import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Z Filter Topology
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {T : Set (Place p)} {T' : ℕ → Set QPlace} {F : ℕ → IntermediateField ℚ Qb}
  [∀ m, NumberField (F m)] (hF : IsFieldSeq K.toSubgroup fun m => grp (F m))
  {A : Type} [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]

instance {k : Type} [Field k] [NumberField k] (T : Set (Pl k)) : Nonempty (Ray T A) := ⟨1, 1, fun _ => ⟨1, by simp⟩, by simp, by simp⟩

variable (K) in
abbrev DD (w : ℕ → QPlace) : Type := ↥((Place.ofSeq p w).D ⊓ K.toSubgroup)

def up {w} : DD K w →ₜ* K.toSubgroup := ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩

def sy (w : ℕ → QPlace) (x : ∀ m, (F m)ˣ) : DD K w := ⟨ofSeq p fun m => art (F m) (w m) (x m),
  ofSeq_mem_D (.of_forall fun _ => ((isArt _).mem _ _).1), (hF _).2 (.of_forall fun _ => ((isArt _).mem _ _).2)⟩

theorem char_seq {G : ℕ → Subgroup GQ} {D : Subgroup (𝔾 p)} (le : D ≤ K.toSubgroup) (hc : IsClosed (D : Set (𝔾 p)))
    (h : ∀ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ G m) → ofSeq p s ∈ D) (l : D →ₜ* A) : ∃ χ : ℕ → GQ → A,
      (∀ᶠ m in NatHyperfilter, Z.IsChar (G m) .univ (χ m)) ∧ ∀ s (g : D), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, χ m (s m) = l g := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hc.isCompact
  obtain ⟨k, kc, -, ke⟩ := Profinite.exists_lift_of_finite_of_injective_of_surjective (Subtype.val : D → 𝔾 p) continuous_subtype_val
    Subtype.val_injective (fun _ : A => ()) (fun _ => ⟨1, rfl⟩) l l.continuous (fun _ => ()) continuous_const rfl
  obtain ⟨f, hf, e⟩ := exists_locallyConstant_seq (L := K) ((IsLocallyConstant.iff_continuous _).2 (kc.comp continuous_subtype_val))
  have e' : ∀ s (g : D), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, f m (s m) = l g := by
    rintro s ⟨g, hg⟩ ⟨⟩; rw [← ke]; exact e s (le hg)
  refine ⟨f, ?_, e'⟩
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ a ∈ G m, ∀ b ∈ G m, f m (a * b) = f m a * f m b := los_eventually_forall fun a ha => los_eventually_forall fun b hb => by
    filter_upwards [e' (a * b) (⟨_, h a ha⟩ * ⟨_, h b hb⟩) (by simp), e' a ⟨_, h a ha⟩ rfl, e' b ⟨_, h b hb⟩ rfl] with m x y z
    rw [y, z, ← map_mul]; exact x
  filter_upwards [h1, e' 1 1 (by simp)] with m h1 h3
  exact ⟨(hf m).continuous.continuousOn, h3.trans l.map_one, h1, by simp⟩

include hF in
theorem loc_char {w} (l : DD K w →ₜ* A) : ∃ χ : ℕ → GQ → A,
    (∀ᶠ m in NatHyperfilter, Z.IsChar ((w m).D ⊓ grp (F m)) .univ (χ m)) ∧ ∀ s (g : DD K w), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, χ m (s m) = l g :=
  char_seq (G := fun m => (w m).D ⊓ grp (F m)) inf_le_right ((Place.isClosed_D _).inter K.isClosed)
    (fun _ h => ⟨ofSeq_mem_D (h.mono fun _ h => h.1), (hF _).2 (h.mono fun _ h => h.2)⟩) l

theorem loc_seq {w} (l : DD K w →ₜ* A) : ∃ r : ∀ m, (F m)ˣ →* A,
    (∀ᶠ m in NatHyperfilter, SmoothAt (pl (F m) (w m)) (r m)) ∧ ∀ x : ∀ m, (F m)ˣ, ∀ᶠ m in NatHyperfilter, r m (x m) = l (sy hF w x) := by
  obtain ⟨χ, h, e⟩ := loc_char hF l
  obtain ⟨r, hr⟩ := skolem.1 (h.mono fun m h => ((isArt (F m)).recip A).loc _ _ h)
  exact ⟨r, hr.mono fun _ h => h.1, fun x => (hr.and (e _ (sy hF w x) rfl)).mono fun m h => (h.1.2 _).symm.trans h.2⟩

def sequenceSymbolHom {w} (l : DD K w →ₜ* A) : (∀ m, (F m)ˣ) →* A := .mk' (fun x => l (sy hF w x)) fun x y => by
  obtain ⟨r, -, e⟩ := loc_seq hF l
  obtain ⟨m, a, b, c⟩ := ((e x).and ((e y).and (e (x * y)))).exists
  simp [← a, ← b, ← c]

theorem artinSymbol_hom_ext {w} {l l' : DD K w →ₜ* A} (k : ∀ x, l (sy hF w x) = l' (sy hF w x)) (g) : l g = l' g := by
  obtain ⟨χ, h, e⟩ := loc_char hF (l / l')
  obtain ⟨V, hV, E⟩ := isClosed_induced_iff.1 (isClosed_eq l.continuous l'.continuous)
  have E g := Set.ext_iff.1 E g
  refine (E g).1 (limSub_subset (U := fun m => (w m).D) (isClosed_imp K.isOpen hV) (fun s hs hK => ?_) (Place.D_ofSeq (p := p) w ▸ g.2.1) g.2.2)
  let a : DD K w := ⟨ofSeq p s, ofSeq_mem_D (.of_forall hs), hK⟩
  obtain ⟨x, hx⟩ := skolem.1 ((h.and ((hF s).1 hK)).mono fun m h => ((isArt (F m)).recip A).dense _ _ h.1 (s m) ⟨hs m, h.2⟩)
  obtain ⟨m, b, c, d⟩ := (hx.and ((e s a rfl).and (e _ (sy hF w x) rfl))).exists
  exact (E a).2 (div_eq_one.1 ((c.symm.trans (b.1.symm.trans d)).trans (div_eq_one.2 (k x))))

def RayLim (ρ : ∀ m, Ray (pl (F m) '' T' m) A) (f : K.toSubgroup →ₜ* A) : Prop :=
  ∀ w x, ∀ᶠ m in NatHyperfilter, (ρ m).loc (pl (F m) (w m)) (x m) = f (up (sy hF w x))

variable (hT : IsPrimeSet K T) (hT' : IsSetSeq T T')
include hT

include hT' in
theorem exists_rays (cx : ∀ᶠ m in NatHyperfilter, NumberField.IsTotallyComplex (F m)) {f : K.toSubgroup →ₜ* A} (hu : UnrOut T f) :
    ∃ ρ, RayLim (T' := T') hF ρ f := by
  obtain ⟨χ, h, e⟩ := char_seq le_rfl K.isClosed (fun s => (hF s).2) f
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ v ∉ T' m, ∀ i ∈ grp (F m), i ∈ v.I → χ m i = 1 :=
    los_eventually_forall fun v hv => los_eventually_forall fun i hi => los_eventually_imp fun hI => (e i ⟨_, (hF i).2 hi⟩ rfl).mono fun m x =>
      x.trans (hu _ ((hT'.not_mem v).2 hv) _ (ofSeq_mem_I hI))
  obtain ⟨ρ, hρ⟩ := skolem.1 ((h.and (h2.and (cx.and (hT'.isFinPl hF hT)))).mono fun m h =>
    haveI := h.2.2.1; ((isArt (F m)).recip A).glob (T' m) (χ m) h.2.2.2 ⟨h.1.1, h.1.2, h.1.3, h.2.1⟩)
  exact ⟨ρ, fun w x => (hρ.and (e _ (up (sy hF w x)) rfl)).mono fun m h => (h.1 _ _).symm.trans h.2⟩

variable (hA : ∃ n : ℕ, ∀ a : A, a ^ p ^ n = 1)
include hA

include hT' in
theorem exists_rayLim (ρ) : ∃ f : K.toSubgroup →ₜ* A, UnrOut T f ∧ RayLim (T' := T') hF ρ f := by
  obtain ⟨χ, hχ⟩ := skolem.1 ((hT'.isFinPl hF hT).mono fun m h => ((isArt (F m)).recip A).exists_glob (T' m) (ρ m) h)
  obtain ⟨X⟩ := FixedSeq.nonempty hT
  have : ∀ᶠ m in NatHyperfilter, ∃ f : X.Cl' m →ₜ* A, ∀ x, f (toCl _ _ x) = χ m (toAbsoluteGalois p x) := by
    filter_upwards [hχ, hF.unique (G₁ := fun m => (X.K' m).toSubgroup.comap (ofAbsGaloisRat p)) X.field,
      hT'.unique (T' := fun m => Place.ofQ p ⁻¹' X.S' m) X.set] with m ⟨h, _⟩ a b
    have mem (x : (X.K' m).toSubgroup) : toAbsoluteGalois p x ∈ grp (F m) := a ▸ (FixedSeq.ofAbsGaloisRat_mem (X.fixed m)).2 x.2
    refine Cl.exists_lift (fun a h => ⟨⟨⊥, isOpen_discrete _⟩, h, hA⟩)
      ⟨.mk' (fun x : (X.K' m).toSubgroup => χ m (toAbsoluteGalois p x)) fun x y => by simpa using h.mul _ (mem x) _ (mem y),
        h.cont.comp_continuous ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) mem⟩ fun w hw x hx => ?_
    by_cases k : w.IsFixed
    · obtain ⟨v, -, ⟨g, g1, rfl⟩, -, I, -⟩ := k.exists_qPlace
      exact h.unr v (fun o => hw (X.stable m g ((FixedSeq.ofAbsGaloisRat_mem (X.fixed m)).1 (by simp [g1])) _ (b.le o))) _ (mem x) (I.1 hx)
    · exact (congrArg (χ m) (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia k hx)).trans h.one
  obtain ⟨f, hf⟩ := skolem.1 this
  obtain ⟨φ, hφ⟩ := X.exists_lim hA f
  refine ⟨φ.comp (toCl _ _), fun w hw g hg => (congrArg φ (toCl_inertia hw hg)).trans (map_one φ), fun w x => ?_⟩
  have mem : (ofSeq p fun m => art (F m) (w m) (x m)) ∈ K.toSubgroup := (sy hF w x).2.2
  filter_upwards [hχ, hf, hφ _ mem, (X.field _).1 mem] with m a b c d
  rwa [cl_of_mem d, cl_of_mem mem, b, toAbsGaloisRat_ofAbsGaloisRat, a.2] at c

omit hA hT in
theorem zmod_pow (n : ℕ) : ∃ k : ℕ, ∀ a : Multiplicative (ZMod (p ^ n)), a ^ p ^ k = 1 :=
  ⟨n, fun a => by simpa using pow_card_eq_one (x := a)⟩

omit hA in
theorem exists_primes : ∃ (J : Type) (_ : Fintype J) (q : J → ℕ → QPlace), (∀ j, Place.ofSeq p (q j) ∉ T) ∧
    ∀ (n : ℕ) (f : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))), UnrOut T f → (∀ j x, f (up (sy hF (q j) x)) = 1) → f = 1 := by
  obtain ⟨s, hs⟩ := Cl.fg hT
  have (c : Cl K.toSubgroup T) : ∃ (q : ℕ → QPlace) (g : DD K q), Place.ofSeq p q ∉ T ∧ toCl _ T (up g) = c := by
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
    obtain ⟨q, o, -, -, out, r, -⟩ := ArtinSoluble.chebotarev hT g.2 Set.countable_empty
    obtain ⟨v, a, ha, e⟩ := exists_ofSeq_mem_prime K q.w
    have fr : q.w.IsFrob K q.φ := by cases o; assumption
    refine ⟨v, ⟨a * q.φ * a⁻¹, e ▸ Place.conj_mem_D_smul.2 fr.mem_D, K.mul_mem (K.mul_mem ha fr.mem) (K.inv_mem ha)⟩, e ▸ out a, ?_⟩
    have : ArtinSoluble.cl K T (g.1⁻¹ * q.φ) = 1 := cl_eq_one_of_mem_ramKer r
    have := (cl_coe (S := T) (g⁻¹ * ⟨q.φ, fr.mem⟩)).symm.trans this
    change toCl K.toSubgroup T (⟨a, ha⟩ * ⟨q.φ, fr.mem⟩ * (⟨a, ha⟩ : K.toSubgroup)⁻¹) = _
    simp only [map_mul, map_inv, inv_mul_eq_one] at this ⊢
    simp [this]
  choose q g hq hg using this
  refine ⟨s, inferInstance, fun j => q j, fun j => hq j, fun n f hu e => ?_⟩
  obtain ⟨φ, hφ⟩ := Cl.exists_lift (fun a h => ⟨⟨⊥, isOpen_discrete _⟩, h, zmod_pow n⟩) f hu
  have : ⊤ ≤ φ.toMonoidHom.ker := hs ▸ Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun c hc =>
    hg c ▸ (hφ _).trans (artinSymbol_hom_ext hF (l := f.comp up) (l' := 1) (e ⟨c, hc⟩) _)) (isClosed_singleton.preimage φ.continuous)
  exact DFunLike.ext _ _ fun x => (hφ x).symm.trans (this trivial)

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
