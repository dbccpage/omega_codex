import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Steps
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Comparison
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.LevelDescent₂
open IsLocalRing Filter
open Z (Form IsFieldSeq)

variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {V : Values B W} {K L L₁ : LimitField p} {S T : Set (Place p)}

variable {A : Type} [CommRing A] [IsLocalRing A] [IsDomain A] [PComplete p A]

variable [IsIso B] [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S)]
  [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup T)] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]

theorem artin_p (hV : V.IsNormalisedByLocalModel) {X : Forms B W L A} {X₁ : Forms B W L₁ A} {ν : Ch L} (sub : S ⊆ T) (le : L₁ ≤ L) (bc : X.Rel X₁ (.id A) fun _ => Form.IsBC)
    (deg : L₁.toSubgroup.relIndex L = p) (η : Cl L.toSubgroup S →* Aˣ) (hη : ∀ (i : ℕ) g, ((η ^ i) g : A) - 1 ∈ maximalIdeal A)
    (ker : ∀ g, η (toCl _ S g) = 1 ↔ g.1 ∈ L₁) {Θ Θ₁ F F₁} (h : V.IsΘ X ν S Θ) (h₁ : V.IsΘ X₁ (Ch.res ν le) S Θ₁) (k : V.IsΘ X ν T F)
    (k₁ : V.IsΘ X₁ (Ch.res ν le) T F₁) (prim : ∀ t, (F t).Primitive) :
    Sim _ (fun t => ∏ i ∈ Finset.range p, Edge.twist _ (η ^ i) (hη i) (Θ t)) fun t => down B le (subset_refl S) (.id A) (Θ₁ t) := by
  have hp : p.Prime := Fact.out
  have pw : ∀ g, (η g : A) ^ p = 1 := (toCl_surjective _ _).forall.2 fun g => by
    have := (η.comp (toCl _ S).toMonoidHom).ker.pow_index_mem g
    rw [(congrArg Subgroup.index (Subgroup.ext ker : (η.comp (toCl _ S).toMonoidHom).ker = L₁.toSubgroup.subgroupOf L)).trans deg, MonoidHom.mem_ker, map_pow] at this
    exact congrArg Units.val this
  obtain ⟨a, ha, na⟩ := SetLike.not_le_iff_exists.1 (mt Subgroup.relIndex_eq_one.2 (deg.trans_ne hp.ne_one))
  lift a to L.toSubgroup using ha
  have hζ := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (pw _) (mt Units.val_eq_one.1 (mt (ker a).1 na)))
  have hx (x : A →+* Ultra ℂ_[p]) : IsPrimitiveRoot (x (η (toCl _ S a))) p :=
    (Polynomial.isRoot_cyclotomic_iff_charZero hp.pos).1 (Polynomial.map_cyclotomic p x ▸ (hζ.isRoot_cyclotomic hp.pos).map)
  have inj := (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
  obtain ⟨z, d⟩ : ∃ z : ℂ_[p], Dense fun x => (x ∈ X.pts ∧ x ∈ X₁.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsBC (X₁.π x m)) ∧ algebraMap _ _ z = x (η (toCl _ S a)) := by
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
    unfold Dense; by_contra! n
    choose f e ne using n
    refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.range p) => ne (z ^ i)) (bc _ fun x m => ?_)
    obtain ⟨i, lt, q⟩ := (hz.map_of_injective inj).eq_pow_of_pow_eq_one (hx x).1
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_range.2 lt) (e _ x ⟨m, by rw [map_pow, q]⟩)
  let Y : Forms B W L A := ⟨setOf _, d, X.π, X.S₀, fun x m => X.lim x m.1.1⟩
  obtain ⟨x, m⟩ : Y.pts.Nonempty := by_contra fun n => one_ne_zero (d 1 fun x m => (n ⟨x, m⟩).elim)
  obtain ⟨ξ, e⟩ : ∃ ξ : Chars (Cl L.toSubgroup S) ℂ_[p], ∀ x ∈ Y.pts, ∀ g, algebraMap ℂ_[p] _ (ξ g) = x (η g) := by
    have ex (g) : ∃ c : ℂ_[p], ∀ x ∈ Y.pts, algebraMap _ _ c = x (η g) :=
      (hζ.eq_pow_of_pow_eq_one (pw g)).elim fun i e => ⟨z ^ i, fun x m => by rw [map_pow, m.2, ← map_pow, e.2]⟩
    choose f e using ex
    let φ := MonoidHom.toHomUnits ⟨⟨f, inj (by simp [e _ x m])⟩, fun _ _ => inj (by simp [e _ x m])⟩
    refine ⟨⟨φ, continuous_of_continuousAt_one φ (EventuallyEq.continuousAt (y := 1) (mem_of_superset (Z.clSub L L₁ S).mem_nhds_one ?_))⟩, fun x m g => e g x m⟩
    rintro _ ⟨g, hg, rfl⟩
    exact Units.ext (inj ((e (toCl _ S g) x m).trans (by simp [(ker g).2 hg])))
  have fin : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, Chars.ext_val fun g => inj (by simpa [e x m] using congrArg x (pw g))⟩
  have ei (i : ℕ) (x) (m : x ∈ Y.pts) (g) : x ((η ^ i) g) = algebraMap ℂ_[p] _ ((ξ ^ i) g) := by simp [e x m]
  have h' (i : Fin p) := Values.IsΘ.twist (X := Y) ⟨h.1, fun x m => h.2 x m.1.1⟩ _ (hη i) fin.pow (ei i)
  have k' (i : Fin p) := Values.IsΘ.twist (X := Y) ⟨k.1, fun x m => k.2 x m.1.1⟩ ((η ^ i.1).comp (Cl.map le_rfl sub).toMonoidHom) (fun _ => hη i _)
    (ξ := (ξ ^ i.1).comp (Cl.map le_rfl sub)) ((Chars.pull (Cl.map le_rfl sub)).isOfFinOrder fin.pow) fun x m g => ei i x m (Cl.map le_rfl sub g)
  simp only [← FamilyComparison.tw_eq ν, FamilyComparison.tw_up] at h' k'
  simp only [Finset.prod_range]
  refine hV.artin (X := Y) (.id A) sub le (d.mono fun x m => ⟨m, m.1.2⟩) (fun i j q => Fin.ext ((hx x).pow_inj i.2 j.2 ?_)) (by simp [deg])
    (fun i => ⟨ContinuousMonoidHom.ext fun g => ?_, fun w n g hg => ?_⟩) h' h₁ k' k₁
    (.inl fun i t n => prim t ((Submodule.sub_mem_iff_right _ n).1 (Ideal.le_radical (Edge.twist_sub_mem _ _ _ _))))
  · simpa [tw, e x m] using congrArg (fun χ : Ch L => algebraMap ℂ_[p] (Ultra ℂ_[p]) (χ a)) q
  · change tw 1 (ξ ^ i.1) ⟨g, le g.2⟩ = 1
    exact Units.ext (inj (by simp [tw, e x m, (ker ⟨g, le g.2⟩).2 g.2]))
  · simp [tw, Z.unrOut_toCl w n g hg]

end ArtinSoluble.L.Fam.LevelDescent₂
