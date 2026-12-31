import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFields.EF.MC.ParallelDensity.StageCharacters₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime]

abbrev Q (p : ℕ) : Type := Multiplicative (ZMod p)

theorem exp_Q : ∃ n : ℕ, ∀ q : Q p, q ^ p ^ n = 1 :=
  ⟨1, fun q => by rw [pow_one]; exact Multiplicative.toAdd.injective (by simp)⟩

theorem sep_Q : ∀ a : Q p, a ≠ 1 → ∃ U : OpenSubgroup (Q p), a ∉ U ∧ ∃ n : ℕ, ∀ b : Q p, b ^ p ^ n ∈ U :=
  fun _ ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, exp_Q⟩

theorem los {X : ℕ → Type} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ x : ∀ i, X i, ∀ᶠ i in NatHyperfilter, P i (x i)) :
    ∀ᶠ i in NatHyperfilter, ∀ x, P i x :=
  (h fun i => Classical.epsilon fun x => ¬ P i x).mono fun i k x => by_contra fun n => Classical.epsilon_spec (p := fun x => ¬ P i x) ⟨x, n⟩ k

variable {K : LimitField p} {S : Set (Place p)}

theorem exists_hom {f : 𝔾 p → Q p} (h : IsQuo K.toSubgroup S f) :
    ∃ F : Cl K.toSubgroup S →ₜ* Q p, ∀ g ∈ K.toSubgroup, F (cl K.toSubgroup S g) = f g := by
  obtain ⟨F, hF⟩ := Cl.exists_lift (p := p) (S := S) sep_Q
    ⟨MonoidHom.mk' (fun g : K.toSubgroup => f g) fun a b => h.mul a a.2 b b.2, h.lc.continuous⟩
    fun w hw x hx => h.unr w hw x ⟨hx, x.2⟩
  exact ⟨F, fun g hg => by rw [cl_of_mem hg]; exact hF ⟨g, hg⟩⟩

theorem isQuo_hom (F : Cl K.toSubgroup S →ₜ* Q p) : IsQuo K.toSubgroup S fun g => F (cl K.toSubgroup S g) where
  mul g hg x hx := by rw [cl_mul hg hx, map_mul]
  lc := by
    simp only [cl_coe]
    exact (IsLocallyConstant.iff_continuous _).2 ((map_continuous F).comp (map_continuous (toCl _ S)))
  unr w hw g hg := by rw [cl_eq_one_of_mem_I hw hg.1, map_one]

theorem ofSeq_mem (hK : IsFixedField K.toSubgroup) {s : ℕ → GQ} :
    ofSeq p s ∈ K.toSubgroup ↔ ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m) ∈ K.toSubgroup := by
  have o := FixedSeq.isOpen_comap hK
  rw [← FixedSeq.ofAbsGaloisRat_mem hK, toAbsGaloisRat_ofSeq]
  exact ⟨fun h => tendsto_ultralimit s (o.mem_nhds h), (Subgroup.isClosed_of_isOpen _ o).mem_of_tendsto (tendsto_ultralimit s)⟩

variable (X : FixedSeq K S)

theorem eq_one_of_lim {f : ∀ m, X.Cl' m →ₜ* Q p} {F : Cl K.toSubgroup S →ₜ* Q p}
    (h : X.HomLim (fun m => f m) F) (e : ∀ g ∈ K.toSubgroup, F (cl _ S g) = 1) : ∀ᶠ m in NatHyperfilter, ∀ c, f m c = 1 :=
  FixedSeq.HomLim.unique (g := fun _ _ => 1) h fun s hs => .of_forall fun _ => (e _ hs).symm

theorem gens {ι : Type} [Finite ι] (hK : ∀ m, X.K' m = K) {b : ι → ℕ → GQ}
    (h : IsGens K.toSubgroup S fun i => ofSeq p (b i)) :
    ∀ᶠ m in NatHyperfilter, IsGens K.toSubgroup (X.S' m) fun i => ofAbsGaloisRat p (b i m) := by
  classical
  have hm : ∀ᶠ m in NatHyperfilter, ∀ i, ofAbsGaloisRat p (b i m) ∈ K.toSubgroup :=
    eventually_all.2 fun i => ((X.field (b i)).1 (h.mem i)).mono fun m a => hK m ▸ a
  have hs : ∀ᶠ m in NatHyperfilter, ∀ y : ι → Q p, ∃ f : X.Cl' m →ₜ* Q p, ∀ i, f (cl _ _ (ofAbsGaloisRat p (b i m))) = y i := by
    refine eventually_all.2 fun y => ?_
    obtain ⟨f, hf, e⟩ := h.surj y
    obtain ⟨F, hF⟩ := exists_hom hf
    obtain ⟨f', hl⟩ := X.exists_homs exp_Q F
    exact (eventually_all.2 fun i => hl (b i) (h.mem i)).mono fun m a =>
      ⟨f' m, fun i => (a i).trans ((hF _ (h.mem i)).trans (e i))⟩
  have hi : ∀ᶠ m in NatHyperfilter, ∀ f : X.Cl' m →ₜ* Q p, (∀ i, f (cl _ _ (ofAbsGaloisRat p (b i m))) = 1) → ∀ c, f c = 1 := by
    refine los (X := fun m => X.Cl' m →ₜ* Q p) fun f => Ultrafilter.eventually_imp.2 fun a => ?_
    obtain ⟨F, hl⟩ := X.exists_lim exp_Q f
    refine eq_one_of_lim X hl fun g hg => h.inj _ (isQuo_hom F) (fun i => ?_) g hg
    obtain ⟨m, u, v⟩ := ((hl (b i) (h.mem i)).and a).exists
    exact u.symm.trans (v i)
  filter_upwards [hm, hs, hi] with m hm hs hi
  revert hs hi
  unfold FixedSeq.Cl'
  rw [hK m]
  intro hs hi
  refine ⟨hm, fun y => ?_, fun f hf e g hg => ?_⟩
  · obtain ⟨f, e⟩ := hs y
    exact ⟨_, isQuo_hom f, e⟩
  · obtain ⟨F, hF⟩ := exists_hom hf
    rw [← hF g hg]
    exact hi F (fun i => (hF _ (hm i)).trans (e i)) _

variable {E : ImagQuad p} {F : Fld E}

theorem dec_zero (hF : IsFixedField F.G) {S : F.Lev} {S' : ℕ → F.Lev} (st : Stages S S')
    {f : ∀ m, (S' m).LevelClassGroup →ₜ* Q p} {φ : S.LevelClassGroup →ₜ* Q p} (hl : (DeterminantLimit.fseq hF st).HomLim (fun m => f m) φ)
    (h : ∀ᶠ m in NatHyperfilter, ∀ w ∈ S' m, ∀ g : F.G, ↑g ∈ w.D → f m ((S' m).toCl g) = 1)
    {w : Place p} (hw : w ∈ S) (g : F.G) (hg : ↑g ∈ w.D) : φ (S.toCl g) = 1 := by
  have base : ∀ v, Place.ofSeq p v ∈ S → ∀ g : F.G, ↑g ∈ (Place.ofSeq p v).D → φ (S.toCl g) = 1 := by
    intro v hv
    have cc : IsClosed (Subtype.val '' {x : F.G | φ (S.toCl x) ≠ 1})ᶜ := (F.K.isOpen.isOpenMap_subtype_val _
      ((isOpen_discrete ({1}ᶜ : Set (Q p))).preimage ((map_continuous φ).comp (map_continuous S.toCl)))).isClosed_compl
    have sub : ∀ s : ℕ → GQ, (∀ m, s m ∈ (v m).D) → ofSeq p s ∈ (Subtype.val '' {x : F.G | φ (S.toCl x) ≠ 1})ᶜ := by
      rintro s hs ⟨x, hx, e⟩
      have hs' : ofSeq p s ∈ F.G := e ▸ x.2
      obtain ⟨m, a, b, c, d⟩ := ((hl s hs').and (((DeterminantLimit.ofSeq_mem hF).1 hs').and (h.and ((st.set v).1 hv)))).exists
      refine hx ?_
      have a : φ (cl F.G S.set (ofSeq p s)) = 1 :=
        a.symm.trans ((congrArg (f m) (cl_of_mem b)).trans (c _ d ⟨_, b⟩ (Place.ofAbsGaloisRat_mem_D_ofQ.2 (hs m))))
      rwa [← e, cl_coe] at a
    intro g hg
    by_contra n
    exact limSub_subset cc sub (Place.D_ofSeq v ▸ hg) ⟨g, n, rfl⟩
  obtain ⟨n, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨s, hs⟩ := (denseRange_ofSeq p).exists_mem_open
    (s := (fun x => x * n⁻¹) ⁻¹' (F.G : Set (𝔾 p))) (F.K.isOpen.preimage (continuous_mul_const n⁻¹))
    ⟨n, by simp⟩
  let k : F.G := ⟨ofSeq p s * n⁻¹, hs⟩
  have e : k.1 • n • Place.ofSeq p v = Place.ofSeq p fun m => s m • v m := by
    rw [← Place.ofSeq_smul, smul_smul]; simp [k]
  have := base _ (e ▸ S.isLevel.stable _ k.2 _ hw) (k * g * k⁻¹) (by
    rw [← e, Place.Aux.mem_D_smul]; simpa [mul_assoc] using hg)
  simpa using this

theorem noSha_stage (hF : IsFixedField F.G) {S : F.Lev} {S' : ℕ → F.Lev} (st : Stages S S')
    (h : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → η g = 0) → η = 0) :
    ∀ᶠ m in NatHyperfilter, ∀ η ∈ (S' m).homs (ZMod p), (∀ w ∈ S' m, ∀ g : F.G, ↑g ∈ w.D → η g = 0) → η = 0 := by
  have key : ∀ᶠ m in NatHyperfilter, ∀ f : (S' m).LevelClassGroup →ₜ* Q p,
      (∀ w ∈ S' m, ∀ g : F.G, ↑g ∈ w.D → f ((S' m).toCl g) = 1) → ∀ c, f c = 1 := by
    refine los fun f => Ultrafilter.eventually_imp.2 fun a => ?_
    obtain ⟨φ, hl⟩ := (DeterminantLimit.fseq hF st).exists_lim exp_Q f
    refine eq_one_of_lim _ hl fun g hg => ?_
    have z := h (fun g => (φ (S.toCl g)).toAdd) (S.mem_homs_iff.2 ⟨φ.toMonoidHom, fun _ => rfl⟩)
      fun w hw g hg => toAdd_eq_zero.2 (dec_zero hF st hl a hw g hg)
    rw [cl_of_mem hg]
    exact toAdd_eq_zero.1 (congrFun z ⟨g, hg⟩)
  filter_upwards [key] with m key η hη hz
  obtain ⟨ha, hc, hu⟩ := (S' m).mem_homs_zmod.1 hη
  obtain ⟨f, hf⟩ := Cl.exists_lift (p := p) (S := (S' m).set) sep_Q
    (f := ⟨MonoidHom.mk' (fun g : F.G => Multiplicative.ofAdd (η g)) ha, hc⟩)
    fun w hw x hx => congrArg Multiplicative.ofAdd (hu w hw x hx)
  funext g
  exact congrArg Multiplicative.toAdd ((hf g).symm.trans
    (key f (fun w hw x hx => (hf x).trans (congrArg Multiplicative.ofAdd (hz w hw x hx))) _))

end ArtinAllFields.EF.MC.ParallelDensity.StageCharacters₂
