import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.LocalLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.FinitePlaces
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.EventuallyConstantIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, MeasurableSpace (G i)]
def jn (a : ι) (t : G a) (y : ∀ i : {i // ¬ i = a}, G i) : ∀ i, G i :=
  (MeasurableEquiv.piEquivPiSubtypeProd G (· = a)).symm
    ((MeasurableEquiv.piUnique (fun i : {i // i = a} => G i)).symm t, y)
theorem jn_apply_self (a : ι) (t : G a) (y : ∀ i : {i // ¬ i = a}, G i) : jn a t y a = t := by
  simp [jn, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique]
  rfl
theorem jn_apply_of_ne (a : ι) (t : G a) (y : ∀ i : {i // ¬ i = a}, G i) {i : ι} (h : ¬ i = a) :
    jn a t y i = y ⟨i, h⟩ := by
  simp [jn, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]
theorem update_insertCoordinate (a : ι) (t t' : G a) (y : ∀ i : {i // ¬ i = a}, G i) :
    Function.update (jn a t y) a t' = jn a t' y := by
  funext i
  by_cases h : i = a
  · subst h; simp [jn_apply_self]
  · rw [Function.update_of_ne h, jn_apply_of_ne a t y h, jn_apply_of_ne a t' y h]
theorem slice (m : ∀ i, Measure (G i)) [∀ i, SigmaFinite (m i)] (a : ι) {F : (∀ i, G i) → ℂ}
    (hF : Integrable F (Measure.pi m)) :
    ∫ x, F x ∂Measure.pi m = ∫ y, ∫ t, F (jn a t y) ∂m a ∂Measure.pi (fun i : {i // ¬ i = a} => m i) := by
  have e := measurePreserving_piEquivPiSubtypeProd m (· = a)
  have e' := e.symm
  rw [← e'.integral_comp' F]
  have hi := (e'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  refine (integral_prod_symm _ hi).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  let : Fintype {i // i = a} := Subtype.fintype _
  have u := measurePreserving_piUnique (X := fun i : {i // i = a} => G i) (fun i => m i)
  exact (u.symm.integral_comp' (fun z => F ((MeasurableEquiv.piEquivPiSubtypeProd G (· = a)).symm (z, y)))).symm
instance sigmaFinite_ite {α : Type} [MeasurableSpace α] (p : Prop) [Decidable p] (a b : Measure α) [SigmaFinite a]
    [SigmaFinite b] : SigmaFinite (if p then a else b) := by
  split <;> assumption
def mT (μ ν : ∀ i, Measure (G i)) (T : Finset ι) : ∀ i, Measure (G i) := fun i => if i ∈ T then ν i else μ i
instance (μ ν : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (T : Finset ι) (i : ι) :
    SigmaFinite (mT μ ν T i) := by unfold mT; infer_instance
theorem prod_rep (μ ν : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : ∀ i, G i → ℂ) (c : ι → ℂ) (Φ : (∀ i, G i) → ℂ)
    (hI : ∀ T : Finset ι, Integrable (fun x => (∏ i ∈ Tᶜ, f i (x i)) * Φ x) (Measure.pi (mT μ ν T)))
    (hs : ∀ i (x : ∀ j, G j), ∫ t, f i t * Φ (Function.update x i t) ∂μ i =
      c i * ∫ t, Φ (Function.update x i t) ∂ν i) :
    ∫ x, (∏ i, f i (x i)) * Φ x ∂Measure.pi μ = (∏ i, c i) * ∫ x, Φ x ∂Measure.pi ν := by
  have key : ∀ T : Finset ι, ∫ x, (∏ i, f i (x i)) * Φ x ∂Measure.pi μ =
      (∏ i ∈ T, c i) * ∫ x, (∏ i ∈ Tᶜ, f i (x i)) * Φ x ∂Measure.pi (mT μ ν T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : mT μ ν ∅ = μ := funext fun i => by simp [mT]
      simp [this]
    | insert a T ha IH =>
      suffices h : ∫ x, (∏ i ∈ Tᶜ, f i (x i)) * Φ x ∂Measure.pi (mT μ ν T) =
          c a * ∫ x, (∏ i ∈ (insert a T)ᶜ, f i (x i)) * Φ x ∂Measure.pi (mT μ ν (insert a T)) by
        rw [IH, Finset.prod_insert ha, h]; ring
      rw [slice _ a (hI T), slice _ a (hI (insert a T))]
      have hm : (fun i : {i // ¬ i = a} => mT μ ν T i) = fun i : {i // ¬ i = a} => mT μ ν (insert a T) i :=
        funext fun i => by simp [mT, Finset.mem_insert, i.2]
      rw [hm, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h1 : mT μ ν T a = μ a := by simp [mT, ha]
      have h2 : mT μ ν (insert a T) a = ν a := by simp [mT]
      have hw : ∀ t t' : G a, (∏ i ∈ (insert a T)ᶜ, f i (jn a t y i)) = ∏ i ∈ (insert a T)ᶜ, f i (jn a t' y i) :=
        fun t t' => Finset.prod_congr rfl fun i hi => by
          have : ¬ i = a := fun e => by simp [e] at hi
          rw [jn_apply_of_ne a t y this, jn_apply_of_ne a t' y this]
      have hs' : ∀ t0 : G a, ∏ i ∈ Tᶜ, f i (jn a t0 y i) = f a t0 * ∏ i ∈ (insert a T)ᶜ, f i (jn a t0 y i) := by
        intro t0
        have : Tᶜ = insert a (insert a T)ᶜ := by
          ext i; by_cases e : i = a <;> simp [e, ha]
        rw [this, Finset.prod_insert (by simp), jn_apply_self]
      simp only [h1, h2]
      rcases isEmpty_or_nonempty (G a) with hE | hne
      · simp [Measure.eq_zero_of_isEmpty (μ a), Measure.eq_zero_of_isEmpty (ν a)]
      obtain ⟨t0⟩ := hne
      have L : ∫ t, (∏ i ∈ Tᶜ, f i (jn a t y i)) * Φ (jn a t y) ∂μ a =
          (∏ i ∈ (insert a T)ᶜ, f i (jn a t0 y i)) * ∫ t, f a t * Φ (Function.update (jn a t0 y) a t) ∂μ a := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [hs' t, hw t t0, update_insertCoordinate]; ring
      have R : ∫ t, (∏ i ∈ (insert a T)ᶜ, f i (jn a t y i)) * Φ (jn a t y) ∂ν a =
          (∏ i ∈ (insert a T)ᶜ, f i (jn a t0 y i)) * ∫ t, Φ (Function.update (jn a t0 y) a t) ∂ν a := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [hw t t0, update_insertCoordinate]
      rw [L, R, hs]; ring
  have := key Finset.univ
  have hm : mT μ ν Finset.univ = ν := funext fun i => by simp [mT]
  simpa [hm] using this
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def Eqv (ρ : Rp (GLv (Fin n) v)) (T : ρ.Y →ₗ[ℂ] FnL n v) : Prop := ∀ g y, T (ρ.π g y) = rt g (T y)
theorem eqv_inj {ρ : Rp (GLv (Fin n) v)} (hg : ρ.Good) {T} (hT : Eqv ρ T) (h0 : T ≠ 0) :
    Function.Injective T := by
  rcases hg.2.2 (LinearMap.ker T) (fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢; rw [hT, hy]; rfl) with h | h
  · exact LinearMap.ker_eq_bot.1 h
  · exact absurd (LinearMap.ker_eq_top.1 h) h0
def stY (ρ : Rp (GLv (Fin n) v)) (y : ρ.Y) : Subgroup (GLv (Fin n) v) where
  carrier := {g | ρ.π g y = y}
  mul_mem' := fun {g g'} h h' => by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [h', h]
  one_mem' := by simp
  inv_mem' := fun {g} h => by
    simp only [Set.mem_ofPred_eq] at *
    nth_rw 1 [← h]; rw [← Module.End.mul_apply, ← map_mul]; simp
theorem eqv_smooth {ρ : Rp (GLv (Fin n) v)} (hs : Smooth ρ.π) {T} (hT : Eqv ρ T) (y : ρ.Y) : FSmooth (T y) :=
  Subgroup.isOpen_mono (H₁ := stY ρ y) (H₂ := stab (T y))
    (fun g (hg : ρ.π g y = y) => show rt g (T y) = T y by rw [← hT, hg]) (hs y)
theorem irr_range {ρ : Rp (GLv (Fin n) v)} (hg : ρ.Good) (ha : Admis ρ.π) {T} (hT : Eqv ρ T) (h0 : T ≠ 0) :
    IrrAdmFn (LinearMap.range T) := by
  have inj := eqv_inj hg hT h0
  refine ⟨fun g f hf => ?_, fun e => h0 (LinearMap.range_eq_bot.1 e), fun f hf => ?_, fun W hW hi => ?_,
    fun J hJ => ?_⟩
  · obtain ⟨y, rfl⟩ := hf; exact ⟨ρ.π g y, hT g y⟩
  · obtain ⟨y, rfl⟩ := hf; exact eqv_smooth hg.1 hT y
  · rcases hg.2.2 (W.comap T) (fun g y hy => by
      show T _ ∈ W; rw [hT]; exact hi g _ hy) with h | h
    · left
      refine eq_bot_iff.2 fun f hf => ?_
      obtain ⟨y, rfl⟩ := hW hf
      have : y ∈ W.comap T := hf
      rw [h, Submodule.mem_bot] at this
      rw [this, map_zero]; exact zero_mem _
    · right
      refine le_antisymm hW ?_
      rintro _ ⟨y, rfl⟩
      have : y ∈ W.comap T := h ▸ Submodule.mem_top
      exact this
  · obtain ⟨W0, fd, hW0⟩ := ha.2 J hJ
    refine ⟨W0.map T, inferInstance, fun f hf hfix => ?_⟩
    obtain ⟨y, rfl⟩ := hf
    exact ⟨y, hW0 y fun j hj => inj (by rw [hT, hfix j hj]), rfl⟩
theorem subquotient_range_of_equivariant {ρ : Rp (GLv (Fin n) v)} (hg : ρ.Good) {T T'} (hT : Eqv ρ T) (hT' : Eqv ρ T') (h0 : T ≠ 0)
    {𝔤 : Fam n v} {z} (h : 𝔤.SubQ z (LinearMap.range T)) : 𝔤.SubQ z (LinearMap.range T') := by
  obtain ⟨A, hA, hi, S, e, hS⟩ := h
  have inj := eqv_inj hg hT h0
  let E := LinearEquiv.ofInjective T inj
  obtain ⟨Q, hQ⟩ := LinearMap.exists_extend (T' ∘ₗ E.symm.toLinearMap)
  have hq : ∀ y, Q (T y) = T' y := fun y => by
    have := LinearMap.congr_fun hQ (E y)
    simpa [E] using this
  have hQT : Q ∘ₗ T = T' := LinearMap.ext hq
  refine ⟨A, hA, hi, Q ∘ₗ S, ?_, fun g ξ hξ => ?_⟩
  · rw [Submodule.map_comp, e, ← LinearMap.range_comp, hQT]
  · have : S ξ ∈ LinearMap.range T := e ▸ Submodule.mem_map_of_mem hξ
    obtain ⟨y, hy⟩ := this
    simp only [LinearMap.comp_apply, hS g ξ hξ, ← hy]
    rw [← hT g y, hq, hT', hq]
theorem whittaker_subset_of_subquotient {ρ : Rp (GLv (Fin n) v)} (hg : ρ.Good) (ha : Admis ρ.π) {ψ : AddChar (Fv K v) Circle}
    (hG : InGen n ψ) {T} (hT : Eqv ρ T) (h0 : T ≠ 0) {𝔤 : Fam n v} {z} (h : 𝔤.SubQ z (LinearMap.range T)) :
    AutomorphicRepresentationsGL.Wh ρ ψ ⊆ 𝔤.FamilyWhittakerModel ψ z := by
  rintro W ⟨Λ, hΛ, y, rfl⟩
  by_cases hL : Λ = 0
  · subst hL
    exact (show (fun g => (0 : ρ.Y →ₗ[ℂ] ℂ) (ρ.π g y)) = 0 from funext fun g => rfl) ▸ zero_mem _
  let T' : ρ.Y →ₗ[ℂ] FnL n v :=
    { toFun := fun y g => Λ (ρ.π g y)
      map_add' := fun a b => funext fun g => by simp
      map_smul' := fun c a => funext fun g => by simp }
  have hT' : Eqv ρ T' := fun g y => funext fun a => by
    simp [T', rt, map_mul, Module.End.mul_apply]
  have h0' : T' ≠ 0 := fun e => hL (LinearMap.ext fun y => by
    simpa [T'] using congrFun (LinearMap.congr_fun e y) 1)
  have le := hG 𝔤 z _ (irr_range hg ha hT' h0') (fun W hW u hu a => by
    obtain ⟨y', rfl⟩ := hW
    simp [T', map_mul, Module.End.mul_apply, hΛ u hu]) (subquotient_range_of_equivariant hg hT hT' h0 h)
  exact le ⟨y, rfl⟩
def Mρ (ρ : Rp (GLv (Fin n) v)) : Submodule ℂ (FnL n v) :=
  ⨆ T : {T : ρ.Y →ₗ[ℂ] FnL n v // Eqv ρ T}, LinearMap.range T.1
theorem mem_Mρ {ρ : Rp (GLv (Fin n) v)} {T} (hT : Eqv ρ T) (y : ρ.Y) : T y ∈ Mρ ρ :=
  Submodule.mem_iSup_of_mem (⟨T, hT⟩ : {T : ρ.Y →ₗ[ℂ] FnL n v // Eqv ρ T}) ⟨y, rfl⟩
def IsSubquotientOfFamilyMember (𝔤 : Fam n v) (ρ : Rp (GLv (Fin n) v)) (z : 𝔤.Z) : Prop :=
  ∃ T, Eqv ρ T ∧ T ≠ 0 ∧ 𝔤.SubQ z (LinearMap.range T)
def νJ (J : Subgroup (GLv (Fin n) v)) : Measure (GLv (Fin n) v) := Measure.map Subtype.val (normalizedHaar J Set.univ)
theorem cpt_J {J : Subgroup (GLv (Fin n) v)} (hJo : IsOpen (J : Set (GLv (Fin n) v))) (hJK : J ≤ IntegralGLSubgroup v (Fin n)) :
    CompactSpace J :=
  isCompact_iff_compactSpace.1 (integralGLSubgroup_compact.of_isClosed_subset (J.isClosed_of_isOpen hJo) hJK)
theorem int_νJ {J : Subgroup (GLv (Fin n) v)} (hJo : IsOpen (J : Set (GLv (Fin n) v))) {F : FnL n v} :
    ∫ x, F x ∂νJ J = ∫ j : J, F j.1 ∂normalizedHaar J Set.univ :=
  (MeasurableEmbedding.subtype_coe (J.isClosed_of_isOpen hJo).measurableSet).integral_map _
theorem integrable_of_continuous_open_subgroup_measure {J : Subgroup (GLv (Fin n) v)} (hJo : IsOpen (J : Set (GLv (Fin n) v))) (hJK : J ≤ IntegralGLSubgroup v (Fin n))
    {F : FnL n v} (hF : Continuous F) : Integrable F (νJ J) := by
  have := cpt_J hJo hJK
  have : (normalizedHaar J Set.univ).IsHaarMeasure := inferInstance
  refine ((MeasurableEmbedding.subtype_coe (J.isClosed_of_isOpen hJo).measurableSet).integrable_map_iff).2 ?_
  exact (hF.comp continuous_subtype_val).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
theorem act_M {ρ : Rp (GLv (Fin n) v)} (hg : ρ.Good) (ha : Admis ρ.π) {𝔤 : Fam n v}
    {J : Subgroup (GLv (Fin n) v)} (hJo : IsOpen (J : Set (GLv (Fin n) v))) (hJK : J ≤ IntegralGLSubgroup v (Fin n))
    {h : FnL n v} (hl : IsLocallyConstant h) (hc : HasCompactSupport h) {a : 𝔤.Z → ℂ}
    (hh : ∀ 𝒱, IrrAdmFn 𝒱 → (∀ z, 𝔤.SubQ z 𝒱 → ∀ f ∈ 𝒱, rightConvolution₂ h f = a z • eJ J f) ∧
      ((∀ z, ¬ 𝔤.SubQ z 𝒱) → ∀ f ∈ 𝒱, rightConvolution₂ h f = 0))
    (c : ℂ) (hcz : (∃ z, IsSubquotientOfFamilyMember 𝔤 ρ z ∧ a z = c) ∨ ((∀ z, ¬ IsSubquotientOfFamilyMember 𝔤 ρ z) ∧ c = 0)) :
    ∀ F ∈ Mρ ρ, ∫ x, h x * F x ∂localHaarGL n v = c * ∫ x, F x ∂νJ J := by
  suffices H : ∀ F ∈ Mρ ρ, FSmooth F ∧ ∫ x, h x * F x ∂localHaarGL n v = c * ∫ x, F x ∂νJ J from fun F hF => (H F hF).2
  intro F hF
  have i1 : ∀ F : FnL n v, FSmooth F → Integrable (fun x => h x * F x) (localHaarGL n v) := fun F hs => by
    simpa using SymplecticTransfer.E2.lc_int hl hc hs 1
  have i2 : ∀ F : FnL n v, FSmooth F → Integrable F (νJ J) := fun F hs =>
    integrable_of_continuous_open_subgroup_measure hJo hJK hs.isLocallyConstant.continuous
  refine Submodule.iSup_induction _ (motive := fun F => FSmooth F ∧ ∫ x, h x * F x ∂localHaarGL n v = c * ∫ x, F x ∂νJ J)
    hF (fun T F hF => ?_) ⟨FSmooth.zero, by simp⟩ (fun F F' a b => ?_)
  · obtain ⟨y, rfl⟩ := hF
    refine ⟨eqv_smooth hg.1 T.2 y, ?_⟩
    by_cases h0 : T.1 = 0
    · simp [h0]
    have key : rightConvolution₂ h (T.1 y) 1 = c * eJ J (T.1 y) 1 := by
      rcases hcz with ⟨z, ⟨T0, hT0, h00, hs⟩, rfl⟩ | ⟨hn, rfl⟩
      · rw [((hh _ (irr_range hg ha T.2 h0)).1 z (subquotient_range_of_equivariant hg hT0 T.2 h00 hs) _ ⟨y, rfl⟩)]; rfl
      · rw [((hh _ (irr_range hg ha T.2 h0)).2 (fun z hz => hn z ⟨T.1, T.2, h0, hz⟩) _ ⟨y, rfl⟩)]; simp
    simpa [rightConvolution₂, eJ, int_νJ hJo] using key
  · refine ⟨a.1.add b.1, ?_⟩
    simp only [Pi.add_apply, mul_add]
    rw [integral_add (i1 _ a.1) (i1 _ b.1), integral_add (i2 _ a.1) (i2 _ b.1), a.2, b.2, mul_add]
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev LocalGLProductOver (S : Finset (Pl K)) (n : ℕ) := ∀ v : S, GL (Fin n) (Fv K v.1)
abbrev νS (S : Finset (Pl K)) (n : ℕ) : Measure (LocalGLProductOver S n) := Measure.pi fun v => localHaarGL n v.1
def finiteAdeleUpdate (S : Finset (Pl K)) (a : FiniteAdeles₄ K) (c : ∀ v : S, Fv K v.1) : FiniteAdeles₄ K :=
  ⟨fun w => if h : w ∈ S then c ⟨w, h⟩ else a w, by
    filter_upwards [a.2, S.finite_toSet.eventually_cofinite_notMem] with w h h'
    rw [dif_neg (show w ∉ S from h')]; exact h⟩
theorem ev_updS_eq_dite (S : Finset (Pl K)) (a : FiniteAdeles₄ K) (c : ∀ v : S, Fv K v.1) (w : Pl K) :
    ev w (finiteAdeleUpdate S a c) = if h : w ∈ S then c ⟨w, h⟩ else ev w a := rfl
def mS (S : Finset (Pl K)) (M : ∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1)) : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K) :=
  of fun i j => finiteAdeleUpdate S ((1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) i j) fun v => M v i j
theorem ev_mS_apply (S : Finset (Pl K)) (M : ∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1)) (w : Pl K) (i j) :
    ev w (mS S M i j) = if h : w ∈ S then M ⟨w, h⟩ i j else (1 : Matrix (Fin n) (Fin n) (Fv K w)) i j := by
  simp only [mS, of_apply, ev_updS_eq_dite]
  split_ifs <;> simp [one_apply, apply_ite (ev w)]
theorem finiteAdelicMatrixOf_mul (S : Finset (Pl K)) (M N : ∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1)) :
    mS S (M * N) = mS S M * mS S N := by
  refine Matrix.ext fun i j => ext_ev fun w => ?_
  rw [ev_mS_apply, mul_apply, map_sum]
  simp only [map_mul, ev_mS_apply]
  by_cases h : w ∈ S
  · simp only [dif_pos h, Pi.mul_apply, mul_apply]
  · simp only [dif_neg h, ← mul_apply, one_mul]
theorem finiteAdelicMatrixOf_one (S : Finset (Pl K)) : mS S (fun _ => (1 : Matrix (Fin n) (Fin n) _)) = 1 := by
  refine Matrix.ext fun i j => ext_ev fun w => ?_
  rw [ev_mS_apply]
  split_ifs <;> simp [one_apply, apply_ite (ev w)]
def localProductToFiniteAdelicGL (S : Finset (Pl K)) : LocalGLProductOver S n →* GL (Fin n) (FiniteAdeles₄ K) where
  toFun x := ⟨mS S fun v => (x v).val, mS S fun v => (x v)⁻¹.val,
    by rw [← finiteAdelicMatrixOf_mul]; convert finiteAdelicMatrixOf_one S; simp,
    by rw [← finiteAdelicMatrixOf_mul]; convert finiteAdelicMatrixOf_one S; simp⟩
  map_one' := Units.ext (by
    show mS S (fun v => ((1 : LocalGLProductOver S n) v).val) = 1
    simp only [Pi.one_apply, Units.val_one]; exact finiteAdelicMatrixOf_one S)
  map_mul' x y := Units.ext (by simp only [Units.val_mul, Pi.mul_apply]; rw [← finiteAdelicMatrixOf_mul]; rfl)
def jX (S : Finset (Pl K)) : LocalGLProductOver S n →* GA K (Fin n) := (MonoidHom.inr _ _).comp (localProductToFiniteAdelicGL S)
theorem jX_fst_eq_one (S : Finset (Pl K)) (x : LocalGLProductOver S n) : (jX S x).1 = 1 := rfl
theorem cA_jX_eq_dite (S : Finset (Pl K)) (x : LocalGLProductOver S n) (w : Pl K) :
    cA w (jX S x) = if h : w ∈ S then x ⟨w, h⟩ else 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ev w (mS S (fun v => (x v).val) i j) = _
  rw [ev_mS_apply]
  split_ifs <;> simp
theorem continuous_jX (S : Finset (Pl K)) : Continuous (jX (n := n) S) := by
  refine (Continuous.prodMk_right 1).comp (cont_gl (fun i j => ?_) fun i j => ?_)
  · refine AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ S (fun x w hw => ?_) fun w => ?_
    · show ‖ev w (mS S _ i j)‖ ≤ 1
      rw [ev_mS_apply, dif_neg hw, one_apply]; split_ifs <;> simp
    · show Continuous fun x : LocalGLProductOver S n => ev w (mS S (fun v => (x v).val) i j)
      simp only [ev_mS_apply]
      split_ifs with h
      · exact (gl_entry_cont i j).comp (continuous_apply _)
      · exact continuous_const
  · refine AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ S (fun x w hw => ?_) fun w => ?_
    · show ‖ev w (mS S _ i j)‖ ≤ 1
      rw [ev_mS_apply, dif_neg hw, one_apply]; split_ifs <;> simp
    · show Continuous fun x : LocalGLProductOver S n => ev w (mS S (fun v => (x v)⁻¹.val) i j)
      simp only [ev_mS_apply]
      split_ifs with h
      · exact (gl_inv_entry_cont i j).comp (continuous_apply _)
      · exact continuous_const
theorem jX_update_eq_mul_jF (S : Finset (Pl K)) (x : LocalGLProductOver S n) (v : S) (t : GL (Fin n) (Fv K v.1)) :
    jX S (Function.update x v t) = jX S (Function.update x v 1) * finitePlaceEmbeddingGL v.1 t := by
  refine adelicGL_ext₃ (by simp [jX_fst_eq_one, finiteEmbedding_fst]) fun w => ?_
  rw [map_mul, cA_jX_eq_dite, cA_jX_eq_dite]
  by_cases e : w = v.1
  · subst e
    rw [dif_pos v.2, dif_pos v.2, cA_jF_eq_self]
    simp
  · rw [cA_jF_eq_one_of_ne e, mul_one]
    split_ifs with h
    · rw [Function.update_of_ne (fun h' => e (congrArg Subtype.val h')),
        Function.update_of_ne (fun h' => e (congrArg Subtype.val h'))]
    · rfl
theorem jX_mul_jF_comm_of_not_mem (S : Finset (Pl K)) (x : LocalGLProductOver S n) {w : Pl K} (hw : w ∉ S) (t : GL (Fin n) (Fv K w)) :
    jX S x * finitePlaceEmbeddingGL w t = finitePlaceEmbeddingGL w t * jX S x := by
  refine adelicGL_ext₃ (by simp [jX_fst_eq_one, finiteEmbedding_fst]) fun u => ?_
  rw [map_mul, map_mul, cA_jX_eq_dite]
  by_cases e : u = w
  · subst e; rw [dif_neg hw]; simp
  · rw [cA_jF_eq_one_of_ne e]; simp
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem locF : T.LocalComponentsAdmissible := LocalHarmonicAnalysis.StrongMultiplicityOne₂.lF LocalHarmonicAnalysis.flathAll
theorem fin_span (π : Cusp K (Fin n)) (v : Pl K) {φ} (hφ : φ ∈ π.fin) :
    φ ∈ Submodule.span ℂ {f | ∃ j : (π.loc v).Y →ₗ[ℂ] (GA K (Fin n) → ℂ), (∀ y, j y ∈ π.1) ∧
      (∀ g y, j ((π.loc v).π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ f ∈ LinearMap.range j} := by
  obtain ⟨ρ0, g0, -, hs⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
  by_cases h0 : ∃ j : ρ0.Y →ₗ[ℂ] (GA K (Fin n) → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π.fin) ∧
      ∀ g y, j (ρ0.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)
  · obtain ⟨j, j0, j1, j2⟩ := h0
    obtain ⟨e, he⟩ := (locF K n π v).2.2.1 ρ0 ⟨g0, j, j0, fun y => (j1 y).1, j2⟩
    refine Submodule.span_mono ?_ (hs hφ)
    rintro f ⟨j', j1', j2', hf⟩
    refine ⟨j' ∘ₗ e.symm.toLinearMap, fun y => (j1' _).1, fun g y => ?_, ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← j2']; congr 1
      apply e.injective; rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · obtain ⟨y, rfl⟩ := hf; exact ⟨e y, by simp⟩
  · push Not at h0
    have hsub : {φ | ∃ j : ρ0.Y →ₗ[ℂ] (GA K (Fin n) → ℂ), (∀ y, j y ∈ π.fin) ∧
        (∀ g y, j (ρ0.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ φ ∈ LinearMap.range j} ⊆ ({0} : Set (GA K (Fin n) → ℂ)) := by
      rintro f ⟨j, j1, j2, y, rfl⟩
      by_contra hne
      obtain ⟨g, y', hg⟩ := h0 j (fun e => hne (by simp [e])) j1
      exact hg (j2 g y')
    have := Submodule.span_mono (R := ℂ) hsub (hs hφ)
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    subst this; exact zero_mem _
theorem slice_M (π : Cusp K (Fin n)) (v : Pl K) {φ} (hφ : φ ∈ π.fin) (g0 : GA K (Fin n)) :
    (fun x => φ (g0 * finitePlaceEmbeddingGL v x)) ∈ AdelicProductDensity.Mρ (π.loc v) := by
  let L : (GA K (Fin n) → ℂ) →ₗ[ℂ] FnL n v := LinearMap.funLeft ℂ ℂ fun x => g0 * finitePlaceEmbeddingGL v x
  refine (Submodule.span_le (p := (AdelicProductDensity.Mρ (π.loc v)).comap L)).2 ?_ (fin_span π v hφ)
  rintro f ⟨j, -, j2, y, rfl⟩
  exact mem_Mρ (T := L ∘ₗ j) (fun g y' => funext fun x => by
    simp [L, LinearMap.funLeft, j2, rt, map_mul, mul_assoc]) y
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem νJ_fin {v : Pl K} {J : Subgroup (GLv (Fin n) v)} (hJo : IsOpen (J : Set (GLv (Fin n) v)))
    (hJK : J ≤ IntegralGLSubgroup v (Fin n)) : IsFiniteMeasure (νJ J) := by
  have := cpt_J hJo hJK
  unfold νJ; infer_instance
theorem νJ_compl {v : Pl K} {J : Subgroup (GLv (Fin n) v)} (hJo : IsOpen (J : Set (GLv (Fin n) v))) :
    νJ J (J : Set (GLv (Fin n) v))ᶜ = 0 := by
  rw [νJ, Measure.map_apply measurable_subtype_coe (J.isClosed_of_isOpen hJo).measurableSet.compl]
  convert measure_empty (μ := normalizedHaar J Set.univ)
  ext x; simp
theorem integrable_prod_mul_mixed_pi_measure {S : Finset (Pl K)} {Φ : LocalGLProductOver S n → ℂ} (hΦ : Continuous Φ) {f : ∀ v : S, FnL n v.1}
    (hfc : ∀ v, Continuous (f v)) (hcs : ∀ v, HasCompactSupport (f v)) {J : ∀ v : S, Subgroup (GLv (Fin n) v.1)}
    (hJo : ∀ v, IsOpen (J v : Set (GLv (Fin n) v.1))) (hJK : ∀ v, J v ≤ IntegralGLSubgroup v.1 (Fin n)) (T : Finset S) :
    Integrable (fun x => (∏ i ∈ Tᶜ, f i (x i)) * Φ x)
      (Measure.pi (mT (fun v => localHaarGL n v.1) (fun v => νJ (J v)) T)) := by
  have fi := fun v => νJ_fin (hJo v) (hJK v)
  have : ∀ i, IsFiniteMeasureOnCompacts (mT (fun v => localHaarGL n v.1) (fun v => νJ (J v)) T i) := fun i => by
    unfold mT; split_ifs <;> infer_instance
  set μ := Measure.pi (mT (fun v => localHaarGL n v.1) (fun v => νJ (J v)) T)
  let C : Set (LocalGLProductOver S n) := Set.univ.pi fun i => if i ∈ T then (J i : Set (GLv (Fin n) i.1)) else tsupport (f i)
  have hC : IsCompact C := isCompact_univ_pi fun i => by
    split_ifs
    · exact integralGLSubgroup_compact.of_isClosed_subset ((J i).isClosed_of_isOpen (hJo i)) (hJK i)
    · exact hcs i
  have hF : Continuous fun x : LocalGLProductOver S n => (∏ i ∈ Tᶜ, f i (x i)) * Φ x :=
    (continuous_finsetProd _ fun i _ => (hfc i).comp (continuous_apply i)).mul hΦ
  have h1 : IntegrableOn (fun x : LocalGLProductOver S n => (∏ i ∈ Tᶜ, f i (x i)) * Φ x) C μ :=
    hF.continuousOn.integrableOn_compact hC
  have ae : ∀ᵐ x ∂μ, ∀ i ∈ T, x i ∈ J i := by
    have : ∀ i : S, ∀ᵐ x ∂μ, i ∈ T → x i ∈ J i := fun i => by
      by_cases hi : i ∈ T
      · have : μ ((fun x : LocalGLProductOver S n => x i) ⁻¹' (J i : Set (GLv (Fin n) i.1))ᶜ) = 0 :=
          Measure.pi_eval_preimage_null _ (by simp only [mT, if_pos hi]; exact νJ_compl (hJo i))
        exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun x hx _ => by simpa using hx
      · exact ae_of_all _ fun x h => (hi h).elim
    filter_upwards [ae_all_iff.2 this] with x hx i hi using hx i hi
  have h2 : IntegrableOn (fun x : LocalGLProductOver S n => (∏ i ∈ Tᶜ, f i (x i)) * Φ x) Cᶜ μ := by
    refine integrableOn_zero.congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' hC.isClosed.measurableSet.compl]
    filter_upwards [ae] with x hx hxC
    simp only [C, Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hxC
    obtain ⟨i, hi⟩ := hxC
    by_cases e : i ∈ T
    · exact (hi (by rw [if_pos e]; exact hx i e)).elim
    · rw [if_neg e] at hi
      rw [Finset.prod_eq_zero (f := fun j => f j (x j)) (i := i) (Finset.mem_compl.2 e)
        (image_eq_zero_of_notMem_tsupport hi)]
      simp
  have := h1.union h2
  rwa [Set.union_compl_self, integrableOn_univ] at this
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def cS {v : Pl K} (𝔤 : Fam n v) (ρ : Rp (GLv (Fin n) v)) (a : 𝔤.Z → ℂ) : ℂ :=
  if h : ∃ z, IsSubquotientOfFamilyMember 𝔤 ρ z then a h.choose else 0
theorem cS_spec {v : Pl K} (𝔤 : Fam n v) (ρ : Rp (GLv (Fin n) v)) (a : 𝔤.Z → ℂ) :
    (∃ z, IsSubquotientOfFamilyMember 𝔤 ρ z ∧ a z = cS 𝔤 ρ a) ∨ ((∀ z, ¬ IsSubquotientOfFamilyMember 𝔤 ρ z) ∧ cS 𝔤 ρ a = 0) := by
  by_cases h : ∃ z, IsSubquotientOfFamilyMember 𝔤 ρ z
  · exact Or.inl ⟨h.choose, h.choose_spec, by simp [cS, h]⟩
  · exact Or.inr ⟨not_exists.1 h, by simp [cS, h]⟩
theorem pure_int (π : Cusp K (Fin n)) {S : Finset (Pl K)} {f : ∀ v : S, FnL n v.1}
    (hl : ∀ v, IsLocallyConstant (f v)) (hc : ∀ v, HasCompactSupport (f v))
    {J : ∀ v : S, Subgroup (GLv (Fin n) v.1)} (hJo : ∀ v, IsOpen (J v : Set (GLv (Fin n) v.1)))
    (hJK : ∀ v, J v ≤ IntegralGLSubgroup v.1 (Fin n)) (𝔤 : ∀ v : S, Fam n v.1) (a : ∀ v : S, (𝔤 v).Z → ℂ)
    (hact : ∀ v 𝒱, IrrAdmFn 𝒱 → (∀ z, (𝔤 v).SubQ z 𝒱 → ∀ f' ∈ 𝒱, rightConvolution₂ (f v) f' = a v z • eJ (J v) f') ∧
      ((∀ z, ¬ (𝔤 v).SubQ z 𝒱) → ∀ f' ∈ 𝒱, rightConvolution₂ (f v) f' = 0))
    {φ} (hφ : φ ∈ π.fin) (g0 : GA K (Fin n)) :
    ∫ x, (∏ v, f v (x v)) * φ (g0 * jX S x) ∂νS S n =
      (∏ v, cS (𝔤 v) (π.loc v.1) (a v)) * ∫ x, φ (g0 * jX S x) ∂Measure.pi fun v => νJ (J v) := by
  have fi := fun v => νJ_fin (hJo v) (hJK v)
  have hΦ : Continuous fun x : LocalGLProductOver S n => φ (g0 * jX S x) :=
    (π.cont hφ.1).comp (continuous_const.mul (continuous_jX S))
  refine prod_rep (fun v => localHaarGL n v.1) (fun v => νJ (J v)) f _ _
    (integrable_prod_mul_mixed_pi_measure hΦ (fun v => (hl v).continuous) hc hJo hJK) fun v x => ?_
  have L := locF K n π v.1
  have e : ∀ t, φ (g0 * jX S (Function.update x v t)) = φ ((g0 * jX S (Function.update x v 1)) * finitePlaceEmbeddingGL v.1 t) :=
    fun t => by rw [jX_update_eq_mul_jF, mul_assoc]
  simp only [e]
  exact act_M L.1.1 L.2.1 (hJo v) (hJK v) (hl v) (hc v) (hact v) _ (cS_spec _ _ _) _
    (slice_M π v.1 hφ _)
theorem kill_fin (π : Cusp K (Fin n)) (S : Finset (Pl K)) {κ : Type} (Kf : Finset κ) (co : κ → ℂ)
    {hf : κ → ∀ v : S, FnL n v.1} (hl : ∀ k v, IsLocallyConstant (hf k v)) (hc : ∀ k v, HasCompactSupport (hf k v))
    {J : ∀ v : S, Subgroup (GLv (Fin n) v.1)} (hJo : ∀ v, IsOpen (J v : Set (GLv (Fin n) v.1)))
    (hJK : ∀ v, J v ≤ IntegralGLSubgroup v.1 (Fin n)) (𝔤 : ∀ v : S, Fam n v.1) (a : κ → ∀ v : S, (𝔤 v).Z → ℂ)
    (hact : ∀ k v 𝒱, IrrAdmFn 𝒱 → (∀ z, (𝔤 v).SubQ z 𝒱 → ∀ f ∈ 𝒱, rightConvolution₂ (hf k v) f = a k v z • eJ (J v) f) ∧
      ((∀ z, ¬ (𝔤 v).SubQ z 𝒱) → ∀ f ∈ 𝒱, rightConvolution₂ (hf k v) f = 0))
    (hY : ∀ y : ∀ v, (𝔤 v).Z, (∀ v, IsSubquotientOfFamilyMember (𝔤 v) (π.loc v.1) (y v)) → ∑ k ∈ Kf, co k * ∏ v, a k v (y v) = 0)
    {φ} (hφ : φ ∈ π.fin) (g0 : GA K (Fin n)) :
    ∫ x, (∑ k ∈ Kf, co k * ∏ v, hf k v (x v)) * φ (g0 * jX S x) ∂νS S n = 0 := by
  have fi := fun v => νJ_fin (hJo v) (hJK v)
  have hΦ : Continuous fun x : LocalGLProductOver S n => φ (g0 * jX S x) :=
    (π.cont hφ.1).comp (continuous_const.mul (continuous_jX S))
  have it : ∀ k, Integrable (fun x => (∏ v, hf k v (x v)) * φ (g0 * jX S x)) (νS S n) := fun k => by
    have := integrable_prod_mul_mixed_pi_measure hΦ (fun v => (hl k v).continuous) (hc k) hJo hJK ∅
    have e : mT (fun v : S => localHaarGL n v.1) (fun v => νJ (J v)) ∅ = fun v : S => localHaarGL n v.1 :=
      funext fun v => by simp [mT]
    simpa [e] using this
  have e1 : ∀ x : LocalGLProductOver S n, (∑ k ∈ Kf, co k * ∏ v, hf k v (x v)) * φ (g0 * jX S x) =
      ∑ k ∈ Kf, co k * ((∏ v, hf k v (x v)) * φ (g0 * jX S x)) := fun x => by
    rw [Finset.sum_mul]; simp only [mul_assoc]
  rw [integral_congr_ae (ae_of_all _ e1), integral_finsetSum _ fun k _ => (it k).const_mul _]
  rw [Finset.sum_congr rfl fun k _ => by
    rw [integral_const_mul, pure_int π (hl k) (hc k) hJo hJK 𝔤 (a k) (hact k) hφ g0]]
  simp only [← mul_assoc, ← Finset.sum_mul]
  refine mul_eq_zero_of_left ?_ _
  by_cases hall : ∀ v : S, ∃ z, IsSubquotientOfFamilyMember (𝔤 v) (π.loc v.1) z
  · convert hY (fun v => (hall v).choose) (fun v => (hall v).choose_spec) using 2 with k
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [cS, dif_pos (hall v)]
  · push Not at hall
    obtain ⟨v0, hv0⟩ := hall
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v0) ?_)
    simp [cS, not_exists.2 hv0]
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def CongruenceProductAtS (S : Finset (Pl K)) (n : ℕ) (m : S → ℕ) : Subgroup (LocalGLProductOver S n) :=
  ⨅ v : S, (PrincipalCongruenceSubgroupGL v.1 (Fin n) (m v)).comap (Pi.evalMonoidHom (fun v : S => GL (Fin n) (Fv K v.1)) v)
theorem mem_congruenceProductAtS {S : Finset (Pl K)} {m : S → ℕ} {x : LocalGLProductOver S n} : x ∈ CongruenceProductAtS S n m ↔ ∀ v, x v ∈ PrincipalCongruenceSubgroupGL v.1 (Fin n) (m v) := by
  simp [CongruenceProductAtS, Subgroup.mem_iInf]
theorem isOpen_congruenceProductAtS (S : Finset (Pl K)) (m : S → ℕ) : IsOpen (CongruenceProductAtS S n m : Set (LocalGLProductOver S n)) := by
  have : (CongruenceProductAtS S n m : Set (LocalGLProductOver S n)) = Set.univ.pi fun v => (PrincipalCongruenceSubgroupGL v.1 (Fin n) (m v) : Set _) := by
    ext x; simp [mem_congruenceProductAtS]
  rw [this]; exact isOpen_set_pi Set.finite_univ fun v _ => principalCongruenceSubgroupGL_open _
def FiniteAdelicLevelAtS (S : Finset (Pl K)) (n : ℕ) (m : S → ℕ) : Subgroup (GL (Fin n) (FiniteAdeles₄ K)) :=
  Loc.Kf K (Fin n) ⊓ ⨅ v : S, (PrincipalCongruenceSubgroupGL v.1 (Fin n) (m v)).comap (cp v.1)
theorem isOpen_finiteAdelicLevelAtS (S : Finset (Pl K)) (m : S → ℕ) : IsOpen (FiniteAdelicLevelAtS S n m : Set (GL (Fin n) (FiniteAdeles₄ K))) := by
  have : (FiniteAdelicLevelAtS S n m : Set (GL (Fin n) (FiniteAdeles₄ K))) = (Loc.Kf K (Fin n) : Set _) ∩ ⋂ v : S, cp v.1 ⁻¹' (PrincipalCongruenceSubgroupGL v.1 (Fin n) (m v)) := by
    ext x; simp [FiniteAdelicLevelAtS]
  rw [this]
  exact Kf_open.inter (isOpen_iInter_of_finite fun v => (principalCongruenceSubgroupGL_open _).preimage (continuous_localComponent₂ v.1))
theorem finiteAdelicLevelAtS_le_Kf (S : Finset (Pl K)) (m : S → ℕ) : FiniteAdelicLevelAtS S n m ≤ Loc.Kf K (Fin n) := inf_le_left
theorem isCompact_KS (S : Finset (Pl K)) (m : S → ℕ) : IsCompact (FiniteAdelicLevelAtS S n m : Set (GL (Fin n) (FiniteAdeles₄ K))) :=
  Loc.Kf_compact.of_isClosed_subset ((FiniteAdelicLevelAtS S n m).isClosed_of_isOpen (isOpen_finiteAdelicLevelAtS S m)) (finiteAdelicLevelAtS_le_Kf S m)
theorem cp_gX_eq_dite (S : Finset (Pl K)) (x : LocalGLProductOver S n) (w : Pl K) :
    cp w (localProductToFiniteAdelicGL S x) = if h : w ∈ S then x ⟨w, h⟩ else 1 := cA_jX_eq_dite S x w
theorem gX_mem_KS_of_mem_US {S : Finset (Pl K)} {m : S → ℕ} {x : LocalGLProductOver S n} (hx : x ∈ CongruenceProductAtS S n m) : localProductToFiniteAdelicGL S x ∈ FiniteAdelicLevelAtS S n m := by
  refine ⟨Loc.mem_Kf.2 fun w => ?_, Subgroup.mem_iInf.2 fun v => ?_⟩
  · rw [cp_gX_eq_dite]
    split_ifs with h
    · exact principalCongruenceSubgroupGL_le₄ _ (mem_congruenceProductAtS.1 hx _)
    · exact one_mem _
  · show cp v.1 (localProductToFiniteAdelicGL S x) ∈ PrincipalCongruenceSubgroupGL v.1 (Fin n) (m v)
    rw [cp_gX_eq_dite, dif_pos v.2]
    exact mem_congruenceProductAtS.1 hx v
theorem jF_snd_mem_KS {S : Finset (Pl K)} (m : S → ℕ) {w : Pl K} (hw : w ∉ S) {k : GL (Fin n) (Fv K w)}
    (hk : k ∈ IntegralGLSubgroup w (Fin n)) : (finitePlaceEmbeddingGL w k).2 ∈ FiniteAdelicLevelAtS S n m := by
  refine ⟨Loc.mem_Kf.2 fun u => ?_, Subgroup.mem_iInf.2 fun v => ?_⟩
  · by_cases e : u = w
    · subst e; rw [cp_jF_snd]; exact hk
    · rw [localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _
  · show cp v.1 (finitePlaceEmbeddingGL w k).2 ∈ PrincipalCongruenceSubgroupGL v.1 (Fin n) (m v)
    rw [localComponent_finiteEmbedding_of_ne₂ (fun e => hw (by rw [← e]; exact v.2))]; exact one_mem _
def cs {S : Finset (Pl K)} (m : S → ℕ) (x : LocalGLProductOver S n) : Set (LocalGLProductOver S n) := {y | x⁻¹ * y ∈ CongruenceProductAtS S n m}
def pk {S : Finset (Pl K)} (s : Set (LocalGLProductOver S n)) : LocalGLProductOver S n := Classical.epsilon (· ∈ s)
theorem exists_pk_cs_eq_mul {S : Finset (Pl K)} (m : S → ℕ) (x : LocalGLProductOver S n) : ∃ u ∈ CongruenceProductAtS S n m, pk (cs m x) = x * u :=
  have : pk (cs m x) ∈ cs m x := Classical.epsilon_spec (p := (· ∈ cs m x)) ⟨x, by simp [cs]⟩
  ⟨x⁻¹ * pk (cs m x), this, by simp⟩
theorem cosetClass_representative {S : Finset (Pl K)} (m : S → ℕ) (x : LocalGLProductOver S n) : cs m (pk (cs m x)) = cs m x := by
  obtain ⟨u, hu, e⟩ := exists_pk_cs_eq_mul m x
  ext y
  show (pk (cs m x))⁻¹ * y ∈ CongruenceProductAtS S n m ↔ x⁻¹ * y ∈ CongruenceProductAtS S n m
  rw [e, _root_.mul_inv_rev, mul_assoc]
  constructor
  · intro h; simpa using (CongruenceProductAtS S n m).mul_mem hu h
  · intro h; exact (CongruenceProductAtS S n m).mul_mem (inv_mem hu) h
theorem fsum {S : Finset (Pl K)} {m : S → ℕ} {h : LocalGLProductOver S n → ℂ} (hc : HasCompactSupport h) :
    ∃ (R : Finset (LocalGLProductOver S n)) (w : LocalGLProductOver S n → ℂ), ∀ F : LocalGLProductOver S n → ℂ,
      (∀ x, ∀ u ∈ CongruenceProductAtS S n m, F (x * u) = F x) → (∀ x, ∀ u ∈ CongruenceProductAtS S n m, h (x * u) = h x) →
      ∫ x, h x * F x ∂νS S n = ∑ r ∈ R, w r * (h r * F r) := by
  have lq : IsLocallyConstant (cs (n := n) m) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [((isOpen_congruenceProductAtS S m).preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)] with y hy
      ext z; simp only [cs, Set.mem_ofPred_eq]
      have hy' : x⁻¹ * y ∈ CongruenceProductAtS S n m := hy
      constructor
      · intro h; simpa [mul_assoc] using (CongruenceProductAtS S n m).mul_mem hy' h
      · intro h; simpa [mul_assoc] using (CongruenceProductAtS S n m).mul_mem (inv_mem hy') h
  have : (νS S n).IsHaarMeasure := inferInstance
  obtain ⟨R, w, hR1, hR⟩ := G4.lc_sum (μ := νS S n) lq hc.isCompact
  refine ⟨R.image pk, fun r => w (cs m r), fun F hF hh => ?_⟩
  have e : ∀ x, h x * F x = (fun s => h (pk s) * F (pk s)) (cs m x) := fun x => by
    obtain ⟨u, hu, e⟩ := exists_pk_cs_eq_mul m x
    simp only [e, hF x u hu, hh x u hu]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport h) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
  refine (setIntegral_congr_fun (isClosed_tsupport h).measurableSet fun x _ => e x).trans
    ((hR fun s => h (pk s) * F (pk s)).trans ?_)
  rw [Finset.sum_image fun s hs s' hs' hss => by
    obtain ⟨x, rfl⟩ := hR1 s hs; obtain ⟨x', rfl⟩ := hR1 s' hs'
    rw [← cosetClass_representative m x, ← cosetClass_representative m x', hss]]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨x, rfl⟩ := hR1 s hs
  show _ = w (cs m (pk (cs m x))) * _
  rw [cosetClass_representative]
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ArchimedeanMaximalCompact₅ (K : Type) [Field K] [NumberField K] (n : ℕ) : Subgroup (GA K (Fin n)) := StandardMaximalCompactAdelic K n ⊓ (MonoidHom.snd _ _).ker
theorem CI_closed : IsClosed (ArchimedeanMaximalCompact₅ K n : Set (GA K (Fin n))) :=
  Loc.isCompact_adelicMaximalCompact₄.isClosed.inter (isClosed_eq continuous_snd continuous_const)
theorem CI_comm {k : GA K (Fin n)} (hk : k ∈ ArchimedeanMaximalCompact₅ K n) (a : GL (Fin n) (FiniteAdeles₄ K)) :
    ((1, a) : GA K (Fin n)) * k = k * (1, a) := by
  have : k.2 = 1 := hk.2
  ext1 <;> simp [this]
theorem finU_of_archimedean_of_level_invariant {φ : GA K (Fin n) → ℂ} {S : Finset (Pl K)} {m : S → ℕ} (hC : IsRightTranslationFinite (ArchimedeanMaximalCompact₅ K n : Set _) φ)
    (hK : ∀ k ∈ FiniteAdelicLevelAtS S n m, rt ((1, k) : GA K (Fin n)) φ = φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set _) φ := by
  obtain ⟨T, -, hT⟩ := cover_cosets (isOpen_finiteAdelicLevelAtS S m) Loc.Kf_compact
  let W := Submodule.span ℂ ((fun k => rt k φ) '' (ArchimedeanMaximalCompact₅ K n : Set (GA K (Fin n))))
  have : FiniteDimensional ℂ W := hC
  let Wt := T.sup fun t => W.map (rtL ((1, t) : GA K (Fin n)))
  have : FiniteDimensional ℂ Wt := Submodule.finiteDimensional_finset_sup _ _
  refine Submodule.finiteDimensional_of_le (S₂ := Wt) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h1, h2⟩ := mem_KA'.1 hg
  obtain ⟨t, ht, htk⟩ := hT g.2 h2
  have hc : ((g.1, 1) : GA K (Fin n)) ∈ ArchimedeanMaximalCompact₅ K n := ⟨mem_KA'.2 ⟨h1, one_mem _⟩, rfl⟩
  have e : rt g φ = rt ((1, t) : GA K (Fin n)) (rt (g.1, 1) φ) := by
    have : g = ((1, t) * (g.1, 1)) * (1, t⁻¹ * g.2) := by ext1 <;> simp
    rw [show rt g φ = rt (((1, t) : GA K (Fin n)) * (g.1, 1) * (1, t⁻¹ * g.2)) φ from congrArg (rt · φ) this,
      rightTranslate_mul₂, hK _ htk, rightTranslate_mul₂]
  refine Finset.le_sup (f := fun t => W.map (rtL ((1, t) : GA K (Fin n)))) ht
    ⟨rt (g.1, 1) φ, Submodule.subset_span ⟨_, hc, rfl⟩, e.symm⟩
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sph_of {v : Pl K} {ρ : Rp (GLv (Fin n) v)} (hg : ρ.Good) {F : FnL n v} (hF : F ∈ Mρ ρ) (h0 : F ≠ 0)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k F = F) : ρ.Sph := by
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  set μ := normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ
  let N := Submodule.span ℂ {f : FnL n v | ∃ T, Eqv ρ T ∧ ∃ y, (∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) ∧ f = T y}
  have it : ∀ F : FnL n v, FSmooth F → ∀ g, Integrable (fun k : IntegralGLSubgroup v (Fin n) => F (g * k.1)) μ := fun F hs g =>
    ((hs.isLocallyConstant.continuous).comp (by fun_prop)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have key : ∀ F ∈ Mρ ρ, FSmooth F ∧ (fun g => ∫ k, F (g * k.1) ∂μ) ∈ N := by
    intro F hF
    refine Submodule.iSup_induction _ (motive := fun F => FSmooth F ∧ (fun g => ∫ k, F (g * k.1) ∂μ) ∈ N)
      hF (fun T F hF => ?_) ⟨FSmooth.zero, by convert N.zero_mem using 1; funext g; simp⟩ (fun F F' a b => ?_)
    · obtain ⟨y, rfl⟩ := hF
      refine ⟨eqv_smooth hg.1 T.2 y, ?_⟩
      have ho : IsOpen (((stY ρ y).subgroupOf (IntegralGLSubgroup v (Fin n)) : Subgroup _) : Set (IntegralGLSubgroup v (Fin n))) :=
        (hg.1 y).preimage continuous_subtype_val
      obtain ⟨R, -, -, hR⟩ := integral_avg (μ := μ) ho
      let e : ρ.Y := ((R.card : ℂ)⁻¹) • ∑ t ∈ R, ρ.π t.1 y
      have av : ∀ (ℓ : ρ.Y →ₗ[ℂ] ℂ) (k0 : IntegralGLSubgroup v (Fin n)), ∫ k, ℓ (ρ.π (k0 * k).1 y) ∂μ = ℓ (ρ.π k0.1 e) := by
        intro ℓ k0
        rw [hR (fun k => ℓ (ρ.π (k0 * k).1 y)) fun b j hj => by
          have : ρ.π j.1 y = y := hj
          simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, mul_assoc, this]]
        simp [e, map_sum, Complex.real_smul, mul_comm]
      have hfix : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k e = e := fun k hk => by
        refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_)
        rw [map_sub, sub_eq_zero, ← av ℓ ⟨k, hk⟩,
          integral_mul_left_eq_self (fun k1 : IntegralGLSubgroup v (Fin n) => ℓ (ρ.π k1.1 y)) ⟨k, hk⟩]
        have := av ℓ 1
        simp only [one_mul, OneMemClass.coe_one, map_one, Module.End.one_apply] at this
        exact this
      apply Submodule.subset_span
      refine ⟨T.1, T.2, e, hfix, funext fun g => ?_⟩
      have := av (LinearMap.proj g ∘ₗ T.1) 1
      simp only [one_mul, LinearMap.comp_apply, LinearMap.proj_apply, OneMemClass.coe_one, map_one,
        Module.End.one_apply] at this
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      show T.1 y (g * k.1) = T.1 (ρ.π k.1 y) g
      rw [T.2]; rfl
    · refine ⟨a.1.add b.1, ?_⟩
      have : (fun g => ∫ k, (F + F') (g * k.1) ∂μ) = (fun g => ∫ k, F (g * k.1) ∂μ) + fun g => ∫ k, F' (g * k.1) ∂μ :=
        funext fun g => by simp only [Pi.add_apply]; exact integral_add (it F a.1 g) (it F' b.1 g)
      rw [this]; exact N.add_mem a.2 b.2
  have e : (fun g => ∫ k, F (g * k.1) ∂μ) = F := funext fun g => by
    simp [show ∀ k : IntegralGLSubgroup v (Fin n), F (g * k.1) = F g from fun k => congrFun (hK k.1 k.2) g]
  have hN := (key F hF).2
  rw [e] at hN
  by_contra hs
  have hb : N = ⊥ := Submodule.span_eq_bot.2 fun f hf => by
    obtain ⟨T, hT, y, hy, rfl⟩ := hf
    by_contra hne
    exact hs ⟨y, fun e => hne (by simp [e]), hy⟩
  rw [hb, Submodule.mem_bot] at hN
  exact h0 hN
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rep_sum {S : Finset (Pl K)} {m : S → ℕ} {h : LocalGLProductOver S n → ℂ} (hh : ∀ x, ∀ u ∈ CongruenceProductAtS S n m, h (x * u) = h x)
    {R : Finset (LocalGLProductOver S n)} {w : LocalGLProductOver S n → ℂ}
    (hR : ∀ F : LocalGLProductOver S n → ℂ, (∀ x, ∀ u ∈ CongruenceProductAtS S n m, F (x * u) = F x) → (∀ x, ∀ u ∈ CongruenceProductAtS S n m, h (x * u) = h x) →
      ∫ x, h x * F x ∂νS S n = ∑ r ∈ R, w r * (h r * F r))
    {φ : GA K (Fin n) → ℂ} (hφ : ∀ k ∈ FiniteAdelicLevelAtS S n m, rt ((1, k) : GA K (Fin n)) φ = φ) :
    (fun g => ∫ x, h x * φ (g * jX S x) ∂νS S n) = ∑ r ∈ R, (w r * h r) • rt (jX S r) φ := by
  funext g
  rw [hR (fun x => φ (g * jX S x)) (fun x u hu => ?_) hh]
  · simp [rt, Finset.sum_apply, mul_assoc]
  · rw [map_mul, ← mul_assoc]
    exact congrFun (hφ _ (gX_mem_KS_of_mem_US hu)) (g * jX S x)
theorem kill_gen (π : Cusp K (Fin n)) {S : Finset (Pl K)} {m : S → ℕ} {h : LocalGLProductOver S n → ℂ} (hc : HasCompactSupport h)
    (hh : ∀ x, ∀ u ∈ CongruenceProductAtS S n m, h (x * u) = h x)
    (H : ∀ φ ∈ π.fin, (∀ w ∉ S, ∀ k ∈ IntegralGLSubgroup w (Fin n), rt (finitePlaceEmbeddingGL w k) φ = φ) → φ ≠ 0 →
      ∀ g, ∫ x, h x * φ (g * jX S x) ∂νS S n = 0)
    {ψ} (hψ : ψ ∈ π.1) (hinv : ∀ k ∈ FiniteAdelicLevelAtS S n m, rt ((1, k) : GA K (Fin n)) ψ = ψ) (g : GA K (Fin n)) :
    ∫ x, h x * ψ (g * jX S x) ∂νS S n = 0 := by
  obtain ⟨R, w, hR⟩ := fsum (m := m) hc
  have rep := fun {φ} (hφ : ∀ k ∈ FiniteAdelicLevelAtS S n m, rt ((1, k) : GA K (Fin n)) φ = φ) => rep_sum hh hR hφ
  by_contra hne
  set φ0 := fun g => ∫ x, h x * ψ (g * jX S x) ∂νS S n with hφ0
  have n0 : φ0 ≠ 0 := fun e => hne (congrFun e g)
  have m0 : φ0 ∈ π.1 := by
    rw [hφ0, rep hinv]
    exact Submodule.sum_mem _ fun r _ => π.1.smul_mem _ (π.rinv _ _ hψ)
  obtain ⟨E, hE0, hE1, hE2, -⟩ := Loc.exists_proj heckeAbs inv π (ArchimedeanMaximalCompact₅ K n) CI_closed inf_le_left m0 n0
  have cm : ∀ a : GL (Fin n) (FiniteAdeles₄ K), ∀ k ∈ ArchimedeanMaximalCompact₅ K n, ((1, a) : GA K (Fin n)) * k = k * (1, a) :=
    fun a k hk => CI_comm hk a
  have iE : ∀ k ∈ FiniteAdelicLevelAtS S n m, rt ((1, k) : GA K (Fin n)) (E ψ) = E ψ := fun k hk => by
    rw [← hE2 _ (cm k) ψ hψ, hinv k hk]
  have eE : E φ0 = fun g => ∫ x, h x * E ψ (g * jX S x) ∂νS S n := by
    rw [rep iE, hφ0, rep hinv, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, show jX S r = ((1, localProductToFiniteAdelicGL S r) : GA K (Fin n)) from rfl, hE2 _ (cm (localProductToFiniteAdelicGL S r)) ψ hψ]
  have hf : E ψ ∈ π.fin := ⟨(hE1 ψ hψ).1, finU_of_archimedean_of_level_invariant (hE1 ψ hψ).2 iE⟩
  have hn : E ψ ≠ 0 := fun e => hE0 (by rw [eE, e]; funext g; simp)
  refine hE0 (eE.trans (funext fun g' => H _ hf (fun w hw k hk => ?_) hn g'))
  have : finitePlaceEmbeddingGL w k = ((1, (finitePlaceEmbeddingGL w k).2) : GA K (Fin n)) := Prod.ext (finiteEmbedding_fst w k) rfl
  rw [this]; exact iE _ (jF_snd_mem_KS m hw hk)
end UnitaryWhittaker.AdelicProductDensity
end
end
