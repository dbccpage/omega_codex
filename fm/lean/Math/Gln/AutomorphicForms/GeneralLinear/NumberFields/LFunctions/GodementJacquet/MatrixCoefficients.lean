import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS (KlS isOpen_congruenceSubgroup₄)
namespace Coeffs
section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (b : InnerProductSpace.Core ℂ V)

theorem riesz0 (W : Submodule ℂ V) [FiniteDimensional ℂ W] (l : Module.Dual ℂ V) : ∃ y ∈ W, ∀ x ∈ W, l x = b.inner y x := by
  let _ := b.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore b.toCore
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  let y := (InnerProductSpace.toDual ℂ W).symm (LinearMap.toContinuousLinearMap (l.comp W.subtype))
  exact ⟨y, y.2, fun x hx => (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := (⟨x, hx⟩ : W)) (y := LinearMap.toContinuousLinearMap (l.comp W.subtype))).symm⟩

theorem eq_of_forall_inner_eq {y y' : V} (h : ∀ x, b.inner y x = b.inner y' x) : y = y' := by
  let _ := b.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore b.toCore
  exact ext_inner_right ℂ h

theorem lin (y : V) : ∃ l : Module.Dual ℂ V, ∀ x, l x = b.inner y x := by
  let _ := b.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore b.toCore
  exact ⟨innerₛₗ ℂ y, fun _ => rfl⟩
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem localComponent_idele_ne_zero (M : (Ad K)ˣ) : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero

theorem mean {n : ℕ} (π : Representation ℂ (GLv v n) V) (M M' : (Ad K)ˣ) (x : V) (hx : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n (pv v M'.val), π κ x = x) :
    ∃ x', (∀ κ ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val), π κ x' = x') ∧ ∀ l : Module.Dual ℂ V, (∀ κ ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val), l (π κ x) = l x) → l x' = l x := by
  obtain ⟨ε, sup, lev, fix⟩ := s_ClassAdmissibility_St_eM K n {v} M M'
  have C := adelicAnalysis_aux_three_holds K n
  have one : (ε.sum fun _ c => c) = 1 := by simpa [act] using congrFun (fix (fun _ => 1) fun _ _ _ => rfl) 1
  refine ⟨ε.sum fun u c => c • π (gv v u) x, fun κ hκ => ?_, fun l hl => ?_⟩
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    have := (lev (fun g => l (π (gv v g) x)) fun y g hy => by simp only [map_mul, Module.End.mul_apply, hx _ (hy.2.2 v)]).1
    rw [Finset.coe_singleton, s_LocalZetaFunction_levelIffLocalLevel] at this
    have := this κ hκ 1
    simp only [act, one_mul, map_mul, (C.jF v κ).2.1, Module.End.mul_apply] at this
    simp only [map_sub, map_finsuppSum, map_smul, smul_eq_mul, this, sub_self]
  · rw [map_finsuppSum, Finsupp.sum_congr (g2 := fun _ c => c * l x) fun u hu => by rw [map_smul, hl _ ((sup u hu).2.2 v), smul_eq_mul], ← Finsupp.sum_mul, one, one_mul]

variable [AdeleTopologyProperties K] {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i : V →ₗ[ℂ] G K f.n → ℂ}

theorem level (A : LocalModelRules f π i) (x : V) : ∃ M : (Ad K)ˣ, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n (pv v M.val), π κ x = x :=
  A.basis _ ((A.adm.1 x).mem_nhds (by simp))

theorem au (I : IsComponent f π i) (hf : Eigen f) (A : LocalModelRules f π i) : ∃ ω : (Ad K)ˣ → ℂ, (∀ z, ‖ω z‖ = 1) ∧ ∀ a ∈ LinearMap.range i, Au ω a := by
  by_cases h : ∃ x : V, x ≠ 0
  · obtain ⟨x, hx⟩ := h
    rw [A.range x hx]
    exact s_LocalZetaFunction_St_cau K f _ _ (I.cl x hx)
  · obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
    obtain ⟨ω, hω, a⟩ := s_LocalZetaFunction_St_cau K f φ ∅ hφ
    refine ⟨ω, hω, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain rfl : x = 0 := by_contra fun n => h ⟨x, n⟩
    rw [map_zero]
    exact a _ (zero_mem _)

theorem coef_eq (I : IsComponent f π i) (x y : V) (h) : coef f π i x y h = TranslatedInnerProduct (i x) (i y) (finitePlaceEmbedding v h) := by
  simp only [coef, TranslatedInnerProduct, I.comm, mul_one]

theorem riesz (A : LocalModelRules f π i) (b : InnerProductSpace.Core ℂ V) (hb : ∀ h x y, b.inner (π h x) (π h y) = b.inner x y) (l : Module.Dual ℂ V) :
    SmoothVector π.dual l ↔ ∃ y, ∀ x, l x = b.inner y x := by
  have d : ∀ h, π.dual h l = l ↔ ∀ x, l (π h⁻¹ x) = l x := fun h => LinearMap.ext_iff
  have e : ∀ h x y, b.inner y (π h⁻¹ x) = b.inner (π h y) x := fun h x y => by rw [← hb h, Representation.self_inv_apply]
  refine ⟨fun s => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨M, hM⟩ := A.basis _ (IsOpen.mem_nhds s (by simp only [Set.mem_ofPred_eq, map_one, Module.End.one_apply]))
    let U : OpenSubgroup (GLv v f.n) := ⟨_, isOpen_congruenceSubgroup₄ (adelic_analysis_basis_statement K) (adelicAnalysis_aux_three_holds K f.n) v (localComponent_idele_ne_zero M)⟩
    have := A.adm.2 U
    obtain ⟨y, hy, hl⟩ := riesz0 b (Submodule.span ℂ {x | ∀ h ∈ U, π h x = x}) l
    have fix : ∀ κ ∈ U, π κ y = y := fun κ hκ => Submodule.span_le (p := LinearMap.eqLocus (π κ) LinearMap.id) (s := {x | ∀ h ∈ U, π h x = x}).2 (fun x hx => hx κ hκ) hy
    obtain ⟨l', hl'⟩ := lin b y
    refine ⟨y, fun x => ?_⟩
    obtain ⟨M', hx⟩ := level A x
    obtain ⟨x', fx, ev⟩ := mean π M M' x hx
    rw [← hl', ← ev l fun κ hκ => by simpa using (d _).1 (hM (U.inv_mem hκ)) x, ← ev l' fun κ hκ => ?_, hl', hl x' (Submodule.subset_span fx)]
    rw [hl', hl', ← hb κ y x, fix κ hκ]
  · convert A.adm.1 y using 1
    simp only [SmoothVector, d, hy, e]
    congr! 3 with h
    exact ⟨eq_of_forall_inner_eq b, fun h _ => by rw [h]⟩

end Coeffs
open Coeffs

theorem s_coeffs (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h5 : St_model K) : St_coeffs K := fun f v V _ _ π i I => by
  obtain ⟨hf, A⟩ := h5 f v V π i I
  obtain ⟨ω, hω, au⟩ := au I hf A
  have P := fun x y => s_LocalZetaFunction_St_pi K f.n ω (i x) (i x) (i y) f.pos hω (au _ ⟨x, rfl⟩) (au _ ⟨x, rfl⟩) (au _ ⟨y, rfl⟩)
  obtain ⟨-, -, S1, S2⟩ := Proofs₂.LocalZetaSesquilinearForm.matrixCoefficient_one_sesquilinear s_LocalZetaFunction_St_pi f.pos ω hω _ au
  obtain ⟨b, hb⟩ : ∃ b : InnerProductSpace.Core ℂ V, ∀ x y, b.inner y x = TranslatedInnerProduct (i x) (i y) 1 :=
    ⟨{ inner := fun y x => TranslatedInnerProduct (i x) (i y) 1
       conj_inner_symm := fun x y => by simpa using (P x y).2.2.1 1
       re_inner_nonneg := fun x => (P x x).2.2.2.1
       add_left := fun x y z => by rw [map_add]; exact S1 _ _ _ ⟨z, rfl⟩ ⟨x, rfl⟩ ⟨y, rfl⟩
       smul_left := fun x y r => by rw [map_smul]; exact S2 _ _ _ ⟨y, rfl⟩ ⟨x, rfl⟩
       definite := fun x h => A.inj (((P x x).2.2.2.2.1 h).trans (map_zero i).symm) }, fun _ _ => rfl⟩
  have inv : ∀ h x y, b.inner (π h x) (π h y) = b.inner x y := fun h x y => by
    rw [hb, hb, _root_.funext (I.comm h x), _root_.funext (I.comm h y), ← (P y x).2.2.2.2.2 (finitePlaceEmbedding v h) 1, mul_one, mul_inv_cancel]
  have R : ∀ l : Module.Dual ℂ V, SmoothVector π.dual l ↔ ∃ y, ∀ x, l x = TranslatedInnerProduct (i x) (i y) 1 := fun l => by simpa only [hb] using riesz A b inv l
  have L : ∀ {x : V} {t}, (∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n t, π κ x = x) → ∀ y, HasLevelAlong v (MonoidHom.id _) t (coef f π i x y) := fun hx y κ hκ g => by
    simp only [coef, MonoidHom.id_apply, map_mul, Module.End.mul_apply, hx κ hκ]
  refine ⟨⟨b, hb, inv⟩, R, fun c => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_⟩, fun x y h => ?_, fun μ _ x e Φ hΦ => ?_⟩
  · rintro ⟨x, l, s, rfl⟩
    obtain ⟨y, hy⟩ := (R l).1 s
    exact ⟨x, y, _root_.funext fun h => hy _⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨l, hl⟩ := lin b y
    simp only [hb] at hl
    exact ⟨x, l, (R l).2 ⟨y, hl⟩, _root_.funext fun h => (hl _).symm⟩
  · obtain ⟨M, hM⟩ := level A x
    exact ⟨_, localComponent_idele_ne_zero M, L hM y⟩
  · obtain ⟨C, hC⟩ := (P x y).1.2
    exact ⟨C, fun h => coef_eq I x y h ▸ hC _⟩
  · rw [coef_eq I, coef_eq I, (P y x).2.2.1, map_inv]
  · obtain ⟨M, hM⟩ := level A x
    obtain ⟨m, -, hm⟩ := s_LocalZetaFunction_truncatedOperatorFiniteSum K v f.n μ _ e (localComponent_idele_ne_zero M) Φ hΦ
    refine ⟨m.sum fun h c => c • π h x, _root_.funext fun g => ?_, fun y => ?_⟩
    · rw [hm _ (finitePlaceEmbedding v) (i x) fun κ hκ g => by rw [← I.comm, hM κ hκ]]
      simp only [Finsupp.sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, I.comm]
    · obtain ⟨l, hl⟩ := lin b y
      rw [shell, hm _ _ _ (L hM y), ← hb, ← hl]
      simp only [map_finsuppSum, map_smul, smul_eq_mul, coef, ← hb, ← hl, one_mul, MonoidHom.id_apply]

end GeneralLinearForms.GodementJacquetLocalFactors
