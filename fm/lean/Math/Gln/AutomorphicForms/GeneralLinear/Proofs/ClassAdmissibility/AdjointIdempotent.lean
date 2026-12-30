import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ClassInnerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.AdjointIdempotent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis

theorem ad_apply {H : Type} [Group H] (μ : H →₀ ℂ) (y : H) : ad μ y = conj (μ y⁻¹) := by
  unfold ClassAdmissibility.ad
  rw [Finsupp.mapRange_apply]
  congr 1
  have := Finsupp.mapDomain_apply_of_injective (inv_injective (G := H)) μ y⁻¹
  rwa [inv_inv] at this

theorem ad_ad {H : Type} [Group H] (μ : H →₀ ℂ) : ad (ad μ) = μ := by
  ext y
  rw [ad_apply, ad_apply, inv_inv, Complex.conj_conj]

theorem act_ad {H : Type} [Group H] (μ : H →₀ ℂ) (F : H → ℂ) (g : H) : act (ad μ) F g = μ.sum fun y c => conj c * F (g * y⁻¹) := by
  unfold act ClassAdmissibility.ad
  rw [Finsupp.sum_mapRange_index (by intro; simp), Finsupp.sum_mapDomain_index (by intro; simp) (by intro a b c; simp [add_mul])]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem infinitePart_eq_one_of_near_zero {S : Set (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
theorem near_on {S : Finset (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : IsTrivialOffPlaces S y := ⟨infinitePart_eq_one_of_near_zero h, h.2.1⟩
theorem on_mul {S : Finset (Pl k)} {y z : G k n} (hy : IsTrivialOffPlaces S y) (hz : IsTrivialOffPlaces S z) : IsTrivialOffPlaces S (y * z) :=
  ⟨by rw [map_mul, hy.1, hz.1, one_mul], fun v hv => by rw [map_mul, hy.2 v hv, hz.2 v hv, one_mul]⟩
theorem on_inv {S : Finset (Pl k)} {y : G k n} (hy : IsTrivialOffPlaces S y) : IsTrivialOffPlaces S y⁻¹ :=
  ⟨by rw [map_inv, hy.1, inv_one], fun v hv => by rw [map_inv, hy.2 v hv, inv_one]⟩

theorem ad_on {S : Finset (Pl k)} {μ : G k n →₀ ℂ} (h : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) : ∀ y ∈ (ad μ).support, IsTrivialOffPlaces S y := fun y hy => by
  have : μ y⁻¹ ≠ 0 := fun e => by
    rw [Finsupp.mem_support_iff, ad_apply, e, map_zero] at hy; exact hy rfl
  have := on_inv (h _ (Finsupp.mem_support_iff.2 this))
  rwa [inv_inv] at this

theorem act_adjoint_eq_self_of_level {S : Finset (Pl k)} {M} {ε : G k n →₀ ℂ} (hs : ∀ y ∈ ε.support, Near S 0 M y) (h3 : ∀ F : G k n → ℂ, Lev S M F → act ε F = F)
    {F : G k n → ℂ} (hF : Lev S M F) : act (ad ε) F = F := by
  funext g
  rw [act_ad]
  have e : ∀ y ∈ ε.support, F (g * y⁻¹) = F g := fun y hy => by
    have := hF y (g * y⁻¹) (hs y hy)
    rw [inv_mul_cancel_right] at this
    exact this.symm
  have s1 : ∑ y ∈ ε.support, ε y = 1 := by
    have := congrFun (h3 (fun _ => 1) (fun _ _ _ => rfl)) 1
    simpa [act, Finsupp.sum] using this
  unfold Finsupp.sum
  have e2 : ∀ y ∈ ε.support, (fun y c => conj c * F (g * y⁻¹)) y (ε y) = conj (ε y) * F g := fun y hy => by
    show conj (ε y) * F (g * y⁻¹) = _
    rw [e y hy]
  rw [Finset.sum_congr rfl e2, ← Finset.sum_mul, ← map_sum, s1, map_one, one_mul]

theorem act_comm {S : Finset (Pl k)} {x' : G k n} (hx : ∀ y, IsTrivialOffPlaces S y → x' * y = y * x') {ν : G k n →₀ ℂ} (hν : ∀ y ∈ ν.support, IsTrivialOffPlaces S y) (F : G k n → ℂ) :
    act ν (fun g => F (g * x')) = fun g => act ν F (g * x') := by
  funext g
  unfold act Finsupp.sum
  refine Finset.sum_congr rfl fun y hy => ?_
  show ν y * F (g * y * x') = ν y * F (g * x' * y)
  rw [mul_assoc g y x', mul_assoc g x' y, hx y (hν y hy)]

theorem translate_mem_span {S : Finset (Pl k)} {φ F : G k n → ℂ} {y : G k n} (hy : IsTrivialOffPlaces S y) (hF : F ∈ spn S φ) : (fun g => F (g * y)) ∈ spn S φ := by
  unfold spn at *
  induction hF using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨z, hz, rfl⟩ := h
    exact Submodule.subset_span ⟨y * z, on_mul hy hz, by funext g; simp [mul_assoc]⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

theorem act_mem_spn {S : Finset (Pl k)} {φ F : G k n → ℂ} {ν : G k n →₀ ℂ} (hν : ∀ y ∈ ν.support, IsTrivialOffPlaces S y) (hF : F ∈ spn S φ) : act ν F ∈ spn S φ := by
  have : act ν F = ∑ y ∈ ν.support, ν y • fun g => F (g * y) := by
    funext g; simp [act, Finsupp.sum, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (translate_mem_span (hν y hy) hF)

theorem lev_univ {S : Finset (Pl k)} {M} {F : G k n → ℂ} (h : Lev Set.univ M F) : Lev S M F := fun y g hy =>
  h y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩

theorem innerProduct_zero_left₂ [AdeleTopologyProperties k] (F : G k n → ℂ) : ip (0 : G k n → ℂ) F = 0 := by simp [ip]
theorem innerProduct_zero_right₂ [AdeleTopologyProperties k] (F : G k n → ℂ) : ip F (0 : G k n → ℂ) = 0 := by simp [ip]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ClassRightTranslate → ClassFiniteTranslateCombination → ClassInnerProductProperties → ClassInnerProductAdjoint → St_eM → St_no → LevelPreservingAnnihilation := by
  intro _ hcmp clX clA ipT ipA eM no k _ _ _ _ S f φ ψ M μ hφ hψ hμ hkeep hkill hψM
  by_contra hθ
  set θ := act μ ψ with hθd
  have θC : InCuspidalClass f θ := clA k f ψ S μ hψ hμ hθ
  have θM : Lev S M θ := hkeep ψ hψM
  obtain ⟨x, hx⟩ := no k f φ θ hφ θC
  have C := hcmp k f.n
  obtain ⟨xS, xS1, xS2⟩ := C.ex 1 (fun v => if v ∈ S then gv v x else 1) (by
    refine (S.finite_toSet.subset fun v hv => ?_)
    by_contra h
    exact hv (by show (if v ∈ S then gv v x else 1) ∈ KO v f.n; rw [if_neg (fun e => h (Finset.mem_coe.2 e))]; exact one_mem _))
  have xSon : IsTrivialOffPlaces S xS := ⟨xS1, fun v hv => by rw [xS2 v, if_neg (fun e => hv (Finset.mem_coe.2 e))]⟩
  set x' := x * xS⁻¹ with hx'
  have xe : x = x' * xS := by rw [hx', inv_mul_cancel_right]
  have comm : ∀ y, IsTrivialOffPlaces S y → x' * y = y * x' := fun y hy => by
    refine C.ext _ _ (by rw [map_mul _ x' y, map_mul _ y x', hy.1, one_mul, mul_one]) fun v => ?_
    rw [map_mul _ x' y, map_mul _ y x']
    by_cases hv : v ∈ S
    · have : gv v x' = 1 := by rw [hx', map_mul, map_inv, xS2 v, if_pos hv, mul_inv_cancel]
      rw [this, one_mul, mul_one]
    · rw [hy.2 v (fun e => hv (Finset.mem_coe.1 e)), one_mul, mul_one]
  set χ₀ : G k f.n → ℂ := fun g => φ (g * xS) with hχ₀
  have χ₀s : χ₀ ∈ spn S φ := Submodule.subset_span ⟨xS, xSon, rfl⟩
  set φ₁ : G k f.n → ℂ := fun g => φ (g * x) with hφ₁
  have φ₁e : φ₁ = fun g => χ₀ (g * x') := by funext g; show φ (g * x) = φ (g * x' * xS); rw [mul_assoc, ← xe]
  have φ₁C : InCuspidalClass f φ₁ := clX k f φ x hφ
  obtain ⟨-, -, M₁, -, φ₁L⟩ := id φ₁C
  obtain ⟨ε, εs, ε2, ε3⟩ := eM k f.n S M M₁
  have εon : ∀ y ∈ ε.support, IsTrivialOffPlaces S y := fun y hy => near_on (εs y hy)
  set φ₂ := act ε φ₁ with hφ₂
  have a1 : ip φ₂ θ = ip φ₁ θ := by rw [hφ₂, ipA k f φ₁ θ ε φ₁C θC, act_adjoint_eq_self_of_level εs ε3 θM]
  have φ₂0 : φ₂ ≠ 0 := fun e => hx (by rw [← a1, e, innerProduct_zero_left₂])
  have φ₂C : InCuspidalClass f φ₂ := clA k f φ₁ S ε φ₁C εon φ₂0
  set φ₃' := act (ad μ) φ₂ with hφ₃'
  have a2 : ip φ₃' ψ = ip φ₂ θ := by rw [hφ₃', ipA k f φ₂ ψ (ad μ) φ₂C hψ, ad_ad]
  have φ₃'0 : φ₃' ≠ 0 := fun e => hx (by rw [← a1, ← a2, e, innerProduct_zero_left₂])
  have φ₃'C : InCuspidalClass f φ₃' := clA k f φ₂ S (ad μ) φ₂C (ad_on hμ) φ₃'0
  obtain ⟨-, -, M₃, -, φ₃'L⟩ := id φ₃'C
  obtain ⟨ε', εs', ε2', ε3'⟩ := eM k f.n S M M₃
  have εon' : ∀ y ∈ ε'.support, IsTrivialOffPlaces S y := fun y hy => near_on (εs' y hy)
  set φ₃ := act ε' φ₃' with hφ₃
  have a3 : ip φ₃ ψ = ip φ₃' ψ := by rw [hφ₃, ipA k f φ₃' ψ ε' φ₃'C hψ, act_adjoint_eq_self_of_level εs' ε3' hψM]
  have φ₃0 : φ₃ ≠ 0 := fun e => hx (by rw [← a1, ← a2, ← a3, e, innerProduct_zero_left₂])
  have φ₃C : InCuspidalClass f φ₃ := clA k f φ₃' S ε' φ₃'C εon' φ₃0
  have φ₃M : Lev S M φ₃ := (ε2' φ₃' (lev_univ φ₃'L)).1
  set χ := act ε' (act (ad μ) (act ε χ₀)) with hχ
  have χs : χ ∈ spn S φ := act_mem_spn εon' (act_mem_spn (ad_on hμ) (act_mem_spn εon χ₀s))
  have φ₃e : φ₃ = fun g => χ (g * x') := by
    rw [hφ₃, hφ₃', hφ₂, φ₁e, act_comm comm εon, act_comm comm (ad_on hμ), act_comm comm εon']
  have χM : Lev S M χ := fun y g hy => by
    have e : ∀ g, χ g = φ₃ (g * x'⁻¹) := fun g => by rw [φ₃e]; simp
    have c : y * x'⁻¹ = x'⁻¹ * y := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, comm y (near_on hy), mul_assoc, mul_inv_cancel, mul_one]
    rw [e, e, mul_assoc, c, ← mul_assoc]
    exact φ₃M y _ hy
  have kill : act μ φ₃ = 0 := by
    rw [φ₃e, act_comm comm hμ, hkill χ χs χM]; rfl
  have : ip φ₃ φ₃ = 0 := by
    conv_lhs => rw [hφ₃]
    rw [ipA k f φ₃' φ₃ ε' φ₃'C φ₃C, act_adjoint_eq_self_of_level εs' ε3' φ₃M, hφ₃', ipA k f φ₂ φ₃ (ad μ) φ₂C φ₃C, ad_ad, kill, innerProduct_zero_right₂]
  exact (ipT k f φ₃ φ₃ φ₃C φ₃C).2.2 this

end GeneralLinearForms.Proofs₂.AdjointIdempotent
