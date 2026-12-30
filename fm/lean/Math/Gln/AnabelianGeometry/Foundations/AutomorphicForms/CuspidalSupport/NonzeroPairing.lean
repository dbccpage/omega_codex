import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.LocalPowerSeries
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N : B.HDiv ka K}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem exists_degreeClassIntegral_eq_sum (fs : CuspFormsFiniteSupport) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (N : B.HDiv ka K) (d : ℤ) (f : Fam ka K k → Om) : ∃ (F : Finset (Cls N k)) (w : Cls N k → Om),
    (∀ c ∈ F, IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d) ∧ ∀ φ, IsCuspFormWithoutCentralCharacter N φ → DegreeClassIntegral N d (φ * f) = ∑ c ∈ F, φ (Quot.out c) * w c := by
  have hf := fs ka K Om gen K0 om ψ k fr N d
  refine ⟨hf.toFinset, fun c => f (Quot.out c) / (Nat.card {γ // IsInPrincipalCongruenceLevel N ((Quot.out c)⁻¹ * cst γ * Quot.out c)} : Om),
    fun c hc => ⟨(hf.mem_toFinset.1 hc).1, (hf.mem_toFinset.1 hc).2.1⟩, fun φ h => ?_⟩
  simp only [← mul_div_assoc]
  refine finsum_cond_eq_sum_of_cond_iff _ fun {c} hc => ?_
  rw [hf.mem_toFinset]
  exact ⟨fun a => ⟨a.1, a.2, φ, h, fun e => hc (by simp [e])⟩, fun a => ⟨a.1, a.2.1⟩⟩

theorem dg_eq_of_valuation_det_eq {g g' : Fam ka K k} (h : ∀ V : P ka K, V.1.valuation (g V).val.det = V.1.valuation (g' V).val.det) : dg g = dg g' := by
  unfold dg IsDeg; simp only [h]

theorem cuspidal_translate_centralElementAtPlace (g0 : G0) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) (V : P ka K) (t : Kˣ) (μ : ℤ → ℤ) :
    IsCuspFormWithoutCentralCharacter N fun g => φ (CentralElementAtPlace V t (μ (dg g)) * g) := by
  obtain ⟨g1, gc, -⟩ := g0 ka K Om gen K0 om ψ k fr
  have sp : ∀ g : Fam ka K k, IsAdelicFamily g → IsDeg g (dg g) := fun g hg => epsilon_spec (g1 g g hg hg).2.1.exists
  have un : ∀ g : Fam ka K k, IsAdelicFamily g → ∀ d, IsDeg g d → dg g = d := fun g hg d hd => (g1 g g hg hg).2.1.unique (sp g hg) hd
  have H := fun m => isC0_comp_mul_left_of_mem_center h (isAdelicFamily_centralElementAtPlace V t m) (Subgroup.mem_center_iff.2 fun x => (centralElementAtPlace_mul_comm V t m x).symm)
  refine ⟨h.1, fun g hg γ => ?_, fun g x hg hx => ?_, fun j a b g hg => ?_⟩
  · simp only [un _ (adelic_mul (gc γ).1 hg) _ (isDeg_mul_add₂ (gc γ).2 (sp g hg)), zero_add]
    exact (H _).2.1 g hg γ
  · have : dg (g * x) = dg g := dg_eq_of_valuation_det_eq fun W => by
      obtain ⟨y, hy⟩ := (hx W).1
      have : W.1.valuation (x W).val.det = 1 := by
        rw [← hy]
        show W.1.valuation (W.1.subtype.mapMatrix y.val).det = 1
        rw [← RingHom.map_det]
        exact (W.1.valuation_eq_one_iff _).1 ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit)
      simp only [Pi.mul_apply, Units.val_mul, Matrix.det_mul, map_mul, this, mul_one]
    simp only [this]
    exact (H _).2.2.1 g x hg hx
  · obtain ⟨D, hD⟩ := (H (μ (dg g))).2.2.2 j a b g hg
    refine ⟨D, fun E hE R hR nu hn => Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (hD E hE R hR nu hn)⟩
    have : dg (nu u * g) = dg g := dg_eq_of_valuation_det_eq fun W => by
      have : (nu u W).val.det = 1 := by
        rw [Matrix.det_of_upperTriangular fun p q (e : q < p) => by
          rw [hn u W, if_neg e.ne', if_neg (by have := Fin.lt_def.1 e; omega)]]
        simp [hn u W]
      simp only [Pi.mul_apply, Units.val_mul, Matrix.det_mul, this, one_mul]
    simp only [this]

theorem exists_degreeClassIntegral_pairing_ne_zero (g0 : G0) (fs : CuspFormsFiniteSupport) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) {x} (hx : IsAdelicFamily x) (h0 : φ x ≠ 0)
    {V : P ka K} {t : Kˣ} (ht : B.IsUnif V (t : K)) (he : 1 ≤ k * V.deg) {n : ℕ} {f f' : Fin n → Fam ka K k → Om} (hf : ∀ i, IsCuspFormWithoutCentralCharacter N (f i))
    (o : ∀ i j, ∑ d ∈ Finset.range (k * V.deg), DegreeClassIntegral N d (f i * f' j) = if i = j then 1 else 0)
    (s : ∀ φ, IsCuspFormWithoutCentralCharacter N φ → (∀ g, IsAdelicFamily g → φ (CentralElementAtPlace V t 1 * g) = φ g) → ∃ c : Fin n → Om, ∀ g, IsAdelicFamily g → φ g = ∑ i, c i * f i g) :
    ∃ m i d, DegreeClassIntegral N d ((fun g => φ (CentralElementAtPlace V t m * g)) * f' i) ≠ 0 := by
  obtain ⟨g1, -, -⟩ := g0 ka K Om gen K0 om ψ k fr
  have sp : ∀ g : Fam ka K k, IsAdelicFamily g → IsDeg g (dg g) := fun g hg => epsilon_spec (g1 g g hg hg).2.1.exists
  have un : ∀ g : Fam ka K k, IsAdelicFamily g → ∀ d, IsDeg g d → dg g = d := fun g hg d hd => (g1 g g hg hg).2.1.unique (sp g hg) hd
  have e0 : (k * V.deg : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt he
  obtain ⟨c, hc⟩ := s _ (cuspidal_translate_centralElementAtPlace g0 fr h V t fun d => dg x / (k * V.deg) - d / (k * V.deg)) fun g hg => by
    simp only [un _ (adelic_mul (isAdelicFamily_centralElementAtPlace V t 1) hg) _ (isDeg_mul_add₂ (isDeg_centralElementAtPlace V t ht 1) (sp g hg))]
    rw [← mul_assoc (CentralElementAtPlace _ _ _), centralElementAtPlace_add, add_comm _ (dg g), mul_assoc (1 : ℤ), Int.add_mul_ediv_right _ _ e0]
    congr 3; ring
  by_contra! z
  have c0 : ∀ j, c j = 0 := fun j => by
    have : ∀ d ∈ Finset.range (k * V.deg), ∑ i, c i * DegreeClassIntegral N d (f i * f' j) = 0 := fun d hd => by
      obtain ⟨F, w, a, b⟩ := exists_degreeClassIntegral_eq_sum fs fr N d (f' j)
      rw [← z (dg x / (k * V.deg)) j d, b _ (cuspidal_translate_centralElementAtPlace g0 fr h V t fun _ => dg x / (k * V.deg))]
      simp only [b _ (hf _), Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_mul, ← hc _ (a y hy).1, un _ (a y hy).1 _ (a y hy).2,
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg d) (by exact_mod_cast Finset.mem_range.1 hd), sub_zero]
    have := Finset.sum_eq_zero this
    rw [Finset.sum_comm] at this
    simpa [← Finset.mul_sum, o] using this
  exact h0 (by simpa [c0, centralElementAtPlace_zero] using hc x hx)
end PadicSections.G.FunctionFieldLanglands.B2
