import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealWhittakerFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem chr (hm : MatApi ℝ n) (L : ℕ) (hL : ∀ l, L ≤ l → l < n → 0 < l) (Φ : GL (Fin n) ℝ → ℂ) (hE : Eqz L Φ) :
    ∀ d l, n - l = d → L ≤ l → ∀ y : GL (Fin n) ℝ, IsUnipotentTrivialColumns₂ l y → ∀ g,
      Φ (y * g) = exp (2 * Real.pi * I * (sup 0 y : ℝ)) * Φ g := by
  have hs1 : sup 0 (1 : GL (Fin n) ℝ) = 0 := by
    have hu : Uni (1 : GL (Fin n) ℝ) := ((hm.z0 1).2.2.1).2 (hm.zs 1).1
    have := hm.sup 0 1 1 hu hu
    rw [mul_one] at this; linarith
  intro d
  induction d with
  | zero =>
    intro l hd _ y hy g
    have hn : IsUnipotentTrivialColumns₂ n y := ⟨hy.1, fun a b _ hab => hy.2 a b (by have := b.isLt; omega) hab⟩
    rw [(hm.z0 y).2.2.2.1.1 hn]
    simp [hs1]
  | succ d ih =>
    intro l hd hLl y hy g
    have hl : l < n := by omega
    obtain ⟨x, y', hy', rfl⟩ := hm.zc l y hy
    have h1 := ih (l + 1) (by omega) (by omega) y' hy' (col l x * g)
    have h2 := hE l hLl hl x g
    have hsup := hm.sup 0 y' (col l x) hy'.1 (hm.col l x 0).1.1
    rw [(hm.col l x 0).2.2 0, if_pos ⟨hL l hLl hl, hl⟩] at hsup
    rw [mul_assoc, h1, h2, hsup, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring

theorem descend (hws : WhittakerInductionStep) (c : ℕ → ℕ × ℂ) (hc : Bd c) (T0 : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (h0 : Inv (SmoothRealPrincipalSeries n c) n T0) : ∀ j, j ≤ n - 1 → ∃ T, Inv (SmoothRealPrincipalSeries n c) (n - j) T := by
  intro j
  induction j with
  | zero => intro _; exact ⟨T0, h0⟩
  | succ j ih =>
    intro hj
    obtain ⟨T, hT⟩ := ih (by omega)
    have he : n - j = n - (j + 1) + 1 := by omega
    rw [he] at hT
    obtain ⟨F, hF⟩ := hws n (n - (j + 1)) c T hc (by omega) (by omega) hT
    exact ⟨_, hF⟩

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.St_r1 → St_ext → LongElementTranslateInvariance → WhittakerInductionStep → St_bump → ExistsRealWhittakerFunctional := by
  intro hmat hr1 hext hwb hws hbump n c hc
  have hm := hmat ℝ n
  obtain ⟨T, hT⟩ := descend hws c hc _ (hwb n c hc) (n - 1) le_rfl
  have hLpos : ∀ l, n - (n - 1) ≤ l → l < n → 0 < l := by intro l h1 h2; omega
  have hsp : (Submodule.span ℂ (SmoothRealPrincipalSeries n c) : Set _) = SmoothRealPrincipalSeries n c := (hext n c).2.1
  have hmem : ∀ f, f ∈ SmoothRealPrincipalSeries n c ↔ f ∈ Submodule.span ℂ (SmoothRealPrincipalSeries n c) := fun f => by rw [← SetLike.mem_coe, hsp]
  have h0V : (0 : GL (Fin n) ℝ → ℂ) ∈ SmoothRealPrincipalSeries n c := (hmem 0).2 (Submodule.zero_mem _)
  have hT0 : T 0 1 = 0 := by
    have e := congrFun (hT.lin 0 h0V 0 h0V 1) 1
    simp only [one_smul, add_zero, Pi.add_apply] at e
    linear_combination -e
  let f0 : Submodule.span ℂ (SmoothRealPrincipalSeries n c) →ₗ[ℂ] ℂ :=
    { toFun := fun x => T x.1 1
      map_add' := fun x y => by
        have e := congrFun (hT.lin x.1 ((hmem _).2 x.2) y.1 ((hmem _).2 y.2) 1) 1
        simp only [one_smul, Pi.add_apply] at e
        simpa using e
      map_smul' := fun a x => by
        have e := congrFun (hT.lin x.1 ((hmem _).2 x.2) 0 h0V a) 1
        simp only [add_zero, Pi.add_apply, Pi.smul_apply, hT0] at e
        simpa using e }
  obtain ⟨l, hl⟩ := LinearMap.exists_extend f0
  have hag : ∀ f ∈ SmoothRealPrincipalSeries n c, l f = T f 1 := fun f hf => LinearMap.congr_fun hl ⟨f, (hmem f).1 hf⟩
  refine ⟨l, ?_, fun f hf y hy => ?_, ?_⟩
  · obtain ⟨r, M, hb⟩ := hT.bd
    obtain ⟨A, hA⟩ := hb 0
    refine ⟨0 + M, A, fun f hf B hB => ?_⟩
    have hB1 : HasEntriesBoundedBy 1 (1 : GL (Fin n) ℝ) := by
      intro a b
      show ‖(1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ≤ 1 ∧ ‖(1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ≤ 1
      rw [Matrix.one_apply]; split_ifs <;> simp
    have h := (hA f hf).2 B hB [] (by simp) 1 1 le_rfl hB1
    rw [hag f hf]
    simpa [wd] using h
  · have hfy : (fun x => f (x * y)) ∈ SmoothRealPrincipalSeries n c := by
      refine ⟨fun y' t g hy' => ?_, (hr1 n f hf.2).2.1 y⟩
      show f (y' * dg t * g * y) = _ * f (g * y)
      rw [mul_assoc (y' * dg t) g y]; exact hf.1 y' t (g * y) hy'
    rw [hag _ hfy, hag f hf, hT.rt, one_mul]
    have hZ : IsUnipotentTrivialColumns₂ (n - (n - 1)) y := by
      rcases (by omega : n - (n - 1) = 0 ∨ n - (n - 1) = 1) with h | h <;> rw [h]
      · exact ((hm.z0 y).2.1).1 hy
      · exact ((hm.z0 y).2.2.1).1 hy
    have := chr hm (n - (n - 1)) hLpos (T f) (hT.eq f hf) (n - (n - (n - 1))) (n - (n - 1)) rfl le_rfl y hZ 1
    rwa [mul_one] at this
  · obtain ⟨f, hf, hcl, hw, hpos⟩ := hbump n c hc
    refine ⟨f, hf, ?_⟩
    rw [hag f hf]
    have hcl' : HasBoundedCellSupport (n - (n - 1)) f := by
      obtain ⟨R, hR⟩ := hcl
      exact ⟨R, fun z hz => hR z (((hm.z0 z).2.1).1 hz.1)⟩
    have := (hT.pos f hf hcl' fun z hz => hpos z hz.1).2 (by rw [hw]; simp)
    intro h; rw [h] at this; simp at this

end GeneralLinearForms.GodementJacquet.RealWhittakerFunctional
