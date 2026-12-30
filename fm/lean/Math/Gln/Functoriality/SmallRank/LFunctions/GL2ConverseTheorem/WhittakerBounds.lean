import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {v : AutomorphicTensorProduct.Pl k}
theorem rho_spec (φ : CD S 2) (hv : v ∉ S) : (rho φ v).Good ∧ AutomorphicRepresentationsGL.Generic (rho φ v) (ψv v) ∧
    supp (cl (x := ptV k v) (rho φ v)) = (φ.D v).bind supp := by
  have hg := φ.gen v hv
  obtain ⟨a, ⟨n, ρ, g, c, gn⟩, sq⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient (x := ptV k v) (ψ := ψv v) (L := (φ.D v).toList) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v)
    (fun a ha => (hg.1 a (Multiset.mem_toList.1 ha)).1) (fun a ha => (hg.1 a (Multiset.mem_toList.1 ha)).2)
  have d1 : dm a = 2 := by
    have e : ((φ.D v).toList.map dm).sum = ((φ.D v).map dm).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [sq.dim.1]
    exact e.trans hg.2
  have d2 : dm a = n := by rw [← c]; simpa using LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g
  obtain rfl : n = 2 := d2.symm.trans d1
  have s : supp a = (φ.D v).bind supp := by
    rw [sq.supp, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
  exact Classical.epsilon_spec (p := fun ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v) =>
    ρ.Good ∧ AutomorphicRepresentationsGL.Generic ρ (ψv v) ∧ supp (cl (x := ptV k v) ρ) = (φ.D v).bind supp)
    ⟨ρ, g, LocalHarmonicAnalysis.Ja.gen_of gn, by rw [c]; exact s⟩
theorem wf_of_mem {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)} {ψ Λ} (Sw : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) {W : AutomorphicComparison.GLv (Fin 2) v → ℂ}
    (h : W ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)) : ∃ y, W = LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Sw.wh.1 hx
  | zero => exact ⟨0, by funext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]⟩
  | add x y _ _ a b =>
    obtain ⟨y1, rfl⟩ := a
    obtain ⟨y2, rfl⟩ := b
    exact ⟨y1 + y2, by funext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]⟩
  | smul c x _ a =>
    obtain ⟨y, rfl⟩ := a
    exact ⟨c • y, by funext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]⟩
def dv (x : (AdelicSymplecticBasics.Fv k v)ˣ) : GL (Fin 2) (AdelicSymplecticBasics.Fv k v) := SymplecticTransfer.dg ![x, 1]
theorem diag_eq_torus_mul_integral (x : (AdelicSymplecticBasics.Fv k v)ˣ) : ∃ (m : ℤ) (k₀ : GL (Fin 2) (AdelicSymplecticBasics.Fv k v)), k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧
    ‖x.val‖ = SymplecticTransfer.qv v ^ (-m) ∧ dv x = SymplecticTransfer.tμ 2 v ![m, 0] * k₀ := by
  obtain ⟨m, u, hu, rfl⟩ := SymplecticTransfer.exists_unif_zpow x
  refine ⟨m, SymplecticTransfer.dg ![u, 1], SymplecticTransfer.diagonal_mem_integralGL_iff.2 ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hu]
  · rw [Units.val_mul, norm_mul, hu, mul_one, SymplecticTransfer.norm_unif_zpow]
  · rw [dv, SymplecticTransfer.tμ, ← SymplecticTransfer.diagonalGL_mul₂]; congr 1; funext i; fin_cases i <;> simp
theorem schur2 (m : ℕ) (α : Fin 2 → ℂ) : SymplecticTransfer.schur ![(m : ℤ), 0] α = SymplecticTransfer.hc α m := by
  simp [SymplecticTransfer.schur, SymplecticTransfer.lastZ, SymplecticTransfer.eA, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, SymplecticTransfer.hc]
theorem hc_bd {α : Fin 2 → ℂ} {B : ℝ} (hB : ∀ i, ‖α i‖ ≤ B) (m : ℕ) : ‖SymplecticTransfer.hc α m‖ ≤ (m + 1) * B ^ m := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have key' : ∀ s : Multiset (Fin 2), ‖MvPolynomial.eval α (s.map MvPolynomial.X).prod‖ ≤ B ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul, Multiset.card_cons, pow_succ']
      simpa using mul_le_mul (hB a) ih (norm_nonneg _) B0
  have key : ∀ s : Sym (Fin 2) m, ‖MvPolynomial.eval α (s.1.map MvPolynomial.X).prod‖ ≤ B ^ m := fun s => by
    simpa [s.2] using key' s.1
  have e : SymplecticTransfer.hc α m = ∑ s : Sym (Fin 2) m, MvPolynomial.eval α (s.1.map MvPolynomial.X).prod := by
    simp [SymplecticTransfer.hc, MvPolynomial.hsymm, map_sum]
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => key s).trans ?_)
  simp [Sym.card_sym_eq_multichoose, Nat.multichoose_two]

theorem bind_self {x : Pt} (D : Multiset (Cl x)) (h : ∀ a ∈ D, supp a = {a}) : D.bind supp = D := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, h a (by simp), ih fun b hb => h b (by simp [hb])]
    simp [Multiset.singleton_add]
theorem num_bd {q b A : ℝ} (hq : 2 ≤ q) (n : ℕ) (hA : b + 1 / 2 ≤ A) :
    q ^ (-(n : ℝ) / 2) * (((n : ℝ) + 1) * (q ^ b) ^ n) ≤ (q ^ (-(n : ℤ))) ^ (-A) := by
  have q0 : 0 < q := by linarith
  have q1 : 1 ≤ q := by linarith
  have h1 : (n : ℝ) + 1 ≤ q ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    calc (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      _ ≤ q ^ n := pow_le_pow_left₀ (by norm_num) hq n
  have h2 : (q ^ b) ^ n = q ^ (b * n) := by rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]
  have h3 : (q ^ (-(n : ℤ))) ^ (-A) = q ^ ((n : ℝ) * A) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul q0.le]; congr 1; push_cast; ring
  rw [h2, h3]
  calc q ^ (-(n : ℝ) / 2) * (((n : ℝ) + 1) * q ^ (b * n)) ≤ q ^ (-(n : ℝ) / 2) * (q ^ (n : ℝ) * q ^ (b * n)) := by
        gcongr
    _ = q ^ ((n : ℝ) * (b + 1 / 2)) := by
        rw [← Real.rpow_add q0, ← Real.rpow_add q0]; congr 1; ring
    _ ≤ q ^ ((n : ℝ) * A) := Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n))
theorem g_bd {q A₀ A : ℝ} (hq : 2 ≤ q) (h1 : 1 ≤ A₀) (hA : Real.logb 2 A₀ ≤ A) (c : ℕ) (m : ℤ) (hm : -(c : ℤ) ≤ m) :
    A₀ ^ m.natAbs ≤ A₀ ^ c * q ^ ((c : ℝ) * A) * (q ^ (-m)) ^ (-A) := by
  have q0 : 0 < q := by linarith
  have q1 : 1 ≤ q := by linarith
  have l0 : 0 ≤ Real.logb 2 A₀ := Real.logb_nonneg (by norm_num) h1
  have A0 : 0 ≤ A := l0.trans hA
  have e : (q ^ (-m)) ^ (-A) = q ^ ((m : ℝ) * A) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul q0.le]; congr 1; push_cast; ring
  have hb : A₀ ≤ q ^ A := by
    calc A₀ = 2 ^ Real.logb 2 A₀ := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ q ^ Real.logb 2 A₀ := Real.rpow_le_rpow (by norm_num) hq l0
      _ ≤ q ^ A := Real.rpow_le_rpow_of_exponent_le q1 hA
  rw [e, mul_assoc, ← Real.rpow_add q0]
  rcases le_or_gt 0 m with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : A₀ ^ n ≤ q ^ ((n : ℝ) * A) := by
      rw [mul_comm, Real.rpow_mul q0.le, Real.rpow_natCast]; exact pow_le_pow_left₀ (by linarith) hb n
    calc A₀ ^ (n : ℤ).natAbs = A₀ ^ n := by simp
      _ ≤ q ^ ((n : ℝ) * A) := this
      _ ≤ q ^ ((c : ℝ) * A + (((n : ℤ) : ℝ)) * A) := Real.rpow_le_rpow_of_exponent_le q1 (by
          push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) A0])
      _ ≤ A₀ ^ c * q ^ ((c : ℝ) * A + (((n : ℤ) : ℝ)) * A) :=
          le_mul_of_one_le_left (Real.rpow_nonneg q0.le _) (one_le_pow₀ h1)
  · have n1 : m.natAbs ≤ c := by omega
    have : 1 ≤ q ^ ((c : ℝ) * A + (m : ℝ) * A) := Real.one_le_rpow q1 (by
      have : (-(c : ℝ)) ≤ m := by exact_mod_cast hm
      nlinarith)
    calc A₀ ^ m.natAbs ≤ A₀ ^ c := pow_le_pow_right₀ h1 n1
      _ ≤ A₀ ^ c * q ^ ((c : ℝ) * A + (m : ℝ) * A) := le_mul_of_one_le_right (by positivity) this
end BaseChangeAndInduction.LocalWhittakerBounds₃
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {v : AutomorphicTensorProduct.Pl k}
theorem q_of {z z' : ℂ} (h : ch (nu (ptV k v) z) = ch (nu (ptV k v) z')) :
    ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) = ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z') := by
  have := BaseChangeAndInduction.CuspFormLocalComponents₂.qPow_eq_of_charClass_eq (x := ptV k v) h
  have e : SymplecticTransfer.qv (ptV k v).v = SymplecticTransfer.qv v := rfl
  rw [e] at this
  exact this
theorem sat_bd (φ : CD S 2) (hv : v ∉ S) {α : Fin 2 → ℂ} (hα : HeckeM (rho φ v) α) {b : ℝ}
    (hb : ∀ a ∈ φ.D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) (i) : ‖α i‖ ≤ SymplecticTransfer.qv v ^ b := by
  obtain ⟨g, gen, sp⟩ := rho_spec φ hv
  obtain ⟨-, z, q, ea⟩ := hα
  have s1 := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := ptV k v) g q
  have s2 : (φ.D v).bind supp = φ.D v := bind_self _ fun a ha => by
    obtain ⟨z, -, rfl⟩ := hb a ha
    exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp
  rw [sp, s2] at s1
  have : ch (nu (ptV k v) (z i)) ∈ φ.D v := by
    rw [s1]; exact Multiset.mem_map.2 ⟨z i, Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _ , rfl⟩, rfl⟩
  obtain ⟨z', h1, h2⟩ := hb _ this
  rw [ea i, q_of h2, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]
  exact Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le (by
    have := (abs_le.1 h1).1
    simp only [Complex.neg_re]; linarith)
theorem cs_bd {ψ : AddChar (AdelicSymplecticBasics.Fv k v) Circle} {α : Fin 2 → ℂ} {Wc : GL (Fin 2) (AdelicSymplecticBasics.Fv k v) → ℂ} (hWc : SymplecticTransfer.IsCasselmanShalika ψ α Wc) {b : ℝ}
    (hB : ∀ i, ‖α i‖ ≤ SymplecticTransfer.qv v ^ b) (x : (AdelicSymplecticBasics.Fv k v)ˣ) :
    (Wc (dv x) ≠ 0 → ‖x.val‖ ≤ 1) ∧ ∀ A : ℝ, b + 1 / 2 ≤ A → ‖Wc (dv x)‖ ≤ ‖x.val‖ ^ (-A) := by
  obtain ⟨m, k₀, hk, hn, hd⟩ := diag_eq_torus_mul_integral x
  rw [hd, RankinSelbergTheory.cs_t hWc _ hk, hn]
  rcases lt_or_ge m 0 with h | h
  · have : ¬ Antitone ![m, 0] := fun a => by
      have := a (show (0 : Fin 2) ≤ 1 from by simp)
      simp at this; omega
    simp only [LocalHarmonicAnalysis.Sph.dominantSchur, if_neg this, mul_zero, ne_eq, not_true_eq_false, false_imp_iff, true_and, norm_zero]
    exact fun A _ => Real.rpow_nonneg (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le _) _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  refine ⟨fun _ => zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ v).le (by simp), fun A hA => ?_⟩
  have an : Antitone ![(n : ℤ), 0] := by
    intro i j l
    fin_cases i <;> fin_cases j <;> simp_all
  have hδ : SymplecticTransfer.δnh v ![(n : ℤ), 0] = SymplecticTransfer.qv v ^ (-(n : ℝ) / 2) := by
    simp only [SymplecticTransfer.δnh, Fin.prod_univ_two]
    simp
    congr 1; ring
  rw [LocalHarmonicAnalysis.Sph.dominantSchur, if_pos an, schur2, hδ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le _)]
  refine (mul_le_mul_of_nonneg_left (hc_bd hB n) (Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le _)).trans ?_
  exact num_bd (SymplecticTransfer.two_le_residueCard₃ v) n hA
theorem sph_bd (φ : CD S 2) (hv : v ∉ S) {W : AutomorphicComparison.GLv (Fin 2) v → ℂ} (hW : W ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (rho φ v) (ψv v)))
    (hs : SymplecticTransfer.IsNormalizedSphericalGL W) (hψ : SymplecticTransfer.Unram v (ψv v)) {b : ℝ}
    (hb : ∀ a ∈ φ.D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) (x : (AdelicSymplecticBasics.Fv k v)ˣ) :
    (W (dv x) ≠ 0 → ‖x.val‖ ≤ 1) ∧ ∀ A : ℝ, b + 1 / 2 ≤ A → ‖W (dv x)‖ ≤ ‖x.val‖ ^ (-A) := by
  obtain ⟨g, gen, sp⟩ := rho_spec φ hv
  obtain ⟨Λ, Sw⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (F := k) (v := v) (ψ := ψv v) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).2 g gen
  obtain ⟨y, rfl⟩ := wf_of_mem Sw hW
  have hK : ∀ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), (rho φ v).π k₀ y = y := fun k₀ hk => sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero Sw fun h => by
    have := congrFun (hs.2 k₀ hk) h
    simp only [SymplecticTransfer.rightTranslate_apply₂, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
    rw [map_sub, map_sub, this, sub_self])
  have l1 : Λ y = 1 := by
    have := hs.1
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_one] at this
    exact this
  have y0 : y ≠ 0 := fun e => by simp [e] at l1
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g ⟨y, y0, hK⟩
  obtain ⟨Wc, hWc⟩ := LocalHarmonicAnalysis.Sph.exists_isCasselmanShalika (n := 2) hψ α
  have e := RankinSelbergTheory.hecke_cs Sw.s hα hψ Sw.w hK hWc
  have hval : LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf (rho φ v).π Λ y = Wc := funext fun g => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, e, l1, one_mul]
  rw [hval]
  exact cs_bd hWc (sat_bd φ hv hα hb) x
theorem gauge_bd (φ : CD S 2) (hv : v ∉ S) {W : AutomorphicComparison.GLv (Fin 2) v → ℂ} (hW : W ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (rho φ v) (ψv v))) :
    ∃ (c : ℕ) (A₀ : ℝ), (∀ x, W (dv x) ≠ 0 → ‖x.val‖ ≤ SymplecticTransfer.qv v ^ (c : ℤ)) ∧
      ∀ A, A₀ ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖W (dv x)‖ ≤ C * ‖x.val‖ ^ (-A) := by
  obtain ⟨g, gen, sp⟩ := rho_spec φ hv
  obtain ⟨Λ, Sw⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (F := k) (v := v) (ψ := ψv v) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).2 g gen
  obtain ⟨y, rfl⟩ := wf_of_mem Sw hW
  obtain ⟨c, C, A₁, h1, h⟩ := Sw.gauge y
  have C0 : 0 ≤ C := by
    have := (h 0 1 (one_mem _)).2
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have q1 : 1 ≤ SymplecticTransfer.qv v := (SymplecticTransfer.one_lt_residueCard₇ v).le
  have hm : ∀ (m : ℤ) k₀, k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf (rho φ v).π Λ y (SymplecticTransfer.tμ 2 v ![m, 0] * k₀) ≠ 0 → -(c : ℤ) ≤ m :=
    fun m k₀ hk e => by
      have := (h ![m, 0] k₀ hk).1 e 0 1 (by simp)
      simp at this; omega
  refine ⟨c, Real.logb 2 A₁, fun x e => ?_, fun A hA => ⟨C * (A₁ ^ c * SymplecticTransfer.qv v ^ ((c : ℝ) * A)), ?_, fun x => ?_⟩⟩
  · obtain ⟨m, k₀, hk, hn, hd⟩ := diag_eq_torus_mul_integral x
    rw [hd] at e
    rw [hn]
    exact zpow_le_zpow_right₀ q1 (by have := hm m k₀ hk e; omega)
  · have : 0 < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
    have : 0 < A₁ := by linarith
    positivity
  · obtain ⟨m, k₀, hk, hn, hd⟩ := diag_eq_torus_mul_integral x
    have qp : 0 < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
    have A1 : 0 < A₁ := by linarith
    rw [hn, hd]
    by_cases e : LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf (rho φ v).π Λ y (SymplecticTransfer.tμ 2 v ![m, 0] * k₀) = 0
    · rw [e, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (zpow_nonneg qp.le _) _)
    refine (h _ _ hk).2.trans ?_
    have s : ∑ i, (![m, 0] i).natAbs = m.natAbs := by simp
    rw [s, mul_assoc]
    exact mul_le_mul_of_nonneg_left (g_bd (SymplecticTransfer.two_le_residueCard₃ v) h1 hA c m (hm m k₀ hk e)) C0
end BaseChangeAndInduction.LocalWhittakerBounds₃
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}
def dA (x : (FiniteAdeles₄ k)ˣ) : GL (Fin 2) (FiniteAdeles₄ k) := SymplecticTransfer.dg ![x, 1]
def nS (S : Finset (AutomorphicTensorProduct.Pl k)) (x : (FiniteAdeles₄ k)ˣ) : ℝ := ∏ᶠ v : SymplecticTransfer.Pf k S, ‖ev v.1 x.val‖
def xv (v : AutomorphicTensorProduct.Pl k) (x : (FiniteAdeles₄ k)ˣ) : (AdelicSymplecticBasics.Fv k v)ˣ := Units.map (ev v).toMonoidHom x
theorem map_ev_dA_eq_dv (v : AutomorphicTensorProduct.Pl k) (x : (FiniteAdeles₄ k)ˣ) : Matrix.GeneralLinearGroup.map (ev v) (dA x) = dv (xv v x) := by
  rw [dA, SymplecticTransfer.map_diagonalGL₂, dv]; congr 1; funext i; fin_cases i <;> simp [xv]
theorem aux1 {x y q : ℝ} (n : ℕ) (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ q⁻¹ ^ n) (h2 : y ≤ 1) :
    x * y * q ^ n ≤ 1 := by
  calc x * y * q ^ n ≤ q⁻¹ ^ n * 1 * q ^ n := by gcongr
    _ = 1 := by rw [mul_one, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow]
theorem ex_d (T : Finset (AutomorphicTensorProduct.Pl k)) (c : AutomorphicTensorProduct.Pl k → ℕ) : ∃ d : 𝓞 k, d ≠ 0 ∧
    ∀ v ∈ T, ‖AdelicSymplecticBasics.toV v (d : k)‖ * SymplecticTransfer.qv v ^ (c v : ℤ) ≤ 1 := by
  have : ∀ v : AutomorphicTensorProduct.Pl k, ∃ a : 𝓞 k, a ≠ 0 ∧ ‖AdelicSymplecticBasics.toV v (a : k)‖ ≤ (SymplecticTransfer.qv v)⁻¹ := fun v => by
    obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    refine ⟨a, a0, ?_⟩
    have l := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ a).2 ha
    have n0 : AdelicSymplecticBasics.toV v (a : k) ≠ 0 := by simpa using a0
    obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow n0
    rw [hj] at l ⊢
    rw [← zpow_neg_one]
    refine zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le ?_
    by_contra h
    exact absurd l (not_lt.2 (one_le_zpow₀ (SymplecticTransfer.one_lt_residueCard₇ v).le (by omega)))
  choose a a0 ha using this
  refine ⟨∏ v ∈ T, a v ^ c v, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (a0 v), fun v hv => ?_⟩
  have qp := SymplecticTransfer.residueCard_pos₃ v
  have e : ‖AdelicSymplecticBasics.toV v ((∏ v ∈ T, a v ^ c v : 𝓞 k) : k)‖ = ‖AdelicSymplecticBasics.toV v (a v : k)‖ ^ c v *
      ∏ u ∈ T.erase v, ‖AdelicSymplecticBasics.toV v (a u : k)‖ ^ c u := by
    rw [Finset.mul_prod_erase T (fun u => ‖AdelicSymplecticBasics.toV v (a u : k)‖ ^ c u) hv]
    simp [map_prod, norm_prod]
  have l1 : ∏ u ∈ T.erase v, ‖AdelicSymplecticBasics.toV v (a u : k)‖ ^ c u ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => by positivity) fun u _ => pow_le_one₀ (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one _)
  have l2 : ‖AdelicSymplecticBasics.toV v (a v : k)‖ ^ c v ≤ ((SymplecticTransfer.qv v)⁻¹) ^ c v := pow_le_pow_left₀ (norm_nonneg _) (ha v) _
  rw [e, zpow_natCast]
  exact aux1 _ qp (by positivity) (Finset.prod_nonneg fun _ _ => by positivity) l2 l1
theorem fin_one (φ : CD S 2) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan φ) W) : ∃ (A₀ : ℝ) (d : 𝓞 k), d ≠ 0 ∧
    (∀ x, UnitaryConverseTheorem.productOutside W (dA x) ≠ 0 → ∀ v ∉ S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖ev v x.val‖ ≤ 1) ∧
    ∀ A, A₀ ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖UnitaryConverseTheorem.productOutside W (dA x)‖ ≤ C * nS S x ^ (-A) := by
  obtain ⟨b, hb⟩ := φ.unr
  have good : ∀ᶠ v : SymplecticTransfer.Pf k S in cofinite, SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z) :=
    hW.2.and (Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb))
  let T : Finset (SymplecticTransfer.Pf k S) := (eventually_cofinite.1 good).toFinset
  have gv : ∀ v, v ∉ T → SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z) := fun v h => by
    by_contra e; exact h ((eventually_cofinite.1 good).mem_toFinset.2 e)
  choose c A₁ h1 h2 using fun v : SymplecticTransfer.Pf k S => gauge_bd φ v.2 (hW.1 v)
  obtain ⟨d, d0, hd⟩ := ex_d (T.image Subtype.val) fun v => if h : v ∉ S then c ⟨v, h⟩ else 0
  have hA₁ : ∀ v ∈ T, A₁ v ≤ ∑ v ∈ T, |A₁ v| := fun v hv =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun v => |A₁ v|) (fun _ _ => abs_nonneg _) hv)
  refine ⟨|b + 1 / 2| + ∑ v ∈ T, |A₁ v|, d, d0, fun x e v hvS => ?_, fun A hA => ?_⟩
  · have fv : W ⟨v, hvS⟩ (dv (xv v x)) ≠ 0 := fun z => e (finprod_eq_zero _ (⟨v, hvS⟩ : SymplecticTransfer.Pf k S)
      (by simpa only [map_ev_dA_eq_dv] using z) (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 _))
    by_cases hT : (⟨v, hvS⟩ : SymplecticTransfer.Pf k S) ∈ T
    · have l1 := h1 ⟨v, hvS⟩ _ fv
      have l2 := hd v (Finset.mem_image.2 ⟨_, hT, rfl⟩)
      rw [dif_pos hvS] at l2
      exact (mul_le_mul_of_nonneg_left l1 (norm_nonneg _)).trans l2
    · obtain ⟨s, u, bb⟩ := gv _ hT
      have l1 := (sph_bd φ hvS (hW.1 ⟨v, hvS⟩) s u bb (xv v x)).1 fv
      exact mul_le_one₀ (SymplecticTransfer.norm_toCompletion_integer_le_one d) (norm_nonneg _) l1
  · have hC : ∀ v : SymplecticTransfer.Pf k S, ∃ C : ℝ, 0 ≤ C ∧ (∀ x, ‖W v (dv x)‖ ≤ C * ‖x.val‖ ^ (-A)) ∧ (v ∉ T → C = 1) := fun v => by
      by_cases hT : v ∈ T
      · obtain ⟨C, a, b'⟩ := h2 v A (by
          have := hA₁ v hT
          have := abs_nonneg (b + 1 / 2)
          linarith)
        exact ⟨C, a, b', fun h => (h hT).elim⟩
      · obtain ⟨s, u, bb⟩ := gv _ hT
        refine ⟨1, zero_le_one, fun x => ?_, fun _ => rfl⟩
        rw [one_mul]
        refine (sph_bd φ v.2 (hW.1 v) s u bb x).2 A ?_
        have := le_abs_self (b + 1 / 2)
        have : 0 ≤ ∑ v ∈ T, |A₁ v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
    choose Cv c0 cb c1 using hC
    refine ⟨∏ v ∈ T, Cv v, Finset.prod_nonneg fun v _ => c0 v, fun x => ?_⟩
    have f1 := UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 (dA x)
    have f2 : (Function.mulSupport fun v : SymplecticTransfer.Pf k S => ‖ev v.1 x.val‖).Finite :=
      (AutomorphicRepresentationsGL.finite_mulSupport_norm_ev x).preimage Subtype.val_injective.injOn
    let Z : Finset (SymplecticTransfer.Pf k S) := T ∪ f1.toFinset ∪ f2.toFinset
    have z1 : Function.mulSupport (fun v : SymplecticTransfer.Pf k S => W v (AutomorphicRepresentationsGL.Loc.cp v.1 (dA x))) ⊆ Z := fun v hv =>
      Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (f1.mem_toFinset.2 hv)))
    have z2 : Function.mulSupport (fun v : SymplecticTransfer.Pf k S => ‖ev v.1 x.val‖) ⊆ Z := fun v hv =>
      Finset.mem_coe.2 (Finset.mem_union_right _ (f2.mem_toFinset.2 hv))
    rw [UnitaryConverseTheorem.productOutside_def, nS, finprod_eq_prod_of_mulSupport_subset _ z1, finprod_eq_prod_of_mulSupport_subset _ z2, norm_prod,
      ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
    have e1 : ∏ v ∈ T, Cv v = ∏ v ∈ Z, Cv v :=
      Finset.prod_subset (fun v hv => by simp [Z, hv]) fun v _ hv => c1 v hv
    rw [e1, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    have : AutomorphicRepresentationsGL.Loc.cp v.1 (dA x) = dv (xv v.1 x) := map_ev_dA_eq_dv _ _
    rw [this]
    exact cb v (xv v.1 x)
end BaseChangeAndInduction.LocalWhittakerBounds₃
end
end
section
open NumberField Filter MeasureTheory Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}
theorem exists_bound_finite_whittaker_product (φ : CD S 2) (hP : UnitaryConverseTheorem.LocFam (WhittakerSpan φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan φ) W) {Ω : Set (UnitaryConverseTheorem.GLFiniteAdeles k 2)}
    (hΩ : IsCompact Ω) : ∃ (A₀ : ℝ) (d : 𝓞 k), d ≠ 0 ∧
    (∀ x, ∀ g ∈ Ω, UnitaryConverseTheorem.productOutside W (dA x * g) ≠ 0 → ∀ v ∉ S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖ev v x.val‖ ≤ 1) ∧
    ∀ A, A₀ ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ g ∈ Ω, ‖UnitaryConverseTheorem.productOutside W (dA x * g)‖ ≤ C * nS S x ^ (-A) := by
  have hs : SymplecticTransfer.FSmooth (UnitaryConverseTheorem.productOutside W) := UnitaryConverseTheorem.fsmooth_Pif hP hW.mem
  have hn : ∀ g : UnitaryConverseTheorem.GLFiniteAdeles k 2, {u | SymplecticTransfer.rt (g⁻¹ * u) (UnitaryConverseTheorem.productOutside W) = UnitaryConverseTheorem.productOutside W} ∈ 𝓝 g := fun g =>
    ((hs.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp))
  obtain ⟨t, -, hc⟩ := hΩ.elim_nhds_subcover _ fun g _ => hn g
  have tr : ∀ X g, g ∈ Ω → ∃ h ∈ t, UnitaryConverseTheorem.productOutside W (X * g) = UnitaryConverseTheorem.productOutside (fun v => SymplecticTransfer.rt (AutomorphicRepresentationsGL.Loc.cp v.1 h) (W v)) X := fun X g hg => by
    obtain ⟨h, ht, e⟩ := Set.mem_iUnion₂.1 (hc hg)
    refine ⟨h, ht, ?_⟩
    rw [← UnitaryConverseTheorem.rightTranslate_productOutside, SymplecticTransfer.rightTranslate_apply₂]
    have := congrFun e (X * h)
    rw [SymplecticTransfer.rightTranslate_apply₂, mul_assoc, mul_inv_cancel_left] at this
    exact this
  choose A₁ d d0 s1 s2 using fun h => fin_one φ (hW.rt hP h)
  have hA₁ : ∀ h ∈ t, A₁ h ≤ ∑ h ∈ t, |A₁ h| := fun h hh =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun h => |A₁ h|) (fun _ _ => abs_nonneg _) hh)
  refine ⟨∑ h ∈ t, |A₁ h|, ∏ h ∈ t, d h, Finset.prod_ne_zero_iff.2 fun h _ => d0 h, fun x g hg e v hv => ?_, fun A hA => ?_⟩
  · obtain ⟨h, ht, e'⟩ := tr (dA x) g hg
    rw [e'] at e
    have l := s1 h x e v hv
    have e2 : ‖AdelicSymplecticBasics.toV v ((∏ h ∈ t, d h : 𝓞 k) : k)‖ = ‖AdelicSymplecticBasics.toV v (d h : k)‖ *
        ∏ u ∈ t.erase h, ‖AdelicSymplecticBasics.toV v (d u : k)‖ := by
      rw [Finset.mul_prod_erase t (fun u => ‖AdelicSymplecticBasics.toV v (d u : k)‖) ht]
      simp [map_prod, norm_prod]
    have l1 : ∏ u ∈ t.erase h, ‖AdelicSymplecticBasics.toV v (d u : k)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => SymplecticTransfer.norm_toCompletion_integer_le_one _
    rw [e2]
    calc _ ≤ ‖AdelicSymplecticBasics.toV v (d h : k)‖ * 1 * ‖ev v x.val‖ := by gcongr
      _ ≤ 1 := by rw [mul_one]; exact l
  · have hC : ∀ h, ∃ C : ℝ, 0 ≤ C ∧ (h ∈ t → ∀ x, ‖UnitaryConverseTheorem.productOutside (fun v => SymplecticTransfer.rt (AutomorphicRepresentationsGL.Loc.cp v.1 h) (W v)) (dA x)‖ ≤ C * nS S x ^ (-A)) := fun h => by
      by_cases ht : h ∈ t
      · obtain ⟨C, a, b⟩ := s2 h A ((hA₁ h ht).trans hA)
        exact ⟨C, a, fun _ => b⟩
      · exact ⟨0, le_rfl, fun e => (ht e).elim⟩
    choose C c0 cb using hC
    refine ⟨∑ h ∈ t, C h, Finset.sum_nonneg fun h _ => c0 h, fun x g hg => ?_⟩
    obtain ⟨h, ht, e'⟩ := tr (dA x) g hg
    rw [e']
    refine (cb h ht x).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun h _ => c0 h) ht) ?_)
    exact Real.rpow_nonneg (finprod_nonneg fun _ => norm_nonneg _) _
section arch
variable {𝕜 : Type} [RCLike 𝕜]
theorem d1_eq (x : 𝕜ˣ) : d1 (x : 𝕜) = SymplecticTransfer.dg ![x, 1] := by
  have hd : (!![(x : 𝕜), 0; 0, 1]).det ≠ 0 := by simp [Matrix.det_fin_two_of]
  have := Classical.epsilon_spec (p := fun g : GL (Fin 2) 𝕜 => g.val = !![(x : 𝕜), 0; 0, 1])
    ⟨((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)).unit, rfl⟩
  refine Units.ext (this.trans ?_)
  rw [SymplecticTransfer.diagonalGL_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem hG_one_le (g : GL (Fin 2) 𝕜) : 1 ≤ hG g := by
  have : 0 ≤ ∑ i, ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖) := by positivity
  simpa [hG] using this
theorem inv_aux {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (h : b ≤ e) :
    (a * (c * e))⁻¹ ≤ (a * b)⁻¹ * c⁻¹ := by
  have := inv_anti₀ hb h
  rw [mul_inv, mul_inv, mul_inv]
  calc a⁻¹ * (c⁻¹ * e⁻¹) = a⁻¹ * c⁻¹ * e⁻¹ := by ring
    _ ≤ a⁻¹ * c⁻¹ * b⁻¹ := by gcongr
    _ = a⁻¹ * b⁻¹ * c⁻¹ := by ring
theorem inv_rpow_mul_le {r A Aw : ℝ} {N : ℕ} (hr : 0 < r) (hAw : 0 ≤ Aw) (h : Aw ≤ A) :
    (r ^ Aw * (1 + r) ^ (N + ⌈A⌉₊))⁻¹ ≤ r ^ (-A) * (1 + r) ^ (-(N : ℝ)) := by
  have p0 : 0 < 1 + r := by linarith
  have h1 : r ^ (A - Aw) ≤ (1 + r) ^ (⌈A⌉₊ : ℝ) :=
    (Real.rpow_le_rpow hr.le (by linarith) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by have := Nat.le_ceil A; linarith))
  have e1 : r ^ A = r ^ Aw * r ^ (A - Aw) := by rw [← Real.rpow_add hr]; congr 1; ring
  have e2 : (1 + r) ^ (N + ⌈A⌉₊) = (1 + r) ^ (N : ℝ) * (1 + r) ^ (⌈A⌉₊ : ℝ) := by
    rw [pow_add, Real.rpow_natCast, Real.rpow_natCast]
  rw [Real.rpow_neg hr.le, Real.rpow_neg p0.le, e1, e2]
  exact inv_aux (by positivity) (by positivity) (by positivity) (by positivity) h1
variable {ω : 𝕜ˣ →* ℂˣ} {α : ℝ} {𝒲 : Set (GL (Fin 2) 𝕜 → ℂ)}
theorem arch_bd (h : LocW ω α 𝒲) {W} (hW : W ∈ 𝒲) : ∃ A₀ : ℝ, ∀ A, A₀ ≤ A → ∀ N : ℕ, ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧
    ∀ (x : 𝕜ˣ) g, ‖W (SymplecticTransfer.dg ![x, 1] * g)‖ ≤ C * hG g ^ B * (‖(x : 𝕜)‖ ^ (-A) * (1 + ‖(x : 𝕜)‖) ^ (-(N : ℝ))) := by
  obtain ⟨Aw, hb⟩ := h.bd W hW
  refine ⟨Aw, fun A hA N => ?_⟩
  obtain ⟨C, B, hc⟩ := hb (N + ⌈A⌉₊)
  have C0 : 0 ≤ C := by
    have := hc 1 1 one_ne_zero
    have p : 0 < hG (1 : GL (Fin 2) 𝕜) ^ B := pow_pos (by linarith [hG_one_le (1 : GL (Fin 2) 𝕜)]) _
    exact nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ _).trans this) p
  refine ⟨C, B, C0, fun x g => ?_⟩
  have r0 : 0 < ‖(x : 𝕜)‖ := norm_pos_iff.2 x.ne_zero
  have l := hc x g x.ne_zero
  rw [d1_eq, mul_assoc] at l
  have P : 0 < ‖(x : 𝕜)‖ ^ Aw * (1 + ‖(x : 𝕜)‖) ^ (N + ⌈A⌉₊) := by positivity
  have H : 0 ≤ C * hG g ^ B := mul_nonneg C0 (pow_nonneg (by linarith [hG_one_le g]) _)
  have := inv_rpow_mul_le (N := N) r0 (Nat.cast_nonneg Aw) hA
  rw [Real.rpow_natCast] at this
  calc ‖W (SymplecticTransfer.dg ![x, 1] * g)‖ ≤ C * hG g ^ B * (‖(x : 𝕜)‖ ^ Aw * (1 + ‖(x : 𝕜)‖) ^ (N + ⌈A⌉₊))⁻¹ := by
        rw [← div_eq_mul_inv]; exact (le_div_iff₀ P).2 l
    _ ≤ _ := mul_le_mul_of_nonneg_left this H
end arch
end BaseChangeAndInduction.LocalWhittakerBounds₃
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}
def dI (a : IdeleGroup₃ k) : G2 k := ((fun w => SymplecticTransfer.dg ![a.1.1 w, 1], fun w => SymplecticTransfer.dg ![a.1.2 w, 1]), dA a.2)
def mj (A : ℝ) (N : ℕ) (r : ℝ) : ℝ := r ^ (-A) * (1 + r) ^ (-(N : ℝ))
theorem mj_nonneg_of_nonneg (A : ℝ) (N : ℕ) {r : ℝ} (h : 0 ≤ r) : 0 ≤ mj A N r :=
  mul_nonneg (Real.rpow_nonneg h _) (Real.rpow_nonneg (by linarith) _)
theorem hI_one_le (g : G2 k) : 1 ≤ UnitaryConverseTheorem.hI g := by
  have a := norm_nonneg (fun i j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))
  have b := norm_nonneg (fun i j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g⁻¹).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))
  simp only [UnitaryConverseTheorem.hI, UnitaryConverseTheorem.nI]; linarith
theorem ent_le (g : G2 k) (i j : Fin 2) : ‖(((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k)‖ ≤ UnitaryConverseTheorem.nI g :=
  (norm_le_pi_norm (fun j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k)) j).trans
    (norm_le_pi_norm (fun i j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k)) i)
theorem ent_re (g : G2 k) (w) (i j : Fin 2) : ‖(g.1.1 w).val i j‖ ≤ UnitaryConverseTheorem.nI g :=
  ((norm_le_pi_norm (fun w => (g.1.1 w).val i j) w).trans (norm_fst_le (((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))).trans (ent_le g i j)
theorem ent_co (g : G2 k) (w) (i j : Fin 2) : ‖(g.1.2 w).val i j‖ ≤ UnitaryConverseTheorem.nI g :=
  ((norm_le_pi_norm (fun w => (g.1.2 w).val i j) w).trans (norm_snd_le (((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))).trans (ent_le g i j)
theorem hG_re (g : G2 k) (w) : hG (g.1.1 w) ≤ 4 * UnitaryConverseTheorem.hI g := by
  have a := fun i j => ent_re g w i j
  have b := fun i j => ent_re g⁻¹ w i j
  have c := hI_one_le g
  have e : (g⁻¹).1.1 w = (g.1.1 w)⁻¹ := rfl
  rw [e] at b
  have a' := norm_nonneg (fun i j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))
  have b' := norm_nonneg (fun i j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g⁻¹).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))
  simp only [hG, Fin.sum_univ_two, UnitaryConverseTheorem.hI]
  linarith [a 0 0, a 0 1, a 1 0, a 1 1, b 0 0, b 0 1, b 1 0, b 1 1]
theorem hG_co (g : G2 k) (w) : hG (g.1.2 w) ≤ 4 * UnitaryConverseTheorem.hI g := by
  have a := fun i j => ent_co g w i j
  have b := fun i j => ent_co g⁻¹ w i j
  have c := hI_one_le g
  have e : (g⁻¹).1.2 w = (g.1.2 w)⁻¹ := rfl
  rw [e] at b
  have a' := norm_nonneg (fun i j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))
  have b' := norm_nonneg (fun i j : Fin 2 => (((LocalHarmonicAnalysis.FlathNumberField.jG g⁻¹).val i j).1 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k))
  simp only [hG, Fin.sum_univ_two, UnitaryConverseTheorem.hI]
  linarith [a 0 0, a 0 1, a 1 0, a 1 1, b 0 0, b 0 1, b 1 0, b 1 1]
theorem prod_bd {ι : Type} [Fintype ι] {f C m h : ι → ℝ} {B : ι → ℕ} {H : ℝ} (f0 : ∀ i, 0 ≤ f i) (c0 : ∀ i, 0 ≤ C i)
    (m0 : ∀ i, 0 ≤ m i) (h0 : ∀ i, 0 ≤ h i) (hH : ∀ i, h i ≤ H) (hf : ∀ i, f i ≤ C i * h i ^ B i * m i) :
    ∏ i, f i ≤ (∏ i, C i) * H ^ (∑ i, B i) * ∏ i, m i := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => f0 i) fun i _ => (hf i).trans ?_
  have := pow_le_pow_left₀ (h0 i) (hH i) (B i)
  have := m0 i
  have := c0 i
  gcongr
theorem maj (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {Ω : Set (UnitaryConverseTheorem.GLFiniteAdeles k 2)}
    (hΩ : IsCompact Ω) : ∃ (A₀ : ℝ) (d : 𝓞 k), d ≠ 0 ∧
    (∀ x, ∀ g ∈ Ω, UnitaryConverseTheorem.productOutside W (dA x * g) ≠ 0 → ∀ v ∉ D.S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖ev v x.val‖ ≤ 1) ∧
    ∀ A, A₀ ≤ A → ∀ N : ℕ, ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ (a : IdeleGroup₃ k) (g : G2 k), g.2 ∈ Ω →
      ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (dI a * g)‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * (∏ w, mj A N ‖(a.1.1 w : ℝ)‖) * (∏ w, mj A N ‖(a.1.2 w : ℂ)‖) *
        nS D.S a.2 ^ (-A) := by
  choose AR hR using fun w => arch_bd (D.re w).1 (D.hWR w).1
  choose AC hC using fun w => arch_bd (D.co w).1 (D.hWC w).1
  obtain ⟨AF, d, d0, hs, hf⟩ := exists_bound_finite_whittaker_product D.φ hF hW hΩ
  have sR : 0 ≤ ∑ w, |AR w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sC : 0 ≤ ∑ w, |AC w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ w, |AR w|) + (∑ w, |AC w|) + |AF|, d, d0, hs, fun A hA N => ?_⟩
  have lR : ∀ w, AR w ≤ A := fun w => by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |AR w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
    have := abs_nonneg AF
    linarith
  have lC : ∀ w, AC w ≤ A := fun w => by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |AC w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
    have := abs_nonneg AF
    linarith
  have lF : AF ≤ A := by
    have := le_abs_self AF
    linarith
  choose CR BR cR bR using fun w => hR w A (lR w) N
  choose CC BC cC bC using fun w => hC w A (lC w) N
  obtain ⟨CF, cF, bF⟩ := hf A lF
  refine ⟨(∏ w, CR w) * (∏ w, CC w) * CF * 4 ^ ((∑ w, BR w) + ∑ w, BC w), (∑ w, BR w) + ∑ w, BC w,
    mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ => cR w) (Finset.prod_nonneg fun w _ => cC w)) cF)
      (by positivity), fun a g hg => ?_⟩
  have H0 := hI_one_le g
  have pR := prod_bd (f := fun w => ‖D.WR w (SymplecticTransfer.dg ![a.1.1 w, 1] * g.1.1 w)‖) (C := CR) (B := BR)
    (m := fun w => mj A N ‖(a.1.1 w : ℝ)‖) (h := fun w => hG (g.1.1 w)) (H := 4 * UnitaryConverseTheorem.hI g) (fun _ => norm_nonneg _) cR
    (fun _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)) (fun w => by linarith [hG_one_le (g.1.1 w)]) (hG_re g) fun w => bR w _ _
  have pC := prod_bd (f := fun w => ‖D.WC w (SymplecticTransfer.dg ![a.1.2 w, 1] * g.1.2 w)‖) (C := CC) (B := BC)
    (m := fun w => mj A N ‖(a.1.2 w : ℂ)‖) (h := fun w => hG (g.1.2 w)) (H := 4 * UnitaryConverseTheorem.hI g) (fun _ => norm_nonneg _) cC
    (fun _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)) (fun w => by linarith [hG_one_le (g.1.2 w)]) (hG_co g) fun w => bC w _ _
  have pF := bF a.2 g.2 hg
  have e : ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (dI a * g)‖ = (∏ w, ‖D.WR w (SymplecticTransfer.dg ![a.1.1 w, 1] * g.1.1 w)‖) *
      (∏ w, ‖D.WC w (SymplecticTransfer.dg ![a.1.2 w, 1] * g.1.2 w)‖) * ‖UnitaryConverseTheorem.productOutside W (dA a.2 * g.2)‖ := by
    simp only [GlobalWhittakerFunction, norm_mul, norm_prod]; rfl
  rw [e]
  have n0 : 0 ≤ nS D.S a.2 ^ (-A) := Real.rpow_nonneg (finprod_nonneg fun _ => norm_nonneg _) _
  have mR : 0 ≤ ∏ w, mj A N ‖(a.1.1 w : ℝ)‖ := Finset.prod_nonneg fun _ _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)
  have mC : 0 ≤ ∏ w, mj A N ‖(a.1.2 w : ℂ)‖ := Finset.prod_nonneg fun _ _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)
  have c1 : 0 ≤ ∏ w, CR w := Finset.prod_nonneg fun w _ => cR w
  have c2 : 0 ≤ ∏ w, CC w := Finset.prod_nonneg fun w _ => cC w
  have H1 : 0 ≤ 4 * UnitaryConverseTheorem.hI g := by linarith
  calc _ ≤ ((∏ w, CR w) * (4 * UnitaryConverseTheorem.hI g) ^ (∑ w, BR w) * ∏ w, mj A N ‖(a.1.1 w : ℝ)‖) *
        ((∏ w, CC w) * (4 * UnitaryConverseTheorem.hI g) ^ (∑ w, BC w) * ∏ w, mj A N ‖(a.1.2 w : ℂ)‖) * (CF * nS D.S a.2 ^ (-A)) := by
        gcongr
    _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
end BaseChangeAndInduction.LocalWhittakerBounds₃
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open NumberField.mixedEmbedding
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}
def Pw (x : k) : ℝ := (∏ w : RP k, (1 + ‖reE w x‖)) * ∏ w : CP k, (1 + ‖coE w x‖)
theorem one_le_prod' {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun i _ => h i
theorem single_le_prod'' {ι : Type} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) {i} (hi : i ∈ s) :
    f i ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f hi]
  exact le_mul_of_one_le_right (by linarith [h i]) (one_le_prod' _ h)
theorem one_le_Pw (x : k) : 1 ≤ Pw x := by
  have a : 1 ≤ ∏ w : RP k, (1 + ‖reE w x‖) := one_le_prod' _ fun w => by linarith [norm_nonneg (reE w x)]
  have b : 1 ≤ ∏ w : CP k, (1 + ‖coE w x‖) := one_le_prod' _ fun w => by linarith [norm_nonneg (coE w x)]
  exact one_le_mul_of_one_le_of_one_le a b
theorem mix_le (x : k) : ‖mixedEmbedding k x‖ ≤ Pw x := by
  have a : 1 ≤ ∏ w : RP k, (1 + ‖reE w x‖) := one_le_prod' _ fun w => by linarith [norm_nonneg (reE w x)]
  have b : 1 ≤ ∏ w : CP k, (1 + ‖coE w x‖) := one_le_prod' _ fun w => by linarith [norm_nonneg (coE w x)]
  have P0 : 0 ≤ Pw x := by linarith [one_le_Pw x]
  refine (Prod.norm_def _).le.trans (max_le ((pi_norm_le_iff_of_nonneg P0).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg P0).2 fun w => ?_))
  · have l := single_le_prod'' Finset.univ (f := fun w : RP k => 1 + ‖reE w x‖) (fun w => by linarith [norm_nonneg (reE w x)]) (Finset.mem_univ w)
    have : ‖(mixedEmbedding k x).1 w‖ = ‖reE w x‖ := rfl
    rw [this]
    calc ‖reE w x‖ ≤ (∏ w : RP k, (1 + ‖reE w x‖)) * 1 := by linarith
      _ ≤ Pw x := mul_le_mul_of_nonneg_left b (by linarith)
  · have l := single_le_prod'' Finset.univ (f := fun w : CP k => 1 + ‖coE w x‖) (fun w => by linarith [norm_nonneg (coE w x)]) (Finset.mem_univ w)
    have : ‖(mixedEmbedding k x).2 w‖ = ‖coE w x‖ := rfl
    rw [this]
    calc ‖coE w x‖ ≤ 1 * ∏ w : CP k, (1 + ‖coE w x‖) := by linarith
      _ ≤ Pw x := mul_le_mul_of_nonneg_right a (by linarith)
theorem summable_rpow_neg_of_finrank_lt {ι : Type} (d : 𝓞 k) (f : ι → k) (z : ι → 𝓞 k) (hz : ∀ i, (z i : k) = d * f i) (d0 : d ≠ 0) (f0 : ∀ i, f i ≠ 0)
    (inj : Function.Injective f) {M : ℝ} (hM : (Module.finrank ℚ k : ℝ) < M) : Summable fun i => Pw (f i) ^ (-M) := by
  have d0' : (d : k) ≠ 0 := by simpa using d0
  have zi : Function.Injective z := fun i j e => inj (mul_left_cancel₀ d0' ((hz i).symm.trans ((congrArg _ e).trans (hz j))))
  have M0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM.le
  have s0 : Summable fun a : 𝓞 k => ‖mixedEmbedding k (a : k)‖ ^ (-M) := by convert ClassFieldsTheory.Th.summable_norm_mixedEmbedding_rpow_neg₂ (K := k) hM
  have s := (s0.comp_injective zi).mul_left (‖mixedEmbedding k (d : k)‖ ^ M)
  refine .of_nonneg_of_le (fun i => Real.rpow_nonneg (by linarith [one_le_Pw (f i)]) _) (fun i => ?_) s
  have p0 : 0 < Pw (f i) := by linarith [one_le_Pw (f i)]
  have m0 : 0 < ‖mixedEmbedding k (d : k)‖ := norm_pos_iff.2 ((map_ne_zero _).2 d0')
  have z0 : 0 < ‖mixedEmbedding k (z i : k)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (by rw [hz]; exact mul_ne_zero d0' (f0 i)))
  have l : ‖mixedEmbedding k (z i : k)‖ ≤ ‖mixedEmbedding k (d : k)‖ * Pw (f i) := by
    rw [hz, map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (mix_le _) m0.le)
  have l2 := Real.rpow_le_rpow_of_nonpos z0 l (by linarith : -M ≤ 0)
  rw [Real.mul_rpow m0.le p0.le, Real.rpow_neg m0.le] at l2
  have m1 : 0 < ‖mixedEmbedding k (d : k)‖ ^ M := Real.rpow_pos_of_pos m0 _
  simp only [Function.comp]
  have e : Pw (f i) ^ (-M) = ‖mixedEmbedding k (d : k)‖ ^ M * ((‖mixedEmbedding k (d : k)‖ ^ M)⁻¹ * Pw (f i) ^ (-M)) := by
    rw [mul_inv_cancel_left₀ m1.ne']
  rw [e]
  exact mul_le_mul_of_nonneg_left l2 m1.le

theorem diagOne_eq_diagonal (a : kˣ) : dk1 (a : k) = SymplecticTransfer.dg ![a, 1] := by
  have hd : (!![(a : k), 0; 0, 1]).det ≠ 0 := by simp [Matrix.det_fin_two_of]
  have := Classical.epsilon_spec (p := fun g : GL (Fin 2) k => g.val = !![(a : k), 0; 0, 1])
    ⟨((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)).unit, rfl⟩
  refine Units.ext (this.trans ?_)
  rw [SymplecticTransfer.diagonalGL_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem rationalPoint_diagOne (a : kˣ) : rationalToAdelicGL₄ k (Fin 2) (dk1 (a : k)) = dI (principalIdele₂ k a) := by
  rw [diagOne_eq_diagonal]
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · show Matrix.GeneralLinearGroup.map (reE w) _ = _
    rw [SymplecticTransfer.map_diagonalGL₂]; congr 1; funext i; fin_cases i
    · rfl
    · exact map_one (Units.map (reE w).toMonoidHom)
  · show Matrix.GeneralLinearGroup.map (coE w) _ = _
    rw [SymplecticTransfer.map_diagonalGL₂]; congr 1; funext i; fin_cases i
    · rfl
    · exact map_one (Units.map (coE w).toMonoidHom)
  · show Matrix.GeneralLinearGroup.map (algebraMap k (FiniteAdeles₄ k)) _ = dA _
    rw [SymplecticTransfer.map_diagonalGL₂, dA]; congr 1; funext i; fin_cases i
    · rfl
    · exact map_one (Units.map (algebraMap k (FiniteAdeles₄ k)).toMonoidHom)
theorem ev_rat (v : AutomorphicTensorProduct.Pl k) (a : kˣ) : ev v (principalIdele₂ k a).2.val = AdelicSymplecticBasics.toV v (a : k) := rfl
theorem nS_ratI_eq_abF_of_mem_SU {a : kˣ} (h : a ∈ SU S) : nS S (principalIdele₂ k a).2 = AutomorphicRepresentationsGL.abF (principalIdele₂ k a).2 := by
  have hs : Function.mulSupport (fun v => ‖ev v (principalIdele₂ k a).2.val‖) ⊆ {v | v ∉ S} := fun v hv hS => hv (by
    show ‖ev v (principalIdele₂ k a).2.val‖ = 1
    rw [ev_rat]; exact h v hS)
  rw [nS, AutomorphicRepresentationsGL.abF, show (∏ᶠ v : SymplecticTransfer.Pf k S, ‖ev v.1 (principalIdele₂ k a).2.val‖) = ∏ᶠ v ∈ ({v | v ∉ S} : Set (AutomorphicTensorProduct.Pl k)), ‖ev v (principalIdele₂ k a).2.val‖ from
    finprod_set_coe_eq_finprod_mem (f := fun v => ‖ev v (principalIdele₂ k a).2.val‖) _,
    ← finprod_mem_inter_mulSupport, Set.inter_eq_right.2 hs, finprod_mem_mulSupport]
theorem T_le {a : kˣ} (h : a ∈ SU S) {A M : ℝ} {N : ℕ} (hA : 0 ≤ A) (hM : M + A ≤ N) (hM0 : 0 ≤ M) :
    (∏ w, mj A N ‖((principalIdele₂ k a).1.1 w : ℝ)‖) * (∏ w, mj A N ‖((principalIdele₂ k a).1.2 w : ℂ)‖) * nS S (principalIdele₂ k a).2 ^ (-A) ≤
      Pw (a : k) ^ (-M) := by
  have f := AutomorphicRepresentationsGL.ideleNorm_principal_eq_one a
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod, ← nS_ratI_eq_abF_of_mem_SU h] at f
  set rR : RP k → ℝ := fun w => ‖reE w (a : k)‖ with hrR
  set rC : CP k → ℝ := fun w => ‖coE w (a : k)‖ with hrC
  have pR : ∀ w, 0 < rR w := fun w => norm_pos_iff.2 (by simp)
  have pC : ∀ w, 0 < rC w := fun w => norm_pos_iff.2 (by simp)
  have e1 : nS S (principalIdele₂ k a).2 ^ (-A) = (∏ w, rR w ^ A) * ∏ w, (rC w ^ 2) ^ A := by
    have f' : ((∏ w, rR w) * ∏ w, rC w ^ 2) * nS S (principalIdele₂ k a).2 = 1 := f
    have P1 : 0 ≤ ∏ w, rR w := Finset.prod_nonneg fun w _ => (pR w).le
    have P2 : 0 ≤ ∏ w, rC w ^ 2 := Finset.prod_nonneg fun w _ => by positivity
    rw [eq_inv_of_mul_eq_one_right f', Real.inv_rpow (mul_nonneg P1 P2), Real.rpow_neg (mul_nonneg P1 P2), inv_inv,
      Real.mul_rpow P1 P2, ← Real.finsetProd_rpow _ _ (fun w _ => (pR w).le),
      ← Real.finsetProd_rpow _ _ (fun w _ => by positivity)]
  have eP : Pw (a : k) ^ (-M) = (∏ w, (1 + rR w) ^ (-M)) * ∏ w, (1 + rC w) ^ (-M) := by
    have P1 : 0 ≤ ∏ w, (1 + rR w) := Finset.prod_nonneg fun w _ => by linarith [pR w]
    have P2 : 0 ≤ ∏ w, (1 + rC w) := Finset.prod_nonneg fun w _ => by linarith [pC w]
    rw [Pw, Real.mul_rpow P1 P2, ← Real.finsetProd_rpow _ _ (fun w _ => by linarith [pR w]),
      ← Real.finsetProd_rpow _ _ (fun w _ => by linarith [pC w])]
  have lR : ∀ w, mj A N (rR w) * rR w ^ A ≤ (1 + rR w) ^ (-M) := fun w => by
    have p := pR w
    rw [mj, mul_right_comm, ← Real.rpow_add p, neg_add_cancel, Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have lC : ∀ w, mj A N (rC w) * (rC w ^ 2) ^ A ≤ (1 + rC w) ^ (-M) := fun w => by
    have p := pC w
    have e : (rC w ^ 2) ^ A = rC w ^ (2 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul p.le]; norm_num
    have p1 : 0 < 1 + rC w := by linarith
    rw [mj, e, mul_right_comm, ← Real.rpow_add p, show -A + 2 * A = A by ring]
    calc rC w ^ A * (1 + rC w) ^ (-(N : ℝ)) ≤ (1 + rC w) ^ A * (1 + rC w) ^ (-(N : ℝ)) := by
          gcongr; linarith
      _ = (1 + rC w) ^ (A + -(N : ℝ)) := (Real.rpow_add p1 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have eR : ∀ w, ‖((principalIdele₂ k a).1.1 w : ℝ)‖ = rR w := fun _ => rfl
  have eC : ∀ w, ‖((principalIdele₂ k a).1.2 w : ℂ)‖ = rC w := fun _ => rfl
  simp only [eR, eC]
  rw [e1, eP, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have n1 : ∀ w, 0 ≤ mj A N (rR w) * rR w ^ A := fun w => mul_nonneg (mj_nonneg_of_nonneg _ _ (pR w).le) (Real.rpow_nonneg (pR w).le _)
  have n2 : ∀ w, 0 ≤ mj A N (rC w) * (rC w ^ 2) ^ A := fun w => mul_nonneg (mj_nonneg_of_nonneg _ _ (pC w).le) (by positivity)
  exact mul_le_mul (Finset.prod_le_prod₀ (fun w _ => n1 w) fun w _ => lR w) (Finset.prod_le_prod₀ (fun w _ => n2 w) fun w _ => lC w)
    (Finset.prod_nonneg fun w _ => n2 w) (Finset.prod_nonneg fun w _ => Real.rpow_nonneg (by linarith [pR w]) _)
end BaseChangeAndInduction.LocalWhittakerBounds₃
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k]
theorem whittaker_bound_sUnits (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {Ω : Set (UnitaryConverseTheorem.GLFiniteAdeles k 2)}
    (hΩ : IsCompact Ω) : ∃ (t : SU D.S → ℝ) (C : ℝ) (B : ℕ), Summable t ∧ (∀ a, 0 ≤ t a) ∧ 0 ≤ C ∧
      ∀ (a : SU D.S) (g : G2 k), g.2 ∈ Ω →
        ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * t a := by
  obtain ⟨A₀, d, d0, hs, hm⟩ := maj D hF hW hΩ
  obtain ⟨A, hA₀, hA⟩ : ∃ A : ℝ, A₀ ≤ A ∧ 0 ≤ A := ⟨max A₀ 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, hMk⟩ : ∃ M : ℝ, M = (Module.finrank ℚ k : ℝ) + 1 := ⟨_, rfl⟩
  have hM : (Module.finrank ℚ k : ℝ) < M := by linarith
  have M0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM.le
  obtain ⟨C, B, c0, hb⟩ := hm A hA₀ ⌈M + A⌉₊
  let cond : SU D.S → Prop := fun a => ∀ v ∉ D.S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖AdelicSymplecticBasics.toV v ((a : kˣ) : k)‖ ≤ 1
  let t : SU D.S → ℝ := fun a => if cond a then Pw ((a : kˣ) : k) ^ (-M) else 0
  have t0 : ∀ a, 0 ≤ t a := fun a => by
    simp only [t]; split_ifs
    · exact Real.rpow_nonneg (by linarith [one_le_Pw ((a : kˣ) : k)]) _
    · exact le_rfl
  refine ⟨t, C, B, ?_, t0, c0, fun a g hg => ?_⟩
  · have int : ∀ a : {a // cond a}, ∃ z : 𝓞 k, (z : k) = d * ((a.1 : kˣ) : k) := fun a => by
      refine LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of fun v => ?_
      by_cases hv : v ∈ D.S
      · rw [map_mul, norm_mul, show ‖AdelicSymplecticBasics.toV v ((a.1 : kˣ) : k)‖ = 1 from a.1.2 v hv, mul_one]
        exact SymplecticTransfer.norm_toCompletion_integer_le_one d
      · rw [map_mul, norm_mul]; exact a.2 v hv
    choose z hz using int
    have s := summable_rpow_neg_of_finrank_lt d (fun a : {a // cond a} => ((a.1 : kˣ) : k)) z hz d0 (fun a => Units.ne_zero _)
      (fun a b e => Subtype.ext (Subtype.ext (Units.ext e))) hM
    rw [← (Subtype.val_injective (p := cond)).summable_iff (f := t) fun x hx => by
      have : ¬ cond x := fun c => hx ⟨⟨x, c⟩, rfl⟩
      simp only [t, if_neg this]]
    refine s.congr fun a => ?_
    simp only [Function.comp, t, if_pos a.2]
  · rw [rationalPoint_diagOne]
    by_cases e : GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (dI (principalIdele₂ k (a : kˣ)) * g) = 0
    · rw [e, norm_zero]
      exact mul_nonneg (mul_nonneg c0 (pow_nonneg (by linarith [hI_one_le g]) _)) (t0 a)
    have hx : UnitaryConverseTheorem.productOutside W (dA (principalIdele₂ k (a : kˣ)).2 * g.2) ≠ 0 := right_ne_zero_of_mul e
    have c : cond a := fun v hv => hs _ _ hg hx v hv
    have ht : t a = Pw ((a : kˣ) : k) ^ (-M) := if_pos c
    rw [ht]
    have l := hb (principalIdele₂ k (a : kˣ)) g hg
    have T := T_le (S := D.S) (A := A) (M := M) (N := ⌈M + A⌉₊) a.2 hA (Nat.le_ceil _) M0
    have p : 0 ≤ C * UnitaryConverseTheorem.hI g ^ B := mul_nonneg c0 (pow_nonneg (by linarith [hI_one_le g]) _)
    refine l.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left T p))
    ring
theorem continuous_globalWhittaker₂ (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) : Continuous (GlobalWhittakerFunction D ξ) := by
  refine ((continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun w _ => ?_)).mul ?_
  · exact ((D.re w).1.cont _ (D.hWR w).1).comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
  · exact ((D.co w).1.cont _ (D.hWC w).1).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
  · exact (UnitaryConverseTheorem.fsmooth_Pif hF hξ).isLocallyConstant.continuous.comp continuous_snd
theorem continuous_archNorm₂ : Continuous (UnitaryConverseTheorem.nI : G2 k → ℝ) :=
  continuous_norm.comp (continuous_pi fun i => continuous_pi fun j =>
    continuous_fst.comp ((SymplecticTransfer.gl_entry_cont i j).comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous))
theorem hI_cont : Continuous (UnitaryConverseTheorem.hI : G2 k → ℝ) :=
  (continuous_const.add continuous_archNorm₂).add (continuous_archNorm₂.comp continuous_inv)
theorem archNorm_congr {a b : G2 k} (h : a.1 = b.1) : UnitaryConverseTheorem.nI a = UnitaryConverseTheorem.nI b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain rfl : a1 = b1 := h
  rfl
theorem hI_congr {a b : G2 k} (h : a.1 = b.1) : UnitaryConverseTheorem.hI a = UnitaryConverseTheorem.hI b := by
  rw [UnitaryConverseTheorem.hI, UnitaryConverseTheorem.hI, archNorm_congr h, archNorm_congr (a := a⁻¹) (b := b⁻¹) (by show a.1⁻¹ = b.1⁻¹; rw [h])]
theorem cont_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    Continuous (U D (UnitaryConverseTheorem.productOutside W)) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := whittaker_bound_sUnits D hF hW (isCompact_singleton (x := g₀.2))
  have hs : SymplecticTransfer.FSmooth (UnitaryConverseTheorem.productOutside W) := UnitaryConverseTheorem.fsmooth_Pif hF hW.mem
  let O : Set (G2 k) := {g | SymplecticTransfer.rt (g₀.2⁻¹ * g.2) (UnitaryConverseTheorem.productOutside W) = UnitaryConverseTheorem.productOutside W} ∩ {g | UnitaryConverseTheorem.hI g < UnitaryConverseTheorem.hI g₀ + 1}
  have oO : IsOpen O := (hs.preimage (continuous_const.mul continuous_snd)).inter (isOpen_lt hI_cont continuous_const)
  have mO : g₀ ∈ O := ⟨by simp, by simp⟩
  have bd : ∀ (a : SU D.S) g, g ∈ O →
      ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ ≤ C * (UnitaryConverseTheorem.hI g₀ + 1) ^ B * t a := fun a g hg => by
    have e : GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g) =
        GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * (g.1, g₀.2)) := by
      have := congrFun hg.1 ((rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k))).2 * g₀.2)
      rw [SymplecticTransfer.rightTranslate_apply₂, mul_assoc, mul_inv_cancel_left] at this
      simp only [GlobalWhittakerFunction]
      congr 1
    have h1 : UnitaryConverseTheorem.hI ((g.1, g₀.2) : G2 k) = UnitaryConverseTheorem.hI g := hI_congr rfl
    rw [e]
    refine (hb a (g.1, g₀.2) rfl).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0) (t0 a))
    rw [h1]
    exact pow_le_pow_left₀ (by linarith [hI_one_le g]) hg.2.le _
  have co : ContinuousOn (U D (UnitaryConverseTheorem.productOutside W)) O := continuousOn_tsum
    (fun a => ((continuous_globalWhittaker₂ D hF hW.mem).comp (continuous_const.mul continuous_id)).continuousOn)
    (ts.mul_left _) bd
  exact co.continuousAt (oO.mem_nhds mO)
theorem moderateGrowth_whittakerSeries_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D (UnitaryConverseTheorem.productOutside W)) := by
  intro Ω hΩ
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := whittaker_bound_sUnits D hF hW hΩ
  refine ⟨C * ∑' a, t a, B, fun g hg => ?_⟩
  have l := tsum_of_norm_bounded (ts.mul_left (C * UnitaryConverseTheorem.hI g ^ B)).hasSum fun a => hb a g hg
  rw [tsum_mul_left] at l
  rw [Real.rpow_natCast]
  calc ‖U D (UnitaryConverseTheorem.productOutside W) g‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * ∑' a, t a := l
    _ = C * (∑' a, t a) * UnitaryConverseTheorem.hI g ^ B := by ring
theorem sum_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (g : G2 k) :
    Summable fun a : SU D.S => ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ := by
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := whittaker_bound_sUnits D hF hW (isCompact_singleton (x := g.2))
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hb a g rfl) (ts.mul_left _)
end BaseChangeAndInduction.LocalWhittakerBounds₃
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k]
theorem globalWhittaker_add (D : Dat k) (x y : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g) : GlobalWhittakerFunction D (x + y) g = GlobalWhittakerFunction D x g + GlobalWhittakerFunction D y g := by
  simp [GlobalWhittakerFunction, mul_add]
theorem globalWhittaker_smul (D : Dat k) (c : ℂ) (x : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g) : GlobalWhittakerFunction D (c • x) g = c * GlobalWhittakerFunction D x g := by
  simp [GlobalWhittakerFunction]; ring
theorem globalWhittaker_zero (D : Dat k) (g) : GlobalWhittakerFunction D 0 g = 0 := by simp [GlobalWhittakerFunction]
theorem moderateGrowth_add {f f' : G2 k → ℂ} (h : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth f) (h' : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth f') : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth fun a => f a + f' a := by
  intro Ω hΩ
  obtain ⟨C, A, b⟩ := h Ω hΩ
  obtain ⟨C', A', b'⟩ := h' Ω hΩ
  refine ⟨|C| + |C'|, max A A', fun a ha => ?_⟩
  have h1 := hI_one_le a
  have e1 : UnitaryConverseTheorem.hI a ^ A ≤ UnitaryConverseTheorem.hI a ^ max A A' := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
  have e2 : UnitaryConverseTheorem.hI a ^ A' ≤ UnitaryConverseTheorem.hI a ^ max A A' := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)
  have p : 0 ≤ UnitaryConverseTheorem.hI a ^ A := Real.rpow_nonneg (by linarith) _
  have p' : 0 ≤ UnitaryConverseTheorem.hI a ^ A' := Real.rpow_nonneg (by linarith) _
  calc ‖f a + f' a‖ ≤ C * UnitaryConverseTheorem.hI a ^ A + C' * UnitaryConverseTheorem.hI a ^ A' := (norm_add_le _ _).trans (add_le_add (b a ha) (b' a ha))
    _ ≤ |C| * UnitaryConverseTheorem.hI a ^ A + |C'| * UnitaryConverseTheorem.hI a ^ A' := by
        gcongr <;> exact le_abs_self _
    _ ≤ |C| * UnitaryConverseTheorem.hI a ^ max A A' + |C'| * UnitaryConverseTheorem.hI a ^ max A A' := by gcongr
    _ = _ := by ring
theorem moderateGrowth_smul (c : ℂ) {f : G2 k → ℂ} (h : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth f) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth fun a => c * f a := by
  intro Ω hΩ
  obtain ⟨C, A, b⟩ := h Ω hΩ
  refine ⟨‖c‖ * C, A, fun a ha => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (b a ha) (norm_nonneg _)
theorem conv_of (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) :
    (∀ g, Summable fun a : SU D.S => ‖GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧
      Continuous (U D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ) := by
  refine UnitaryConverseTheorem.Pif_ind (p := fun ξ => (∀ g, Summable fun a : SU D.S => ‖GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧
      Continuous (U D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ)) (fun W hW => ⟨sum_pure D hF hW, cont_pure D hF hW, moderateGrowth_whittakerSeries_pure D hF hW⟩)
    ?_ ?_ ?_ hξ
  · have e : U D 0 = 0 := funext fun g => by simp [U, globalWhittaker_zero]
    refine ⟨fun g => by simp [globalWhittaker_zero, summable_zero], by rw [e]; exact continuous_zero, ?_⟩
    rw [e]
    exact fun Ω _ => ⟨0, 0, fun a _ => by simp⟩
  · rintro x - y - ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have e : U D (x + y) = fun g => U D x g + U D y g := funext fun g => by
      simp only [U, globalWhittaker_add]
      exact (a1 g).of_norm.tsum_add (b1 g).of_norm
    refine ⟨fun g => ?_, by rw [e]; exact a2.add b2, by rw [e]; exact moderateGrowth_add a3 b3⟩
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) ((a1 g).add (b1 g))
    rw [globalWhittaker_add]; exact norm_add_le _ _
  · rintro c x - ⟨a1, a2, a3⟩
    have e : U D (c • x) = fun g => c * U D x g := funext fun g => by
      simp only [U, globalWhittaker_smul]
      exact tsum_mul_left
    refine ⟨fun g => ?_, by rw [e]; exact continuous_const.mul a2, by rw [e]; exact moderateGrowth_smul c a3⟩
    simpa only [globalWhittaker_smul, norm_mul] using (a1 g).mul_left ‖c‖
end BaseChangeAndInduction.LocalWhittakerBounds₃
namespace BaseChangeAndInduction.Cp
theorem whittakerSeriesConverges_of_localFamily (hF : WhittakerSpanIsLocalFamily) : WhittakerSeriesConverges := fun k _ D _ hξ => LocalWhittakerBounds₃.conv_of D (hF k D) hξ
end BaseChangeAndInduction.Cp
end
end
section
end
