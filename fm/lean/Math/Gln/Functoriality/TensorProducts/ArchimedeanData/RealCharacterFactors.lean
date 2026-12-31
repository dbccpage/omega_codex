import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.GammaBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
open Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.RealLocalData
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory.GodementSections

theorem inv_sign_pow (x : ℝ) (n : ℕ) : ((((SignType.sign x : ℝ) : ℂ) ^ n)⁻¹) = ((SignType.sign x : ℝ) : ℂ) ^ n := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sign_neg h, ← inv_pow]
  · rcases n with _ | n <;> simp
  · simp [sign_pos h]

theorem inv_realCharacter (n : ℕ) (u : ℂ) (x : ℝ) : (chR n u x)⁻¹ = chR n (-u) x := by
  rw [chR, chR, mul_inv, inv_sign_pow, Complex.cpow_neg]

theorem iR_ne_zero_of_im_ne_zero (n : ℕ) (s : ℂ) (h : s.im ≠ 0) : RankinSelbergTheory.iR n s ≠ 0 := inv_ne_zero fun z => by
  obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
  apply h
  have := congrArg Complex.im hm
  simpa using this

variable {C : CF ℝ} (e : ℕ ≃+ C.I)

def LFr (hch : ∀ i u x, C.ch (e i) u x = chR i u x) (hg : ∀ i s, C.gam (e i) s = BaseChangeAndInduction.gR i 0 s) : LF C where
  ng := id
  iL i s := RankinSelbergTheory.iR (e.symm i) s
  ng_involutive _ := rfl
  inv i u := by
    funext x
    obtain ⟨n, rfl⟩ := e.surjective i
    show (C.ch (e n) u x)⁻¹ = C.ch (e n) (-u) x
    rw [hch, hch, inv_realCharacter]
  ent i := (UnitaryWhittaker.GammaStripBound.gd_iR_one_sub _).dA
  nz i s h := (UnitaryWhittaker.GammaStripBound.gd_iR_one_sub _).nA s h
  nzi i s h := iR_ne_zero_of_im_ne_zero _ s h
  gr i R := by
    obtain ⟨B, -, hB⟩ := (UnitaryWhittaker.GammaStripBound.gd_iR_one_sub (e.symm i)).up (-R) R
    exact ⟨B, fun s hs => (hB s (abs_le.1 hs).1 (abs_le.1 hs).2).1⟩
  gam i j := by
    obtain ⟨n, hn⟩ := e.surjective (i + j)
    refine ⟨Complex.I ^ (n % 2), pow_ne_zero _ Complex.I_ne_zero, fun s h0 h1 => ?_⟩
    show C.gam (i + j) s * RankinSelbergTheory.iR (e.symm (i + j)) (1 - s) = _ * RankinSelbergTheory.iR (e.symm (i + j)) s
    rw [← hn, hg, e.symm_apply_apply]
    have ne : RankinSelbergTheory.iR n (1 - s) ≠ 0 := (UnitaryWhittaker.GammaStripBound.gd_iR_one_sub n).nA _ (by simp; linarith)
    simp only [BaseChangeAndInduction.gR, add_zero, sub_zero]
    field_simp

open SymmetricPowerDeduction in
theorem invRealLFactor_ne_zero (r : RI) {w : ℂ} (h : 0 < w.re) : RI.RealWeilLFactorInv r w ≠ 0 := by
  rcases r with ⟨ε, t⟩ | ⟨k, t⟩
  · show (Complex.Gammaℝ (w + t * I + ε.toNat))⁻¹ ≠ 0
    refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    have : (w + (t : ℂ) * I + (ε.toNat : ℂ)).re = w.re + ε.toNat := by simp
    rw [this]; positivity
  · show (Complex.Gammaℂ (w + t * I + ((k : ℕ) : ℂ) / 2))⁻¹ ≠ 0
    refine inv_ne_zero ?_
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    have : (w + (t : ℂ) * I + ((k : ℕ) : ℂ) / 2).re = w.re + (k : ℕ) / 2 := by simp
    refine mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_) (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    · rw [this]; positivity
    · rw [Complex.add_re, this]; simp; positivity

theorem invRealL_singleton_ne_zero (a b : SymmetricPowerDeduction.RI × ℝ) (s : ℂ) (h : 0 < s.re + a.2 + b.2) : CyclicBaseChange.C.iLR {a} {b} s ≠ 0 := by
  rw [CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_eq_realParameterTensor]
  simp only [CyclicBaseChange.C.ArchimedeanLFactorLemmas.RealInverseLFactorProduct, CyclicBaseChange.C.ArchimedeanLFactorLemmas.RealParameterTensor, Multiset.singleton_bind]
  refine Multiset.prod_ne_zero fun hm => ?_
  obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 hm
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hc
  exact invRealLFactor_ne_zero r (by simp; linarith) e

def Gd (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∀ s, analyticOrderAt f s ≠ ⊤

theorem analyticNonzero_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {y : ℂ} (hy : f y ≠ 0) : Gd f :=
  ⟨hf, fun s => AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ) (fun z _ => hf.analyticAt z) isPreconnected_univ
    (Set.mem_univ y) (Set.mem_univ s) (by rw [(hf.analyticAt y).analyticOrderAt_eq_zero.2 hy]; exact ENat.zero_ne_top)⟩

theorem Gd.mul {f g : ℂ → ℂ} (a : Gd f) (b : Gd g) : Gd fun s => f s * g s :=
  ⟨a.1.mul b.1, fun s => by
    rw [show (fun s => f s * g s) = f * g from rfl, analyticOrderAt_mul (a.1.analyticAt s) (b.1.analyticAt s)]
    exact WithTop.add_ne_top.2 ⟨a.2 s, b.2 s⟩⟩

theorem Gd.one : Gd fun _ => 1 := analyticNonzero_of_ne_zero (differentiable_const _) (y := 0) one_ne_zero

theorem Gd.mprod {α : Type} (M : Multiset α) (F : α → ℂ → ℂ) (h : ∀ a ∈ M, Gd (F a)) : Gd fun s => (M.map fun a => F a s).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using Gd.one
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem Gd.ne {f : ℂ → ℂ} (a : Gd f) : f ≠ 0 := fun h => a.2 0 (by rw [h]; exact analyticOrderAt_eq_top.2 (Filter.Eventually.of_forall fun _ => rfl))

theorem ord_refl (f : ℂ → ℂ) (s : ℂ) : analyticOrderAt (fun s => f (1 - s)) s = analyticOrderAt f (1 - s) :=
  analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun s => 1 - s) (z₀ := s) (by fun_prop) (by simp)

theorem Gd.refl {f : ℂ → ℂ} (a : Gd f) : Gd fun s => f (1 - s) :=
  ⟨a.1.comp (by fun_prop), fun s => by rw [ord_refl]; exact a.2 _⟩

theorem ord_eq {A B P Q : ℂ → ℂ} (gA : Gd A) (gB : Gd B) (gP : Gd P) (gQ : Gd Q) {K : ℂ} (hK : K ≠ 0)
    (h : BaseChangeAndInduction.MeromorphicEq (fun s => A s / B s) fun s => K * (P s / Q s)) (s : ℂ) :
    analyticOrderAt Q s + analyticOrderAt A s = analyticOrderAt P s + analyticOrderAt B s := by
  have o := h.order s
  have mA := (gA.1.analyticAt s)
  have mB := (gB.1.analyticAt s)
  have mP := (gP.1.analyticAt s)
  have mQ := (gQ.1.analyticAt s)
  change meromorphicOrderAt (A / B) s = meromorphicOrderAt ((fun _ => K) * (P / Q)) s at o
  rw [meromorphicOrderAt_div mA.meromorphicAt mB.meromorphicAt,
    meromorphicOrderAt_mul analyticAt_const.meromorphicAt (mP.meromorphicAt.div mQ.meromorphicAt),
    meromorphicOrderAt_div mP.meromorphicAt mQ.meromorphicAt, meromorphicOrderAt_const, if_neg hK,
    mA.meromorphicOrderAt_eq, mB.meromorphicOrderAt_eq, mP.meromorphicOrderAt_eq, mQ.meromorphicOrderAt_eq] at o
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (gA.2 s)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (gB.2 s)
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.1 (gP.2 s)
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.1 (gQ.2 s)
  rw [← ha, ← hb, ← hp, ← hq] at o ⊢
  simp only [ENat.map_natCast] at o
  have o' : ((a : ℤ) - b : ℤ) = 0 + ((p : ℤ) - q) := by exact_mod_cast o
  have : q + a = p + b := by omega
  exact_mod_cast this
end FontaineMazurTheory.Z.RealLocalData
