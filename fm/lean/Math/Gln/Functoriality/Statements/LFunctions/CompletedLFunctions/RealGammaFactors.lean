import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ParameterAlgebra
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RealGammaFactors
open AutomorphicRepresentationsGL (restrictRealParameterToComplex RP CP Cusp)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄)
open AdmissibleField.In (atEm tenC cjC)
open CharactersWithLocalConditions (Fld)
open ArchimedeanWeilGroup.ParameterAlgebra (res_add res_zero resRC_tenR conj_tensorComplexParameter₂)
theorem gam_add (X Y : Multiset ℂ) (s : ℂ) : gam (X + Y) s = gam X s * gam Y s := by
  simp [gam, Multiset.map_add, Multiset.prod_add]
theorem gam_zero (s : ℂ) : gam 0 s = 1 := by simp [gam]
theorem gam_bind {α : Type} (φ : Multiset α) (f : α → Multiset ℂ) (s : ℂ) :
    gam (φ.bind f) s = (φ.map fun a => gam (f a) s).prod := by
  induction φ using Multiset.induction_on with
  | empty => simp [gam_zero]
  | cons a φ ih => simp [gam_add, ih]
theorem gam_sum {ι : Type} (S : Finset ι) (f : ι → Multiset ℂ) (s : ℂ) :
    gam (∑ i ∈ S, f i) s = ∏ i ∈ S, gam (f i) s := by
  induction S using Finset.induction_on with
  | empty => simp [gam_zero]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, gam_add, ih]
theorem inv_gammaComplex_eq_mul_inv_gammaReal (u : ℂ) : (Gammaℂ u)⁻¹ = (Gammaℝ u)⁻¹ * (Gammaℝ (u + 1))⁻¹ := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
theorem gam_two (u s : ℂ) : gam {u, u + 1} s = (Gammaℂ (s + u))⁻¹ := by
  rw [inv_gammaComplex_eq_mul_inv_gammaReal, add_assoc]
  simp [gam]
theorem gam_diff (X : Multiset ℂ) : Differentiable ℂ (gam X) := by
  induction X using Multiset.induction_on with
  | empty =>
    have e : gam 0 = fun _ => (1 : ℂ) := funext gam_zero
    rw [e]
    exact differentiable_const _
  | cons u X ih =>
    have e : gam (u ::ₘ X) = fun s => (Gammaℝ (s + u))⁻¹ * gam X s := funext fun s => by simp [gam]
    rw [e]
    exact (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const u)).mul ih
theorem gam_eq_zero {X : Multiset ℂ} {z : ℂ} (h : gam X z = 0) : ∃ u ∈ X, z.re ≤ -u.re := by
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 e)
  refine ⟨y, hy, ?_⟩
  have := congrArg Complex.re hn
  simp at this
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith
theorem gam_ne (X : Multiset ℂ) : gam X ≠ 0 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ u ∈ X, -B < u.re := by
    induction X using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons u X ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (-u.re + 1), fun y hy => ?_⟩
      rcases Multiset.mem_cons.1 hy with rfl | hy
      · have := le_max_right B (-y.re + 1)
        linarith
      · have := le_max_left B (-u.re + 1)
        have := hB y hy
        linarith
  intro h
  obtain ⟨u, hu, hz⟩ := gam_eq_zero (congrFun h (B : ℂ))
  have := hB u hu
  simp at hz
  linarith
def xC (a : ℤ × ℂ) : Multiset ℂ := {a.2 + (a.1.natAbs : ℂ) / 2, a.2 + (a.1.natAbs : ℂ) / 2 + 1}
def xR : SymmetricPowerDeduction.RI × ℝ → Multiset ℂ
  | (.inl c, x) => {(x : ℂ) + c.2 * I + (c.1.toNat : ℂ)}
  | (.inr c, x) => {(x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, (x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2 + 1}
theorem re_le_re_of_mem_xC (a : ℤ × ℂ) {u : ℂ} (h : u ∈ xC a) : a.2.re ≤ u.re := by
  have n0 : (0 : ℝ) ≤ |(a.1 : ℝ)| := abs_nonneg _
  simp only [xC, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  rcases h with rfl | rfl <;> simp <;> linarith
theorem le_re_of_mem_xR (a : SymmetricPowerDeduction.RI × ℝ) {u : ℂ} (h : u ∈ xR a) : a.2 ≤ u.re := by
  obtain ⟨c | c, x⟩ := a
  · have n0 : (0 : ℝ) ≤ (c.1.toNat : ℝ) := Nat.cast_nonneg _
    simp only [xR, Multiset.mem_singleton] at h
    subst h
    simp
  · have n0 : (0 : ℝ) ≤ ((c.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [xR, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp <;> linarith
theorem exists_mem_xC (a : ℤ × ℂ) : ∃ u, u ∈ xC a := ⟨a.2 + (a.1.natAbs : ℂ) / 2, by simp [xC]⟩
theorem exists_mem_xR (a : SymmetricPowerDeduction.RI × ℝ) : ∃ u, u ∈ xR a := by
  obtain ⟨c | c, x⟩ := a
  · exact ⟨_, Multiset.mem_singleton_self _⟩
  · exact ⟨(x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, by simp [xR]⟩
theorem LR_eq (φ : RealParameter₃) (s : ℂ) : LR φ s = gam (φ.bind xR) s := by
  rw [gam_bind]
  show (Multiset.map (fun a : SymmetricPowerDeduction.RI × ℝ => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + (a.2 : ℂ))) φ).prod = _
  congr 1
  refine Multiset.map_congr rfl ?_
  rintro ⟨c | c, x⟩ -
  · show SymmetricPowerDeduction.RI.RealWeilLFactorInv (.inl c) (s + x) = gam {(x : ℂ) + c.2 * I + (c.1.toNat : ℂ)} s
    simp only [SymmetricPowerDeduction.RI.RealWeilLFactorInv, gam, Multiset.map_singleton, Multiset.prod_singleton]
    congr 2
    ring
  · show SymmetricPowerDeduction.RI.RealWeilLFactorInv (.inr c) (s + x) = gam {(x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, (x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2 + 1} s
    rw [gam_two]
    simp only [SymmetricPowerDeduction.RI.RealWeilLFactorInv]
    congr 2
    ring
theorem complexLFactor_eq_gammaProduct (φ : ComplexParameter₄) (s : ℂ) : LC φ s = gam (φ.bind xC) s := by
  rw [gam_bind, LC]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [xC, gam_two, RankinSelbergTheory.iC]
  congr 2
  ring
section
variable {k : Fld} [NumberField k]
def placeGammaShifts (φ : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) : Multiset ℂ :=
  if h : w.IsReal then (φ.re ⟨w, h⟩).bind xR
  else (φ.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).bind xC
def xI (φ : TotallyRealAndCMFunctoriality.Fam k) : Multiset ℂ := ∑ w, placeGammaShifts φ w
theorem LI_eq_gam_xI (φ : TotallyRealAndCMFunctoriality.Fam k) (s : ℂ) : LI φ s = gam (xI φ) s := by
  rw [xI, gam_sum, LI]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [InfinitePlaceLFactor, placeGammaShifts]
  split
  · exact LR_eq _ _
  · exact complexLFactor_eq_gammaProduct _ _
theorem mem_xI {φ : TotallyRealAndCMFunctoriality.Fam k} {w : InfinitePlace k} {u : ℂ} (h : u ∈ placeGammaShifts φ w) : u ∈ xI φ :=
  Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, h⟩
theorem at_re (φ : TotallyRealAndCMFunctoriality.Fam k) (w : RP k) : atEm φ w.1.embedding = restrictRealParameterToComplex (φ.re w) := by
  have e := InfinitePlace.mk_embedding w.1
  rw [atEm, dif_pos (by rw [e]; exact w.2)]
  congr 2
  exact Subtype.ext e
theorem at_co (φ : TotallyRealAndCMFunctoriality.Fam k) (w : CP k) : atEm φ w.1.embedding = φ.co w := by
  have e := InfinitePlace.mk_embedding w.1
  have c : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [e]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  rw [atEm, dif_neg c, if_pos (by rw [e])]
  congr 1
  exact Subtype.ext e
theorem res_mem {φ : RealParameter₃} {p : ℤ × ℂ} (h : p ∈ restrictRealParameterToComplex φ) : ∃ a ∈ φ, p.2.re = a.2 := by
  obtain ⟨⟨c | c, x⟩, ha, hp⟩ := Multiset.mem_bind.1 h
  · refine ⟨_, ha, ?_⟩
    simp only [Multiset.mem_singleton] at hp
    subst hp
    simp
  · refine ⟨_, ha, ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
theorem mem_res {φ : RealParameter₃} {a : SymmetricPowerDeduction.RI × ℝ} (h : a ∈ φ) : ∃ p ∈ restrictRealParameterToComplex φ, p.2.re = a.2 := by
  obtain ⟨c | c, x⟩ := a
  · exact ⟨(0, (x : ℂ) + c.2 * I), Multiset.mem_bind.2 ⟨_, h, Multiset.mem_singleton_self _⟩, by simp⟩
  · exact ⟨(((c.1 : ℕ) : ℤ), (x : ℂ) + c.2 * I), Multiset.mem_bind.2 ⟨_, h, Multiset.mem_cons_self _ _⟩, by simp⟩
theorem at_all (P : ℝ → Prop) (φ : TotallyRealAndCMFunctoriality.Fam k) : (∀ t, ∀ p ∈ atEm φ t, P p.2.re) ↔
    (∀ w, ∀ a ∈ φ.re w, P a.2) ∧ ∀ w, ∀ a ∈ φ.co w, P a.2.re := by
  constructor
  · refine fun H => ⟨fun w a ha => ?_, fun w a ha => ?_⟩
    · obtain ⟨p, hp, e⟩ := mem_res ha
      rw [← e]
      exact H w.1.embedding p (by rw [at_re]; exact hp)
    · exact H w.1.embedding a (by rw [at_co]; exact ha)
  · rintro ⟨H, H'⟩ t p hp
    rw [atEm] at hp
    split at hp
    · obtain ⟨a, ha, e⟩ := res_mem hp
      rw [e]
      exact H _ a ha
    · split at hp
      · exact H' _ p hp
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
        exact H' _ a ha
theorem exp_iff (φ : TotallyRealAndCMFunctoriality.Fam k) (b : ℝ) : HasBoundedInfiniteExponents φ b ↔
    (∀ w, ∀ a ∈ φ.re w, |a.2| < b) ∧ ∀ w, ∀ a ∈ φ.co w, |a.2.re| < b :=
  at_all (fun x => |x| < b) φ
theorem isTemperedAtEmbedding_of_exponents_eq_zero (φ : TotallyRealAndCMFunctoriality.Fam k) (hr : ∀ w, ∀ a ∈ φ.re w, a.2 = 0) (hc : ∀ w, ∀ a ∈ φ.co w, a.2.re = 0) (t : k →+* ℂ) :
    IsTemperedAtEmbedding φ t := (at_all (fun x => x = 0) φ).2 ⟨hr, hc⟩ t
theorem exp_dual {φ : TotallyRealAndCMFunctoriality.Fam k} {b : ℝ} (h : HasBoundedInfiniteExponents φ b) : HasBoundedInfiniteExponents (dualF φ) b := by
  obtain ⟨h1, h2⟩ := (exp_iff φ b).1 h
  refine (exp_iff _ b).2 ⟨fun w a ha => ?_, fun w a ha => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
    simpa using h1 w y hy
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
    simpa using h2 w y hy
theorem atEm_tenF (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (tenF φ ψ) t = tenC (atEm φ t) (atEm ψ t) := by
  simp only [atEm]
  split
  · exact resRC_tenR _ _
  · split
    · rfl
    · exact conj_tensorComplexParameter₂ _ _
theorem exists_re_eq_add_of_mem_complexTensor {A B : ComplexParameter₄} {p : ℤ × ℂ} (h : p ∈ tenC A B) : ∃ a ∈ A, ∃ c ∈ B, p.2.re = a.2.re + c.2.re := by
  obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 h
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
  exact ⟨a, ha, c, hc, by simp⟩
theorem res_sum {ι : Type} (S : Finset ι) (f : ι → RealParameter₃) : restrictRealParameterToComplex (∑ i ∈ S, f i) = ∑ i ∈ S, restrictRealParameterToComplex (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [res_zero]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, res_add, ih]
theorem conjParameter_sum {ι : Type} (S : Finset ι) (f : ι → ComplexParameter₄) : cjC (∑ i ∈ S, f i) = ∑ i ∈ S, cjC (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [cjC]
  | insert a S h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    exact Multiset.map_add ..
theorem at_sum {ι : Type} [Fintype ι] (ψ : ι → TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (familySum ψ) t = ∑ i, atEm (ψ i) t := by
  simp only [atEm]
  split
  · exact res_sum _ _
  · split
    · rfl
    · exact conjParameter_sum _ _
theorem xI_lb {φ : TotallyRealAndCMFunctoriality.Fam k} {b : ℝ} (h : HasBoundedInfiniteExponents φ b) : ∀ u ∈ xI φ, -b < u.re := by
  obtain ⟨h1, h2⟩ := (exp_iff φ b).1 h
  intro u hu
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hu
  rw [placeGammaShifts] at hw
  split at hw
  · obtain ⟨a, ha, hu⟩ := Multiset.mem_bind.1 hw
    have := abs_lt.1 (h1 _ a ha)
    have := le_re_of_mem_xR a hu
    linarith [(abs_lt.1 (h1 _ a ha)).1]
  · obtain ⟨a, ha, hu⟩ := Multiset.mem_bind.1 hw
    have := re_le_re_of_mem_xC a hu
    linarith [(abs_lt.1 (h2 _ a ha)).1]
theorem xI_ne {φ : TotallyRealAndCMFunctoriality.Fam k} (h : ∃ t, atEm φ t ≠ 0) : xI φ ≠ 0 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero ht
  suffices H : ∃ u, u ∈ xI φ by
    obtain ⟨u, hu⟩ := H
    exact fun e => by simp [e] at hu
  rw [atEm] at hp
  split at hp
  · rename_i c
    obtain ⟨a, ha, -⟩ := res_mem hp
    obtain ⟨u, hu⟩ := exists_mem_xR a
    exact ⟨u, mem_xI (w := .mk t) (by rw [placeGammaShifts, dif_pos c]; exact Multiset.mem_bind.2 ⟨a, ha, hu⟩)⟩
  · rename_i c
    have key : ∀ a ∈ φ.co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 c⟩, ∃ u, u ∈ xI φ := fun a ha => by
      obtain ⟨u, hu⟩ := exists_mem_xC a
      exact ⟨u, mem_xI (w := .mk t) (by rw [placeGammaShifts, dif_neg c]; exact Multiset.mem_bind.2 ⟨a, ha, hu⟩)⟩
    split at hp
    · exact key p hp
    · obtain ⟨a, ha, -⟩ := Multiset.mem_map.1 hp
      exact key a ha
end
end CompletedLFunctionTheory.RealGammaFactors
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL (Cusp)
open AdmissibleField.In (atEm)
open AutomorphicRepComparison (famC)
open RealGammaFactors
theorem infiniteLFactorGammaRealProduct_holds : InfiniteLFactorGammaRealProduct := by
  intro k _ φ b
  have hL : LI φ = gam (xI φ) := funext (LI_eq_gam_xI φ)
  refine ⟨fun hE => ⟨exp_dual hE, fun z hz => ?_, ⟨xI φ, LI_eq_gam_xI φ, xI_lb hE, xI_ne⟩, fun ψ => ⟨fun b' hψ t p hp => ?_, fun hψ hT t p hp => ?_⟩⟩,
    fun ι _ ψ hψ t p hp => ?_, ?_, ?_, fun n π hn hu => ⟨?_, ?_⟩⟩
  · rw [LI_eq_gam_xI] at hz
    obtain ⟨u, hu, h⟩ := gam_eq_zero hz
    linarith [xI_lb hE u hu]
  · rw [atEm_tenF] at hp
    obtain ⟨a, ha, c, hc, e⟩ := exists_re_eq_add_of_mem_complexTensor hp
    rw [e]
    exact (abs_add_le _ _).trans_lt (add_lt_add (hE t a ha) (hψ t c hc))
  · rw [atEm_tenF] at hp
    obtain ⟨a, ha, c, hc, e⟩ := exists_re_eq_add_of_mem_complexTensor hp
    rw [e]
    rcases hT t with h | h
    · rw [h a ha, zero_add]
      exact hψ t c hc
    · rw [h c hc, add_zero]
      exact hE t a ha
  · rw [at_sum] at hp
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hp
    exact hψ i t p hi
  · rw [hL]
    exact gam_diff _
  · rw [hL]
    exact gam_ne _
  · have M := RankinSelbergTheory.Main.ms k n π hn hu
    exact (exp_iff _ _).2 ⟨fun w a ha => M.1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl) a ha,
      fun w a ha => M.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl) a ha⟩
  · rintro rfl t
    refine isTemperedAtEmbedding_of_exponents_eq_zero _ (fun w a ha => ?_) (fun w a ha => ?_) t
    · have := RankinSelbergTheory.UnitaryExponents.msR hu w ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl) a ha
      simpa using this
    · have := RankinSelbergTheory.UnitaryExponents.msC hu w ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl) a ha
      simpa using this
end CompletedLFunctionTheory
end
