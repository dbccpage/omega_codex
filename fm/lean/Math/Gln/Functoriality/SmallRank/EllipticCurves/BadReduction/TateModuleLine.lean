import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.FormalGroup
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section
open EllipticTateModule
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] {e : ℕ → Fin 2 → A}

lemma bas_tor (hb : Bas l e) (n : ℕ) (i : Fin 2) : l ^ n • e n i = 0 := by
  induction n with
  | zero => simp [hb.zero]
  | succ n ih => rw [pow_succ, mul_smul, hb.succ, ih]
lemma bas_down (hb : Bas l e) (m n : ℕ) (i : Fin 2) : l ^ n • e (m + n) i = e m i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ← add_assoc, hb.succ, ih]
lemma seq_down {z : ℕ → A} (hs : ∀ n, l • z (n + 1) = z n) (m n : ℕ) : l ^ n • z (m + n) = z m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ← add_assoc, hs, ih]
lemma seq_tor {z : ℕ → A} (h0 : z 0 = 0) (hs : ∀ n, l • z (n + 1) = z n) (n : ℕ) : l ^ n • z n = 0 := by
  have := seq_down hs 0 n
  rwa [zero_add, h0] at this
lemma sum_fin_two_of_ne {i₀ i₁ : Fin 2} (h : i₀ ≠ i₁) (c : Fin 2 → A) : ∑ i, c i = c i₀ + c i₁ := by
  rw [Fin.sum_univ_two]
  have : (i₀ = 0 ∧ i₁ = 1) ∨ (i₀ = 1 ∧ i₁ = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

theorem ex_bas (hb : Bas l e) {z : ℕ → A} (h0 : z 0 = 0) (hs : ∀ n, l • z (n + 1) = z n) (h1 : z 1 ≠ 0) :
    ∃ i₁, Bas l (fun n => ![z n, e n i₁]) := by
  have hl : Nat.Prime l := Fact.out
  have hlz : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl
  choose a ha using fun n => hb.span n (z n) (seq_tor h0 hs n)
  obtain ⟨i₀, hi⟩ : ∃ i₀, ¬ (l : ℤ) ∣ a 1 i₀ := by
    by_contra c
    push Not at c
    refine h1 ?_
    rw [ha 1]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨b, hb'⟩ := c i
    have := bas_tor hb 1 i
    rw [hb', mul_comm, mul_smul, natCast_zsmul (e 1 i) l, show l • e 1 i = 0 by simpa using this, smul_zero]
  obtain ⟨i₁, hne⟩ : ∃ i₁, i₀ ≠ i₁ := ⟨i₀ + 1, by omega⟩
  have E : ∀ n, z n = a n i₀ • e n i₀ + a n i₁ • e n i₁ := fun n => (ha n).trans (sum_fin_two_of_ne hne _)
  have un : ∀ m, ¬ (l : ℤ) ∣ a (m + 1) i₀ := fun m c => hi (by
    have e1 := seq_down hs 1 m
    rw [add_comm 1 m, ha (m + 1), Finset.smul_sum] at e1
    have e2 : ∑ i, (a (m + 1) i - a 1 i) • e 1 i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← ha 1, ← e1]
      simp only [smul_comm _ (a (m + 1) _)]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← bas_down hb 1 m i, add_comm 1 m]
    have := hb.free 1 _ e2 i₀
    rw [pow_one] at this
    exact (dvd_sub_right c).1 this)
  have cop : ∀ m, IsCoprime (a (m + 1) i₀) ((l : ℤ) ^ (m + 1)) := fun m =>
    IsCoprime.pow_right ((Irreducible.coprime_iff_not_dvd hlz.irreducible).2 (un m)).symm
  refine ⟨i₁, ⟨fun i => ?_, fun n i => ?_, fun n Q hQ => ?_, fun n c hc => ?_⟩⟩
  · fin_cases i
    · simpa using h0
    · simpa using hb.zero i₁
  · fin_cases i
    · simpa using hs n
    · simpa using hb.succ n i₁
  · cases n with
    | zero => exact ⟨0, by simpa using hQ⟩
    | succ m =>
      obtain ⟨c, hc⟩ := hb.span _ Q hQ
      rw [sum_fin_two_of_ne hne] at hc
      obtain ⟨x, y, hxy⟩ := cop m
      have t₀ : ((l : ℤ) ^ (m + 1)) • e (m + 1) i₀ = 0 := by
        rw [show ((l : ℤ) ^ (m + 1)) = ((l ^ (m + 1) : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
        exact bas_tor hb _ _
      have h1' : (x * a (m + 1) i₀ + y * (l : ℤ) ^ (m + 1)) • e (m + 1) i₀ = e (m + 1) i₀ := by rw [hxy, one_smul]
      rw [add_smul, mul_smul y, t₀, smul_zero, add_zero] at h1'
      have e₀ : e (m + 1) i₀ = x • z (m + 1) - (x * a (m + 1) i₁) • e (m + 1) i₁ := by
        rw [E (m + 1), smul_add, smul_smul, smul_smul, add_sub_cancel_right, h1']
      refine ⟨![c i₀ * x, c i₁ - c i₀ * (x * a (m + 1) i₁)], ?_⟩
      rw [Fin.sum_univ_two, hc]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize z (m + 1) = Z at e₀
      generalize e (m + 1) i₁ = E1 at e₀
      rw [e₀]
      module
  · cases n with
    | zero => intro i; simp
    | succ m =>
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      rw [E (m + 1)] at hc
      have f0 := hb.free (m + 1) (fun i => c 0 * a (m + 1) i + if i = i₁ then c 1 else 0) (by
        rw [sum_fin_two_of_ne hne]
        simp only [if_neg hne, ↓reduceIte, add_zero]
        rw [← hc]; module)
      have d₀ := f0 i₀
      have d₁ := f0 i₁
      simp only [if_neg hne, ↓reduceIte, add_zero] at d₀ d₁
      have c0 : (l : ℤ) ^ (m + 1) ∣ c 0 := (cop m).symm.dvd_of_dvd_mul_right d₀
      have c1 : (l : ℤ) ^ (m + 1) ∣ c 1 := (dvd_add_right (c0.mul_right _)).1 d₁
      intro i
      fin_cases i
      · exact c0
      · exact c1

lemma eq_of_dvd {x y : ℤ_[l]} (h : ∀ n, ((l : ℤ) ^ n) ∣ ((PadicInt.toZModPow n x).val : ℤ) - (PadicInt.toZModPow n y).val) : x = y := by
  have hl : Nat.Prime l := Fact.out
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (l ^ n)).2 (by exact_mod_cast h n)
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  exact sub_eq_zero.1 this

theorem exists_triangular_of_line (hT : T.TA) (hb : Bas l e) {z : ℕ → A} (h0 : z 0 = 0) (hs : ∀ n, l • z (n + 1) = z n) (h1 : z 1 ≠ 0) :
    ∃ X : Matrix.GeneralLinearGroup (Fin 2) ℤ_[l], ∀ (f : A →+ A) (M : Matrix (Fin 2) (Fin 2) ℤ_[l]) (c : ℤ_[l]), Mx l e f M →
      (∀ n, f (z n) = (PadicInt.toZModPow n c).val • z n) →
      ((X : Matrix (Fin 2) (Fin 2) ℤ_[l]) * M * ((X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ_[l]) : Matrix (Fin 2) (Fin 2) ℤ_[l])) 1 0 = 0 ∧
      ((X : Matrix (Fin 2) (Fin 2) ℤ_[l]) * M * ((X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ_[l]) : Matrix (Fin 2) (Fin 2) ℤ_[l])) 0 0 = c := by
  obtain ⟨i₁, hB⟩ := ex_bas hb h0 hs h1
  obtain ⟨X, hX⟩ := ((hT l A).2 e hb).2.2.2.2.1 _ hB
  refine ⟨X, fun f M c hM hc => ?_⟩
  have hM' := hX f M hM
  generalize (X : Matrix (Fin 2) (Fin 2) ℤ_[l]) * M * ((X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ_[l]) : Matrix (Fin 2) (Fin 2) ℤ_[l]) = M' at hM'
  have key : ∀ n, ((l : ℤ) ^ n) ∣ ((PadicInt.toZModPow n (M' 0 0)).val : ℤ) - (PadicInt.toZModPow n c).val ∧
      ((l : ℤ) ^ n) ∣ ((PadicInt.toZModPow n (M' 1 0)).val : ℤ) - (PadicInt.toZModPow n (0 : ℤ_[l])).val := fun n => by
    have e1 := hM' n 0
    rw [Fin.sum_univ_two] at e1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1
    rw [hc n] at e1
    have f0 := hB.free n ![((PadicInt.toZModPow n (M' 0 0)).val : ℤ) - (PadicInt.toZModPow n c).val,
      ((PadicInt.toZModPow n (M' 1 0)).val : ℤ)] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul, natCast_zsmul]
      rw [sub_add_eq_add_sub, ← e1, sub_self])
    have d₀ := f0 0
    have d₁ := f0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at d₀ d₁
    refine ⟨d₀, ?_⟩
    simpa using d₁
  exact ⟨eq_of_dvd fun n => (key n).2, eq_of_dvd fun n => (key n).1⟩
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain IsLocalRing Polynomial
open EllipticTateModule EllipticTateModule.LocalGoodReductionComparison
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
section dvr
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] (W : WeierstrassCurve K)

theorem exists_multiplicative_integralModel (h : (W.minimal R).HasMultiplicativeReduction R) : ∃ (C : VariableChange K) (V : WeierstrassCurve R),
    C • W = V.map (algebraMap R K) ∧ IsUnit V.c₄ ∧ ¬ IsUnit V.Δ ∧ integralModel R (W.minimal R) = V := by
  refine ⟨_, integralModel R (W.minimal R), (baseChange_integralModel_eq R (W.minimal R)).symm, ?_, ?_, rfl⟩
  · have := h.multiplicativeReduction
    rw [← integralModel_c₄_eq R (W.minimal R), HeightOneSpectrum.valuation_eq_one_iff_notMem] at this
    by_contra c; exact this c
  · have := h.badReduction
    rw [← integralModel_Δ_eq R (W.minimal R), valuation_lt_one_iff_mem] at this
    exact this

theorem hasMultiplicativeReduction_minimal (C : VariableChange K) (V : WeierstrassCurve R) (h : C • W = V.map (algebraMap R K))
    (hc : IsUnit V.c₄) (hd : ¬ IsUnit V.Δ) (h0 : V.Δ ≠ 0) : (W.minimal R).HasMultiplicativeReduction R := by
  have hm : IsMinimal R (W.minimal R) := inferInstance
  have e : (C * (W.exists_isMinimal R).choose⁻¹) • W.minimal R = V.map (algebraMap R K) := by
    rw [minimal, mul_smul, inv_smul_smul, h]
  have i : IsIntegral R (V.map (algebraMap R K)) := ⟨V, rfl⟩
  have := hm.val_Δ_maximal.2 (j := C * (W.exists_isMinimal R).choose⁻¹) (by simp only [e]; exact i)
  simp only [e, one_smul, ← Subtype.coe_le_coe] at this
  generalize hD : C * (W.exists_isMinimal R).choose⁻¹ = D at *
  have le : (valuation_Δ_aux R (V.map (algebraMap R K))).1 ≤ (valuation_Δ_aux R (W.minimal R)).1 := by
    rcases le_total (valuation_Δ_aux R (V.map (algebraMap R K))).1 (valuation_Δ_aux R (W.minimal R)).1 with c | c
    · exact c
    · exact this c
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at le
  have eD := congrArg Δ e
  have e4 := congrArg c₄ e
  rw [variableChange_Δ, map_Δ] at eD
  rw [variableChange_c₄, map_c₄] at e4
  rw [map_Δ] at le
  have vV : valuation K (maximalIdeal R) (algebraMap R K V.c₄) = 1 :=
    (valuation_eq_one_iff_notMem _).2 fun c => c hc
  have vD : valuation K (maximalIdeal R) (algebraMap R K V.Δ) < 1 := (valuation_lt_one_iff_mem _ _).2 hd
  have vD0 : valuation K (maximalIdeal R) (algebraMap R K V.Δ) ≠ 0 :=
    (_root_.map_ne_zero _).2 (fun c => h0 (IsFractionRing.injective R K (by rw [c, _root_.map_zero])))
  have vM : valuation K (maximalIdeal R) (W.minimal R).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R (W.minimal R)]; exact valuation_le_one _ _
  have x1 := congrArg (valuation K (maximalIdeal R)) eD
  have x2 := congrArg (valuation K (maximalIdeal R)) e4
  rw [map_mul, map_pow] at x1 x2
  rw [vV] at x2
  generalize valuation K (maximalIdeal R) (↑D.u⁻¹ : K) = a at x1 x2
  generalize hm4 : valuation K (maximalIdeal R) (W.minimal R).c₄ = m at x2 vM
  generalize hdd : valuation K (maximalIdeal R) (W.minimal R).Δ = d at x1 le
  generalize valuation K (maximalIdeal R) (algebraMap R K V.Δ) = b at x1 le vD vD0
  have a1 : 1 ≤ a := by
    by_contra c
    rw [not_le] at c
    exact absurd x2 ((mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le c (by norm_num)) vM).ne)
  have d0 : d ≠ 0 := fun c => vD0 (by rw [← x1, c, mul_zero])
  have a2 : a ≤ 1 := by
    by_contra c
    rw [not_le] at c
    have : 1 < a ^ 12 := one_lt_pow₀ c (by norm_num)
    rw [← x1] at le
    exact absurd le (not_le.2 (lt_mul_of_one_lt_left (zero_lt_iff.2 d0) this))
  have a3 : a = 1 := le_antisymm a2 a1
  rw [a3, one_pow, one_mul] at x1 x2
  exact { toIsMinimal := hm, badReduction := by rw [hdd, x1]; exact vD, multiplicativeReduction := by rw [hm4, x2] }
end dvr
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain IsLocalRing Polynomial Filter Topology
open EllipticTateModule EllipticTateModule.LocalGoodReductionComparison
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
def pf {A : Type} [CommRing A] (U : WeierstrassCurve A) : A[X] :=
  C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X - C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
lemma splittingPolynomial_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (U : WeierstrassCurve A) : (pf U).map f = pf (U.map f) := by
  simp [pf, map_c₄, map_b₂, map_b₄, map_b₆, map_ofNat]
lemma splittingPolynomial_eval {A : Type} [CommRing A] (U : WeierstrassCurve A) (x : A) :
    (pf U).eval x = U.c₄ * x ^ 2 + U.a₁ * U.c₄ * x - (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄) := by
  simp [pf]
lemma splits_quad {κ : Type} [Field κ] {U : WeierstrassCurve κ} (hc : U.c₄ ≠ 0) : (pf U).Splits ↔ ∃ ρ, (pf U).eval ρ = 0 := by
  have e0 : pf U = C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X + C (-(54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)) := by
    rw [pf, C_neg]; ring
  refine ⟨fun h => h.exists_eval_eq_zero (by rw [e0, degree_quadratic hc]; norm_num), fun ⟨ρ, hρ⟩ => ?_⟩
  rw [splittingPolynomial_eval] at hρ
  have e1 : 54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄ = U.c₄ * ρ ^ 2 + U.a₁ * U.c₄ * ρ := by linear_combination -hρ
  have e2 : pf U = C U.c₄ * ((X - C ρ) * (X - C (-U.a₁ - ρ))) := by
    rw [pf, e1]
    simp only [C_add, C_mul, C_pow, C_sub, C_neg]
    ring
  rw [e2]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).C_mul _

structure IntegralMultiplicativeReduction {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (V : WeierstrassCurve F) : Prop where
  a₁ : v.valuation F V.a₁ ≤ 1
  a₂ : v.valuation F V.a₂ ≤ 1
  a₃ : v.valuation F V.a₃ ≤ 1
  a₄ : v.valuation F V.a₄ ≤ 1
  a₆ : v.valuation F V.a₆ ≤ 1
  c₄ : v.valuation F V.c₄ = 1
  Δ : v.valuation F V.Δ < 1

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)

theorem near (H : ((W.baseChange (v.adicCompletion F)).minimal (CompletedIntegersAt v)).HasMultiplicativeReduction (CompletedIntegersAt v)) :
    ∃ C : VariableChange F, IntegralMultiplicativeReduction v (C • W) ∧
      (((W.baseChange (v.adicCompletion F)).minimal (CompletedIntegersAt v)).HasSplitMultiplicativeReduction (CompletedIntegersAt v) ↔
        ∃ x : F, v.valuation F x ≤ 1 ∧ v.valuation F ((pf (C • W)).eval x) < 1) := by
  obtain ⟨C₀, I, hC, hc, hd, hI⟩ := exists_multiplicative_integralModel (CompletedIntegersAt v) _ H
  obtain ⟨C, ha⟩ := approx v W C₀
  refine ⟨C, ?_⟩
  generalize hW₁ : C • W = V at ha ⊢
  have ha' : ∀ i, (CompletedIntegersAt v).valuation (io v (cf V i) - (cf I i : CompletedIntegersAt v)) < 1 := fun i => by
    have := ha i
    rwa [show C₀ • W.map (io v) = _ from hC, weierstrassCoeff_map] at this
  have e1 := eqK v
  have i0 := fun i => (co v e1 (ha' i)).1
  let A := (v.valuation F).integer
  have mem : ∀ c : A, io v c ∈ CompletedIntegersAt v := fun c =>
    ((CompletedIntegersAt v).valuation_le_one_iff _).1 (e1.le_one_iff_le_one.2 c.2)
  let ι : A →+* CompletedIntegersAt v := ((io v).comp A.subtype).codRestrict (CompletedIntegersAt v).toSubring mem
  let ψ : A →+* ResidueField (CompletedIntegersAt v) := (residue (CompletedIntegersAt v)).comp ι
  let V₀ : WeierstrassCurve A := ⟨⟨_, i0 0⟩, ⟨_, i0 1⟩, ⟨_, i0 2⟩, ⟨_, i0 3⟩, ⟨_, i0 4⟩⟩
  have hV₀ : V₀.map A.subtype = V := rfl
  have res : ∀ (c : A) (y : CompletedIntegersAt v), (CompletedIntegersAt v).valuation (io v c - y) < 1 → ψ c = residue (CompletedIntegersAt v) y := fun c y e =>
    Ideal.Quotient.eq.2 (((CompletedIntegersAt v).valuation_lt_one_iff _).2 e)
  have hm : V₀.map ψ = I.map (residue (CompletedIntegersAt v)) :=
    WeierstrassCurve.ext (res _ _ (ha' 0)) (res _ _ (ha' 1)) (res _ _ (ha' 2)) (res _ _ (ha' 3)) (res _ _ (ha' 4))
  have ker : ∀ c : A, ψ c = 0 ↔ v.valuation F c < 1 := fun c => by
    rw [show ψ c = residue (CompletedIntegersAt v) (ι c) from rfl, residue_eq_zero_iff, (CompletedIntegersAt v).valuation_lt_one_iff]
    exact e1.lt_one_iff_lt_one
  have surj : Function.Surjective ψ := fun z => by
    obtain ⟨y, rfl⟩ := residue_surjective z
    obtain ⟨_, ⟨c, rfl⟩, e⟩ := ((mem_closure_iff_frequently.1 (v.denseRange_algebraMap F y)).and_eventually
      (ev v continuous_id _)).exists
    exact ⟨⟨c, (co v e1 e).1⟩, res _ _ e⟩
  have c4r : ψ V₀.c₄ = residue _ I.c₄ := by
    have := congrArg c₄ hm
    rwa [map_c₄, map_c₄] at this
  have dr : ψ V₀.Δ = residue _ I.Δ := by
    have := congrArg Δ hm
    rwa [map_Δ, map_Δ] at this
  have c4n : ψ V₀.c₄ ≠ 0 := by rw [c4r]; exact (hc.map (residue _)).ne_zero
  have dz : ψ V₀.Δ = 0 := by rw [dr, residue_eq_zero_iff]; exact hd
  have cV : ((V₀.c₄ : A) : F) = V.c₄ := by rw [← hV₀, map_c₄]; rfl
  have dV : ((V₀.Δ : A) : F) = V.Δ := by rw [← hV₀, map_Δ]; rfl
  have vc : v.valuation F V.c₄ = 1 := by
    rw [← cV]
    exact le_antisymm (V₀.c₄).2 (not_lt.1 fun c => c4n ((ker _).2 c))
  have vd : v.valuation F V.Δ < 1 := by rw [← dV]; exact (ker _).1 dz
  refine ⟨⟨i0 0, i0 1, i0 2, i0 3, i0 4, vc, vd⟩, ?_⟩
  have ev₁ : ∀ x : A, (pf V).eval (x : F) = (((pf V₀).eval x : A) : F) := fun x => by
    have := splittingPolynomial_map A.subtype V₀
    rw [hV₀] at this
    rw [← this, eval_map]; exact eval₂_at_apply A.subtype x
  have ev₂ : ∀ x : A, (pf (V₀.map ψ)).eval (ψ x) = ψ ((pf V₀).eval x) := fun x => by
    rw [← splittingPolynomial_map, eval_map, eval₂_at_apply]
  have hs : ((W.baseChange (v.adicCompletion F)).minimal (CompletedIntegersAt v)).HasSplitMultiplicativeReduction (CompletedIntegersAt v) ↔ (pf (V₀.map ψ)).Splits := by
    rw [hasSplitMultiplicativeReduction_iff, hm, ← splittingPolynomial_map]
    refine ⟨fun h => ?_, fun h => ⟨H, ?_⟩⟩
    · have := h.2; rw [hI] at this; exact this
    · rw [hI]; exact h
  have c4' : (V₀.map ψ).c₄ ≠ 0 := by rw [map_c₄]; exact c4n
  rw [hs, splits_quad c4']
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨x, rfl⟩ := surj ρ
    rw [ev₂, ker] at hρ
    exact ⟨x, x.2, by rw [ev₁]; exact hρ⟩
  · rintro ⟨x, h1, h2⟩
    refine ⟨ψ ⟨x, h1⟩, ?_⟩
    rw [ev₂, ker]
    rw [show x = ((⟨x, h1⟩ : A) : F) from rfl, ev₁] at h2
    exact h2

theorem up (C : VariableChange F) (h : IntegralMultiplicativeReduction v (C • W)) (h0 : (C • W).Δ ≠ 0) :
    ((W.baseChange (v.adicCompletion F)).minimal (CompletedIntegersAt v)).HasMultiplicativeReduction (CompletedIntegersAt v) := by
  generalize hW₁ : C • W = V at h h0
  have e := eqK v
  have n : ∀ x, v.valuation F x ≤ 1 → io v x ∈ CompletedIntegersAt v := fun x hx =>
    ((CompletedIntegersAt v).valuation_le_one_iff _).1 (e.le_one_iff_le_one.2 hx)
  let V₁ : WeierstrassCurve (CompletedIntegersAt v) := ⟨⟨_, n _ h.a₁⟩, ⟨_, n _ h.a₂⟩, ⟨_, n _ h.a₃⟩, ⟨_, n _ h.a₄⟩, ⟨_, n _ h.a₆⟩⟩
  have hV : V.map (io v) = V₁.map (algebraMap _ _) := rfl
  have x4 : ((V₁.c₄ : CompletedIntegersAt v) : v.adicCompletion F) = io v V.c₄ := by
    have := congrArg c₄ hV
    rw [map_c₄, map_c₄] at this
    exact this.symm
  have xd : ((V₁.Δ : CompletedIntegersAt v) : v.adicCompletion F) = io v V.Δ := by
    have := congrArg Δ hV
    rw [map_Δ, map_Δ] at this
    exact this.symm
  refine hasMultiplicativeReduction_minimal (CompletedIntegersAt v) _ (C.map (io v)) V₁ ((map_variableChange ..).trans (hW₁ ▸ hV)) ?_ ?_ ?_
  · refine ((CompletedIntegersAt v).valuation_eq_one_iff _).2 ?_
    rw [x4]
    exact e.eq_one_iff_eq_one.2 h.c₄
  · intro c
    have := ((CompletedIntegersAt v).valuation_eq_one_iff _).1 c
    rw [xd] at this
    exact absurd (e.eq_one_iff_eq_one.1 this) h.Δ.ne
  · intro c
    have := xd
    rw [c] at this
    exact h0 (by simpa using this.symm)
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {k : Fld} [NumberField k] {W : WeierstrassCurve k} [W.IsElliptic] {P : Ideal Zb} {O : ValuationSubring Qb}

def tt (W : WeierstrassCurve k) : k := W.Δ / W.c₆ ^ 2
def gam (W : WeierstrassCurve k) : k := -W.c₆ / W.c₄

theorem facts {v : HeightOneSpectrum (𝓞 k)} (hj : ¬ IsJIntegralAt₂ W v) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 ∧ tt W ≠ 0 ∧ v.valuation k (tt W) < 1 := by
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hr := W.c_relation
  have hj' : 1 < v.valuation k (W.c₄ ^ 3 / W.Δ) := not_le.1 hj
  have c4 : W.c₄ ≠ 0 := fun e => by
    rw [e] at hj'; simp at hj'
  have e1 : W.c₄ ^ 3 / W.Δ - 1728 = W.c₆ ^ 2 / W.Δ := by
    field_simp; linear_combination -hr
  have v1 : v.valuation k (1728 : k) ≤ 1 := valuation_ofNat_le_one _ 1728
  have v2 : v.valuation k (W.c₆ ^ 2 / W.Δ) = v.valuation k (W.c₄ ^ 3 / W.Δ) := by
    rw [← e1, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact v1.trans_lt hj')]
  have c6 : W.c₆ ≠ 0 := fun e => by
    rw [← v2, e] at hj'; simp at hj'
  have t0 : tt W ≠ 0 := div_ne_zero hΔ (pow_ne_zero _ c6)
  refine ⟨c4, c6, t0, ?_⟩
  have : tt W = (W.c₆ ^ 2 / W.Δ)⁻¹ := by rw [tt, inv_div]
  rw [this, map_inv₀, v2]
  exact inv_lt_one_of_one_lt₀ hj'

variable (hP : P.IsMaximal) (hO : IsValuationRingOf O P)
include hP hO
theorem valuation_comap_isEquiv_place_valuation : (O.valuation.comap (algebraMap k Qb)).IsEquiv ((TotallyRealModularity.pl k P hP).valuation k) :=
  LocalGoodReductionComparison.eqv _ (algebraMap k Qb) hO fun x z hz => by
    have : z = algebraMap (𝓞 k) Zb x := Subtype.ext (hz.trans rfl)
    subst this; exact Iff.rfl

theorem hy {l : ℕ} (hj : ¬ IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) (hl : l.Prime) (hlP : (l : Zb) ∉ P) :
    Hy O (-36 * algebraMap k Qb (tt W)) (-algebraMap k Qb (tt W)) l := by
  obtain ⟨-, -, t0, t1⟩ := facts hj
  have v1 : O.valuation (algebraMap k Qb (tt W)) < 1 := (valuation_comap_isEquiv_place_valuation hP hO).lt_one_iff_lt_one.2 t1
  have vA : O.valuation (-36 * algebraMap k Qb (tt W)) ≤ O.valuation (algebraMap k Qb (tt W)) := by
    rw [neg_mul, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' (valuation_ofNat_le_one _ 36)
  refine ⟨vA.trans_lt v1, by rwa [Valuation.map_neg], by rwa [Valuation.map_neg], by simpa using t0, ?_, hl⟩
  simpa using GoodReductionValuationRing.v1 hO hlP

theorem dl0 (hj : ¬ IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) : (Cv (-36 * algebraMap k Qb (tt W)) (-algebraMap k Qb (tt W))).Δ ≠ 0 := by
  obtain ⟨-, -, t0, t1⟩ := facts hj
  have v1 : O.valuation (algebraMap k Qb (tt W)) < 1 := (valuation_comap_isEquiv_place_valuation hP hO).lt_one_iff_lt_one.2 t1
  have v2 : O.valuation (1728 * algebraMap k Qb (tt W)) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_ofNat_le_one _ 1728)).trans_lt v1
  have v3 : O.valuation (1 + 1728 * algebraMap k Qb (tt W)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have n3 : 1 + 1728 * algebraMap k Qb (tt W) ≠ 0 := fun e => by rw [e, _root_.map_zero] at v3; exact zero_ne_one v3
  rw [← curveFamily_zero_eq, Vd_discriminant_eq]
  simpa using ⟨by simpa using t0, n3⟩

omit hP hO in
lemma zsm {A : Type} [AddCommGroup A] {l : ℕ} [Fact l.Prime] {z : A} {n : ℕ} (t : l ^ n • z = 0) (x : ℤ_[l]) (d : ℤ) :
    (PadicInt.toZModPow n ((d : ℤ_[l]) * x)).val • z = d • ((PadicInt.toZModPow n x).val • z) := by
  have hl : Nat.Prime l := Fact.out
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have e1 : ((((PadicInt.toZModPow n ((d : ℤ_[l]) * x)).val : ℤ) - d * (PadicInt.toZModPow n x).val : ℤ) : ZMod (l ^ n)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_mul, map_intCast, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (l ^ n)).1 e1
  have e2 : ((PadicInt.toZModPow n ((d : ℤ_[l]) * x)).val : ℤ) = d * (PadicInt.toZModPow n x).val + (l ^ n : ℕ) * m := by
    linear_combination hm
  rw [← natCast_zsmul, e2, add_smul, mul_smul, natCast_zsmul, mul_comm, mul_smul, smul_comm, natCast_zsmul z (l ^ n), t, smul_zero, add_zero]

def dl (u : Qb) (g : G) : ℤˣ := if g u = u then 1 else -1

theorem tate (hj : ¬ IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) (u : Qbˣ) (hu : (u : Qb) ^ 2 = algebraMap k Qb (gam W)) {l : ℕ} [Fact l.Prime]
    (hlP : (l : Zb) ∉ P) (e₀ : ℕ → Fin 2 → Pt (W.map (algebraMap k Qb))) (ρ : Rep 2 ℤ_[l]) (hT : Tate k (W.map (algebraMap k Qb)) e₀ ρ) :
    (∃ X : GL (Fin 2) ℤ_[l], ∀ g ∈ loc k P, (X * ρ g * X⁻¹).val 1 0 = 0 ∧
        (X * ρ g * X⁻¹).val 0 0 = (dl u g : ℤ_[l]) * (EllipticTateModule.ez l g : ℤ_[l]) ∧ (X * ρ g * X⁻¹).val 1 1 = (dl u g : ℤ_[l])) ∧
      ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → ∃ g ∈ Ine P ⊓ Gal K, ρ g ≠ 1 := by
  have hl : l.Prime := Fact.out
  obtain ⟨c4, c6, t0, t1⟩ := facts hj
  have fd : FiniteDimensional ℚ k := inferInstance
  have h := hy (O := O) hP hO hj hl hlP
  have hΔ := dl0 (O := O) hP hO hj
  have ovr : IsEllipticCurveOver k (W.map (algebraMap k Qb)) :=
    ⟨fd, (W.a₁).2, (W.a₂).2, (W.a₃).2, (W.a₄).2, (W.a₆).2, by simpa using W.isUnit_Δ.ne_zero⟩
  generalize hWq : W.map (algebraMap k Qb) = Wq at *
  have hc4 : Wq.c₄ = algebraMap k Qb W.c₄ := by rw [← hWq, map_c₄]
  have hc6 : Wq.c₆ = algebraMap k Qb W.c₆ := by rw [← hWq, map_c₆]
  have hDl : Wq.Δ = algebraMap k Qb W.Δ := by rw [← hWq, map_Δ]
  have tw1 := twC Wq u 0 (by rw [hc4]; simpa using c4) (by rw [hc6]; simpa using c6) (by simp)
    (by rw [hc4, hc6, mul_zero, add_zero, mul_one, hu, gam]; simp)
  rw [curveFamily_zero_eq, show Wq.Δ / Wq.c₆ ^ 2 = algebraMap k Qb (tt W) by rw [hDl, hc6, tt]; simp] at tw1
  generalize hA : -36 * algebraMap k Qb (tt W) = A at *
  generalize hB : -algebraMap k Qb (tt W) = B at *
  obtain ⟨f, hf, -⟩ := (EllipticTateModule.L.pm Qb Qb Wq).2 (VariableChangeToTwistedCurve Wq u 0) (Cv A B) tw1.symm
  have hAk : A ∈ k := by
    have : A = algebraMap k Qb (-36 * tt W) := by rw [← hA, map_mul, map_neg, map_ofNat]
    rw [this]; exact (-36 * tt W : k).2
  have hBk : B ∈ k := by
    have : B = algebraMap k Qb (-tt W) := by rw [← hB]; simp
    rw [this]; exact (-tt W : k).2
  have gA : ∀ g ∈ Gal k, g A = A := fun g hg => hg ⟨A, hAk⟩
  have gB : ∀ g ∈ Gal k, g B = B := fun g hg => hg ⟨B, hBk⟩
  have hγ : ∀ g ∈ Gal k, g ((u : Qb) ^ 2) = (u : Qb) ^ 2 := fun g hg => by
    rw [hu]; exact hg (gam W)
  have pm : ∀ g ∈ Gal k, g (u : Qb) = u ∨ g (u : Qb) = -u := fun g hg =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hγ g hg])
  have tw2 : ∀ g ∈ Gal k, ∀ Q, (g (u : Qb) = u → act Wq g (f Q) = f (act _ g Q)) ∧ (g (u : Qb) = -u → act Wq g (f Q) = -f (act _ g Q)) :=
    fun g hg Q => tw_act (GoodReductionValuationRing.weierstrassCurve_map_gal_eq ovr hg) (hγ g hg) (curve_map_eq_of_fixed (gA g hg) (gB g hg)) f hf Q
  have dsm : ∀ g ∈ Gal k, ∀ Q, act Wq g (f Q) = ((dl (u : Qb) g : ℤˣ) : ℤ) • f (act _ g Q) := fun g hg Q => by
    by_cases c : g (u : Qb) = u
    · simp [dl, c, (tw2 g hg Q).1 c]
    · simp [dl, c, (tw2 g hg Q).2 ((pm g hg).resolve_left c)]
  have add := (EllipticTateModule.L.existenceProperty k Wq ovr).1
  obtain ⟨Y, y0, ys, y1, yg⟩ := line EllipticTateModule.L.pm EllipticTateModule.L.n1 h hΔ hP hO k hAk hBk
  obtain ⟨X, hX⟩ := exists_triangular_of_line (z := fun n => f (Y n)) EllipticTateModule.ta hT.1 (by simp [y0]) (fun n => by rw [← map_nsmul, ys])
    (fun c => y1 (f.injective (by rw [c, _root_.map_zero])))
  refine ⟨⟨X, fun g hg => ?_⟩, fun K hK fK => ?_⟩
  · have hM : Mx l e₀ (AddMonoidHom.mk' (act Wq g) (add g hg.2)) (ρ g).val := hT.2 g hg.2
    have hc : ∀ n, (AddMonoidHom.mk' (act Wq g) (add g hg.2)) (f (Y n)) =
        (PadicInt.toZModPow n ((dl (u : Qb) g : ℤ_[l]) * (ez l g : ℤ_[l]))).val • f (Y n) := fun n => by
      have t : l ^ n • f (Y n) = 0 := by
        rw [← map_nsmul, seq_tor y0 ys n, _root_.map_zero]
      show act Wq g (f (Y n)) = _
      rw [dsm g hg.2, yg g hg n, map_nsmul]
      exact (zsm t _ _).symm
    obtain ⟨r1, r2⟩ := hX _ _ _ hM hc
    have vv : (X * ρ g * X⁻¹).val = (X : Matrix (Fin 2) (Fin 2) ℤ_[l]) * (ρ g).val * ((X⁻¹ : GL (Fin 2) ℤ_[l]) : Matrix (Fin 2) (Fin 2) ℤ_[l]) := rfl
    rw [← vv] at r1 r2
    have hdet : (X * ρ g * X⁻¹).val.det = (ez l g : ℤ_[l]) := by
      have e1 : Matrix.GeneralLinearGroup.det (X * ρ g * X⁻¹) = Matrix.GeneralLinearGroup.det (ρ g) := by
        rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      have e2 := congrArg Units.val e1
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply] at e2
      rw [e2]
      exact EllipticTateModule.L.tateDeterminantCyclotomic_holds l k Wq e₀ ρ ovr hT g hg.2
    rw [Matrix.det_fin_two, r1, r2, mul_zero, sub_zero] at hdet
    have s1 : (dl (u : Qb) g : ℤ_[l]) * (dl (u : Qb) g : ℤ_[l]) = 1 := by
      have h2 : ((dl (u : Qb) g : ℤˣ) : ℤ) * ((dl (u : Qb) g : ℤˣ) : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have := congrArg (Int.cast : ℤ → ℤ_[l]) h2
      push_cast at this
      exact this
    refine ⟨r1, r2, ?_⟩
    generalize (X * ρ g * X⁻¹).val 1 1 = N at *
    have h1 : (dl (u : Qb) g : ℤ_[l]) * N = 1 := (ez l g).isUnit.mul_left_cancel (by linear_combination hdet)
    linear_combination (dl (u : Qb) g : ℤ_[l]) * h1 - N * s1
  · by_contra hc
    push Not at hc
    have fU : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(u : Qb)}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have mU : (u : Qb) ∈ K ⊔ IntermediateField.adjoin ℚ {(u : Qb)} :=
      (le_sup_right : _ ≤ K ⊔ IntermediateField.adjoin ℚ {(u : Qb)}) (IntermediateField.mem_adjoin_simple_self ℚ _)
    have le : k ≤ K ⊔ IntermediateField.adjoin ℚ {(u : Qb)} := hK.trans le_sup_left
    refine ram EllipticTateModule.L.n1 h hΔ hP hO (K ⊔ IntermediateField.adjoin ℚ {(u : Qb)}) (le hAk) (le hBk) fun g hg n Q t => ?_
    have gK : g ∈ Gal K := Gal_anti le_sup_left hg.2
    have gk : g ∈ Gal k := Gal_anti hK gK
    have gu : g (u : Qb) = u := hg.2 ⟨_, mU⟩
    have r1 := hc g ⟨hg.1, gK⟩
    have hM : Mx l e₀ (AddMonoidHom.mk' (act Wq g) (add g gk)) (ρ g).val := hT.2 g gk
    have key := ((EllipticTateModule.ta l _).2 e₀ hT.1).2.2.2.1 _ _ n 1 hM
    have fixR := key.2 fun i j => by simp [r1]
    have tq : l ^ n • f Q = 0 := by rw [← map_nsmul, t, _root_.map_zero]
    refine f.injective ?_
    rw [← (tw2 g gk Q).1 gu]
    exact (fixR (f Q) tq).trans (one_smul _ _)
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {k : Fld} [NumberField k] {P : Ideal Zb} {O : ValuationSubring Qb}

theorem frob_res (hP : P.IsMaximal) (hO : IsValuationRingOf O P) {g : G} {q : ℕ} (hg : ∀ x : Zb, g • x - x ^ q ∈ P) (h0 : ∀ b : Zb, b ∉ P → g • b ∉ P) {z : Qb} (hz : z ∈ O) :
    O.valuation (g z - z ^ q) < 1 := by
  obtain ⟨a, b, hb, e⟩ := (GoodReductionValuationRing.frac hP hO).1 hz
  have hgb : g • b ∉ P := h0 b hb
  have hbq : b ^ q ∉ P := fun h => hb (hP.isPrime.mem_of_pow_mem _ h)
  have vb := GoodReductionValuationRing.v1 hO hb
  have vgb := GoodReductionValuationRing.v1 hO hgb
  have vq := GoodReductionValuationRing.v1 hO hbq
  have b0 : (b : Qb) ≠ 0 := fun h => by rw [h, _root_.map_zero] at vb; exact zero_ne_one vb
  have gb0 : ((g • b : Zb) : Qb) ≠ 0 := fun h => by rw [h, _root_.map_zero] at vgb; exact zero_ne_one vgb
  have n : g • a * b ^ q - a ^ q * g • b ∈ P := by
    have : g • a * b ^ q - a ^ q * g • b = (g • a - a ^ q) * b ^ q - a ^ q * (g • b - b ^ q) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (hg a)) (P.mul_mem_left _ (hg b))
  have vn := ((hO _).2).1 n
  have ez : g z - z ^ q = ((g • a * b ^ q - a ^ q * g • b : Zb) : Qb) / (((b : Qb) ^ q) * ((g • b : Zb) : Qb)) := by
    have hz' : z = a / b := by rw [eq_div_iff b0]; exact e
    have c : ((g • a * b ^ q - a ^ q * g • b : Zb) : Qb) = ((g • a : Zb) : Qb) * (b : Qb) ^ q - (a : Qb) ^ q * ((g • b : Zb) : Qb) := by
      push_cast; rfl
    have c2 : g (a : Qb) = ((g • a : Zb) : Qb) := rfl
    have c3 : g (b : Qb) = ((g • b : Zb) : Qb) := rfl
    rw [hz', map_div₀, c, c2, c3, div_pow]
    have b1 : (b : Qb) ^ q ≠ 0 := pow_ne_zero _ b0
    field_simp
  rw [ez, map_div₀, map_mul, vgb, mul_one, map_pow, vb, one_pow, div_one]
  exact vn

theorem inertia_trivial_on_residueField (hP : P.IsMaximal) (hO : IsValuationRingOf O P) {g : G} (hg : g ∈ Ine P) {z : Qb} (hz : z ∈ O) : O.valuation (g z - z) < 1 := by
  have h0 : ∀ b : Zb, b ∉ P → g • b ∉ P := fun b hb h => hb (by
    have := P.sub_mem h (hg b); simpa using this)
  simpa using frob_res (q := 1) hP hO (fun x => by simpa using hg x) h0 hz

structure HasUnitDiscriminant (O : ValuationSubring Qb) (γ T N e : k) : Prop where
  e0 : e ≠ 0
  hT : O.valuation (algebraMap k Qb T) ≤ 1
  hN : O.valuation (algebraMap k Qb N) ≤ 1
  hD : O.valuation (algebraMap k Qb (T ^ 2 - 4 * N)) = 1
  eq : T ^ 2 - 4 * N = e ^ 2 * γ

variable {γ T N e : k} {u : Qb}
lemma HasUnitDiscriminant.root (h : HasUnitDiscriminant O γ T N e) (hu : u ^ 2 = (algebraMap k Qb) γ) : O.valuation ((algebraMap k Qb) e * u) = 1 ∧
    ∀ θ : Qb, (θ = ((algebraMap k Qb) T + (algebraMap k Qb) e * u) / 2 ∨ θ = ((algebraMap k Qb) T - (algebraMap k Qb) e * u) / 2) → θ ^ 2 - (algebraMap k Qb) T * θ + (algebraMap k Qb) N = 0 ∧ O.valuation θ ≤ 1 := by
  have e1 : ((algebraMap k Qb) e * u) ^ 2 = (algebraMap k Qb) (T ^ 2 - 4 * N) := by
    rw [h.eq, mul_pow, hu]; simp
  have hv : O.valuation ((algebraMap k Qb) e * u) = 1 := by
    have := congrArg O.valuation e1
    rw [h.hD, map_pow] at this
    by_contra c
    rcases lt_or_gt_of_ne c with d | d
    · exact absurd this (pow_lt_one₀ zero_le d two_ne_zero).ne
    · exact absurd this (one_lt_pow₀ d two_ne_zero).ne'
  refine ⟨hv, fun θ c => ?_⟩
  have e2 : ((algebraMap k Qb) e * u) ^ 2 = (algebraMap k Qb) T ^ 2 - 4 * (algebraMap k Qb) N := by rw [e1, map_sub, map_pow, map_mul, map_ofNat]
  have q : θ ^ 2 - (algebraMap k Qb) T * θ + (algebraMap k Qb) N = 0 := by
    rcases c with rfl | rfl <;> (field_simp; linear_combination e2)
  refine ⟨q, ?_⟩
  by_contra c'
  rw [not_le] at c'
  have h1 : O.valuation (θ ^ 2) = O.valuation θ ^ 2 := map_pow _ _ _
  have h2 : O.valuation ((algebraMap k Qb) T * θ - (algebraMap k Qb) N) < O.valuation (θ ^ 2) := by
    rw [h1, sq]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left' h.hT).trans_lt (lt_mul_of_one_lt_left (zero_lt_one.trans c') c')
    · exact h.hN.trans_lt (one_lt_mul_of_lt_of_le c' c'.le)
  have : θ ^ 2 = (algebraMap k Qb) T * θ - (algebraMap k Qb) N := by linear_combination q
  rw [← this] at h2
  exact lt_irrefl _ h2

lemma HasUnitDiscriminant.fix (h : HasUnitDiscriminant O γ T N e) (hu : u ^ 2 = (algebraMap k Qb) γ) {g : G} (hg : g ∈ Gal k) {θ : Qb}
    (hθ : θ = ((algebraMap k Qb) T + (algebraMap k Qb) e * u) / 2 ∨ θ = ((algebraMap k Qb) T - (algebraMap k Qb) e * u) / 2) (d : O.valuation (g θ - θ) < 1) : g u = u := by
  obtain ⟨hv, -⟩ := h.root hu
  have gk : ∀ x : k, g ((algebraMap k Qb) x) = (algebraMap k Qb) x := fun x => hg x
  have pm : g u = u ∨ g u = -u := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hu, gk])
  have e0 : (algebraMap k Qb) e * u ≠ 0 := fun c => by rw [c, _root_.map_zero] at hv; exact zero_ne_one hv
  by_contra c
  have c' := pm.resolve_left c
  have two : O.valuation (2 : Qb) ≤ 1 := valuation_ofNat_le_one _ 2
  have : g θ - θ = (algebraMap k Qb) e * u ∨ g θ - θ = -((algebraMap k Qb) e * u) := by
    rcases hθ with rfl | rfl
    · right
      rw [map_div₀, map_add, map_mul, gk, gk, c', map_ofNat]; ring
    · left
      rw [map_div₀, map_sub, map_mul, gk, gk, c', map_ofNat]; ring
  rcases this with q | q <;> rw [q] at d <;> simp only [Valuation.map_neg, hv] at d <;> exact lt_irrefl _ d

theorem HasUnitDiscriminant.ine (h : HasUnitDiscriminant O γ T N e) (hu : u ^ 2 = (algebraMap k Qb) γ) (hP : P.IsMaximal) (hO : IsValuationRingOf O P) {g : G} (hg : g ∈ Ine P ⊓ Gal k) : g u = u := by
  obtain ⟨-, r⟩ := h.root hu
  exact h.fix hu hg.2 (.inl rfl) (inertia_trivial_on_residueField hP hO hg.1 ((O.valuation_le_one_iff _).1 (r _ (.inl rfl)).2))

theorem HasUnitDiscriminant.dec (h : HasUnitDiscriminant O γ T N e) (hu : u ^ 2 = (algebraMap k Qb) γ) (hP : P.IsMaximal) (hO : IsValuationRingOf O P) {x : k} (hx : O.valuation ((algebraMap k Qb) x) ≤ 1)
    (hr : O.valuation ((algebraMap k Qb) (x ^ 2 - T * x + N)) < 1) {g : G} (hg : g ∈ loc k P) : g u = u := by
  obtain ⟨-, r⟩ := h.root hu
  obtain ⟨q₁, i₁⟩ := r _ (.inl rfl)
  obtain ⟨q₂, i₂⟩ := r _ (.inr rfl)
  have fac : (algebraMap k Qb) (x ^ 2 - T * x + N) = ((algebraMap k Qb) x - ((algebraMap k Qb) T + (algebraMap k Qb) e * u) / 2) * ((algebraMap k Qb) x - ((algebraMap k Qb) T - (algebraMap k Qb) e * u) / 2) := by
    have e2 : ((algebraMap k Qb) e * u) ^ 2 = (algebraMap k Qb) T ^ 2 - 4 * (algebraMap k Qb) N := by
      rw [mul_pow, hu, ← map_pow, ← map_mul, ← h.eq, map_sub, map_pow, map_mul, map_ofNat]
    simp only [map_add, map_sub, map_mul, map_pow]
    field_simp
    linear_combination e2
  rw [fac, map_mul] at hr
  have main : ∀ θ : Qb, (θ = ((algebraMap k Qb) T + (algebraMap k Qb) e * u) / 2 ∨ θ = ((algebraMap k Qb) T - (algebraMap k Qb) e * u) / 2) → O.valuation ((algebraMap k Qb) x - θ) < 1 → g u = u := fun θ hθ c => by
    refine h.fix hu hg.2 hθ ?_
    have e1 : g θ - θ = -g ((algebraMap k Qb) x - θ) + ((algebraMap k Qb) x - θ) := by
      rw [map_sub, show g ((algebraMap k Qb) x) = (algebraMap k Qb) x from hg.2 x]; ring
    rw [e1]
    refine O.valuation.map_add_lt ?_ c
    rw [Valuation.map_neg, v_g hP hO hg.1]; exact c
  by_cases c : O.valuation ((algebraMap k Qb) x - ((algebraMap k Qb) T + (algebraMap k Qb) e * u) / 2) < 1
  · exact main _ (.inl rfl) c
  by_cases c' : O.valuation ((algebraMap k Qb) x - ((algebraMap k Qb) T - (algebraMap k Qb) e * u) / 2) < 1
  · exact main _ (.inr rfl) c'
  have a1 := le_antisymm (O.valuation.map_sub_le hx i₁) (not_lt.1 c)
  have a2 := le_antisymm (O.valuation.map_sub_le hx i₂) (not_lt.1 c')
  rw [a1, a2, one_mul] at hr
  exact absurd hr (lt_irrefl _)
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {k : Fld} [NumberField k] {P : Ideal Zb} {O : ValuationSubring Qb}

lemma fixed_mem {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : ∃ c : k, (algebraMap k Qb) c = x := by
  have := (InfiniteGalois.mem_bot_iff_fixed (k := k) (K := Qb) x).2 fun f =>
    h (f.restrictScalars ℚ) (mem_Gal.2 fun y hy => f.commutes ⟨y, hy⟩)
  exact IntermediateField.mem_bot.1 this

theorem exists_un_of_inertia_fixes_sqrt {u : Qb} {γ : k} (hu : u ^ 2 = (algebraMap k Qb) γ) (hγ : γ ≠ 0) (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hI : ∀ g ∈ Ine P ⊓ Gal k, g u = u) :
    ∃ T N e : k, HasUnitDiscriminant O γ T N e := by
  have u0 : u ≠ 0 := fun c => hγ (by simpa [c, eq_comm] using hu)
  have inj : Function.Injective (algebraMap k Qb) := (algebraMap k Qb).injective
  by_cases hk : ∀ g ∈ Gal k, g u = u
  · obtain ⟨c, rfl⟩ := fixed_mem hk
    have c0 : c ≠ 0 := fun q => u0 (by simp [q])
    have hc : c ^ 2 = γ := inj (by simpa using hu)
    refine ⟨1, 0, c⁻¹, ⟨inv_ne_zero c0, by simp, by simp, by simp, ?_⟩⟩
    rw [← hc]; field_simp; ring
  push Not at hk
  obtain ⟨τ, hτ, τu⟩ := hk
  have pm : ∀ g ∈ Gal k, g u = u ∨ g u = -u := fun g hg => sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [← map_pow, hu]; exact hg γ)
  have τm : τ u = -u := (pm τ hτ).resolve_left τu
  have τc : ∀ x, τ (τ⁻¹ x) = x := fun x => τ.apply_symm_apply x
  have τi : τ⁻¹ u = -u := (pm _ (inv_mem hτ)).resolve_left fun c => τu (by
    have := congrArg τ c; rw [τc] at this; exact this.symm)
  have := hP.isPrime
  have memN : ∀ g ∈ Gal k, g u = u → g ∈ Gal (k ⊔ IntermediateField.adjoin ℚ {u}) := fun g hg h => by
    rw [Gal_sup]; exact ⟨hg, mem_Gal_adjoin.2 h⟩
  have mu : u ∈ k ⊔ IntermediateField.adjoin ℚ {u} :=
    (le_sup_right : _ ≤ k ⊔ IntermediateField.adjoin ℚ {u}) (IntermediateField.mem_adjoin_simple_self ℚ _)
  by_cases all : ∀ a : 𝓞 (k ⊔ IntermediateField.adjoin ℚ {u} : Fld), τ • algebraMap (𝓞 _) Zb a - algebraMap (𝓞 _) Zb a ∈ P
  · obtain ⟨h, hh, hi⟩ := exists_mul_mem_inertia₄ _ P τ all
    have hk' : h ∈ Gal k := Gal_anti le_sup_left hh
    have hu' : h u = u := mem_Gal.1 hh u mu
    have := hI (τ * h) ⟨hi, mul_mem hτ hk'⟩
    rw [AlgEquiv.mul_apply, hu'] at this
    exact absurd this τu
  push Not at all
  obtain ⟨a, ha⟩ := all
  obtain ⟨z, hz⟩ : ∃ z : Zb, z = algebraMap (𝓞 (k ⊔ IntermediateField.adjoin ℚ {u} : Fld)) Zb a := ⟨_, rfl⟩
  rw [← hz] at ha
  have mθ : (z : Qb) ∈ k ⊔ IntermediateField.adjoin ℚ {u} := by
    rw [hz]; exact (a : (k ⊔ IntermediateField.adjoin ℚ {u} : Fld)).2
  have fx : ∀ g ∈ Gal k, g u = u → g (z : Qb) = z := fun g hg h => mem_Gal.1 (memN g hg h) _ mθ
  have mv : ∀ g ∈ Gal k, g u = -u → g (z : Qb) = τ z := fun g hg h => by
    have := fx (τ⁻¹ * g) (mul_mem (inv_mem hτ) hg) (by rw [AlgEquiv.mul_apply, h, map_neg, τi, neg_neg])
    rw [AlgEquiv.mul_apply] at this
    have := congrArg τ this
    rwa [τc] at this
  have two : ∀ g ∈ Gal k, (g (z : Qb) = z ∧ g (τ z) = τ z ∧ g u = u) ∨ (g (z : Qb) = τ z ∧ g (τ z) = z ∧ g u = -u) := fun g hg => by
    have gt := mul_mem hg hτ
    rcases pm g hg with c | c
    · exact .inl ⟨fx g hg c, mv _ gt (by rw [AlgEquiv.mul_apply, τm, map_neg, c]), c⟩
    · exact .inr ⟨mv g hg c, fx _ gt (by rw [AlgEquiv.mul_apply, τm, map_neg, c, neg_neg]), c⟩
  obtain ⟨T, hT⟩ := fixed_mem (k := k) (x := (z : Qb) + τ z) fun g hg => by
    rcases two g hg with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> rw [map_add, a1, a2]
    exact add_comm _ _
  obtain ⟨N, hN⟩ := fixed_mem (k := k) (x := (z : Qb) * τ z) fun g hg => by
    rcases two g hg with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> rw [map_mul, a1, a2]
    exact mul_comm _ _
  obtain ⟨e, he⟩ := fixed_mem (k := k) (x := ((z : Qb) - τ z) / u) fun g hg => by
    rcases two g hg with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rw [map_div₀, map_sub, a1, a2, a3]
    rw [div_neg, ← neg_div, neg_sub]
  have vz : O.valuation (z : Qb) ≤ 1 := (O.valuation_le_one_iff _).2 (hO z).1
  have O.valuationτ : O.valuation (τ z) ≤ 1 := (O.valuation_le_one_iff _).2 (hO (τ • z)).1
  have v1 : O.valuation ((z : Qb) - τ z) = 1 := by
    rw [Valuation.map_sub_swap]
    exact GoodReductionValuationRing.v1 hO ha
  have d0 : (z : Qb) - τ z ≠ 0 := fun c => by rw [c, _root_.map_zero] at v1; exact zero_ne_one v1
  have hd : (algebraMap k Qb) (T ^ 2 - 4 * N) = ((z : Qb) - τ z) ^ 2 := by
    rw [map_sub, map_pow, map_mul, hT, hN, map_ofNat]; ring
  refine ⟨T, N, e, ⟨fun c => ?_, ?_, ?_, ?_, inj ?_⟩⟩
  · rw [c, _root_.map_zero, eq_comm, div_eq_zero_iff] at he
    exact he.elim d0 u0
  · rw [hT]; exact O.valuation.map_add_le vz O.valuationτ
  · rw [hN, map_mul]; exact mul_le_one' vz O.valuationτ
  · rw [hd, map_pow, v1, one_pow]
  · rw [hd, map_mul, map_pow, he, ← hu]
    field_simp

lemma fin_root {F κ : Type} [Field F] [Finite F] [Field κ] (j : F →+* κ) {t : κ} (h : t ^ Nat.card F = t) : ∃ a, j a = t := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h
  by_contra nt
  push Not at nt
  have q1 : 1 < Fintype.card F := Fintype.one_lt_card
  have p0 := FiniteField.X_pow_card_sub_X_ne_zero κ q1
  have cd : (insert t (Finset.univ.image j)).card = Fintype.card F + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa using nt), Finset.card_image_of_injective _ j.injective, Finset.card_univ]
  have sub : insert t (Finset.univ.image j) ⊆ (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial κ).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots p0]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · simp [Polynomial.IsRoot, h]
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      simp [Polynomial.IsRoot, ← map_pow, FiniteField.pow_card]
  have c2 := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [cd, FiniteField.X_pow_card_sub_X_natDegree_eq κ q1] at c2
  omega

theorem HasUnitDiscriminant.frob {u : Qb} {γ T N e : k} (h : HasUnitDiscriminant O γ T N e) (hu : u ^ 2 = (algebraMap k Qb) γ) (hP : P.IsMaximal) (hO : IsValuationRingOf O P)
    (hD : ∀ g ∈ loc k P, g u = u) : ∃ x : k, O.valuation ((algebraMap k Qb) x) ≤ 1 ∧ O.valuation ((algebraMap k Qb) (x ^ 2 - T * x + N)) < 1 := by
  have := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k P
  have hl : φ ∈ loc k P := LocalLiftingRing.B.frob_loc inferInstance hP hφ
  obtain ⟨-, r⟩ := h.root hu
  obtain ⟨q₁, i₁⟩ := r _ (.inl rfl)
  obtain ⟨q₂, i₂⟩ := r _ (.inr rfl)
  generalize hθ : ((algebraMap k Qb) T + (algebraMap k Qb) e * u) / 2 = θ at *
  have fθ : φ θ = θ := by
    have a : ∀ c : k, φ ((algebraMap k Qb) c) = (algebraMap k Qb) c := fun c => hl.2 c
    rw [← hθ, map_div₀, map_add, map_mul, a, a, hD φ hl, map_ofNat]
  have h0 : ∀ b : Zb, b ∉ P → φ • b ∉ P := fun b hb c => hb (by
    rw [show P = φ • P from (hl.1 : φ • P = P).symm] at c
    exact (Ideal.smul_mem_pointwise_smul_iff).1 c)
  have mθ : θ ∈ O := (O.valuation_le_one_iff _).1 i₁
  have fr := frob_res hP hO hφ.2 h0 mθ
  rw [fθ] at fr
  have e1 := valuation_comap_isEquiv_place_valuation (k := k) hP hO
  obtain ⟨j, hj⟩ := LocalGoodReductionComparison.exists_residueField_hom_of_place (TotallyRealModularity.pl k P hP) O (algebraMap k Qb) e1
  have : Fact (TotallyRealModularity.pl k P hP).asIdeal.IsMaximal := ⟨(TotallyRealModularity.pl k P hP).isMaximal⟩
  have := (TotallyRealModularity.pl k P hP).isMaximal
  let _ := Ideal.Quotient.field (TotallyRealModularity.pl k P hP).asIdeal
  have fin : Finite (𝓞 k ⧸ (TotallyRealModularity.pl k P hP).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (TotallyRealModularity.pl k P hP).ne_bot
  have qe : (TotallyRealModularity.pl k P hP).asIdeal = P.under (𝓞 k) := Ideal.ext fun x => Iff.rfl
  have r1 : (IsLocalRing.residue O ⟨θ, mθ⟩) ^ Nat.card (𝓞 k ⧸ (TotallyRealModularity.pl k P hP).asIdeal) = IsLocalRing.residue O ⟨θ, mθ⟩ := by
    rw [← map_pow, qe, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    show O.valuation (θ ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - θ) < 1
    rw [Valuation.map_sub_swap]; exact fr
  obtain ⟨a, ha⟩ := fin_root j r1
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective a
  have m₀ : (algebraMap k Qb) (x₀ : k) ∈ O := (hO (algebraMap (𝓞 k) Zb x₀)).1
  have e2 := hj x₀ ⟨_, m₀⟩ (by simp)
  rw [e2, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff] at ha
  have d : O.valuation ((algebraMap k Qb) (x₀ : k) - θ) < 1 := ha
  have vx : O.valuation ((algebraMap k Qb) (x₀ : k)) ≤ 1 := (O.valuation_le_one_iff _).2 m₀
  refine ⟨x₀, vx, ?_⟩
  have fac : (algebraMap k Qb) ((x₀ : k) ^ 2 - T * x₀ + N) = ((algebraMap k Qb) (x₀ : k) - θ) * ((algebraMap k Qb) (x₀ : k) - ((algebraMap k Qb) T - (algebraMap k Qb) e * u) / 2) := by
    have e3 : ((algebraMap k Qb) e * u) ^ 2 = (algebraMap k Qb) T ^ 2 - 4 * (algebraMap k Qb) N := by
      rw [mul_pow, hu, ← map_pow, ← map_mul, ← h.eq, map_sub, map_pow, map_mul, map_ofNat]
    simp only [map_add, map_sub, map_mul, map_pow]
    rw [← hθ]
    field_simp
    linear_combination e3
  rw [fac, map_mul]
  exact mul_lt_one_of_lt_of_le d (O.valuation.map_sub_le vx i₂) |>.trans_le le_rfl
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Polynomial
open EllipticTateModule
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {k : Fld} [NumberField k] {W : WeierstrassCurve k} [W.IsElliptic] {P : Ideal Zb} {O : ValuationSubring Qb}

lemma eq_one_of_pow_eq_one_valueGroup {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 := by
  by_contra c
  rcases lt_or_gt_of_ne c with d | d
  · exact absurd h (pow_lt_one₀ zero_le d hn).ne
  · exact absurd h (one_lt_pow₀ d hn).ne'

theorem quadratic_data_of_multiplicative_reduction (hP : P.IsMaximal) (hO : IsValuationRingOf O P) {C : VariableChange k} (h : FormalGroupBadReduction.IntegralMultiplicativeReduction (TotallyRealModularity.pl k P hP) (C • W)) (c4 : W.c₄ ≠ 0) :
    HasUnitDiscriminant O (gam W) (-(C • W).a₁) (-(54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄) / (C • W).c₄) ((C.u⁻¹ : kˣ) : k) := by
  have e := valuation_comap_isEquiv_place_valuation (k := k) hP hO
  have E4 := variableChange_c₄ W C
  have E6 := variableChange_c₆ W C
  generalize C • W = V at *
  generalize hw : (TotallyRealModularity.pl k P hP).valuation k = w at *
  subst hw
  have c0 : V.c₄ ≠ 0 := fun c => by
    have := h.c₄
    rw [c, _root_.map_zero] at this
    exact zero_ne_one this
  have mul1 : ∀ {a b : k}, (TotallyRealModularity.pl k P hP).valuation k a ≤ 1 → (TotallyRealModularity.pl k P hP).valuation k b ≤ 1 → (TotallyRealModularity.pl k P hP).valuation k (a * b) ≤ 1 :=
    fun h1 h2 => by rw [map_mul]; exact mul_le_one' h1 h2
  have add1 : ∀ {a b : k}, (TotallyRealModularity.pl k P hP).valuation k a ≤ 1 → (TotallyRealModularity.pl k P hP).valuation k b ≤ 1 → (TotallyRealModularity.pl k P hP).valuation k (a + b) ≤ 1 :=
    fun h1 h2 => Valuation.map_add_le _ h1 h2
  have sub1 : ∀ {a b : k}, (TotallyRealModularity.pl k P hP).valuation k a ≤ 1 → (TotallyRealModularity.pl k P hP).valuation k b ≤ 1 → (TotallyRealModularity.pl k P hP).valuation k (a - b) ≤ 1 :=
    fun h1 h2 => Valuation.map_sub_le _ h1 h2
  have n2 := valuation_ofNat_le_one ((TotallyRealModularity.pl k P hP).valuation k) (K := k) 2
  have n3 := valuation_ofNat_le_one ((TotallyRealModularity.pl k P hP).valuation k) (K := k) 3
  have n4 := valuation_ofNat_le_one ((TotallyRealModularity.pl k P hP).valuation k) (K := k) 4
  have n54 := valuation_ofNat_le_one ((TotallyRealModularity.pl k P hP).valuation k) (K := k) 54
  have b2 : (TotallyRealModularity.pl k P hP).valuation k V.b₂ ≤ 1 := by
    simp only [b₂, sq]; exact add1 (mul1 h.a₁ h.a₁) (mul1 n4 h.a₂)
  have b4 : (TotallyRealModularity.pl k P hP).valuation k V.b₄ ≤ 1 := by
    simp only [b₄]; exact add1 (mul1 n2 h.a₄) (mul1 h.a₁ h.a₃)
  have b6 : (TotallyRealModularity.pl k P hP).valuation k V.b₆ ≤ 1 := by
    simp only [b₆, sq]; exact add1 (mul1 h.a₃ h.a₃) (mul1 n4 h.a₆)
  have vE : (TotallyRealModularity.pl k P hP).valuation k (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) ≤ 1 :=
    add1 (sub1 (mul1 n54 b6) (mul1 (mul1 n3 b2) b4)) (mul1 h.a₂ h.c₄.le)
  have idn : (-V.a₁) ^ 2 - 4 * (-(54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) / V.c₄) = -V.c₆ / V.c₄ := by
    field_simp
    simp only [c₄, c₆, b₂, b₄, b₆]
    ring
  have v6 : (TotallyRealModularity.pl k P hP).valuation k V.c₆ = 1 := by
    have r := V.c_relation
    have e6 : V.c₆ ^ 2 = V.c₄ ^ 3 + -(1728 * V.Δ) := by linear_combination r
    have vv : (TotallyRealModularity.pl k P hP).valuation k (V.c₆ ^ 2) = 1 := by
      rw [e6, Valuation.map_add_eq_of_lt_left _ (by
        rw [Valuation.map_neg, map_mul, map_pow, h.c₄, one_pow]
        exact (mul_le_of_le_one_left' (valuation_ofNat_le_one _ 1728)).trans_lt h.Δ), map_pow, h.c₄, one_pow]
    rw [map_pow] at vv
    exact eq_one_of_pow_eq_one_valueGroup two_ne_zero vv
  refine ⟨Units.ne_zero _, e.le_one_iff_le_one.2 ?_, e.le_one_iff_le_one.2 ?_, e.eq_one_iff_eq_one.2 ?_, ?_⟩
  · rw [Valuation.map_neg]; exact h.a₁
  · rw [map_div₀, Valuation.map_neg, h.c₄, div_one]; exact vE
  · rw [idn, map_div₀, Valuation.map_neg, h.c₄, v6, div_one]
  · rw [idn, E4, E6, gam]
    have u0 : ((C.u⁻¹ : kˣ) : k) ≠ 0 := Units.ne_zero _
    field_simp

theorem integralMultiplicativeReduction_of_un (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hj : ¬ IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) {T N e : k} (h : HasUnitDiscriminant O (gam W) T N e) :
    ∃ C : VariableChange k, FormalGroupBadReduction.IntegralMultiplicativeReduction (TotallyRealModularity.pl k P hP) (C • W) := by
  have eq := valuation_comap_isEquiv_place_valuation (k := k) hP hO
  obtain ⟨c4, c6, t0, t1⟩ := facts hj
  have vT : (TotallyRealModularity.pl k P hP).valuation k T ≤ 1 := eq.le_one_iff_le_one.1 h.hT
  have vN : (TotallyRealModularity.pl k P hP).valuation k N ≤ 1 := eq.le_one_iff_le_one.1 h.hN
  have vD : (TotallyRealModularity.pl k P hP).valuation k (T ^ 2 - 4 * N) = 1 := eq.eq_one_iff_eq_one.1 h.hD
  obtain ⟨d, w, hd, hD, w0, hw⟩ : ∃ d w : k, (TotallyRealModularity.pl k P hP).valuation k d ≤ 1 ∧ (TotallyRealModularity.pl k P hP).valuation k (1 + 4 * d) = 1 ∧ w ≠ 0 ∧
      w ^ 2 * (1 + 4 * d) = gam W := by
    have D0 : T ^ 2 - 4 * N ≠ 0 := fun c => by rw [c, _root_.map_zero] at vD; exact zero_ne_one vD
    by_cases c : (TotallyRealModularity.pl k P hP).valuation k T = 1
    · have T0 : T ≠ 0 := fun q => by rw [q, _root_.map_zero] at c; exact zero_ne_one c
      refine ⟨-N / T ^ 2, T / e, ?_, ?_, div_ne_zero T0 h.e0, ?_⟩
      · rw [map_div₀, Valuation.map_neg, map_pow, c, one_pow, div_one]; exact vN
      · have : 1 + 4 * (-N / T ^ 2) = (T ^ 2 - 4 * N) / T ^ 2 := by field_simp; ring
        rw [this, map_div₀, vD, map_pow, c, one_pow, div_one]
      · have : 1 + 4 * (-N / T ^ 2) = (T ^ 2 - 4 * N) / T ^ 2 := by field_simp; ring
        rw [this, h.eq]
        have := h.e0
        field_simp
    · have cT : (TotallyRealModularity.pl k P hP).valuation k T < 1 := lt_of_le_of_ne vT c
      have T2 : (TotallyRealModularity.pl k P hP).valuation k (T ^ 2) < 1 := by
        rw [map_pow]; exact pow_lt_one₀ zero_le cT two_ne_zero
      have v1 : (TotallyRealModularity.pl k P hP).valuation k (4 * N) = 1 := by
        rw [show 4 * N = -(T ^ 2 - 4 * N) + T ^ 2 by ring, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, vD]; exact T2),
          Valuation.map_neg, vD]
      have v4 : (TotallyRealModularity.pl k P hP).valuation k (4 : k) = 1 := by
        rw [map_mul] at v1
        by_contra q
        exact absurd v1 (mul_lt_one_of_lt_of_le (lt_of_le_of_ne (valuation_ofNat_le_one _ 4) q) vN).ne
      have f4 : (4 : k) ≠ 0 := by norm_num
      have e4 : 1 + 4 * ((T ^ 2 - 4 * N - 1) / 4) = T ^ 2 - 4 * N := by field_simp; ring
      refine ⟨(T ^ 2 - 4 * N - 1) / 4, e⁻¹, ?_, by rw [e4]; exact vD, inv_ne_zero h.e0, ?_⟩
      · rw [map_div₀, v4, div_one]
        exact Valuation.map_sub_le _ vD.le (map_one _).le
      · rw [e4, h.eq]
        have := h.e0
        field_simp
  have D0 : 1 + 4 * d ≠ 0 := fun c => by rw [c, _root_.map_zero] at hD; exact zero_ne_one hD
  have tw1 := twC W (Units.mk0 w w0) d c4 c6 D0 hw
  refine ⟨VariableChangeToTwistedCurve W (Units.mk0 w w0) d, ?_⟩
  rw [tw1]
  generalize hv : (TotallyRealModularity.pl k P hP).valuation k = ww at *
  have ht : tt W = W.Δ / W.c₆ ^ 2 := rfl
  rw [← ht]
  generalize tt W = t at *
  have t2 : ww (1728 * t) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_ofNat_le_one _ 1728)).trans_lt t1
  have t3 : ww (1 + 1728 * t) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  subst hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [TwistedParameterCurve]
  · exact hd
  · simp [TwistedParameterCurve]
  · simp only [TwistedParameterCurve, map_mul, map_pow, hD, one_pow, mul_one, Valuation.map_neg]
    exact mul_le_one' (valuation_ofNat_le_one _ 36) t1.le
  · simp only [TwistedParameterCurve, map_mul, map_pow, hD, one_pow, mul_one, Valuation.map_neg]
    exact t1.le
  · rw [Vd_c4_eq, map_mul, map_pow, hD, one_pow, one_mul, t3]
  · rw [Vd_discriminant_eq, map_mul, map_mul, map_pow, map_pow, hD, t3, one_pow, one_pow, one_mul, mul_one]
    exact t1
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Polynomial
open EllipticTateModule
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {k : Fld} [NumberField k] {W : WeierstrassCurve k} [W.IsElliptic] {P : Ideal Zb} {O : ValuationSubring Qb}

lemma dl_eq_one_iff {u : Qb} {g : G} : dl u g = 1 ↔ g u = u := by
  unfold dl
  split_ifs with c
  · simpa using c
  · simpa using c

lemma quadraticSign_mul {u : Qb} {γ : k} (hu : u ^ 2 = (algebraMap k Qb) γ) (u0 : u ≠ 0) {g h : G} (hg : g ∈ Gal k) (hh : h ∈ Gal k) : dl u (g * h) = dl u g * dl u h := by
  have pm : ∀ g ∈ Gal k, g u = u ∨ g u = -u := fun g hg => sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [← map_pow, hu]; exact hg γ)
  have ne : -u ≠ u := fun c => u0 (by linear_combination -c / 2)
  have ne' : ∀ f : G, f u = -u → f u ≠ u := fun f c => by rw [c]; exact ne
  have v1 : ∀ f : G, f u = u → dl u f = 1 := fun f c => if_pos c
  have v2 : ∀ f : G, f u = -u → dl u f = -1 := fun f c => if_neg (ne' f c)
  rcases pm g hg with a | a <;> rcases pm h hh with b | b
  · rw [v1 g a, v1 h b, v1 _ (by rw [AlgEquiv.mul_apply, b, a])]; rfl
  · rw [v1 g a, v2 h b, v2 _ (by rw [AlgEquiv.mul_apply, b, map_neg, a])]; rfl
  · rw [v2 g a, v1 h b, v2 _ (by rw [AlgEquiv.mul_apply, b, a])]; rfl
  · rw [v2 g a, v2 h b, v1 _ (by rw [AlgEquiv.mul_apply, b, map_neg, a, neg_neg])]; rfl

lemma eval_rel {V : WeierstrassCurve k} (c0 : V.c₄ ≠ 0) (x : k) : (pf V).eval x = V.c₄ * (x ^ 2 - (-V.a₁) * x +
    (-(54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) / V.c₄)) := by
  rw [splittingPolynomial_eval]; field_simp; ring

theorem mult_iff (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hj : ¬ IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) {u : Qb} (hu : u ^ 2 = algebraMap k Qb (gam W)) :
    (minEq W (TotallyRealModularity.pl k P hP)).HasMultiplicativeReduction ((TotallyRealModularity.pl k P hP).adicCompletionIntegers k) ↔
    ∀ g ∈ Ine P ⊓ Gal k, dl u g = 1 := by
  obtain ⟨c4, c6, t0, t1⟩ := facts hj
  have γ0 : gam W ≠ 0 := div_ne_zero (neg_ne_zero.2 c6) c4
  constructor
  · intro H g hg
    obtain ⟨C, hC, -⟩ := near _ W H
    exact dl_eq_one_iff.2 ((quadratic_data_of_multiplicative_reduction hP hO hC c4).ine hu hP hO hg)
  · intro h
    obtain ⟨T, N, e, hU⟩ := exists_un_of_inertia_fixes_sqrt hu γ0 hP hO fun g hg => dl_eq_one_iff.1 (h g hg)
    obtain ⟨C, hC⟩ := integralMultiplicativeReduction_of_un hP hO hj hU
    refine up _ W C hC ?_
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) W.isUnit_Δ.ne_zero

theorem split_iff (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hj : ¬ IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) {u : Qb} (hu : u ^ 2 = algebraMap k Qb (gam W)) :
    (minEq W (TotallyRealModularity.pl k P hP)).HasSplitMultiplicativeReduction ((TotallyRealModularity.pl k P hP).adicCompletionIntegers k) ↔
    ∀ g ∈ loc k P, dl u g = 1 := by
  obtain ⟨c4, c6, t0, t1⟩ := facts hj
  have e := valuation_comap_isEquiv_place_valuation (k := k) hP hO
  constructor
  · intro Hs g hg
    have H := Hs.toHasMultiplicativeReduction
    obtain ⟨C, hC, hS⟩ := near _ W H
    obtain ⟨x, h1, h2⟩ := hS.1 Hs
    have c0 : (C • W).c₄ ≠ 0 := fun c => by
      have := hC.c₄
      rw [c, _root_.map_zero] at this
      exact zero_ne_one this
    rw [eval_rel c0, map_mul, hC.c₄, one_mul] at h2
    exact dl_eq_one_iff.2 ((quadratic_data_of_multiplicative_reduction hP hO hC c4).dec hu hP hO (e.le_one_iff_le_one.2 h1) (e.lt_one_iff_lt_one.2 h2) hg)
  · intro h
    have H := (mult_iff hP hO hj hu).2 fun g hg => h g ⟨Ine_le_Dec P hg.1, hg.2⟩
    obtain ⟨C, hC, hS⟩ := near _ W H
    have c0 : (C • W).c₄ ≠ 0 := fun c => by
      have := hC.c₄
      rw [c, _root_.map_zero] at this
      exact zero_ne_one this
    obtain ⟨x, h1, h2⟩ := (quadratic_data_of_multiplicative_reduction hP hO hC c4).frob hu hP hO fun g hg => dl_eq_one_iff.1 (h g hg)
    refine hS.2 ⟨x, e.le_one_iff_le_one.1 h1, ?_⟩
    rw [eval_rel c0, map_mul, hC.c₄, one_mul]
    exact e.lt_one_iff_lt_one.1 h2
end TotallyRealModularity.FormalGroupBadReduction
namespace TotallyRealModularity
open FormalGroupBadReduction
theorem mulZ : TateModuleNonIntegralJ := by
  intro k _ W _ P hP hj
  obtain ⟨c4, c6, t0, t1⟩ := facts hj
  have γ0 : gam W ≠ 0 := div_ne_zero (neg_ne_zero.2 c6) c4
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k Qb (gam W)) two_pos
  have u0 : u ≠ 0 := fun c => γ0 ((map_eq_zero (algebraMap k Qb)).1 (by rw [← hu, c]; simp))
  obtain ⟨O, hO⟩ := GoodReductionValuationRing.exO hP
  have hu' : ((Units.mk0 u u0 : Qbˣ) : Qb) ^ 2 = algebraMap k Qb (gam W) := hu
  refine ⟨dl u, fun g hg h hh => quadraticSign_mul hu u0 hg.2 hh.2, ⟨IntermediateField.adjoin ℚ {u}, fd_adjoin u, fun g hg => dl_eq_one_iff.2 (mem_Gal_adjoin.1 hg.2)⟩,
    split_iff hP hO hj hu, mult_iff hP hO hj hu, ?_⟩
  intro l _ e ρ hl hT
  exact tate hP hO hj (Units.mk0 u u0) hu' hl e ρ hT
end TotallyRealModularity
end
end
