import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace ModularityOverCMFields
def HasIsobaricEpsilonExponent {k : Fld} [NumberField k] (A : AutomorphicTensorProduct.Isob k) (v : TotallyRealModularity.Pl k) (m : ℝ) : Prop :=
  ∃ c : ℂ, ∀ s, WeilDeligneTheory.epsPsi (ptV k v) (WeilDeligneTheory.psi (ptV k v)) (LocalLanglandsCorrespondence.parI (ptV k v) A) s =
    c * ((ptV k v).q : ℂ) ^ (-((m : ℂ) * s))
def IsobaricFunctionalEquationConductor : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (A : AutomorphicTensorProduct.Isob k) (m : TotallyRealModularity.Pl k → ℝ), AutomorphicTensorProduct.Unit A →
  AutomorphicTensorProduct.rank A = 2 → (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) → (∀ᶠ v in Filter.cofinite, (AutomorphicTensorProduct.satI A v).prod = 1) →
  (∀ v, HasIsobaricEpsilonExponent A v (m v)) → (Function.support m).Finite ∧
  ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k => (ParameterLFactorInv (LocalLanglandsCorrespondence.parI (ptV k v) A) s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) *
      Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧ ∀ s, Λ (1 - s) = w * Λ s
def EpsilonExponentSemistableCM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : AutomorphicTensorProduct.Isob k),
  IsIsobaricModular k W A → ∀ v, (TotallyRealModularity.Good W v → HasIsobaricEpsilonExponent A v (2 * TotallyRealModularity.nP v)) ∧
    ((TotallyRealModularity.minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) → HasIsobaricEpsilonExponent A v (1 + 2 * TotallyRealModularity.nP v))
def ExpPMc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : AutomorphicTensorProduct.Isob k),
  IsIsobaricModular k W A → ∀ v, ¬ TotallyRealModularity.IsJIntegralAt₂ W v → (TotallyRealModularity.minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k) →
    (2 : 𝓞 k) ∉ v.asIdeal → HasIsobaricEpsilonExponent A v (2 + 2 * TotallyRealModularity.nP v)
def ExpPGc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : AutomorphicTensorProduct.Isob k),
  IsIsobaricModular k W A → ∀ v, TotallyRealModularity.IsJIntegralAt₂ W v → (TotallyRealModularity.minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k) →
    (6 : 𝓞 k) ∉ v.asIdeal → HasIsobaricEpsilonExponent A v (2 + 2 * TotallyRealModularity.nP v)
end ModularityOverCMFields
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
noncomputable section
namespace ModularityOverCMFields.ConductorCMIntermediate
open ModularityOverCMFields.Z ModularityOverCMFields.ManyPrimesSelection

def om (Q n l : ℕ) : ℕ := orderOf ((Q : ℕ) : ZMod (l ^ 2 * n))

def ParameterPowerCondition (Q : ℕ) (S : ℂ) (ε : ℤ) (a : ℂ) (n l : ℕ) [Fact l.Prime] : Prop :=
  ¬ l ∣ Q ∧ 0 < om Q n l ∧
    (‖a‖ = 1 ∨ (a ^ 2) ^ om Q n l = (Q : ℂ) ^ om Q n l ∨ (a⁻¹ ^ 2) ^ om Q n l = (Q : ℂ) ^ om Q n l) ∧
    ∀ ι : Ql l ≃+* ℂ, ∃ c₀ : Ol l, (ι (c₀ : Ql l) = (S * a) ^ om Q n l ∨ ι (c₀ : Ql l) = (S * a⁻¹) ^ om Q n l) ∧
      (‖(c₀ : Ql l) - ((ε : Ql l) * (Q : Ql l)) ^ om Q n l‖ < 1 ∨ ‖(c₀ : Ql l) - (ε : Ql l) ^ om Q n l‖ < 1)

theorem many_mono {p p' : ∀ (_ l : ℕ) [Fact l.Prime], Prop} (h : Many p)
    (H : ∀ (n l : ℕ) [Fact l.Prime], p n l → p' n l) : Many p' := by
  obtain ⟨N, b₀, B, fd, gal, X⟩ := h
  refine ⟨N, b₀, B, fd, gal, fun n np nb c => ?_⟩
  obtain ⟨b, hb⟩ := X n np nb c
  exact ⟨b, fun l _ lb sp r => H n l (hb l lb sp r)⟩

theorem odd_order_of_coprime {Q n l : ℕ} (hc : Nat.Coprime (l ^ 2) n) (ol : Odd (orderOf (Q : ZMod (l ^ 2))))
    (on : Odd (orderOf (Q : ZMod (n ^ 2)))) : Odd (om Q n l) := by
  set m₁ := orderOf (Q : ZMod (l ^ 2))
  set m₂ := orderOf (Q : ZMod (n ^ 2))
  have e1 : ((Q ^ (m₁ * m₂) : ℕ) : ZMod (l ^ 2)) = ((1 : ℕ) : ZMod (l ^ 2)) := by
    push_cast; rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have e2 : ((Q ^ (m₁ * m₂) : ℕ) : ZMod (n ^ 2)) = ((1 : ℕ) : ZMod (n ^ 2)) := by
    push_cast; rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have f1 := (ZMod.natCast_eq_natCast_iff _ _ _).1 e1
  have f2 := ((ZMod.natCast_eq_natCast_iff _ _ _).1 e2).of_dvd (Dvd.intro_left (n ^ 1) (by ring) : n ∣ n ^ 2)
  have f3 := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨f1, f2⟩
  have f4 := (ZMod.natCast_eq_natCast_iff _ _ _).2 f3
  have f5 : (Q : ZMod (l ^ 2 * n)) ^ (m₁ * m₂) = 1 := by push_cast at f4; exact f4
  exact Odd.of_dvd_nat (ol.mul on) (orderOf_dvd_of_pow_eq_one f5)

section
variable {l : ℕ} [Fact l.Prime]

theorem norm_dvd {z : ℤ} (h : (l : ℤ) ∣ z) : ‖(z : Ql l)‖ < 1 := by
  have e : (z : Ql l) = algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) := by simp
  rw [e, norm_algebraMap']
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := l) z).2 h
  rw [← PadicInt.padic_norm_e_of_padicInt] at this
  simpa using this

theorem near_Q {Q n : ℕ} : ‖(Q : Ql l) ^ om Q n l - 1‖ < 1 := by
  have e : (Q : ZMod (l ^ 2 * n)) ^ om Q n l = 1 := pow_orderOf_eq_one _
  have e1 : (((Q ^ om Q n l : ℕ) : ℤ) : ZMod (l ^ 2 * n)) = ((1 : ℤ) : ZMod (l ^ 2 * n)) := by
    push_cast; exact e
  have e2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e1
  have e3 : (l : ℤ) ∣ ((Q ^ om Q n l : ℕ) : ℤ) - 1 := by
    have : (l : ℤ) ∣ ((l ^ 2 * n : ℕ) : ℤ) := by push_cast; exact ⟨l * n, by ring⟩
    have := this.trans e2
    rwa [← dvd_neg, neg_sub] at this
  have := norm_dvd e3
  push_cast at this
  exact this

theorem inv_near {y : Ql l} {m : ℕ} (hy : ‖y‖ = 1) (h : ‖y ^ m - 1‖ < 1) : ‖y⁻¹ ^ m - 1‖ < 1 := by
  have := div_near (x := 1) (y := y ^ m) (by rw [norm_pow, hy, one_pow]) (by rw [norm_sub_rev]; exact h)
  rwa [one_div, ← inv_pow] at this

theorem fin2 (ι : Ql l ≃+* ℂ) {Q m : ℕ} {ε : ℤ} {A A' : ℂ} (hl : ¬ l ∣ Q) (hm : 0 < m) (he : ε = 1 ∨ ε = -1)
    (hAA : A * A' = Q) (c₀ : Ql l) (h1 : ι c₀ = A ^ m ∨ ι c₀ = A' ^ m)
    (h2 : ‖c₀ - ((ε : Ql l) * Q) ^ m‖ < 1 ∨ ‖c₀ - (ε : Ql l) ^ m‖ < 1) :
    ‖ι.symm A‖ = 1 ∧ (‖(ι.symm A / ((ε : Ql l) * Q)) ^ m - 1‖ < 1 ∨ ‖((ε : Ql l) / ι.symm A) ^ m - 1‖ < 1) := by
  have nε : ‖(ε : Ql l)‖ = 1 := by rcases he with rfl | rfl <;> simp
  have ee : (ε : Ql l) * ε = 1 := by rcases he with rfl | rfl <;> simp
  have nQ := norm_unit (l := l) hl
  have na : ‖(ε : Ql l) * Q‖ = 1 := by rw [norm_mul, nε, nQ, one_mul]
  have nc : ‖c₀‖ = 1 := by
    rcases h2 with g | g
    · exact norm_eq_of g (by rw [norm_pow, na, one_pow])
    · exact norm_eq_of g (by rw [norm_pow, nε, one_pow])
  have eB : ι.symm A * ι.symm A' = (Q : Ql l) := by rw [← map_mul, hAA, map_natCast]
  have nq : ‖ι.symm A‖ * ‖ι.symm A'‖ = 1 := by rw [← norm_mul, eB, nQ]
  have e1 : c₀ = ι.symm A ^ m ∨ c₀ = ι.symm A' ^ m := by
    rcases h1 with h | h
    · left; rw [← map_pow, ← h, RingEquiv.symm_apply_apply]
    · right; rw [← map_pow, ← h, RingEquiv.symm_apply_apply]
  have nA : ‖ι.symm A‖ = 1 := by
    rcases e1 with e | e
    · rw [e, norm_pow] at nc
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 nc
    · rw [e, norm_pow] at nc
      rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 nc, mul_one] at nq
      exact nq
  have A0 : ι.symm A ≠ 0 := norm_ne_zero_iff.1 (by rw [nA]; exact one_ne_zero)
  have ε0 : (ε : Ql l) ≠ 0 := norm_ne_zero_iff.1 (by rw [nε]; exact one_ne_zero)
  refine ⟨nA, ?_⟩
  have C := cong (a := (ε : Ql l) * Q) (b := (ε : Ql l)) (u := ι.symm A) (c := c₀) (m := m) na nε nA ?_ h2
  · rcases C with C | C
    · exact Or.inl C
    · right
      have := inv_near (y := ι.symm A / (ε : Ql l)) (by rw [norm_div, nA, nε, div_one]) C
      rwa [inv_div] at this
  · rcases e1 with e | e
    · exact Or.inl e
    · right
      rw [e]; congr 1
      rw [eq_div_iff A0, mul_comm, eB, mul_right_comm, ee, one_mul]

theorem fin3 (h2 : ¬ l ∣ 2) {Q m : ℕ} {ε η : ℤ} (he : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1) (hm : Odd m)
    (hQ : ‖(Q : Ql l) ^ m - 1‖ < 1) (c : Ql l) (h1 : c = (η : Ql l) ^ m ∨ c = ((η : Ql l) * Q) ^ m)
    (h3 : ‖c - ((ε : Ql l) * Q) ^ m‖ < 1 ∨ ‖c - (ε : Ql l) ^ m‖ < 1) : η = ε := by
  have pε : (ε : Ql l) ^ m = ε := by rcases he with rfl | rfl <;> simp [hm.neg_one_pow]
  have pη : (η : Ql l) ^ m = η := by rcases hη with rfl | rfl <;> simp [hm.neg_one_pow]
  have nε : ‖(ε : Ql l)‖ = 1 := by rcases he with rfl | rfl <;> simp
  have nη : ‖(η : Ql l)‖ = 1 := by rcases hη with rfl | rfl <;> simp
  have add1 : ∀ x y : Ql l, ‖x‖ < 1 → ‖y‖ < 1 → ‖x + y‖ < 1 := fun x y hx hy =>
    (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  have key : ∀ y z : Ql l, ‖y - 1‖ < 1 → ‖z - 1‖ < 1 → ‖(η : Ql l) * y - ε * z‖ < 1 → ‖(η : Ql l) - ε‖ < 1 := by
    intro y z hy hz h
    have e : (η : Ql l) - ε = ((η : Ql l) * y - ε * z) + (-(η * (y - 1)) + ε * (z - 1)) := by ring
    rw [e]
    refine add1 _ _ h (add1 _ _ ?_ ?_)
    · rw [norm_neg, norm_mul, nη, one_mul]; exact hy
    · rw [norm_mul, nε, one_mul]; exact hz
  have o1 : ‖(1 : Ql l) - 1‖ < 1 := by simp
  have H : ‖(η : Ql l) - ε‖ < 1 := by
    rcases h1 with rfl | rfl <;> rcases h3 with h | h
    · exact key 1 _ o1 hQ (by rw [mul_one]; rw [mul_pow, pε, pη] at h; exact h)
    · exact key 1 1 o1 o1 (by rw [mul_one, mul_one]; rw [pε, pη] at h; exact h)
    · exact key _ _ hQ hQ (by rw [mul_pow, mul_pow, pε, pη] at h; exact h)
    · exact key _ 1 hQ o1 (by rw [mul_one]; rw [mul_pow, pη, pε] at h; exact h)
  by_contra hne
  have n2 := norm_unit (l := l) h2
  have : ‖(η : Ql l) - ε‖ = 1 := by
    rcases he with rfl | rfl <;> rcases hη with rfl | rfl
    · exact absurd rfl hne
    · have : ((-1 : ℤ) : Ql l) - ((1 : ℤ) : Ql l) = -((2 : ℕ) : Ql l) := by push_cast; ring
      rw [this, norm_neg, n2]
    · have : ((1 : ℤ) : Ql l) - ((-1 : ℤ) : Ql l) = ((2 : ℕ) : Ql l) := by push_cast; ring
      rw [this, n2]
    · exact absurd rfl hne
  linarith
end

theorem hyp2 (j : Qb →+* ℂ) {Q : ℕ} (hQ : 1 < Q) {a : ℂ} (ha1 : ‖a‖ = 1) (x : Fin 2 → Qb)
    (hx : ∀ i, x i ≠ 1) (h0 : j (x 0) ^ 2 * Q = a ^ 2) (h1 : j (x 1) ^ 2 * Q = a⁻¹ ^ 2) :
    (∀ i, x i ≠ 1 ∧ ∀ m k : ℤ, m ≠ 0 → x i ^ m = (Q : Qb) ^ k → k = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ i, x i ^ (2 * k) * (Q : Qb) ^ k = 1 := by
  have F : ∀ i, ∃ u : ℂ, j (x i) ^ 2 * Q = u ∧ ‖u‖ = 1 ∧ (∀ M : ℕ, a ^ M = 1 → u ^ M = 1) ∧
      ∀ n : ℕ, u ^ n = 1 → a ^ (2 * n) = 1 := Fin.forall_fin_two.2
    ⟨⟨a ^ 2, h0, by simp [ha1], fun M e => by rw [← pow_mul, mul_comm, pow_mul, e, one_pow],
      fun n e => by rw [pow_mul]; exact e⟩,
     ⟨a⁻¹ ^ 2, h1, by simp [ha1], fun M e => by rw [← pow_mul, mul_comm, pow_mul, inv_pow, e]; simp,
      fun n e => by rw [← pow_mul, inv_pow] at e; exact inv_eq_one.1 e⟩⟩
  have Qr : (1 : ℝ) < Q := by exact_mod_cast hQ
  have Q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have nQ : ∀ e : ℤ, ‖(Q : ℂ) ^ e‖ = 1 → e = 0 := fun e he => by
    rw [norm_zpow, Complex.norm_natCast] at he
    exact (zpow_eq_one_iff_right₀ (by positivity) Qr.ne').1 he
  by_cases T : ∃ M : ℕ, 0 < M ∧ a ^ M = 1
  · obtain ⟨M, hM, hT⟩ := T
    right
    refine ⟨M, hM, fun i => ?_⟩
    obtain ⟨u, hu, -, t1, -⟩ := F i
    apply j.injective
    rw [map_one, map_mul, map_pow, map_pow, map_natCast, pow_mul, ← mul_pow, hu, t1 M hT]
  · left
    intro i
    refine ⟨hx i, fun M k hM e => ?_⟩
    exfalso
    obtain ⟨u, hu, nu, -, t2⟩ := F i
    have e' := congrArg j e
    rw [map_zpow₀, map_zpow₀, map_natCast] at e'
    have h3 : u ^ M = (Q : ℂ) ^ (2 * k + M) := by
      rw [← hu, mul_zpow, zpow_add₀ Q0, zpow_mul, ← zpow_natCast (j (x i)) 2, ← zpow_mul, mul_comm ((2 : ℕ) : ℤ) M,
        zpow_mul, e', zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      norm_num
      rw [mul_comm k 2, mul_comm]
    have n4 : ‖(Q : ℂ) ^ (2 * k + M)‖ = 1 := by rw [← h3, norm_zpow, nu]; simp
    rw [nQ _ n4, zpow_zero] at h3
    have h5 : u ^ M.natAbs = 1 := by
      rcases Int.natAbs_eq M with e5 | e5
      · rw [e5, zpow_natCast] at h3; simpa using h3
      · rw [e5, zpow_neg, zpow_natCast, inv_eq_one] at h3; simpa using h3
    exact T ⟨2 * M.natAbs, by have := Int.natAbs_pos.2 hM; omega, t2 _ h5⟩
end ModularityOverCMFields.ConductorCMIntermediate
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
noncomputable section
namespace ModularityOverCMFields.ConductorCMIntermediate
open ModularityOverCMFields.Z ModularityOverCMFields.ManyPrimesSelection

theorem step1 (kum : KummerSupportProblemTwoElements) (chb : ChebotarevBoundedPrimePart) (io : PadicComplexIsoExists) {Q : ℕ} {S a : ℂ} {ε : ℤ} (hQ : 1 < Q) (hS : S ^ 2 = Q)
    (ha : a ≠ 0) (ha1 : ‖a‖ = 1) (he : ε = 1 ∨ ε = -1) (hM : Many fun n l _ => ParameterPowerCondition Q S ε a n l) :
    a = ε * S ∨ a = ε / S := by
  have Q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have S0 : S ≠ 0 := fun e => Q0 (by rw [← hS, e]; simp)
  have E2 : (ε : ℂ) ^ 2 = 1 := by rcases he with rfl | rfl <;> simp
  have E0 : (ε : ℂ) ≠ 0 := by rcases he with rfl | rfl <;> simp
  set A : ℂ := S * a with hA
  have A0 : A ≠ 0 := mul_ne_zero S0 ha
  have hAA : A * (S * a⁻¹) = Q := by
    rw [← hS, hA]; field_simp
  obtain ⟨n0, l0, i0, hl0, hm0, -, hι0⟩ := many_ex chb hM
  have alg : IsAlgebraic ℚ A := io.2.1 l0 A A0 fun ι => by
    obtain ⟨c₁, h1, h2⟩ := hι0 ι
    exact (fin2 ι hl0 hm0 he hAA c₁ h1 h2).1
  obtain ⟨j, hj⟩ := io.2.2
  obtain ⟨A₀, eA⟩ := hj A alg
  have A00 : A₀ ≠ 0 := by
    rintro rfl
    exact A0 (by rw [← eA, map_zero])
  have ε0 : (ε : Qb) ≠ 0 := by rcases he with rfl | rfl <;> simp
  have Q00 : (Q : Qb) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  by_contra hne
  obtain ⟨ne1, ne2⟩ := not_or.1 hne
  obtain ⟨x, hxd⟩ : ∃ x : Fin 2 → Qb, x = ![A₀ / ((ε : Qb) * Q), (ε : Qb) / A₀] := ⟨_, rfl⟩
  have x0 : x 0 = A₀ / ((ε : Qb) * Q) := by rw [hxd]; rfl
  have x1 : x 1 = (ε : Qb) / A₀ := by rw [hxd]; rfl
  have hx0 : j (x 0) = A / ((ε : ℂ) * Q) := by
    rw [x0, map_div₀, map_mul, map_intCast, map_natCast, eA]
  have hx1 : j (x 1) = (ε : ℂ) / A := by
    rw [x1, map_div₀, map_intCast, eA]
  have hx : ∀ i, x i ≠ 1 := Fin.forall_fin_two.2
    ⟨fun e => ne1 (by
      rw [e, map_one] at hx0
      have h := (div_eq_one_iff_eq (mul_ne_zero E0 Q0)).1 hx0.symm
      refine mul_left_cancel₀ S0 ?_
      rw [← hA, h, ← hS]; ring),
     fun e => ne2 (by
      rw [e, map_one] at hx1
      have h := (div_eq_one_iff_eq A0).1 hx1.symm
      refine eq_div_of_mul_eq S0 ?_
      rw [h, hA]; ring)⟩
  have H := hyp2 j hQ ha1 x hx
    (by rw [hx0, hA, div_pow, mul_pow, mul_pow, hS, E2, one_mul]; field_simp)
    (by rw [hx1, hA, div_pow, mul_pow, hS, E2, inv_pow]; field_simp)
  obtain ⟨N₁, b₀, B, fd₁, gal₁, HM⟩ := hM
  obtain ⟨N, fd, gal, le, mA, -⟩ := exN N₁ A₀ A₀ fd₁
  have hxN : ∀ i, x i ∈ N ∧ x i ≠ 0 := Fin.forall_fin_two.2
    ⟨by rw [x0]; exact ⟨div_mem mA (mul_mem (intCast_mem N ε) (natCast_mem N Q)),
        div_ne_zero A00 (mul_ne_zero ε0 Q00)⟩,
     by rw [x1]; exact ⟨div_mem (intCast_mem N ε) mA, div_ne_zero ε0 A00⟩⟩
  obtain ⟨n, N', σ, b₁, np, nb, NN, fd', gal', hσ, K⟩ := kum Q b₀ N x hQ fd gal hxN H
  obtain ⟨c₂, hc₂⟩ := chb N N' σ B gal NN gal' fd' hσ
  obtain ⟨b, hb⟩ := HM n np nb c₂
  obtain ⟨l, lp, lb, spl, hrr, 𝔓, φ, hmx, hl𝔓, hfr, hφ⟩ := hc₂ (max b b₁)
  have fl : Fact l.Prime := ⟨lp⟩
  obtain ⟨hl, hm, -, hιl⟩ := hb l (lt_of_le_of_lt (le_max_left _ _) lb)
    (fun P hP hp => (spl P hP hp).trans (IntermediateField.fixingSubgroup_antitone le)) hrr
  obtain ⟨ι, e, he', hemb⟩ := io.1 l 𝔓 j hmx hl𝔓
  have hat : At l 𝔓 φ e := ⟨hmx, hl𝔓, hfr, hemb⟩
  have K' := K l 𝔓 φ e (lt_of_le_of_lt (le_max_right _ _) lb) hat hφ
  obtain ⟨c₁, h1, h2⟩ := hιl ι
  obtain ⟨-, fin⟩ := fin2 ι hl hm he hAA c₁ h1 h2
  have sy : ι.symm A = e A₀ := by rw [← eA, ← he', RingEquiv.symm_apply_apply]
  rw [sy] at fin
  rcases fin with f | f
  · refine K' 0 ?_
    rw [x0, map_div₀, map_mul, map_intCast, map_natCast]; exact f
  · refine K' 1 ?_
    rw [x1, map_div₀, map_intCast]; exact f

theorem step2 (chb : ChebotarevBoundedPrimePart) (io : PadicComplexIsoExists) (odl : TotallyRealModularity.OddOrderPrimesChebotarev) {Q : ℕ} {S a : ℂ} {ε η : ℤ} (hQ : 1 < Q)
    (he : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1)
    (hA : (S * a = η ∧ S * a⁻¹ = η * Q) ∨ (S * a = η * Q ∧ S * a⁻¹ = η))
    (hM : Many fun n l _ => ParameterPowerCondition Q S ε a n l) : η = ε := by
  obtain ⟨N₁, b₀, B, fd, gal, HM⟩ := hM
  obtain ⟨N', σ, le, fd', gal', hσ, HO⟩ := odl Q N₁ hQ fd gal
  obtain ⟨cn, hcn⟩ := chb N₁ N' σ ∅ gal le gal' fd' hσ
  obtain ⟨n, np, nb, -, -, 𝔓n, φn, mxn, hn𝔓, frn, hφn⟩ := hcn (b₀ + 2 * Q)
  have on := HO n 𝔓n φn np (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) mxn hn𝔓 frn hφn
  obtain ⟨c, hc⟩ := chb N₁ N' σ B gal le gal' fd' hσ
  obtain ⟨b, hb⟩ := HM n np (by omega) c
  obtain ⟨l, lp, lb, spl, hrr, 𝔓, φ, mx, hl𝔓, fr, hφ⟩ := hc (b + 2 * Q + n)
  have ol := HO l 𝔓 φ lp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) mx hl𝔓 fr hφ
  haveI : Fact l.Prime := ⟨lp⟩
  obtain ⟨hl, hm, -, hι⟩ := hb l (by omega) spl hrr
  obtain ⟨j, -⟩ := io.2.2
  obtain ⟨ι, -, -, -⟩ := io.1 l 𝔓 j mx hl𝔓
  obtain ⟨c₀, h1, h2⟩ := hι ι
  have cop : Nat.Coprime (l ^ 2) n := Nat.Coprime.pow_left 2 ((Nat.coprime_primes lp np).2 (by omega))
  have mo := odd_order_of_coprime cop ol on
  have c1 : (c₀ : Ql l) = (η : Ql l) ^ om Q n l ∨ (c₀ : Ql l) = ((η : Ql l) * Q) ^ om Q n l := by
    have e1 : ι ((η : Ql l) ^ om Q n l) = (η : ℂ) ^ om Q n l := by rw [map_pow, map_intCast]
    have e2 : ι (((η : Ql l) * Q) ^ om Q n l) = ((η : ℂ) * Q) ^ om Q n l := by
      rw [map_pow, map_mul, map_intCast, map_natCast]
    rcases hA with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rw [p1, p2, ← e1, ← e2] at h1 <;> rcases h1 with h | h
    · exact Or.inl (ι.injective h)
    · exact Or.inr (ι.injective h)
    · exact Or.inr (ι.injective h)
    · exact Or.inl (ι.injective h)
  exact fin3 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) he hη mo near_Q _ c1 h2

theorem sq_roots {y S : ℂ} (h : y ^ 2 = S ^ 2) : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ y = η * S := by
  have h0 : (y - S) * (y + S) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with e | e
  · exact ⟨1, Or.inl rfl, by push_cast; linear_combination e⟩
  · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination e⟩

theorem aux {y S : ℂ} {η : ℤ} {Q : ℕ} (hS : S ^ 2 = Q) (S0 : S ≠ 0) (hη : η = 1 ∨ η = -1) (e : y = η * S) :
    S * y = η * Q ∧ S * y⁻¹ = η := by
  subst e
  constructor
  · rw [← hS]; ring
  · rcases hη with rfl | rfl <;> push_cast <;> field_simp

theorem eq_mul_or_eq_div_of_parameterPowerCondition (kum : KummerSupportProblemTwoElements) (chb : ChebotarevBoundedPrimePart) (io : PadicComplexIsoExists) (odl : TotallyRealModularity.OddOrderPrimesChebotarev) {Q : ℕ} {S a : ℂ} {ε : ℤ} (hQ : 1 < Q)
    (hS : S ^ 2 = Q) (ha : a ≠ 0) (he : ε = 1 ∨ ε = -1)
    (lo : ‖a‖ ≠ 1 → (∃ f : ℕ, 0 < f ∧ ((a ^ 2) ^ f = (Q : ℂ) ^ f ∨ (a⁻¹ ^ 2) ^ f = (Q : ℂ) ^ f)) →
      a ^ 2 = Q ∨ a⁻¹ ^ 2 = Q) (hM : Many fun n l _ => ParameterPowerCondition Q S ε a n l) : a = ε * S ∨ a = ε / S := by
  by_cases h1 : ‖a‖ = 1
  · exact step1 kum chb io hQ hS ha h1 he hM
  have Q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have S0 : S ≠ 0 := fun e => Q0 (by rw [← hS, e]; simp)
  obtain ⟨n0, l0, i0, hl0, hm0, dich, -⟩ := many_ex chb hM
  rcases lo h1 ⟨_, hm0, dich.resolve_left h1⟩ with e | e
  · obtain ⟨η, hη, ea⟩ := sq_roots (e.trans hS.symm)
    obtain ⟨p1, p2⟩ := aux hS S0 hη ea
    left
    rw [ea, step2 chb io odl hQ he hη (Or.inr ⟨p1, p2⟩) hM]
  · obtain ⟨η, hη, ea⟩ := sq_roots (e.trans hS.symm)
    obtain ⟨p1, p2⟩ := aux hS S0 hη ea
    rw [inv_inv] at p2
    right
    have := step2 chb io odl hQ he hη (Or.inl ⟨p2, p1⟩) hM
    rw [← this]
    refine eq_div_of_mul_eq S0 ?_
    rw [mul_comm, p2]
end ModularityOverCMFields.ConductorCMIntermediate

namespace ModularityOverCMFields.Zz
open ModularityOverCMFields.Z ModularityOverCMFields.ConductorCMIntermediate
theorem eigenvalues_nonintegral_j : ZEmOf := by
  intro kum chb io odl lo zc K _ _ W _ hB π hW hMt P hP δ hJ hT g d a hD hd hE
  have M := zc K W hB π hW hMt P hP δ hJ hT g d a hD hd hE
  have hq : 1 < GaloisComparison.qq K P := by
    have := hP
    exact WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have hQ : 1 < GaloisComparison.qq K P ^ d := Nat.one_lt_pow hd.ne' hq
  have s2 : (((√(GaloisComparison.qq K P) : ℝ) : ℂ)) ^ 2 = GaloisComparison.qq K P := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have hS : ((((√(GaloisComparison.qq K P) : ℝ) : ℂ)) ^ d) ^ 2 = ((GaloisComparison.qq K P ^ d : ℕ) : ℂ) := by
    rw [← pow_mul, mul_comm, pow_mul, s2]; push_cast; rfl
  have he : ((δ g : ℤˣ) : ℤ) = 1 ∨ ((δ g : ℤˣ) : ℤ) = -1 := by
    rcases Int.units_eq_one_or (δ g) with h | h <;> rw [h] <;> simp
  have M' : Many fun n l _ => ParameterPowerCondition (GaloisComparison.qq K P ^ d) ((((√(GaloisComparison.qq K P) : ℝ) : ℂ)) ^ d) (δ g : ℤ) a n l :=
    many_mono M fun n l _ ⟨h1, h2, h3, h4⟩ => ⟨fun e => h1 ((Fact.out : l.Prime).dvd_of_dvd_pow e), h2,
      by simpa [om, Z.od] using h3, fun ι => by
        obtain ⟨c₀, p1, p2⟩ := h4 ι
        refine ⟨c₀, p1, ?_⟩
        simpa [om, Z.od] using p2⟩
  exact eq_mul_or_eq_div_of_parameterPowerCondition kum chb io odl hQ hS hE.1 he (fun h1 ⟨f, hf, e⟩ =>
    by
      have := lo K π hW P hP g d a hD hd hE h1 ⟨f, hf, by simpa using e⟩
      simpa using this) M'
end ModularityOverCMFields.Zz
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob cf satI)
open TotallyRealModularity (pl SphericalWithParameterAt sE minEq IsJIntegralAt₂)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace ModularityOverCMFields.LocalParameterMatching
variable {k : Fld} [NumberField k]
theorem pl_ptV_eq_self (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) : pl k (WeilDeligneTheory.ptV k v).P (WeilDeligneTheory.ptV k v).max = v :=
  IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV k v).ov
theorem par_mk (fd : FiniteDimensional ℚ k) {v₁ v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (e : v₁ = v₂) (P : Ideal Zb)
    (m : P.IsMaximal) (o₁ o₂) (π : Cusp k (Fin 2)) (s : ℂ) :
    ParameterLFactorInv (Cusp.par (WeilDeligneTheory.Pt.mk k fd v₁ P m o₁) π) s = ParameterLFactorInv (Cusp.par (WeilDeligneTheory.Pt.mk k fd v₂ P m o₂) π) s := by
  subst e; rfl
theorem parameterLFactorInv_cusp_eq_isobaric (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) (π : Cusp k (Fin 2)) (s : ℂ) :
    ParameterLFactorInv (Cusp.par (pt k (WeilDeligneTheory.ptV k v).P (WeilDeligneTheory.ptV k v).max) π) s = ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) {cf π two_pos}) s := by
  have e : LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) {cf π two_pos} = Cusp.par (WeilDeligneTheory.ptV k v) π := Multiset.singleton_bind _ _
  rw [e]
  exact par_mk _ (pl_ptV_eq_self v) _ _ _ _ π s
theorem rhs_eq (W : WeierstrassCurve k) [W.IsElliptic] {u v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (e : u = v) (s : ℂ) :
    (if (minEq W u).HasSplitMultiplicativeReduction (u.adicCompletionIntegers k) then 1 - (TotallyRealModularity.q u : ℂ) ^ (-(s + 1 / 2))
     else if (minEq W u).HasMultiplicativeReduction (u.adicCompletionIntegers k) then 1 + (TotallyRealModularity.q u : ℂ) ^ (-(s + 1 / 2))
     else 1) =
    (if (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers k) then 1 - (TotallyRealModularity.q v : ℂ) ^ (-(s + 1 / 2))
     else if (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) then 1 + (TotallyRealModularity.q v : ℂ) ^ (-(s + 1 / 2))
     else 1) := by
  subst e; rfl
theorem good_one (W : WeierstrassCurve k) [W.IsElliptic] {P : Ideal Zb} (hP : P.IsMaximal) (h : IsGoodAtConjugatePlaces W P) :
    TotallyRealModularity.Good W (pl k P hP) := by
  have key : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), Q = P → TotallyRealModularity.Good W (pl k Q hQ) → TotallyRealModularity.Good W (pl k P hP) := by
    intro Q hQ e g
    subst e
    exact g
  obtain ⟨h', g⟩ := h 1 (one_mem _)
  exact key _ h' (one_smul _ _) g
theorem match_of (W : WeierstrassCurve k) [W.IsElliptic] {π : Cusp k (Fin 2)} (hA : IsIsobaricModular k W {cf π two_pos}) (P : Ideal Zb)
    (hP : P.IsMaximal) (h : IsGoodAtConjugatePlaces W P) : SphericalWithParameterAt k (sE W) π P hP := by
  obtain ⟨a, b⟩ := hA.2.2.2 P hP (good_one W hP h)
  refine ⟨⟨hP, a _ (Multiset.mem_singleton_self _)⟩, ?_⟩
  have e : satI {cf π two_pos} (pt k P hP).v = AutomorphicTensorProduct.sat (π.loc (pt k P hP).v) := Multiset.singleton_bind _ _
  exact e.symm.trans b
theorem definedOver_map_algebraMap (W : WeierstrassCurve k) [W.IsElliptic] : EllipticTateModule.IsEllipticCurveOver k (W.map (algebraMap k Qb)) :=
  ⟨inferInstance, (W.a₁).2, (W.a₂).2, (W.a₃).2, (W.a₄).2, (W.a₆).2, by
    rw [WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero⟩
end ModularityOverCMFields.LocalParameterMatching
namespace ModularityOverCMFields.Zz
open ModularityOverCMFields.LocalParameterMatching in
theorem locMcOf : LocMcOf := by
  intro _ bc mz na ze fm k _ _ W _ A hA v hj s
  obtain ⟨nD, nA, π, rfl, w0⟩ := na k W A v hj hA
  have big : HasUniformlyBigImage k (W.map (algebraMap k Qb)) := bc k _ (definedOver_map_algebraMap W) nD nA
  have ev := pl_ptV_eq_self v
  have hj' : ¬ IsJIntegralAt₂ W (pl k (WeilDeligneTheory.ptV k v).P (WeilDeligneTheory.ptV k v).max) := by rwa [ev]
  obtain ⟨δ, -, -, -, -, hm⟩ := mz k W (WeilDeligneTheory.ptV k v).P (WeilDeligneTheory.ptV k v).max hj'
  have tri : Tri k (W.map (algebraMap k Qb)) (WeilDeligneTheory.ptV k v).P δ := fun l _ e ρ hl t => (hm l e ρ hl t).1
  have mt := match_of W hA
  have h := fm k W big π w0 _ (WeilDeligneTheory.ptV k v).max δ hj' tri (ze k W big π w0 mt _ (WeilDeligneTheory.ptV k v).max δ hj' tri) s
  exact (parameterLFactorInv_cusp_eq_isobaric v π s).symm.trans (h.trans (rhs_eq W ev s))
end ModularityOverCMFields.Zz
end
end
