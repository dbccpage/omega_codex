import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.FinitelyGeneratedFields AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem exists_eq_open_mul_inertia_of_fix_rootsOfUnity {p : ℕ} [hp : Fact p.Prime] (O : OpenSubgroup (padicAbsGaloisGroup p)) : ∃ m, ¬ p ∣ m ∧ ∀ g : padicAbsGaloisGroup p, (∀ y : Qb p, y ^ m = 1 → g y = y) → ∃ o ∈ O, ∃ h ∈ padicInertiaSubgroup p, g = o * h := by
  have : Nonempty {m // ¬ p ∣ m} := ⟨⟨1, hp.out.not_dvd_one⟩⟩
  obtain ⟨m, h⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun m : {m // ¬ p ∣ m} => {g : padicAbsGaloisGroup p | ∀ y : Qb p, y ^ m.1 = 1 → g y = y})
    (fun m n => ⟨⟨m * n, fun o => (hp.out.dvd_mul.1 o).elim m.2 n.2⟩, fun g o y e => o y (by rw [pow_mul, e, one_pow]), fun g o y e => o y (by rw [pow_mul', e, one_pow])⟩)
    (fun m => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_setOf_galois_fixes y)
    (U := (O : Set (padicAbsGaloisGroup p)) * (padicInertiaSubgroup p : Set (padicAbsGaloisGroup p)))
    fun g o => (O.isOpen.mul_right).mem_nhds (Set.mem_mul.2 ⟨1, O.one_mem, g, mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.2 fun a m d e => Set.mem_iInter.1 o ⟨m, d⟩ a e, one_mul g⟩)
  exact ⟨m, m.2, fun g o => let ⟨a, b, c, d, e⟩ := Set.mem_mul.1 (h o); ⟨a, b, c, d, e.symm⟩⟩
theorem fd_four {p : ℕ} (p2 : 2 ≤ p) {i : ℕ} (h : p ^ i ≡ 1 [MOD p ^ 4 - 1]) : 4 ∣ i := by
  have a : p ^ 4 ≡ 1 [MOD p ^ 4 - 1] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).2 dvd_rfl |>.symm
  have b : p ^ (i % 4) ≡ 1 [MOD p ^ 4 - 1] := by
    have := (a.pow (i / 4)).mul_right (p ^ (i % 4))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at this
    exact this.symm.trans h
  have c : p ^ (i % 4) ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num)))
  have e : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left p2 3
  have f : 2 * p ^ 3 ≤ p ^ 4 := by rw [pow_succ p 3, mul_comm]; exact Nat.mul_le_mul_left _ p2
  have g := b.eq_of_lt_of_lt (by omega) (by omega)
  exact Nat.dvd_of_mod_eq_zero ((Nat.pow_eq_one.1 g).resolve_left (by omega))
theorem fd_of : FrobeniusPowersDense₂ := fun p hp _ => by
  have p2 := hp.out.two_le
  have q1 : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) p2
  have : NeZero (p ^ 4 - 1) := ⟨(Nat.sub_pos_of_lt q1).ne'⟩
  have : NeZero ((p ^ 4 - 1 : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt q1).ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ 4 - 1)
  obtain ⟨F, hF⟩ := exists_frobenius_padicAlgCl p
  refine ⟨⟨MulAction.stabilizer _ ξ, stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) ξ⟩, fun σ s O => ?_⟩
  replace s : σ ξ = ξ := s
  obtain ⟨m, d, h⟩ := exists_eq_open_mul_inertia_of_fix_rootsOfUnity O
  have k0 : 4 * m.totient ≠ 0 := mul_ne_zero (by norm_num) (Nat.totient_pos.2 (Nat.pos_of_ne_zero (ForallProSigmaSurfaceQuotients.l1_ne d))).ne'
  have l1 : 1 ≤ p ^ (4 * m.totient) := Nat.one_le_pow _ _ hp.out.pos
  have n1 : p ^ (4 * m.totient) - 1 + 1 = p ^ (4 * m.totient) := Nat.sub_add_cancel l1
  have dm : m ∣ p ^ (4 * m.totient) - 1 := (Nat.modEq_iff_dvd' l1).1 (by
    have := (Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 d)).pow 4
    rw [← pow_mul, one_pow, mul_comm] at this
    exact this.symm)
  have dq : p ^ 4 - 1 ∣ p ^ (4 * m.totient) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (p ^ 4) 1 m.totient
    rwa [← pow_mul, one_pow] at this
  have dN : ¬ p ∣ p ^ (4 * m.totient) - 1 := fun o => hp.out.not_dvd_one ((Nat.dvd_add_right o).1 (n1 ▸ dvd_pow_self p k0))
  generalize p ^ (4 * m.totient) - 1 = N at dm dq dN
  have : NeZero N := ⟨ForallProSigmaSurfaceQuotients.l1_ne dN⟩
  have : NeZero (N : Qb p) := ⟨Nat.cast_ne_zero.2 (ForallProSigmaSurfaceQuotients.l1_ne dN)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) N
  obtain ⟨i, eσ⟩ := exists_galois_rootOfUnity_eq_pow_prime_pow σ dN hζ.pow_eq_one
  obtain ⟨c, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (ξ := ξ) (by obtain ⟨t, rfl⟩ := dq; rw [pow_mul, hξ.pow_eq_one, one_pow])
  have li : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp.out.pos
  obtain ⟨j, rfl⟩ := fd_four p2 ((Nat.modEq_iff_dvd' li).2 (hξ.dvd_of_pow_eq_one _ (mul_right_cancel₀ (hξ.ne_zero (Nat.sub_pos_of_lt q1).ne') (by
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel li]
    conv_rhs => rw [← s, map_pow, eσ]
    exact pow_right_comm _ _ _)))).symm
  have nζ : ‖ζ‖ = 1 := ForallProSigmaSurfaceQuotients.l1_n1 (ForallProSigmaSurfaceQuotients.l1_ne dN) (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have eF : (F ^ (4 * j)) ζ = ζ ^ p ^ (4 * j) := ForallProSigmaSurfaceQuotients.l1_eq dN (by rw [← map_pow, pow_right_comm, hζ.pow_eq_one, map_one, one_pow]) (by
    rw [norm_pow, nζ, one_pow]; exact norm_frobenius_pow_sub_lt_one p F hF _ ζ nζ.le)
  have eρ : (σ⁻¹ * F ^ (4 * j)) ζ = ζ := by
    rw [AlgEquiv.mul_apply, eF, ← eσ, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  obtain ⟨o, oO, η, ηH, e⟩ := h _ fun y u => by
    obtain ⟨t, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y) (by obtain ⟨t, rfl⟩ := dm; rw [pow_mul, u, one_pow])
    rw [map_pow, eρ]
  refine ⟨o, oO, j, fun a n => ?_⟩
  rw [show σ * o = F ^ (4 * j) * η⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e, mul_inv_cancel_left], AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((F ^ (4 * j)) a)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (norm_frobenius_pow_sub_lt_one p F hF _ a n))
  rw [← map_sub, norm_algEquiv_padicAlgCl]
  exact (mem_padicInertiaSubgroup_iff _).1 (inv_mem ηH) a n
end ProPGrothendieck.CurvesOverTowers
