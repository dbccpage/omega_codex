import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.HeisenbergPart02

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM Filter Topology

variable (p : ℕ) [Fact p.Prime]

theorem eps_pow_prime_pow (hE : GenusZeroDataExist p) (k : ℕ) : eps p k ^ p ^ k = 1 := by
  induction k with
  | zero => simpa using hE.1.1
  | succ k ih => rw [pow_succ', pow_mul, hE.1.2.2 k, ih]

theorem eps_pow_mod_prime_pow₂ (hE : GenusZeroDataExist p) (k n : ℕ) : eps p k ^ (n % p ^ k) = eps p k ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n (p ^ k)]
  rw [pow_add, pow_mul, eps_pow_prime_pow p hE, one_pow, one_mul]

theorem heisenberg_invariantCharacterReduction_holds : HeisenbergInvariantCharacterReduction p := by
  intro hE hS X M z hF hz k i0 l0 hil
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨T, hTlc, hT⟩ := exists_heisenberg_lift₂ M k i0 l0
  have hτ : ∀ w ∈ abModPowKernel₃ M k, ∀ w' ∈ abModPowKernel₃ M k, heisenbergCentreCoord T (w * w') = heisenbergCentreCoord T w + heisenbergCentreCoord T w' :=
    fun w hw w' hw' => heisenbergCentreCoord_mul T hT hw hw'
  have hτ1 : heisenbergCentreCoord T 1 = 0 := by
    have h1 := hτ 1 (abModPowKernel₃ M k).one_mem 1 (abModPowKernel₃ M k).one_mem
    rw [one_mul] at h1
    exact left_eq_add.mp h1
  have hex : ∀ j, ∃ M' : Mod X, M'.V = abModPowKernel₃ M j ∧ M'.IsFull := fun j => (hE.2.2.2 X).1 _ (isOpen_modPowerKernel M j)
  choose MM hMM using hex
  obtain ⟨m, hm⟩ := exists_step_centreCoordinate_vanishes hS hF hz k (heisenbergCentreCoord T) hτ (tau_lc T hTlc) MM hMM
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + m + 3 * k := ⟨_, rfl⟩
  have hk'V : (MM k').V = abModPowKernel₃ M k' := (hMM k').1
  have hY : ∀ y ∈ weightOneKernel (MM k'), heisenbergCentreCoord T y = 0 := fun y hy => hm y (Y_anti (hMM _).2 (hMM _).2
    (by rw [(hMM _).1, (hMM _).1]; exact modPowerKernel_antitone M (by omega)) hy)
  have hV'k : ∀ w ∈ (MM k').V, w ∈ abModPowKernel₃ M k := fun w hw => modPowerKernel_antitone M (by omega) (hk'V ▸ hw)
  choose wv hwv using exists_mem_ab_eq₄ (MM k')
  have hkey : ∀ w ∈ (MM k').V, heisenbergCentreCoord T (wv ((MM k').ab w)) = heisenbergCentreCoord T w := by
    intro w hw
    obtain ⟨h1, h2⟩ := hwv ((MM k').ab w)
    have hiw := (MM k').V.mul_mem ((MM k').V.inv_mem h1) hw
    have hd : (wv ((MM k').ab w))⁻¹ * w ∈ weightOneKernel (MM k') := by
      rw [mem_weightOneKernel_iff]
      refine ⟨hiw, funext fun i => ?_⟩
      rw [ab_mul_apply (MM k') ((MM k').V.inv_mem h1) hw, ab_inv_apply (MM k') h1, h2]
      simp
    have h3 := hτ _ (hV'k _ h1) _ (hV'k _ hiw)
    rw [mul_inv_cancel_left, hY _ hd, add_zero] at h3
    exact h3.symm
  let ψ : AddChar (MM k').B ℂ_[p] :=
    { toFun := fun a => eps p k ^ (heisenbergCentreCoord T (wv a)).val
      map_zero_eq_one' := by
        have h := hkey 1 (MM k').V.one_mem
        have h1 : (MM k').ab 1 = 0 := funext fun i => ab_one_apply (MM k') i
        rw [h1, hτ1] at h
        show eps p k ^ (heisenbergCentreCoord T (wv 0)).val = 1
        rw [h, ZMod.val_zero, pow_zero]
      map_add_eq_mul' := fun a b => by
        obtain ⟨ha1, ha2⟩ := hwv a
        obtain ⟨hb1, hb2⟩ := hwv b
        have hab : (MM k').ab (wv a * wv b) = a + b := by
          funext i; rw [ab_mul_apply (MM k') ha1 hb1, ha2, hb2]; rfl
        show eps p k ^ (heisenbergCentreCoord T (wv (a + b))).val =
          eps p k ^ (heisenbergCentreCoord T (wv a)).val * eps p k ^ (heisenbergCentreCoord T (wv b)).val
        rw [← hab, hkey _ ((MM k').V.mul_mem ha1 hb1), hτ _ (hV'k _ ha1) _ (hV'k _ hb1), ZMod.val_add,
          eps_pow_mod_prime_pow₂ p hE, pow_add] }
  have hψ : ∀ w ∈ (MM k').V, ψ ((MM k').ab w) = eps p k ^ (heisenbergCentreCoord T w).val := fun w hw => by
    show eps p k ^ (heisenbergCentreCoord T (wv ((MM k').ab w))).val = _
    rw [hkey w hw]
  choose v hv using fun i : Fin M.h => exists_mem_ab_eq₄ M (-Pi.single i 1)
  refine ⟨k', MM k', ψ, v, by omega, (hMM k').2, by rw [hk'V]; exact isModPowerKernel_modPowerKernel M k', ?_, hv, ?_, ?_, ?_⟩
  · intro a
    show (eps p k ^ (heisenbergCentreCoord T (wv a)).val) ^ p ^ k = 1
    rw [← pow_mul, mul_comm, pow_mul, eps_pow_prime_pow p hE, one_pow]
  · intro g hg w hw
    have hw0 : w ∈ abModPowKernel₃ M k := hV'k w hw
    have hgw1 : g * w ∈ M.V := M.V.mul_mem hg hw0.1
    have hgwM : g * w * g⁻¹ ∈ M.V := M.V.mul_mem hgw1 (M.V.inv_mem hg)
    have hgw : g * w * g⁻¹ ∈ (MM k').V := by
      rw [hk'V] at hw ⊢
      refine ⟨hgwM, fun i => ?_⟩
      rw [ab_mul_apply M hgw1 (M.V.inv_mem hg), ab_mul_apply M hg hw0.1, ab_inv_apply M hg, map_add, map_add,
        map_neg, hw.2 i]
      ring
    rw [hψ _ hgw, hψ _ hw, heisenbergCentreCoord_eq T hgwM, heisenbergCentreCoord_eq T hw0.1,
      show (⟨g * w * g⁻¹, hgwM⟩ : M.V) = ⟨g, hg⟩ * ⟨w, hw0.1⟩ * (⟨g, hg⟩ : M.V)⁻¹ from rfl,
      map_mul, map_mul, map_inv, cofinality_lemma3 _ _ (by rw [(hT _).1]; exact hw0.2 i0) (by rw [(hT _).2]; exact hw0.2 l0)]
  · intro i
    have hvi := (hv i).1
    have hpM : v i ^ p ^ k' ∈ M.V := M.V.pow_mem hvi _
    have hmem : v i ^ p ^ k' ∈ (MM k').V := by
      rw [hk'V]
      refine ⟨hpM, fun j => ?_⟩
      have h := congrArg Multiplicative.toAdd (map_pow (homReductionModPow p (isHom_ab_apply M j) k') ⟨v i, hvi⟩ (p ^ k'))
      simp only [homReductionModPow_apply, toAdd_pow, toAdd_ofAdd, SubgroupClass.coe_pow] at h
      rw [h, nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [hψ _ hmem, heisenbergCentreCoord_eq T hpM,
      show (⟨v i ^ p ^ k', hpM⟩ : M.V) = (⟨v i, hvi⟩ : M.V) ^ p ^ k' from Subtype.ext (by simp),
      map_pow, hk', pow_add, pow_mul', cofinality_lemma5, one_pow, cofinality_lemma14, ZMod.val_zero, pow_zero]
  · intro i l hli
    have hvi := (hv i).1
    have hvl := (hv l).1
    have h2 : v i * v l ∈ M.V := M.V.mul_mem hvi hvl
    have h3 : v i * v l * (v i)⁻¹ ∈ M.V := M.V.mul_mem h2 (M.V.inv_mem hvi)
    have h4 : v i * v l * (v i)⁻¹ * (v l)⁻¹ ∈ M.V := M.V.mul_mem h3 (M.V.inv_mem hvl)
    have hc : v i * v l * (v i)⁻¹ * (v l)⁻¹ ∈ (MM k').V := by
      rw [hk'V]
      refine ⟨h4, fun j => ?_⟩
      rw [ab_mul_apply M h3 (M.V.inv_mem hvl), ab_mul_apply M h2 (M.V.inv_mem hvi), ab_mul_apply M hvi hvl,
        ab_inv_apply M hvi, ab_inv_apply M hvl]
      ring_nf
      exact map_zero _
    rw [hψ _ hc, heisenbergCentreCoord_eq T h4,
      show (⟨v i * v l * (v i)⁻¹ * (v l)⁻¹, h4⟩ : M.V) =
        (⟨v i, hvi⟩ : M.V) * ⟨v l, hvl⟩ * (⟨v i, hvi⟩ : M.V)⁻¹ * (⟨v l, hvl⟩ : M.V)⁻¹ from rfl,
      map_mul, map_mul, map_mul, map_inv, map_inv, cofinality_lemma2]
    dsimp only
    rw [(hT _).1, (hT _).2, (hT _).1, (hT _).2]
    dsimp only
    rw [(hv i).2, (hv l).2]
    have hne : ¬ (i0 = l ∧ l0 = i) := fun h => by
      obtain ⟨rfl, rfl⟩ := h
      exact lt_asymm hli hil
    by_cases hA : i = i0 ∧ l = l0
    · obtain ⟨rfl, rfl⟩ := hA
      have e1 : i ≠ l := (ne_of_lt hli).symm
      simp [Pi.single_apply, e1, e1.symm, ZMod.val_one_eq_one_mod, eps_pow_mod_prime_pow₂ p hE]
    · have hz : (PadicInt.toZModPow k ((-Pi.single i 1 : Fin M.h → ℤ_[p]) i0)) *
          PadicInt.toZModPow k ((-Pi.single l 1 : Fin M.h → ℤ_[p]) l0) -
          PadicInt.toZModPow k ((-Pi.single l 1 : Fin M.h → ℤ_[p]) i0) *
          PadicInt.toZModPow k ((-Pi.single i 1 : Fin M.h → ℤ_[p]) l0) = 0 := by
        by_cases a1 : i0 = i <;> by_cases a2 : l0 = l <;> by_cases a3 : i0 = l <;> by_cases a4 : l0 = i <;>
          simp_all [Pi.single_apply]
      rw [if_neg hA, hz, ZMod.val_zero, pow_zero]

end AbsoluteGrothendieck.TransportRankOne.Cof
