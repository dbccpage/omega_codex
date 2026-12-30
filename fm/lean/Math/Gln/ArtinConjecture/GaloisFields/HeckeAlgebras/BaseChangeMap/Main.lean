import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PowersOfRoots
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_T
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D D' : Datum B} (c : Coef B) [CanP] (L : DatumLiesOver D D')

theorem symm_sqrt (q i : ℕ) (hi : i ≤ 2 * B.b + 1) :
    B.iC.symm ((Real.sqrt (q : ℝ) : ℂ) ^ (i * (2 * B.b + 1 - i))) = (q : Ql B.p) ^ dd B i := by
  rw [← two_mul_normalizingExponent hi, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), map_pow]
  simp

theorem evF (ho : CoefficientRingProperties) (n : ℕ) (hn : ∀ w' : PlaceOutsideLevel D' n, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (dn L w'))
    (χ : Arith D) (χ' : Arith D') (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (hl : χ.Lev n) (hχ : ∀ g, (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2)
    (hφ : ∀ (w' : PlaceOutsideLevel D' n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' →
      ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e))
    (hf : EvF n χ φ f) : EvF n χ' φ' (f.comp (tau c L n)) := by
  obtain ⟨hS, hT⟩ := hf
  refine ⟨?_, fun w' i a' hi hiN ha' => ?_⟩
  · have e : (f.comp (tau c L n)).comp (algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n)) =
        (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))).comp (sig c L n) :=
      RingHom.ext fun s => congrArg f (tau_alg c L n s)
    rw [e]
    exact levelEvaluation_comp_baseChangeMap c L n χ χ' _ hl hχ hS
  · obtain ⟨a, ha, rfl⟩ := hφ w' ⟨dn L w', hn w'⟩ (dg L w') a' (exists_residueDegree_place_below (hK L) w'.1).choose_spec ha'
    have hcard : a.card = D.N := by
      obtain ⟨ψ, -, -, hs⟩ := ha
      exact hs.1
    let w : PlaceOutsideLevel D n := ⟨dn L w', hn w'⟩
    have hN : D.N = 2 * B.b + 1 := B.hp
    have hq0 : ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
      exact w.1.ne_bot
    have hE : ∀ k, 0 < k → k ≤ D.N → f (E D c n w k) = B.iC.symm (a.esymm k) := by
      intro k hk hkN
      obtain ⟨u, hu⟩ := q_unit D c ho n w
      have hfu : f (u : AbstractLevelHeckeAlgebra D c n) = ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p) := by rw [hu, qT, map_natCast]
      rw [E, ← hu, Ring.inverse_unit, map_mul, map_pow, map_units_inv, hfu, hT w k a hk hkN ha, map_mul]
      rw [hN, show RamanujanSelberg.q w.1 = Ideal.absNorm w.1.asIdeal from rfl, symm_sqrt _ _ (hN ▸ hkN), ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hq0, one_pow, one_mul]
    show f (tau c L n (T D' c n w' i)) = _
    rw [tau_T c L n w' i hi hiN (hn w'), map_mul, map_pow, map_natCast, map_aeval_int, map_mul,
      esymm_pow a hcard]
    rw [show RamanujanSelberg.q w'.1 = Ideal.absNorm w'.1.asIdeal from rfl,
      show i * (D'.N - i) = i * (2 * B.b + 1 - i) by rw [show D'.N = 2 * B.b + 1 from B.hp],
      symm_sqrt _ _ (show i ≤ 2 * B.b + 1 by rw [← hN]; exact hiN)]
    congr 1
    refine Eq.trans ?_ (map_aeval_int B.iC.symm.toRingHom (fun j : Fin D.N => a.esymm (j.val + 1)) _).symm
    refine congrArg (fun v => MvPolynomial.aeval v (pr D.N (dg L w') i)) (funext fun m => ?_)
    exact hE _ (Nat.succ_pos _) m.isLt

end ArtinGaloisProofs.F8R_T

open ArtinGaloisProofs.F8R_T in
theorem ArtinGalois.Fam.heckeBaseChangeTheorems_holds : ArtinGalois.Fam.HeckeBaseChangeImplication := by
  unfold ArtinGalois.Fam.HeckeBaseChangeImplication
  intro _ ho _
  intro B D D' c L hS
  refine ⟨tau c L, RingHom.pi fun n => (tau c L n).comp (prT D' c n), fun t n => rfl, fun s' x' h => ?_, ?_⟩
  · exact ⟨show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => sig c L n (s' n), funext fun n => tau_alg c L n (s' n),
      sig_lim c L s' x' h⟩
  · filter_upwards [eventually_place_below_notMem L hS] with n hn
    exact ⟨fun w' w e he => pow_roots c L ho n hn w' w e he,
      fun χ χ' φ φ' f hl hχ hφ hf => evF c L ho n hn χ χ' φ φ' f hl hχ hφ hf⟩
