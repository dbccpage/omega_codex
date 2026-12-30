import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.ImageOfHeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_T
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D D' : Datum B} (c : Coef B) [CanP] (L : DatumLiesOver D D')

theorem lev_eq {χ : Arith D} {n : ℕ} (h : χ.Lev n) (x y : Fin D.r → ℤ_[B.p])
    (hxy : ∀ i, PadicInt.toZModPow n (x i) = PadicInt.toZModPow n (y i)) :
    χ.δ (Multiplicative.ofAdd x) = χ.δ (Multiplicative.ofAdd y) := by
  have hk : ∀ i, ∃ z : ℤ_[B.p], y i - x i = z * (B.p : ℤ_[B.p]) ^ n := fun i => by
    have h1 : y i - x i ∈ RingHom.ker (PadicInt.toZModPow (p := B.p) n) := by
      rw [RingHom.mem_ker, map_sub, hxy i, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h1
    obtain ⟨z, hz⟩ := h1
    exact ⟨z, hz.symm⟩
  choose z hz using hk
  have e : y = x + (B.p : ℤ_[B.p]) ^ n • z := funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hz i
  rw [e, ofAdd_add, map_mul, h z, mul_one]

theorem levelEvaluation_comp_baseChangeMap (n : ℕ) (χ : Arith D) (χ' : Arith D') (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hl : χ.Lev n)
    (hχ : ∀ g, (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2) (hf : EvS χ n f) :
    EvS χ' n (f.comp (sig c L n)) := by
  obtain ⟨⟨ho, hg, hk⟩, hd⟩ := hf
  have e : ∀ a, f (sig c L n (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n) a)) = f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (weightAlgebraMap c L a)) :=
    fun a => congrArg f (sig_alg c L n a)
  refine ⟨⟨fun o => ?_, fun g => ?_, fun k => ?_⟩, fun d => ?_⟩
  · show f (sig c L n (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n) _)) = _
    rw [e, weightAlgebraMap, iwasawaAlgebraMap_alg]
    exact ho o
  · show f (sig c L n (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n) _)) = _
    rw [e, weightAlgebraMap, show (gl g : WeightIwasawaAlgebra D' c) = ArtinSoluble.Iwasawa.of c.O g from rfl, iwasawaAlgebraMap_of₄]
    refine (hg (nuW L g)).trans ?_
    have := hχ (g, 1)
    rw [nu_inl L g] at this
    simpa using this.symm
  · obtain ⟨U, hU⟩ := hk k
    obtain ⟨V, hV⟩ := proj_iwasawaAlgebraMap₂ (O := c.O) (nuW L) (continuous_weightGroupMap L) U
    refine ⟨V, fun x hx => ?_⟩
    show ‖f (sig c L n (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n) x))‖ ≤ _
    rw [e]
    exact hU _ ((hV x).1 hx)
  · show f (sig c L n (LevelWeightDiamondAlgebra.of D' c d)) = _
    rw [sig_of, hd]
    have := hχ (1, diamondRepresentativeLift d)
    simp only [map_one, Units.val_one, one_mul] at this
    rw [this, diamondRepresentativeLift, diamondRepresentativeLift, L.νD, map_one, Units.val_one, one_mul]
    refine congrArg Units.val (lev_eq hl _ _ fun i => ?_)
    simp [dnMap, map_sum]

theorem pow_roots (ho : CoefficientRingProperties) (n : ℕ) (hn : ∀ w' : PlaceOutsideLevel D' n, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (dn L w'))
    (w' : PlaceOutsideLevel D' n) (w : PlaceOutsideLevel D n) (e : ℕ) (he : LiesOverWithResidueDegree w'.1 w.1 e) :
    PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial D' c n w').map (tau c L n)) := by
  have hw : w = ⟨dn L w', hn w'⟩ := Subtype.ext (placeBelow_eq_of_liesOver (hK L) he.1).symm
  subst hw
  have hd : e = dg L w' := exp_unique he (exists_residueDegree_place_below (hK L) w'.1).choose_spec
  subst hd
  refine powRoots_of _ _ (E D c n ⟨dn L w', hn w'⟩) (fun k => tau c L n (E D' c n w' k))
    (coeff_heckePolynomial_eq_ite_le D c n _) (fun k => ?_) (E_zero D c n _) (by show tau c L n (E D' c n w' 0) = 1; rw [E_zero, map_one])
    fun i hi hiN => ?_
  · rw [Polynomial.coeff_map, coeff_heckePolynomial_eq_ite_le]
    split_ifs with h
    · simp
    · simp
  · show tau c L n (E D' c n w' i) = _
    obtain ⟨u, hu⟩ := q_unit D' c ho n w'
    rw [E, ← hu, Ring.inverse_unit, map_mul, map_pow, tau_T c L n w' i hi hiN (hn w')]
    have hq : ((Ideal.absNorm w'.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) = tau c L n (u : AbstractLevelHeckeAlgebra D' c n) := by
      rw [hu, qT, map_natCast]
    rw [hq, ← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul]

end ArtinGaloisProofs.F8R_T
