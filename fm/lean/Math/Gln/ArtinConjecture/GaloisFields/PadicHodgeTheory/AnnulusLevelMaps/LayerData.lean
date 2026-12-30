import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.Divisibility
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure Dat (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O] (ιO : O →+* Qp p)
    (E : IntermediateField ℚ_[p] (Qp p)) (n : ℕ) where
  hE : ∀ o, ιO o ∈ E
  hb : ∀ o, ‖ιO o‖ ≤ 1
  hzp : ∀ a : ℤ_[p], ιO (algebraMap (Polynomial ℤ_[p]) O (Polynomial.C a)) = algebraMap ℤ_[p] (Qp p) a
  v : O
  v' : O
  cO : O
  h0 : O
  m : ℕ
  hn : 1 ≤ n
  hm : m = (p - 1) * p ^ (n - 1)
  hvX : PolynomialVariableImage p O ^ m = (p : O) * v
  hvv : v * v' = 1
  hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO
  hh : (p : O) = PolynomialVariableImage p O * h0

section K
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ)
  {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] {ιO : O →+* Qp p} {n : ℕ} (d : Dat p O ιO E n)

abbrev layerCoefficientImage (o : O) : IntegralLevelTensorRing E k := toIntegralLevelTensorRing E k ιO d.hE d.hb o

def z0 : IntegralLevelTensorRing E k := layerCoefficientImage E k d (PolynomialVariableImage p O ^ (d.m - 1) * d.v')

theorem m_pos : 1 ≤ d.m := by
  rw [d.hm]; exact Nat.mul_pos (by have := (Fact.out : p.Prime).two_le; omega) (pow_pos (Fact.out : p.Prime).pos _)

theorem hxD : coordinateInLevelRing E k ιO d.hE d.hb * (ιB E k (z0 E k d) * primeInverse E k) = 1 := by
  rw [coordinateInLevelRing, z0, ← mul_assoc, ← map_mul, ← map_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (m_pos E d), d.hvX,
    mul_assoc, d.hvv, mul_one, map_natCast, map_natCast, natCast_mul_pinv]

abbrev xiD : BB E k := ιB E k (z0 E k d) * primeInverse E k

def LayerAnnulusTensorMap : AnnulusTensor p O →+* BB E k := AnnulusTensorMap E k ιO d.hE d.hb n (xiD E k d) (hxD E k d) d.hzp

abbrev qD : Q p →+* BB E k := annulusRingToLevelRing E k ιO d.hE d.hb n (xiD E k d) (hxD E k d)

theorem GD_tmul_eq_mul (o : O) (q : Q p) : LayerAnnulusTensorMap E k d (o ⊗ₜ q) = ιB E k (layerCoefficientImage E k d o) * qD E k d q := GB_tmul_eq_mul _ _ _ _ _ _ _ _ _ _ _

def cG (k n m : ℕ) : ℕ := ((k - 1) * k + k * p ^ n) + (k + m)

theorem bd_qD (q : Q p) : Bd p (ιB E k) (cG (p := p) k n d.m) (qD E k d q) := by
  have hY := bd_Yb_pow E k ιO d.hE d.hb n (layerCoefficientImage E k d d.cO) (by
    rw [coordinateInLevelRing, ← map_pow, ← map_pow, d.hc, map_mul, map_mul, map_natCast, map_natCast])
  have hZ := bd_Zb_pow E k ιO d.hE d.hb n (z0 E k d) (layerCoefficientImage E k d d.v) (layerCoefficientImage E k d d.v') d.m d.hn d.hm (hxD E k d)
    (by rw [coordinateInLevelRing, ← map_pow, ← map_pow, d.hvX, map_mul, map_mul, map_natCast, map_natCast])
    (by rw [← map_mul, d.hvv, map_one])
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  unfold qD annulusRingToLevelRing
  rw [Ideal.Quotient.lift_mk]
  refine MvPolynomial.induction_on' P (fun s a => ?_) (fun P Q hP hQ => ?_)
  · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Bd_mono (ιB E k) (by unfold cG; omega) (Bd_mul (ιB E k) (bd_zero_hA E k n a) (Bd_mul (ιB E k) (hY (s 0)) (hZ (s 1))))
  · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_add]
    exact Bd_add (ιB E k) hP hQ

theorem bd_GD (f : AnnulusTensor p O) : Bd p (ιB E k) (cG (p := p) k n d.m) (LayerAnnulusTensorMap E k d f) := by
  induction f using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Bd_zero _ _
  | tmul o q => rw [GD_tmul_eq_mul]; exact bounded_map_mul _ _ (bd_qD E k d q)
  | add x y hx hy => rw [map_add]; exact Bd_add _ hx hy

set_option maxHeartbeats 800000 in
theorem exists_ringHom_extending_GD : ∃ J : AnnulusBaseChange p O →+* BB E k, (∀ f, J (ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f) = LayerAnnulusTensorMap E k d f) ∧
    ∀ a, Bd p (ιB E k) (cG (p := p) k n d.m) (J a) := by
  have hd : ∀ (N : ℕ) (a : AnnulusBaseChange p O), ∃ f z, a - ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = (p : AnnulusBaseChange p O) ^ N * z :=
    fun N a => p_dense O (p ^ n) d.cO d.hc N a
  have hdiv : ∀ N (f : AnnulusTensor p O) (z : AnnulusBaseChange p O), ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = (p : AnnulusBaseChange p O) ^ N * z →
      ∃ w, ιB E k ((p : IntegralLevelTensorRing E k) ^ N * w) = (p : BB E k) ^ cG (p := p) k n d.m * LayerAnnulusTensorMap E k d f := by
    intro N f z hz
    obtain ⟨F, rfl⟩ := p_div O (p ^ n) d.cO d.h0 d.hc d.hh N f z hz
    obtain ⟨w, hw⟩ := bd_GD E k d F
    refine ⟨w, ?_⟩
    rw [map_mul (ιB E k), hw, map_mul (LayerAnnulusTensorMap E k d), map_pow (ιB E k), map_natCast (ιB E k), map_pow (LayerAnnulusTensorMap E k d),
      map_natCast (LayerAnnulusTensorMap E k d)]
    exact mul_left_comm _ _ _
  exact ext_ring (ιB E k) (ιB_inj E k) (pB E k) (ArtinGaloisProofs.beta178.toAdicCompletionRingHom _) (LayerAnnulusTensorMap E k d) (cG (p := p) k n d.m)
    (bd_GD E k d) hd hdiv

def LayerLevelMap : AnnulusBaseChange p O →+* BB E k := (exists_ringHom_extending_GD E k d).choose

theorem JC_ofRH (f : AnnulusTensor p O) : LayerLevelMap E k d (ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f) = LayerAnnulusTensorMap E k d f := (exists_ringHom_extending_GD E k d).choose_spec.1 f

theorem bd_JC (a : AnnulusBaseChange p O) : Bd p (ιB E k) (cG (p := p) k n d.m) (LayerLevelMap E k d a) := (exists_ringHom_extending_GD E k d).choose_spec.2 a

theorem isUnit_levelRingElement : IsUnit (uB E k n) :=
  have h : uB E k n * (uB E k n ^ (p ^ n - 1) * (GeometricSumXiDivP E k * primeInverse E k)) = 1 := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos n), uB_pow_p_pow, uC_mul_SB_mul_pinv]
  ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

end K
end
end ArtinGaloisProofs.lvl178
