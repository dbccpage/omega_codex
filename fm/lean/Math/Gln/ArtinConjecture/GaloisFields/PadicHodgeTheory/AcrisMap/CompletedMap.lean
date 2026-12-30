import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.DividedPowerMap
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
namespace ArtinGaloisProofs.beta178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem padicCompletion_exists_approx {R : Type} [CommRing R] (k : ℕ) (x : PadicCompletionRing₂ p R) :
    ∃ (y : R) (z : PadicCompletionRing₂ p R), x - algebraMap R (PadicCompletionRing₂ p R) y = (p : PadicCompletionRing₂ p R) ^ k * z := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {(p : R)}) R k x)
  have h1 : x - AdicCompletion.of _ R y ∈ (Ideal.span {(p : R)} ^ k • ⊤ : Submodule R (PadicCompletionRing₂ p R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, ← hy, Submodule.mkQ_apply, sub_self]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at h1
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
  refine ⟨y, z, ?_⟩
  change x - AdicCompletion.of _ R y = _
  rw [← hz, Algebra.smul_def, map_pow, map_natCast]

def toAdicCompletionRingHom {R : Type} [CommRing R] (I : Ideal R) : R →+* AdicCompletion I R := algebraMap R (AdicCompletion I R)

section G
variable (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]

def includeRightCompletion : Q p →+* AnnulusBaseChange p O :=
  (toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O})).comp
    (Algebra.TensorProduct.includeRight : Q p →ₐ[Polynomial ℤ_[p]] AnnulusTensor p O).toRingHom

theorem qQ_algebraMap_eq_sA (a : Ainf p) : includeRightCompletion O (algebraMap (Ainf p) (Q p) a) = sA p O a := rfl

theorem qQ_eq_ofRH_one_tmul (q : Q p) : includeRightCompletion O q = toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) ((1 : O) ⊗ₜ q) := rfl

theorem ιQ_eq (o : O) : ιQ p O o = toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) (o ⊗ₜ 1) := by
  rw [ιQ, RingHom.comp_apply, iRC, compMap_of, baseChangeInclusion_apply_eq_tmul_one]; rfl

theorem qQ_X_eq_iotaQ_XR : includeRightCompletion O (X p) = ιQ p O (PolynomialVariableImage p O) := by
  rw [ιQ_eq, qQ_eq_ofRH_one_tmul]
  congr 1
  rw [← algebraMap_annulus_X, ← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  rfl

theorem annulusBaseChangeAction_of (g : Γ p) (y : AnnulusTensor p O) :
    annulusBaseChangeAction p O g (toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) y) = toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) (annulusTensorAction p O g y) := by
  rw [annulusBaseChangeAction]; exact compMap_of _ _ _ _ y

theorem annulusBaseChangeAction_qQ (g : Γ p) (q : Q p) : annulusBaseChangeAction p O g (includeRightCompletion O q) = includeRightCompletion O (annulusGaloisAction p g q) := by
  rw [qQ_eq_ofRH_one_tmul, qQ_eq_ofRH_one_tmul, annulusBaseChangeAction_of]
  congr 1

theorem annulusBaseChangeAction_ιQ (g : Γ p) (o : O) : annulusBaseChangeAction p O g (ιQ p O o) = ιQ p O o := by
  rw [ιQ_eq, annulusBaseChangeAction_of]
  congr 1
  change Algebra.TensorProduct.map (AlgHom.id _ O) (annulusActionPolynomial p g) (o ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

def γ (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO) : DividedPowerQuotientRing (p := p) n →+* AnnulusBaseChange p O :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom (includeRightCompletion O) (ιQ p O cO)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, pMulSubXPowRelation]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [map_natCast, map_pow, qQ_X_eq_iotaQ_XR, ← map_pow, hc, map_mul, map_natCast, sub_self, mul_zero])

theorem γ_mk (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO) (f : Polynomial (Q p)) :
    γ O n cO hc (Ideal.Quotient.mk _ f) = Polynomial.eval₂ (includeRightCompletion O) (ιQ p O cO) f :=
  Ideal.Quotient.lift_mk _ _ _

theorem γ_ψ0 (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO) (a : Ainf p) :
    γ O n cO hc (ψ0 n a) = sA p O ((⇑(φA (p := p)))^[n + 1] a) := by
  change γ O n cO hc (Ideal.Quotient.mk _ (Polynomial.C (algebraMap (Ainf p) (Q p) (itA (n + 1) a)))) = _
  rw [γ_mk, Polynomial.eval₂_C, qQ_algebraMap_eq_sA, iterFrobeniusAinf_apply]

def βA (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO) : Acris0 p →+* AnnulusBaseChange p O :=
  (γ O n cO hc).comp (β0 n)

theorem QR_pcomplete (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO) (h0 : O)
    (hp : (p : O) = PolynomialVariableImage p O * h0) : IsAdicComplete (Ideal.span {(p : AnnulusBaseChange p O)}) (AnnulusBaseChange p O) :=
  complete_of (AnnulusBaseChangeX p O) (p : AnnulusBaseChange p O) (ιQ p O h0) (ιQ p O cO) (p ^ n) (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    (by rw [AnnulusBaseChangeX, ← map_mul, ← hp, map_natCast]) (by rw [AnnulusBaseChangeX, ← map_pow, hc, map_mul, map_natCast]) (QR_complete O)

def β (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO)
    (hpc : IsAdicComplete (Ideal.span {(p : AnnulusBaseChange p O)}) (AnnulusBaseChange p O)) : Acris p →+* AnnulusBaseChange p O :=
  (padicCompletionInverse hpc).comp (padicCompletionMap₂ p (βA O n cO hc))

theorem β_of (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO)
    (hpc : IsAdicComplete (Ideal.span {(p : AnnulusBaseChange p O)}) (AnnulusBaseChange p O)) (y : Acris0 p) :
    β O n cO hc hpc (algebraMap (Acris0 p) (Acris p) y) = βA O n cO hc y := by
  change padicCompletionInverse hpc (compMap _ _ (βA O n cO hc) _ (algebraMap (Acris0 p) (PadicCompletionRing₂ p (Acris0 p)) y)) = _
  rw [compMap_of, padicCompletionInverse_algebraMap]

theorem β_alg (n : ℕ) (cO : O) (hc : PolynomialVariableImage p O ^ p ^ n = (p : O) * cO)
    (hpc : IsAdicComplete (Ideal.span {(p : AnnulusBaseChange p O)}) (AnnulusBaseChange p O)) (a : Ainf p) :
    β O n cO hc hpc (algebraMap (Ainf p) (Acris p) a) = sA p O ((⇑(φA (p := p)))^[n + 1] a) := by
  rw [IsScalarTower.algebraMap_apply (Ainf p) (Acris0 p) (Acris p), β_of, βA, RingHom.comp_apply, β0_alg, γ_ψ0]
end G

end
end ArtinGaloisProofs.beta178
