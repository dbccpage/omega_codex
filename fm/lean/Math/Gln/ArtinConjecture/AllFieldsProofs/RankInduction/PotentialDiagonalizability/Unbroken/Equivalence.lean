import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenEquivalence.TupleMatrix
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenEquivalence.Minors
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem unbroken_of_equiv {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ} (X : DistinguishedElementData 𝒦 E)
    (st : Fin N → SgK 𝒦 E × ℕ) (z z' : (X.sf n st).Tp X.S) (he : (X.sf n st).SameLatticeChain z z') :
    X.IsUnbrokenTuple st z → X.IsUnbrokenTuple st z' := by
  intro hU i hi0 hin
  obtain ⟨Bm, hBm, hnil⟩ := hU i hi0 hin
  obtain ⟨c, q, q', hq, hh⟩ := he
  have hmat : ∀ ψ : SpecialFibreComponents E, (X.sf n st).mat z' ψ =
      (c ψ)⁻¹.val * (X.sf n st).mat z ψ * (c (frobeniusInvComponent ψ)).val.map X.φS :=
    fun ψ => ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.tupleMatrix_eq_inv_mul_mul_frobenius (X.sf n st) hq hh ψ
  have hfr : ∀ M : Matrix (Fin n) (Fin n) X.S,
      (M.map X.φS).map X.S.subtype = (M.map X.S.subtype).map (frobenius (Fl p) p) := fun M => by
    ext a b
    rfl
  let Cm : SpecialFibreComponents E → Matrix {s : Finset (Fin n) // s.card = i} {s : Finset (Fin n) // s.card = i} (Fl p) :=
    fun ψ => minorsM i ((c ψ).val.map X.S.subtype)
  let Dm' : SpecialFibreComponents E → Matrix {s : Finset (Fin n) // s.card = i} {s : Finset (Fin n) // s.card = i} (Fl p) :=
    fun ψ => minorsM i ((c ψ)⁻¹.val.map X.S.subtype)
  have hCD : ∀ ψ, Cm ψ * Dm' ψ = 1 := fun ψ => by
    show minorsM i ((c ψ).val.map X.S.subtype) * minorsM i ((c ψ)⁻¹.val.map X.S.subtype) = 1
    rw [← ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.minorsM_mul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.map_one_hom, ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.minorsM_one]
  have hDC : ∀ ψ, Dm' ψ * Cm ψ = 1 := fun ψ => mul_eq_one_comm.mp (hCD ψ)
  refine ⟨fun ψ => Dm' ψ * Bm ψ * (Cm (frobeniusInvComponent ψ)).map (frobenius (Fl p) p), fun ψ => ?_, fun ψ => ?_⟩
  · rw [hmat ψ, Matrix.map_mul, Matrix.map_mul, ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.minorsM_mul, ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.minorsM_mul,
      hBm ψ, hfr, ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.minorsM_map i (frobenius (Fl p) p) ((c (frobeniusInvComponent ψ)).val.map X.S.subtype)]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  · let F := frobenius (Fl p) p
    let P : ℕ → Matrix {s : Finset (Fin n) // s.card = i} {s : Finset (Fin n) // s.card = i} (Fl p) :=
      fun k => (Dm' (frobeniusInvComponent^[k] ψ)).map (⇑F)^[k]
    let Q : ℕ → Matrix {s : Finset (Fin n) // s.card = i} {s : Finset (Fin n) // s.card = i} (Fl p) :=
      fun k => (Bm (frobeniusInvComponent^[k] ψ)).map (⇑F)^[k]
    let R : ℕ → Matrix {s : Finset (Fin n) // s.card = i} {s : Finset (Fin n) // s.card = i} (Fl p) :=
      fun k => (Cm (frobeniusInvComponent^[k] ψ)).map (⇑F)^[k]
    have hRP : ∀ k, R k * P k = 1 := fun k => by
      show (Cm (frobeniusInvComponent^[k] ψ)).map (⇑F)^[k] * (Dm' (frobeniusInvComponent^[k] ψ)).map (⇑F)^[k] = 1
      rw [← ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.map_iterate_mul, hCD, ← RingHom.coe_pow, ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.map_one_hom]
    have hP0 : P 0 * R 0 = 1 := by
      show (Dm' (frobeniusInvComponent^[0] ψ)).map (⇑F)^[0] * (Cm (frobeniusInvComponent^[0] ψ)).map (⇑F)^[0] = 1
      simp only [Function.iterate_zero, id_eq, Matrix.map_id]
      exact hDC ψ
    have hterm : ∀ k, (Dm' (frobeniusInvComponent^[k] ψ) * Bm (frobeniusInvComponent^[k] ψ) * (Cm (frobeniusInvComponent (frobeniusInvComponent^[k] ψ))).map F).map (⇑F)^[k] =
        P k * Q k * R (k + 1) := fun k => by
      rw [ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.map_iterate_mul, ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.map_iterate_mul,
        ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.map_map_iterate, ← Function.iterate_succ_apply' frobeniusInvComponent k ψ]
    have htele := ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.list_prod_telescoping P Q R hRP hP0 (Function.minimalPeriod frobeniusInvComponent ψ)
    rw [← funext hterm] at htele
    have hcyc : cycProd (fun ψ => Dm' ψ * Bm ψ * (Cm (frobeniusInvComponent ψ)).map (frobenius (Fl p) p)) ψ =
        P 0 * cycProd Bm ψ * R (Function.minimalPeriod frobeniusInvComponent ψ) := htele
    have hL : frobeniusInvComponent^[Function.minimalPeriod frobeniusInvComponent ψ] ψ = ψ := Function.iterate_minimalPeriod
    have hS : ∀ y ∈ X.S, pi0 p y ∈ X.S := X.piS
    have hRL : (R (Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) = (Cm ψ).map (pi0 p) := by
      show ((Cm (frobeniusInvComponent^[Function.minimalPeriod frobeniusInvComponent ψ] ψ)).map (⇑F)^[Function.minimalPeriod frobeniusInvComponent ψ]).map (pi0 p) = _
      rw [hL]
      ext a b
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
      have hy : Cm ψ a b ∈ X.S := by
        show (minorsM i ((c ψ).val.map X.S.subtype)) a b ∈ X.S
        rw [ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.minorsM_map]
        exact (minorsM i (c ψ).val a b).2
      have hid : pi0 p (pi0 p (Cm ψ a b)) = pi0 p (Cm ψ a b) :=
        PadicHodge.pi0_eq ((PadicHodge.pi0_spec (p := p)) (Cm ψ a b)).2 (by rw [sub_self, PadicHodge.tiltNorm_zero]; exact one_pos)
      rw [iterate_frobenius, map_pow, ← iterate_frobenius]
      exact X.cst ψ _ (hS _ hy) hid
    have hP0' : P 0 = Dm' ψ := by
      show (Dm' (frobeniusInvComponent^[0] ψ)).map (⇑F)^[0] = Dm' ψ
      simp only [Function.iterate_zero, id_eq, Matrix.map_id]
    rw [hcyc, Matrix.map_mul, Matrix.map_mul, hRL, hP0']
    refine ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.isNilpotent_conj _ _ _ ?_ (hnil ψ)
    rw [← Matrix.map_mul, hCD, ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent.map_one_hom]
end ArtinAllFieldsProofs.PotentialDiagonalisability
