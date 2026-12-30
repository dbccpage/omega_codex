import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KummerTowerFixesReductions
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

theorem unit_S (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (x : X.S) (hx : IsUnit (x : Fl p)) : IsUnit x := by
  have := X.isDiscreteValuationRing₈
  by_contra hn
  have hm : x ∈ IsLocalRing.maximalIdeal X.S := (IsLocalRing.mem_maximalIdeal x).2 hn
  rw [X.unifS.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have hu : IsUnit X.u := isUnit_of_dvd_unit ⟨(c : Fl p), by simpa using congrArg Subtype.val hc⟩ hx
  have := (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 hu
  linarith [X.u1]

theorem red_ex (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (g : GL (Fin n) (IntegersTensorAinf E))
    (hg : ∀ a b, g.val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (ψ : SpecialFibreComponents E) :
    ∃ g' : GL (Fin n) X.S, g'.val.map X.S.subtype = g.val.map (red ψ) := by
  let M : Matrix (Fin n) (Fin n) X.S := Matrix.of fun a b => ⟨red ψ (g.val a b), X.redS ψ _ (hg a b)⟩
  have hM : M.map X.S.subtype = g.val.map (red ψ) := by ext a b; rfl
  have hu : IsUnit M.det := by
    apply unit_S X
    have e1 : ((M.det : X.S) : Fl p) = (M.map X.S.subtype).det := RingHom.map_det X.S.subtype M
    rw [e1, hM]
    have e2 : (g.val.map (red ψ)).det = (red ψ).toRingHom g.val.det :=
      (RingHom.map_det (red ψ).toRingHom g.val).symm
    rw [e2]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map _
  exact ⟨M.nonsingInvUnit hu, hM⟩

theorem mat_red (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (st : Fin N → ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E × ℕ)
    (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hn : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (ψ : SpecialFibreComponents E) :
    ((X.sf n st).mat (X.red st h) ψ).map X.S.subtype = (X.mat st h).map (red ψ) := by
  have spec : ∀ i, (X.red st h ψ i).val.map X.S.subtype = (h i).val.map (red ψ) := fun i =>
    Classical.epsilon_spec (p := fun g : GL (Fin n) X.S => g.val.map X.S.subtype = (h i).val.map (red ψ))
      (red_ex X (h i) (hn i) ψ)
  change (tup (fun i => (X.red st h ψ i).val) fun i => Dm n _ _).map X.S.subtype =
    (tup (fun i => (h i).val) fun i => Dm n (X.ξ (st i).1) (st i).2).map (red ψ).toRingHom
  rw [tupleProduct_map, tupleProduct_map]
  congr 1
  · funext i; exact spec i
  · funext i; rw [partialDiagonal_map, partialDiagonal_map]; rfl

def ι (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) : FractionRing X.S →+* Cfl p :=
  IsFractionRing.map (j := X.S.subtype) Subtype.val_injective

theorem ι_inj (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) : Function.Injective (ι X) :=
  (ι X).injective

theorem ι_alg (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (x : X.S) :
    ι X (algebraMap X.S (FractionRing X.S) x) = algebraMap (Fl p) (Cfl p) x := by
  unfold ι IsFractionRing.map
  exact IsLocalization.map_eq _ _

theorem ι_φ (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (st : Fin N → ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E × ℕ) (x : FractionRing X.S) :
    ι X ((X.sf n st).φF x) = ι X x ^ p := by
  have e : (ι X).comp (X.sf n st).φF = (frobenius (Cfl p) p).comp (ι X) :=
    IsLocalization.ringHom_ext (nonZeroDivisors X.S) (RingHom.ext fun y => by
      simp only [RingHom.comp_apply]
      have e1 : (X.sf n st).φF (algebraMap X.S (FractionRing X.S) y) =
          algebraMap X.S (FractionRing X.S) (X.φS y) := by
        unfold SpecialFibreDatum.φF IsFractionRing.map
        exact IsLocalization.map_eq _ _
      rw [e1, ι_alg, ι_alg, frobenius_def, ← map_pow]
      rfl)
  exact (RingHom.congr_fun e x).trans (frobenius_def _ _)

theorem hg_of (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (st : Fin N → ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E × ℕ)
    (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p))
    (hY : Y.val.map (coeffTensorMap _ φW) = Y.val * (X.mat st h).map (coeffTensorMap _ ainfToWittTilt)) (ψ : SpecialFibreComponents E) (i j : Fin n) :
    (Matrix.GeneralLinearGroup.map (wittTensorReduction (frobeniusInvComponent ψ)).toRingHom Y).val i j ^ p =
      ((Matrix.GeneralLinearGroup.map (wittTensorReduction ψ).toRingHom Y).val *
        ((X.mat st h).map (red ψ)).map (algebraMap (Fl p) (Cfl p))) i j := by
  have := congrArg (wittTensorReduction ψ) (congrFun (congrFun hY i) j)
  simpa [wittTensorReduction_frobenius, Matrix.mul_apply, wittTensorReduction_ainfToWittTilt] using this

theorem sol_of (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (st : Fin N → ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E × ℕ)
    (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hn : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u)
    (yb : SpecialFibreComponents E → GL (Fin n) (Cfl p))
    (hg : ∀ ψ i j, (yb (frobeniusInvComponent ψ)).val i j ^ p =
      ((yb ψ).val * ((X.mat st h).map (red ψ)).map (algebraMap (Fl p) (Cfl p))) i j)
    (key : ∀ ψ i j, ∃ s : FractionRing X.S, ι X s = (yb ψ).val i j) :
    (X.sf n st).Sol (X.red st h) := by
  choose s hs using key
  have hdet : ∀ ψ, IsUnit (Matrix.of (s ψ)).det := fun ψ => by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have e : ι X (Matrix.of (s ψ)).det = (yb ψ).val.det := by
      rw [RingHom.map_det]; congr 1; ext i j; exact hs ψ i j
    rw [h0, map_zero] at e
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (yb ψ).isUnit).ne_zero e.symm
  refine ⟨fun ψ => (Matrix.of (s ψ)).nonsingInvUnit (hdet ψ), fun (ψ : SpecialFibreComponents E) => ?_⟩
  apply Matrix.map_injective (ι_inj X)
  ext i j
  have hm := mat_red X st h hn ψ
  change ι X ((X.sf n st).φF (s (frobeniusInvComponent ψ) i j)) = ι X (∑ k, s ψ i k *
    algebraMap X.S (FractionRing X.S) ((X.sf n st).mat (X.red st h) ψ k j))
  rw [ι_φ, hs, hg ψ i j, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, hs ψ i k, ι_alg, Matrix.map_apply, Matrix.map_apply]
  congr 1
  have := congrFun (congrFun hm k) j
  simp only [Matrix.map_apply] at this
  rw [← this]
  rfl

end ArtinAllFieldsProofs.KummerTowerFixesReductions
