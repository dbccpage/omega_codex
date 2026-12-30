import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummand.Operators
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummand.ProfiniteLimit
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.HeckeReduction
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.CoefficientRing
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.OrdinarySummand
open CategoryTheory ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D} {n j cc : ℕ}

def Tow.of {S A0 : Type} [CommRing S] [CommRing A0] {A : ℕ → Type} [∀ k, CommRing (A k)] (φ : ∀ k, A0 →+* A k)
    (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S) (hd : ∀ i, d (i + 1) * d i = 0)
    (f0 : S →+* A0) (f : ∀ k, S →+* A k) (h : ∀ k x, f k x = φ k (f0 x)) : Tow φ where
  rk := rk
  d0 i := (d i).map f0
  dd0 i := by rw [← Matrix.map_mul, hd i, Matrix.map_zero _ (map_zero _)]
  d k i := (d i).map (f k)
  dd k i := by rw [← Matrix.map_mul, hd i, Matrix.map_zero _ (map_zero _)]
  red k _ _ _ := h k _

variable (j) in
def towerOfComplex (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) : Tow fun k => Ideal.Quotient.factor (freeIdeal_le_indexedIdeal D c n j k) :=
  .of _ (C.rk n) (C.d n) (C.dd n) (Ideal.Quotient.mk _) (fun _ => Ideal.Quotient.mk _)
    fun _ _ => (Ideal.Quotient.factor_mk _ _).symm
def towerOfFiniteModel (F : FinMod D c W0 n j cc) : Tow fun k => Ideal.Quotient.factor (freeIdeal_le_indexedIdeal D c n j k) :=
  .of _ F.rk F.d F.dd (Ideal.Quotient.factor le_rfl) (fun k => Ideal.Quotient.factor (freeIdeal_le_indexedIdeal D c n j k))
    fun _ _ => (Ideal.Quotient.factor_comp_apply _ _ _).symm

theorem reduction_operator_of_isChain (C : Cx D c (RamifiedHeckeFunction D c W0)) {t} (ht : ArtinGalois.Fam.IsChain (C.d n) t) :
    Tow.Red (P := towerOfComplex j C n) (X := towerOfComplex j C n) (fun k => C.opA n (aK D c n j k) t ht) (C.opA n (aFree D c n j) t ht) :=
  fun k q x => funext (ArtinGaloisProofs.FreeComplexLimit.map_mk_mulVec_qB (freeIdeal_le_indexedIdeal D c n j k) (t q) x)

theorem red_of_relC_cmap (F : FinMod D c W0 n j cc) (ψ : ∀ k, CoefficientModuleCochains W0 n (aK D c n j k) cc ⟶ CoefficientModuleCochains W0 n (aK D c n j k) cc)
    (ψ0 : CoefficientModuleCochains W0 n (aFree D c n j) cc ⟶ CoefficientModuleCochains W0 n (aFree D c n j) cc)
    (h : ∀ k q y' y, IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q y' y →
      IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q (((cochainMapOfHom D (ψ k)).f q).hom y') (((cochainMapOfHom D ψ0).f q).hom y)) :
    Tow.Red (P := towerOfFiniteModel F) (X := towerOfFiniteModel F)
      (fun k => F.a _ (freeIdeal_le_indexedIdeal D c n j k) ≫ cochainMapOfHom D (ψ k) ≫ F.b _ (freeIdeal_le_indexedIdeal D c n j k))
      (F.a _ le_rfl ≫ cochainMapOfHom D ψ0 ≫ F.b _ le_rfl) := fun k q x => by
  have h1 := F.ra _ _ le_rfl (freeIdeal_le_indexedIdeal D c n j k) q ((towerOfFiniteModel F).down k q x) x fun _ => rfl
  have h2 := F.rb _ _ le_rfl (freeIdeal_le_indexedIdeal D c n j k) q _ _ (h k q _ _ h1)
  exact funext h2

variable (W0 cc) in
structure HeckeOperatorIndex₂ (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : Type where
  w : PlaceOutsideLevel D n
  k : Fin D.N
  ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc
  h : IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (k.val + 1) ψ
variable (W0 cc) in
structure UpOperatorIndex (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : Type where
  w : RamanujanSelberg.Pl D.K
  hw : D.LiesAbovePlaceSet₂ D.P w
  π : w.adicCompletion D.K
  ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc
  h : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ

set_option maxHeartbeats 800000 in
theorem summand_free {C : Cx D c (RamifiedHeckeFunction D c W0)} (F : FinMod D c W0 n j cc) (htw : TwAt D c W0 n (aFree D c n j) cc)
    (hfin : ∀ k, Finite (LevelWeightDiamondAlgebra D c n ⧸ aK D c n j k)) (S : ∀ k, Summand C n (aK D c n j k) cc) :
    Nonempty (Summand C n (aFree D c n j) cc) := by
  have h0 := freeIdeal_le_indexedIdeal D c n j
  obtain ⟨Λ, hΛ⟩ := exists_ultra _ _ h0 (aK_succ_le_aK D c n j) hfin (limRing_holds J D c n j)
  choose t ht using fun (ω : HeckeOperatorIndex₂ W0 cc (aFree D c n j)) k => ArtinGaloisProofs.LimitHeckeOperator.exTop (W0 := W0) (cc := cc) (aK D c n j k) ω.w ω.k
  choose U hU using fun (ω : UpOperatorIndex W0 cc (aFree D c n j)) k => exists_isUpOperator (S k).tw ω.h.1
  have hs := fun ω : HeckeOperatorIndex₂ W0 cc (aFree D c n j) => C.opT_isChain n (ArtinGalois.Fam.T D c n ω.w (ω.k.val + 1))
  have hk : ∀ k, Ret (fun ω => C.opA n (aK D c n j k) _ (hs ω)) (fun ω => cochainMapOfHom D (t ω k)) fun ω => cochainMapOfHom D (U ω k) := by
    refine fun k => ⟨(S k).i, (S k).r, .of_homotopy (S k).ir.some,
      fun ω => .of_homotopy ((S k).top _ _ _ (ht ω k)).some, fun ω => ?_⟩
    obtain ⟨u, ⟨hu⟩⟩ := (S k).uw _ ω.hw _ _ (hU ω k)
    exact ⟨u.hom, u.inv, .of_homotopy u.homotopyHomInvId, .of_homotopy u.homotopyInvHomId, .of_homotopy hu⟩
  have hk' := fun k => (ret_conj (F.ab _ (h0 k)) (F.ba _ (h0 k))).2 (hk k)
  have r1 := fun ω => reduction_operator_of_isChain (j := j) C (hs ω)
  have r2 := fun ω => red_of_relC_cmap F (t ω) ω.ψ fun k _ _ _ hy => ArtinGaloisProofs.LimitHeckeOperator.heckeOperator_cochain_reduction _ ω.w ω.k ω.h (ht ω k) hy
  have r3 := fun ω => red_of_relC_cmap F (U ω) ω.ψ fun k _ _ _ hy => related_cochains_upOperator _ (S 0).one_le htw (S k).tw ω.h (hU ω k) hy
  have key := Tow.ret_lim hΛ (towerOfComplex j C n) (towerOfFiniteModel F) _ _ _ _ _ _ r1 r2 r3 hk'
  obtain ⟨i, r, h1, h2, h3⟩ := (ret_conj (s := fun ω => C.opA n (aFree D c n j) _ (hs ω)) (t := fun ω => cochainMapOfHom D ω.ψ)
    (U := fun ω : UpOperatorIndex W0 cc (aFree D c n j) => cochainMapOfHom D ω.ψ) (F.ab _ le_rfl) (F.ba _ le_rfl)).1 key
  refine ⟨⟨(S 0).one_le, htw, i, r, ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h1,
    fun w k ψ h => ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy (h2 ⟨w, k, ψ, h⟩), fun w hw π ψ h => ?_⟩⟩
  obtain ⟨u, v, h1, h2, h3⟩ := h3 ⟨w, hw, π, ψ, h⟩
  exact ⟨⟨u, v, (ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h1).some, (ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h2).some⟩, ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h3⟩

end ArtinSoluble.L.PatchedFamilies.OrdinarySummand
