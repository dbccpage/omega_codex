import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.BlockDeterminantTransport
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisNebentypusLocal
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

theorem completion_equiv_algebraMap_eq_galois {γ : AbsGaloisRat} {hγ : GalK D γ} (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x))
    {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) (hφ : ∀ g, a g w' = φ (g w)) :
    ∀ x : D.K, φ (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x) := fun x => by
  have h1 := hφ (algebraMap D.K _ x)
  rw [ha] at h1
  exact h1.symm

set_option maxHeartbeats 800000 in
theorem loc_W (hLN : LocNorm) {γ : AbsGaloisRat} (hγ : GalK D γ)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x))
    {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) (hφ : ∀ g, a g w' = φ (g w))
    (hw : D.LiesAbovePlaceSet₂ D.P w) (h : ∃ v : D.P, PlaceLiesAbove w v.1) (h' : ∃ v : D.P, PlaceLiesAbove w' v.1) {cc : ℕ} (hc : 1 ≤ cc) (u : FiniteAdelicGL₁₁ D)
    (hu : atW D w u ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hui : (atW D w u)⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (hG : atW D w' (gA D a γ u) ∈ BlockCongruenceSubgroup D w' (D.N - 1) cc)
    (hGi : (atW D w' (gA D a γ u))⁻¹ ∈ BlockCongruenceSubgroup D w' (D.N - 1) cc)
    (U : Subgroup (WeightGroup D)) (m : ℕ) (hm : m ≤ cc)
    (hmU : ∀ (x : (w.adicCompletionIntegers D.K)ˣ) (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U) :
    ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor h' (atW D w' (gA D a γ u)) * (ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor h (atW D w u))⁻¹ ∈ U := by
  have hK := completion_equiv_algebraMap_eq_galois a ha φ hφ
  have hr := ArtinGaloisProofs.LevelGaloisStability.rel_of φ hK
  have hs := ArtinGaloisProofs.LevelGaloisStability.str_cases hr (n := 0) (Or.inl hw)
  have e : h'.choose = h.choose := choose_congr h' h (funext fun v => propext (liesOver_iff_of_galois_conjugate hr v.1))
  have ent := (ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply (γ := γ) a φ hφ u (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D)).1
  have hy := ArtinGaloisProofs.NebentypusWeightPart.eps_spec hLN h hc hu hui
  have hy' := ArtinGaloisProofs.NebentypusWeightPart.eps_spec hLN h' hc hG hGi
  have hE := (hLN B D h.choose.1 w h.choose.2 h.choose_spec).1
  unfold ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor
  generalize ArtinGaloisProofs.NebentypusWeightPart.yE h' (atW D w' (gA D a γ u)) = y' at hy' ⊢
  generalize ArtinGaloisProofs.NebentypusWeightPart.yE h (atW D w u) = y at hy ⊢
  rw [ent] at hy'
  revert y' hy'
  rw [e]
  intro y' hy'
  by_cases ht : FixesBaseFieldPointwise (B := B) γ
  · rw [if_pos ht] at hy' hs
    have h2 := (isNorm_iff hγ φ hK _ _).1 hy'
    have hyy : y' = y := Units.ext (Subtype.ext (ArtinGaloisProofs.NebentypusWeightPart.isNorm_unique hE h2 hy))
    subst hyy
    have hz : (if Str D w' then (1 : ℤ) else -1) = (if Str D w then 1 else -1) := by
      by_cases hS : Str D w <;> simp [hS, hs]
    rw [hz, mul_inv_cancel]
    exact U.one_mem
  · rw [if_neg ht] at hy' hs
    have h2 := (isNorm_iff hγ φ hK _ _).1 hy'
    have hmul := ArtinGaloisProofs.NebentypusWeightPart.isNorm_mul h2 hy
    have hui' : (atW D w u)⁻¹⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by rw [inv_inv]; exact hu
    have hv1 := ArtinGaloisProofs.NebentypusWeightPart.entry_val_one hc hui hui'
    have hv2 := ArtinGaloisProofs.NebentypusWeightPart.entry_val_one hc hu hui
    have hx1 : Valued.v ((atW D w u)⁻¹.val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D) *
        (atW D w u).val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D)) = 1 := by
      rw [map_mul, hv1, hv2, one_mul]
    have hem := ArtinGaloisProofs.NebentypusWeightPart.entry_mul hui hu
    rw [inv_mul_cancel] at hem
    have hle : Valued.v ((((ArtinGaloisProofs.NebentypusWeightPart.toUnit _ hx1 : (w.adicCompletionIntegers D.K)ˣ) :
        w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) := by
      rw [ArtinGaloisProofs.NebentypusWeightPart.toUnit_val, Valuation.map_sub_swap]
      refine le_trans ?_ (WithZero.exp_le_exp.2 (show -(cc : ℤ) ≤ -(m : ℤ) by omega))
      simpa using hem
    have hN : IsNorm (D := D) (((ArtinGaloisProofs.NebentypusWeightPart.toUnit _ hx1 : (w.adicCompletionIntegers D.K)ˣ) :
        w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        (((y' * y : (h.choose.1.adicCompletionIntegers D.F)ˣ) : h.choose.1.adicCompletionIntegers D.F) :
          h.choose.1.adicCompletion D.F) := by
      rw [ArtinGaloisProofs.NebentypusWeightPart.toUnit_val]
      rw [Units.val_mul]
      exact hmul
    have hmem := hmU _ _ hle hN
    have hA : (QuotientGroup.mk (atv h.choose (y' * y)) : WeightGroup D) =
        (QuotientGroup.mk (atv h.choose y') : WeightGroup D) * QuotientGroup.mk (atv h.choose y) := by
      rw [← QuotientGroup.mk_mul]
      unfold atv
      rw [Pi.mulSingle_mul]
    rw [hA] at hmem
    by_cases hS : Str D w
    · rw [if_pos hS, if_neg (fun h0 => (hs.1 h0) hS), zpow_neg_one, zpow_one, ← mul_inv]
      exact U.inv_mem hmem
    · rw [if_neg hS, if_pos (hs.2 hS), zpow_one, zpow_neg_one, inv_inv]
      exact hmem

end ArtinGaloisProofs.GaloisNebentypusLocal
