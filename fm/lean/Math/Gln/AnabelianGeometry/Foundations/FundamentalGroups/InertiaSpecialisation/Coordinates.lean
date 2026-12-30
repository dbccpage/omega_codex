import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.KummerRootAtCusp

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleLocalCoordinates

open B GenusZeroSpecialisation HR SpecialisationDatum

theorem unif_mul {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F) (t e : F)
    (ht : IsUnif V t) (he : V.1.valuation e = 1) : IsUnif V (t * e) := by
  refine ⟨by rw [map_mul, he, mul_one]; exact ht.1, fun x hx => ?_⟩
  rw [map_mul, he, mul_one]
  exact ht.2 x hx

theorem inv_mem {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (D : Dat l a u) (x : MarkedLineTower l a) (hx : x ∈ D.w)
    (hj : D.j (IsLocalRing.residue D.w ⟨x, hx⟩) ≠ 0) :
    ∃ h : x⁻¹ ∈ D.w, D.j (IsLocalRing.residue D.w ⟨x⁻¹, h⟩) =
      (D.j (IsLocalRing.residue D.w ⟨x, hx⟩))⁻¹ := by
  have hr : IsLocalRing.residue D.w ⟨x, hx⟩ ≠ 0 := fun h => hj (by rw [h, map_zero])
  rw [IsLocalRing.residue_ne_zero_iff_isUnit] at hr
  obtain ⟨v, hv⟩ := hr
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hj
    have : (⟨0, hx⟩ : D.w) = 0 := rfl
    rw [this, map_zero, map_zero]
  have h1 : ((v⁻¹ : D.wˣ) : D.w).1 = x⁻¹ := by
    have e : (v : D.w).1 * ((v⁻¹ : D.wˣ) : D.w).1 = 1 := by
      have := congrArg Subtype.val v.mul_inv
      exact this
    rw [hv] at e
    exact (eq_inv_of_mul_eq_one_right e)
  have hmem : x⁻¹ ∈ D.w := h1 ▸ ((v⁻¹ : D.wˣ) : D.w).2
  refine ⟨hmem, ?_⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← map_mul]
  have : (⟨x⁻¹, hmem⟩ : D.w) * ⟨x, hx⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
  rw [this, map_one, map_one]

theorem l_ne {K : Type} [Field K] {p l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (hl : l.Prime) (hu : Good p l u a) :
    ((l : ClosureResidueField u) ≠ 0) ∧ ((l : HE.Cl K) ≠ 0) := by
  obtain ⟨-, hp, hpl, hch, -, -⟩ := hu
  have h1 : (l : ClosureResidueField u) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ClosureResidueField u) p l).1 h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 this)
  refine ⟨h1, fun h => h1 ?_⟩
  have e : ((l : u) : HE.Cl K) = 0 := by simpa using h
  have e2 : (l : u) = 0 := Subtype.ext e
  have := congrArg (IsLocalRing.residue u) e2
  simpa using this

end CompatibleLocalCoordinates
open B GenusZeroSpecialisation HR SpecialisationDatum

open CompatibleLocalCoordinates ReductionCompatibility₂ in
theorem existsCompatibleLocalCoordinates_holds : ExistsCompatibleLocalCoordinates := by
  intro K _ p l n a u hl hn ha hu D i W Wb hW hWb
  obtain ⟨hl1, hl2⟩ := l_ne hl hu
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  set i2 : Fin n := ⟨2, by omega⟩ with hi2
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  have h2 : a i2 = none := (ha.2 i2).2.2 rfl
  have h0 : a i0 = some 0 := (ha.2 i0).1 rfl
  have hb2 : abar u a i2 = none := by simp [abar, h2, redPt]
  obtain ⟨V, hVo, hV⟩ := hW
  obtain ⟨Vb, hVbo, hVb⟩ := hWb
  have hUV : ∀ V' : HPlace (HE.Cl K) (RatFunc (HE.Cl K)),
      W.1.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = V'.1 → V' = V :=
    fun V' h => Subtype.ext (h.symm.trans hV)
  have hUVb : ∀ V' : HPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)),
      Wb.1.comap (algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a))) = V'.1 → V' = Vb :=
    fun V' h => Subtype.ext (h.symm.trans hVb)
  have hVo' : OverPt (a i) V := hVo
  have hVbo' : OverPt (abar u a i) Vb := hVbo
  cases hai : a i with
  | none =>
    have hbi : abar u a i = none := by simp [abar, hai, redPt]
    rw [hai] at hVo'
    rw [hbi] at hVbo'
    have hjt : D.j (IsLocalRing.residue D.w ⟨tM l a, t_mem D⟩) ≠ 0 := by
      rw [D.jT (t_mem D)]
      exact (map_ne_zero _).2 RatFunc.X_ne_zero
    obtain ⟨hm, hjm⟩ := inv_mem D (tM l a) (t_mem D) hjt
    have e1 : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (RatFunc.X)⁻¹ = (tM l a)⁻¹ := by
      rw [map_inv₀]; rfl
    refine ⟨(RatFunc.X)⁻¹, (RatFunc.X)⁻¹, e1 ▸ hm, fun V' h => (hUV V' h) ▸ isUnif_inv_X_of_overPt_infty V hVo',
      fun V' h => (hUVb V' h) ▸ isUnif_inv_X_of_overPt_infty Vb hVbo', ?_, ?_, ?_, ?_⟩
    · rw [e1, inv_inv]; exact t_mem D
    · have e2 : (⟨algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (RatFunc.X)⁻¹, e1 ▸ hm⟩ : D.w) =
          ⟨(tM l a)⁻¹, hm⟩ := Subtype.ext e1
      rw [e2, hjm, D.jT (t_mem D), map_inv₀]
    · intro b
      obtain ⟨r, hr⟩ := exists_pow_eq_tM_sub_cM hl hl2 i2 h2 i0 h0 b
      refine ⟨r⁻¹, ?_⟩
      rw [inv_pow, hr, e1]
      simp [cM]
    · intro b
      have hb0 : abar u a i0 = some 0 := by
        show redPt u (a i0) = _
        rw [h0]
        simp only [redPt, dif_pos u.zero_mem]
        exact congrArg some (map_zero (IsLocalRing.residue u))
      obtain ⟨r, hr⟩ := exists_pow_eq_tM_sub_cM hl hl1 i2 hb2 i0 hb0 b
      refine ⟨r⁻¹, ?_⟩
      rw [inv_pow, hr, map_inv₀]
      simp [cM, tM]
  | some c =>
    have hc : c ∈ u := by
      by_contra hc
      have hbi : abar u a i = abar u a i2 := by simp [abar, hai, h2, redPt, hc]
      have := hu.2.2.2.2.2 hbi
      rw [this, h2] at hai
      simp at hai
    have hbi : abar u a i = some (res u c hc) := by simp [abar, hai, redPt, hc, res]
    rw [hai] at hVo'
    rw [hbi] at hVbo'
    have hsM : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (RatFunc.X - algebraMap (HE.Cl K) _ c) =
        tM l a - cM l a c := by rw [map_sub]; rfl
    have hmem : tM l a - cM l a c ∈ D.w := D.w.sub_mem (t_mem D) (c_mem D c hc)
    have hjs : D.j (IsLocalRing.residue D.w ⟨tM l a - cM l a c, hmem⟩) =
        algebraMap (RatFunc (ClosureResidueField u)) _ (RatFunc.X - algebraMap (ClosureResidueField u) _ (res u c hc)) := by
      have e : (⟨tM l a - cM l a c, hmem⟩ : D.w) = ⟨tM l a, t_mem D⟩ - ⟨cM l a c, c_mem D c hc⟩ := rfl
      rw [e, map_sub, map_sub, D.jT (t_mem D), D.jC c hc (c_mem D c hc), map_sub]
    have hjs0 : D.j (IsLocalRing.residue D.w ⟨tM l a - cM l a c, hmem⟩) ≠ 0 := by
      rw [hjs]
      exact (map_ne_zero _).2 (ratFunc_X_sub_algebraMap_ne_zero₂ _)
    obtain ⟨hinv, -⟩ := inv_mem D _ hmem hjs0
    refine ⟨RatFunc.X - algebraMap (HE.Cl K) _ c, RatFunc.X - algebraMap (ClosureResidueField u) _ (res u c hc),
      hsM ▸ hmem, fun V' h => (hUV V' h) ▸ isUnif_X_sub_C_of_overPt V c hVo',
      fun V' h => (hUVb V' h) ▸ isUnif_X_sub_C_of_overPt Vb (res u c hc) hVbo', ?_, ?_, ?_, ?_⟩
    · rw [hsM]; exact hinv
    · have e2 : (⟨algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (RatFunc.X - algebraMap (HE.Cl K) _ c),
          hsM ▸ hmem⟩ : D.w) = ⟨tM l a - cM l a c, hmem⟩ := Subtype.ext hsM
      rw [e2, hjs]
    · intro b
      obtain ⟨r, hr⟩ := exists_pow_eq_tM_sub_cM hl hl2 i2 h2 i hai b
      exact ⟨r, hr.trans hsM.symm⟩
    · intro b
      obtain ⟨r, hr⟩ := exists_pow_eq_tM_sub_cM hl hl1 i2 hb2 i hbi b
      refine ⟨r, hr.trans ?_⟩
      rw [map_sub]; rfl

end G
end PadicSections
