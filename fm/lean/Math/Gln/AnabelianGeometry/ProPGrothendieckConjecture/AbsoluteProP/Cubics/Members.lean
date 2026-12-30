import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.FixedCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.UnitValues

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
theorem m5_of (pg : NormalClosedSubgroupCover) (bc : ConstantBaseChange₂) (fr : PuncturedLineFreeProP) : M5 := by
  classical
  intro p _ K _ _ f a b p2 e f0 ab ra rb
  obtain ⟨tr, al⟩ := m1_tt K
  obtain ⟨nn, cl, C, cv, eC⟩ := pg p K (RatFuncAlgebraicClosure₃ K) (tt K) ∅ p2 e tr al f f0
  have : CharZero K⟮tt K⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosure K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := ⟨inferInstance, al⟩
  have : IsGalois K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := {}
  have : ProPGrothendieck.MeasureValuedCocycles.Pf (Au K) := {}
  have nc : (PuncturedLineProPKernel p (tt K) f).normalCore = PuncturedLineProPKernel p (tt K) f := Subgroup.normalCore_eq_self _
  have k : (mq p f).ker = PuncturedLineProPKernel p (tt K) f := (QuotientGroup.ker_mk' _).trans nc
  have cl' : IsClosed ((PuncturedLineProPKernel p (tt K) f).normalCore : Set (Au K)) := nc.symm ▸ cl
  have jc : Continuous (mq p f) := QuotientGroup.continuous_mk
  have js : Function.Surjective (mq p f) := QuotientGroup.mk'_surjective _
  have t2 : T2Space (GeometricProPGroup p f) := inferInstance
  refine ⟨?_, ⟨C, cv, k.trans eC⟩, jc, js, ?_⟩
  · have := js.compactSpace jc
    obtain ⟨F, _, _, _, φ, -, φk⟩ := ProPGrothendieck.CuspidalExtension.exists_profinite_quotient_ker_eq (mq p f).ker inferInstance (isClosed_eq jc continuous_const)
    obtain ⟨g, fc, hf⟩ := exists_continuous_factor_of_ker_le₃ (mq p f) φ.toMonoidHom jc js φ.continuous φk.ge
    have : TotallyDisconnectedSpace (GeometricProPGroup p f) := ⟨isTotallyDisconnected_of_image fc.continuousOn ((injective_iff_map_eq_one g).2 (js.forall.2 fun s h => φk.le ((hf s).symm.trans h)))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
    exact {}
  · let F : Type := algebraicClosure K (RatFuncAlgebraicClosure₃ K)
    have : IsAlgClosed F := IsAlgClosure.isAlgClosed K
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have e' : Nonempty (F →+* Qb p) := by
      obtain ⟨e⟩ := e
      let := e.toAlgebra
      exact ⟨(IsAlgClosed.lift (R := K) (S := F) (M := Qb p)).toRingHom⟩
    have tr' : Transcendental F (tt K) := tr.extendScalars F
    have al' := isAlgebraic_adjoin_over_constants K F (tt K)
    have g0 : f.map (algebraMap K F) ≠ 0 := map_ne_zero f0
    obtain ⟨h, -, -, hk, -⟩ := exists_geometric_hom_ker_eq_fixingSubgroup F tr p2 e jc k rfl pg bc f0 rfl
    obtain ⟨-, cg, -⟩ := pg p F (RatFuncAlgebraicClosure₃ K) (tt K) ∅ p2 e' tr' al' _ g0
    have := isGalois_of_isAlgClosed_of_charZero F⟮tt K⟯
    have r : ∀ a : RatFuncAlgebraicClosure₃ K, aeval a f = 0 → ∃ a' : F, algebraMap F _ a' = a ∧ (f.map (algebraMap K F)).IsRoot a' := fun a o =>
      ⟨⟨a, mem_algebraicClosure_iff.2 ⟨f, f0, o⟩⟩, rfl, (algebraMap F (RatFuncAlgebraicClosure₃ K)).injective (by rw [eval_map_algebraMap, ← aeval_algebraMap_apply, map_zero]; exact o)⟩
    obtain ⟨a, rfl, sa⟩ := r a ra
    obtain ⟨b, rfl, sb⟩ := r b rb
    replace ab : a ≠ b := fun o => ab (congrArg _ o)
    generalize f.map (algebraMap K F) = g at g0 hk cg sa sb
    obtain ⟨g, rfl⟩ : pb {a, b} ∣ g := by
      rw [pb, Finset.prod_pair ab]
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 ab).isUnit).mul_dvd (dvd_iff_isRoot.2 sa) (dvd_iff_isRoot.2 sb)
    obtain ⟨u, H⟩ := fr p F (RatFuncAlgebraicClosure₃ K) (tt K) {a, b} p2 e' tr' al'
    obtain ⟨P, _, _, c, x, y, n⟩ := exists_noncommutative_finite_pGroup p
    obtain ⟨τ, ⟨-, l, t⟩, -⟩ := H P c fun i => if i.1 = a then x else y
    let A := u ⟨a, by simp⟩
    let B := u ⟨b, by simp⟩
    obtain ⟨A', mA, eA⟩ := (h A).2
    obtain ⟨B', mB, eB⟩ := (h B).2
    refine ⟨A', mA, B', mB, fun q => n ?_⟩
    have m : ((A * B)⁻¹ * (B * A)).1 ∈ h.ker := by
      rw [map_mul, map_mul, eA, eB] at q
      have : h A * h B = h B * h A := Subtype.ext q
      simp only [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, this, inv_mul_cancel]
    have m' : ((A * B)⁻¹ * (B * A)).1 ∈ PuncturedLineProPKernel p (tt K) (pb {a, b} * g) := by
      rw [← show _ = PuncturedLineProPKernel p (tt K) (pb {a, b} * g) from InfiniteGalois.fixingSubgroup_fixedField ⟨_, cg⟩, IntermediateField.mem_fixingSubgroup_iff]
      rw [hk, _root_.mem_fixingSubgroup_iff] at m
      exact fun z o => m z fun s w => (mem_fixedField_iff _ _).1 o s w
    have : τ ((A * B)⁻¹ * (B * A)) = 1 := l (m1_le p (tt K) g0 (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root g0 sa)).ne' m')
    rwa [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, show τ A = x from (congrFun t _).trans (if_pos rfl), show τ B = y from (congrFun t _).trans (if_neg ab.symm)] at this
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
