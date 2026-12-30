import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumMonogenic.Lemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumMonogenic.DerivativeRelation
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.RootDivisibility
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial HE

theorem monogenic_model_of_transcendental {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] [Finite k] (y : K2) (hy : Transcendental k y)
    (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (th0 w : Cl K') (Fb : Polynomial (Polynomial k))
    (N : Polynomial k) (hN : N ≠ 0) :
    letI := (constantsEmbedding₂ K2 k).toAlgebra
    th0 ∈ galoisClosureOverAdjoin K2 k y →
    (∀ z ∈ galoisClosureOverAdjoin K2 k y, z ∈ IntermediateField.adjoin k {(y : Cl K'), th0}) →
    (∀ x : K2, (x : Cl K') ∈ galoisClosureOverAdjoin K2 k y) →
    Fb.Monic → (Fb.map (Polynomial.aeval (y : Cl K')).toRingHom).eval th0 = 0 →
    w ∈ Algebra.adjoin k {(y : Cl K'), th0} →
    w * (Fb.derivative.map (Polynomial.aeval (y : Cl K')).toRingHom).eval th0 =
      Polynomial.aeval (y : Cl K') N →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3, (0 : k3) ∉ Fs →
    (∀ a : Cl K', a ≠ 0 → Polynomial.eval₂ (constantsEmbedding₂ K2 k) a N = 0 →
      ∃ b ∈ Fs, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a) →
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    ∃ tht : galoisConstantCompositum K2 k y p n, IsMonogenicModelData k3
      (algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
        (IntermediateField.inclusion (le_constantExtension K2 p n) y)) Fs tht := by
  classical
  intro hth hsub hK2L0 hmon hev hw hwN k3 _ _ hk3 hK3 Fs h0 hroots
  obtain ⟨φ, hφ⟩ := exists_ringHom_constants_lift (k := k) (k3 := k3) hK3
    ((IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom.comp (algebraMap k K2))
  letI iK := (constantsEmbedding₂ K2 k).toAlgebra
  letI i3 := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI t3 := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  have : Finite k3 := hk3
  have hρφ : ∀ c, algebraMap k3 (Cl K') (φ c) = algebraMap k (Cl K') c := by
    intro c
    change ((algebraMap k3 (constantExtensionInClosure K2 p n) (φ c) : (constantExtensionInClosure K2 p n)) : Cl K') = _
    rw [hφ c]; rfl
  have hρφ' : (algebraMap k3 (Cl K')).comp φ = algebraMap k (Cl K') := RingHom.ext hρφ
  let valt : (galoisConstantCompositum K2 k y p n) →ₐ[k3] Cl K' :=
    { (galoisConstantCompositum K2 k y p n).val.toRingHom with commutes' := fun _ => rfl }
  have hinj : Function.Injective valt := valt.toRingHom.injective
  set yt : (galoisConstantCompositum K2 k y p n) := algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n) ((IntermediateField.inclusion (le_constantExtension K2 p n) y)) with hyt
  have hvy : valt yt = (y : Cl K') := rfl
  have hthKt : th0 ∈ (galoisConstantCompositum K2 k y p n) := by
    rw [galoisConstantCompositum, IntermediateField.mem_extendScalars]
    exact (le_sup_right : (galoisClosureOverAdjoin K2 k y) ≤ (constantExtensionInClosure K2 p n) ⊔ (galoisClosureOverAdjoin K2 k y)) hth
  set tht : (galoisConstantCompositum K2 k y p n) := ⟨th0, hthKt⟩ with htht
  have hvt : valt tht = th0 := rfl
  set s : Set (Cl K') := {(y : Cl K'), th0} with hs
  set A3 := IntermediateField.adjoin k3 s with hA3
  let A3k : IntermediateField k (Cl K') :=
    { toSubalgebra :=
        { A3.toSubalgebra.toSubsemiring with
          algebraMap_mem' := fun c => by
            rw [← hρφ c]; exact A3.algebraMap_mem (φ c) }
      inv_mem' := fun x hx => A3.inv_mem hx }
  have hadjF : ∀ z, z ∈ IntermediateField.adjoin k s → z ∈ A3 := by
    intro z hz
    have hle : IntermediateField.adjoin k s ≤ A3k := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin k3 s
    exact hle hz
  set B3 := Algebra.adjoin k3 s with hB3
  let B3k : Subalgebra k (Cl K') :=
    { B3.toSubsemiring with
      algebraMap_mem' := fun c => by
        rw [← hρφ c]; exact B3.algebraMap_mem (φ c) }
  have hwB : w ∈ B3 := by
    have hle : Algebra.adjoin k s ≤ B3k := Algebra.adjoin_le (Algebra.subset_adjoin (R := k3))
    exact hle hw
  have hK2A3 : ∀ x : K2, (x : Cl K') ∈ A3 := fun x => hadjF _ (hsub _ (hK2L0 x))
  have htop : IntermediateField.adjoin k3 ({yt, tht} : Set (galoisConstantCompositum K2 k y p n)) = ⊤ := by
    have hmap := IntermediateField.adjoin_map (F := k3) ({yt, tht} : Set (galoisConstantCompositum K2 k y p n)) valt
    rw [Set.image_pair, hvy, hvt] at hmap
    let A3K : IntermediateField K' (Cl K') :=
      { toSubalgebra :=
          { A3.toSubalgebra.toSubsemiring with
            algebraMap_mem' := fun r => hK2A3 (algebraMap K' K2 r) }
        inv_mem' := fun x hx => A3.inv_mem hx }
    have hconstExtLe : (constantExtensionInClosure K2 p n) ≤ A3K := by
      refine sup_le (fun x hx => hK2A3 ⟨x, hx⟩) ?_
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hxK3 : x ∈ (constantExtensionInClosure K2 p n) :=
        (le_sup_right : IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x} ≤ (constantExtensionInClosure K2 p n))
          (IntermediateField.subset_adjoin K' _ hx)
      have hq : 1 < p ^ n := Nat.one_lt_pow hn hp.one_lt
      have halg : IsAlgebraic k3 (⟨x, hxK3⟩ : (constantExtensionInClosure K2 p n)) := by
        refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero k3 hq, ?_⟩
        apply Subtype.ext
        simp only [map_sub, map_pow, Polynomial.aeval_X]
        change x ^ (p ^ n) - x = 0
        rw [show x ^ (p ^ n) = x from hx, sub_self]
      obtain ⟨b, hb⟩ := hK3.2.2 _ halg
      change x ∈ A3
      have : algebraMap k3 (Cl K') b = x := by
        change ((algebraMap k3 (constantExtensionInClosure K2 p n) b : (constantExtensionInClosure K2 p n)) : Cl K') = x
        rw [hb]
      rw [← this]
      exact A3.algebraMap_mem b
    have hgaloisClosureLe : (galoisClosureOverAdjoin K2 k y) ≤ A3K := fun z hz => hadjF z (hsub z hz)
    rw [eq_top_iff]
    intro x _
    have hx : (x : Cl K') ∈ (constantExtensionInClosure K2 p n) ⊔ (galoisClosureOverAdjoin K2 k y) := x.2
    have hxA : (x : Cl K') ∈ A3 := sup_le hconstExtLe hgaloisClosureLe hx
    rw [hA3, hs, ← hmap] at hxA
    obtain ⟨x', hx', hxx⟩ := hxA
    have : x' = x := hinj hxx
    rw [← this]; exact hx'
  have hy3 : Transcendental k3 yt := by
    obtain ⟨h0y, hm⟩ := ne_zero_and_pow_ne_one_of_transcendental y hy
    refine transcendental_of_pow_ne_one yt (fun h => h0y ?_) (fun m hm1 h => hm m hm1 ?_)
    · have := congrArg valt h
      rw [hvy, map_zero] at this
      exact Subtype.ext this
    · have := congrArg valt h
      rw [map_pow, hvy, map_one] at this
      exact Subtype.ext (by simpa using this)
  have hcomp : (Polynomial.aeval (R := k3) (y : Cl K')).toRingHom.comp (Polynomial.mapRingHom φ) =
      (Polynomial.aeval (R := k) (y : Cl K')).toRingHom := by
    refine RingHom.ext fun q => ?_
    change Polynomial.aeval (y : Cl K') (q.map φ) = Polynomial.aeval (y : Cl K') q
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hρφ']
  have hPt : ∀ P : Polynomial (Polynomial k),
      valt (((P.map (Polynomial.mapRingHom φ)).map (Polynomial.aeval yt).toRingHom).eval tht) =
        (P.map (Polynomial.aeval (R := k) (y : Cl K')).toRingHom).eval th0 := by
    intro P
    rw [algHom_eval_map_aeval valt, hvy, hvt, Polynomial.map_map, hcomp]
  set F0 := Fb.map (Polynomial.mapRingHom φ) with hF0
  have hmon' : F0.Monic := hmon.map _
  have hev3 : (F0.map (Polynomial.aeval yt).toRingHom).eval tht = 0 :=
    hinj (by rw [hPt, hev, map_zero])
  have hmapB := Algebra.adjoin_image k3 valt ({yt, tht} : Set (galoisConstantCompositum K2 k y p n))
  rw [Set.image_pair, hvy, hvt] at hmapB
  rw [hB3, hs, hmapB] at hwB
  obtain ⟨w3, hw3, hw3e⟩ := hwB
  have hNt : valt (Polynomial.aeval yt (N.map φ)) = Polynomial.aeval (R := k) (y : Cl K') N := by
    rw [← Polynomial.aeval_algHom_apply valt yt (N.map φ), hvy]
    exact congrArg (fun f => f N) (congrArg DFunLike.coe hcomp)
  have hwN3 : w3 * (F0.derivative.map (Polynomial.aeval yt).toRingHom).eval tht =
      Polynomial.aeval yt (N.map φ) := by
    apply hinj
    rw [map_mul, hNt, hF0, Polynomial.derivative_map, hPt]
    have hw3e' : valt w3 = w := hw3e
    rw [hw3e']; exact hwN
  have hr : ∀ a : Cl K', a ≠ 0 → ((N.map φ).map (algebraMap k3 (Cl K'))).eval a = 0 →
      ∃ b ∈ Fs, algebraMap k3 (Cl K') b = a := by
    intro a ha h
    rw [Polynomial.map_map, hρφ', Polynomial.eval_map] at h
    exact hroots a ha h
  obtain ⟨R, hR⟩ := dvd_X_mul_prod_pow_natDegree (algebraMap k3 (Cl K')) (N.map φ)
    (Polynomial.map_ne_zero hN) Fs hr
  exact ⟨tht, MD_of_mul_eval_derivative_eq yt tht Fs hy3 h0 htop F0 hmon' hev3 (N.map φ) R _ hR
    w3 hw3 hwN3⟩

end KummerReductionSourceData
end G
end PadicSections
