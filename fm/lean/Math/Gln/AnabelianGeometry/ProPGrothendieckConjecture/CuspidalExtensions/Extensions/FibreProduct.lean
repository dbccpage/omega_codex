import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.OpenStabilizerOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.FibreProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.PrimeOfEmbedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)

section
variable (l : ℕ) [Fact l.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  (pr : E →* AbsGaloisGroup₂ k) (ι : Kb k →+* Qb l) (Γ : Subgroup (padicAbsGaloisGroup l))
def fibreProductInclusion : galoisFibreProduct l pr ι Γ →* Gam pr l ι where
  toFun γ := ⟨(γ.1.1, γ.1.2), γ.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def fibreProductKerEquiv : (galoisFibreProductSnd l pr ι Γ).ker ≃* (prG pr l ι).rangeRestrict.ker where
  toFun g := ⟨fibreProductInclusion l pr ι Γ g, Subtype.ext (congrArg (fun y : Γ => (y : padicAbsGaloisGroup l)) (show g.1.1.2 = 1 from g.2))⟩
  invFun g := ⟨⟨(g.1.1.1, 1), fun z => by
    have h1 : ι (pr g.1.1.1 z) = g.1.1.2 (ι z) := g.1.2 z
    have h2 : g.1.1.2 = 1 := congrArg Subtype.val (show (prG pr l ι).rangeRestrict g.1 = 1 from g.2)
    rw [h2] at h1
    exact h1⟩, rfl⟩
  left_inv g := by
    have h2 : g.1.1.2 = 1 := g.2
    ext : 3
    · rfl
    · exact h2.symm
  right_inv g := by
    have h2 : g.1.1.2 = 1 := congrArg Subtype.val (show (prG pr l ι).rangeRestrict g.1 = 1 from g.2)
    ext : 3
    · rfl
    · exact h2.symm
  map_mul' _ _ := rfl
end

theorem cuspidal_extension_fibre_product : WeightsZeroOneGiveLocalCurve := by
  intro l _ g n k F E _ _ _ _ _ _ _ _ M hl hg H v hv hlv
  have := isProfiniteGroup_galoisGroup k (Kb k)
  obtain ⟨w, hw, hwv⟩ := gal_over k (Kb k) v
  obtain ⟨ι, hι⟩ := (prime_of_embedding l k).2 w hw (by
    rw [← hwv, Ideal.mem_comap, map_natCast] at hlv
    exact hlv)
  obtain ⟨U, hU, hP⟩ := exists_isOpen_subgroup_cuspRelation_self M (cyclotomicCharacter.continuous l k (Kb k))
  obtain ⟨-, -, -, -, -, -, -, Γ, hΓ, -, -, g1, g2⟩ := local_field_fixed_field l k ι U hU
  refine ⟨w, Dk l ι Γ, hw, hwv, ?_, ?_⟩
  · have : Finite (AbsGaloisGroup₂ k ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
    have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    rw [g2]
    exact Subgroup.relIndex_inf_ne_zero (by rw [Subgroup.relIndex_eq_one.2 hι]; exact one_ne_zero) Subgroup.FiniteIndex.index_ne_zero
  let pr : E →* AbsGaloisGroup₂ k := M.π.toMonoidHom
  have hc : Continuous pr := M.π.continuous
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen hΓ).isCompact
  have hX : IsClosed (galoisFibreProduct l pr ι Γ : Set (E × Γ)) :=
    (isClosed_galois_fibreProduct l hc ι).preimage (continuous_id.prodMap continuous_subtype_val)
  have : CompactSpace (galoisFibreProduct l pr ι Γ) := isCompact_iff_compactSpace.1 hX.isCompact
  have : CompactSpace (Gam pr l ι) := isCompact_iff_compactSpace.1 (isClosed_galois_fibreProduct l hc ι).isCompact
  let j : F →* pr.ker := M.j.toMonoidHom.codRestrict _ fun q => (M.ex _).2 ⟨q, rfl⟩
  have jb : Function.Bijective j := ⟨fun a b h => M.inj (congrArg Subtype.val h), fun y => ((M.ex _).1 y.2).imp fun q h => Subtype.ext h⟩
  let η : F ≃* (galoisFibreProductSnd l pr ι Γ).ker := (MulEquiv.ofBijective j jb).trans (galoisFibreProductKerEquiv l pr ι Γ)
  have ηv : ∀ q, (η q).1.1 = (M.j q, 1) := fun q => rfl
  have e1 : Continuous η := continuous_induced_rng.2 (continuous_induced_rng.2 (M.j.continuous.prodMk continuous_const))
  have e2 : Continuous η.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := η.toEquiv) e1
  have f1 : Continuous (fibreProductInclusion l pr ι Γ) := continuous_induced_rng.2
    (continuous_subtype_val.fst.prodMk (continuous_subtype_val.comp continuous_subtype_val.snd))
  have t1 : Continuous (fibreProductKerEquiv l pr ι Γ) := continuous_induced_rng.2 (f1.comp continuous_subtype_val)
  have t2 : Continuous (fibreProductKerEquiv l pr ι Γ).symm := continuous_induced_rng.2 (continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_subtype_val).fst.prodMk continuous_const))
  have f2 : IsOpen ((fibreProductInclusion l pr ι Γ).range : Set (Gam pr l ι)) :=
    Subgroup.isOpen_mono (H₁ := Γ.comap (prG pr l ι)) (fun y hy => ⟨⟨(y.1.1, ⟨y.1.2, hy⟩), y.2⟩, rfl⟩) (hΓ.preimage continuous_subtype_val.snd)
  have := Subgroup.quotient_finite_of_isOpen _ f2
  have : (fibreProductInclusion l pr ι Γ).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨hW, hN⟩ := H ι (fun c => fibreProductKerEquiv l pr ι Γ (η (M.S.c c (ofAdd 1)))) fun c => rfl
  have hs : Function.Surjective (galoisFibreProductSnd l pr ι Γ) := fun τ => by
    obtain ⟨σ, -, a⟩ := g1 τ τ.2
    obtain ⟨e, rfl⟩ := M.surj σ
    exact ⟨⟨(e, τ), a⟩, rfl⟩
  have hD : ∀ γ : galoisFibreProduct l pr ι Γ, M.π γ.1.1 ∈ Dk l ι Γ := fun γ => (mem_Dk_iff ι Γ _).2 ⟨γ.1.2, γ.1.2.2, γ.2⟩
  have hχ : ∀ γ : galoisFibreProduct l pr ι Γ, cy l k (Kb k) (M.π γ.1.1) = padicCyclotomicChar (galoisFibreProductSnd l pr ι Γ γ : padicAbsGaloisGroup l) := fun γ => cyclotomicChar_eq_of_compatible l γ.2
  have key := AbsoluteGrothendieck.CrossedProductExtension.localTheoremOneCusp_holds₂ l hl Γ (galoisFibreProduct l pr ι Γ) (galoisFibreProductSnd l pr ι Γ) g (n + 1) (fun i => η (M.S.a i)) (fun i => η (M.S.b i))
    (fun c => η (M.S.c c (ofAdd 1))) hΓ continuous_subtype_val.snd hs
    (AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.proP_of_continuous_mulEquiv η e1 fun N a _ => M.S.pro ⟨N, a⟩)
    (AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.tw_mark η e1 e2 ⟨by omega, by omega, M.S.one, M.S.univ⟩) ?_
    (we_transport_of_compatible_proj l _ _ (fibreProductInclusion l pr ι Γ) (fibreProductKerEquiv l pr ι Γ) f1 t1 t2 (fun _ => rfl) (fun _ => rfl) hW)
    (noStableNoncuspidalClass_transport l _ _ (fibreProductInclusion l pr ι Γ) (fibreProductKerEquiv l pr ι Γ) t1 t2 (fun _ => rfl) _ hN)
  · obtain ⟨C, i, i1, i2, i3, i4, S, b, ε, π, a1, ⟨a2, a3, a4⟩, ⟨a5, a6, a7⟩, a8⟩ := exists_cuspidal_data_restrictScalars l _ _ hs _ g key
    refine ⟨C, (MonoidHom.fst E Γ).comp ((galoisFibreProduct l pr ι Γ).subtype.comp i), ⟨(continuous_subtype_val.comp i1).fst, i3,
      fun γ => (hχ (i γ)).trans (i4 γ), S, b, ε, η.symm.toMonoidHom.comp π, a1, ⟨e2.comp a2, η.symm.surjective.comp a3,
        fun γ => η.symm.map_eq_one_iff.trans (a4 γ)⟩, ⟨a5, a6, fun c => (a7 c).imp fun γ h => ⟨h.1, ?_⟩⟩, fun γ => ?_⟩, ?_⟩
    · have t := η.symm.toMonoidHom.map_isConj h.2
      rwa [show η.symm.toMonoidHom (η (M.S.c c (ofAdd 1))) = M.S.c c (ofAdd 1) from η.symm_apply_apply _] at t
    · have t := ηv (η.symm (π γ))
      rw [η.apply_symm_apply] at t
      show (i (γ.restrictScalars C.L)).1.1 = M.j (η.symm (π γ))
      rw [a8]
      exact congrArg Prod.fst t
    · ext e
      constructor
      · rintro ⟨γ, rfl⟩
        exact hD (i γ)
      · intro he
        obtain ⟨τ, a, b⟩ := (mem_Dk_iff ι Γ _).1 he
        obtain ⟨γ, hγ⟩ := i2 ⟨(e, ⟨τ, a⟩), b⟩
        exact ⟨γ, congrArg (fun y => y.1.1) hγ⟩
  · intro c
    refine ⟨η.toMonoidHom.comp (M.S.c c).toMonoidHom, e1.comp (M.S.c c).continuous, rfl, fun γ => ?_⟩
    obtain ⟨r, r1, r2⟩ := hP γ.1.1 (g2 ▸ hD γ : _ ∈ Dk l ι ⊤ ⊓ U).2 c
    obtain ⟨q, rfl⟩ := (M.ex r).1 r1
    have t := r2 1
    rw [mul_one, hχ] at t
    refine ⟨η q, ?_⟩
    ext : 2
    · exact t
    · exact (mul_inv_eq_one.2 (mul_one _)).trans (mul_inv_eq_one.2 (mul_one _)).symm

theorem xw_of_eo_cu_nc : TwoSurfaceGroupsLemma → HyperbolicSurfaceCuspLemma → PlaceValuationRingLemma → WeightsZeroOneGiveLocalCurve := fun _ _ _ => cuspidal_extension_fibre_product
end ProPGrothendieck.CuspidalExtension
