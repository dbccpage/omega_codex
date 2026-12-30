import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.SmashProduct
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.WittLaws
open CategoryTheory MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum LiftTensorProduct
open SphericalLifts (lm isMap_comp)

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I] {U X : Cx p I} (o : U.Unit)

namespace LiftTensorProduct

include o in
theorem unit_deg {i n} {x : U.M i} (h : x ∈ DifferentialGrading.X n) (k : n ≠ 0) : x = 0 := by
  rw [← (U.isDG i).part_self (o.deg i x), (U.isDG i).part_apply 0 h, if_neg k]

include o in
theorem unit_d {i} (x : U.M i) : d x = 0 := unit_deg o ((U.isDG i).d_mem (o.deg i x)) (by simp)

theorem unit_surj {i} (x : U.M i) : ∃ r : ZMod p, r • o.one i = x := (o.bijective i).2 x

theorem unit_map (y : ∀ i, X.M i) (mem : ∀ i, y i ∈ DifferentialGrading.X 0) (cl : ∀ i, d (y i) = 0) (nat : ∀ {i j} (φ : i ⟶ j), X.map φ (y i) = y j) :
    ∃ f, IsChainMapOverId U X 0 f ∧ ∀ i (r : ZMod p), f i (r • o.one i) = r • y i := by
  have this (i) : ∃ f : U.M i →ₗ[ZMod p] X.M i, ∀ r : ZMod p, f (r • o.one i) = r • y i :=
    let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod p) _ (o.one i)) (o.bijective i)
    ⟨e.symm.toLinearMap.smulRight (y i), fun r => congrArg (· • y i) (e.symm_apply_apply r)⟩
  choose f h using this
  refine ⟨fun i => f i, ⟨⟨fun i => map_add (f i), fun i n x m => ?_, fun {i j} φ x => ?_⟩, fun i x => ?_⟩, h⟩ <;> obtain ⟨r, rfl⟩ := unit_surj o x
  · change f i _ ∈ DifferentialGrading.X (M := X.M i) _
    obtain rfl | k := eq_or_ne n 0
    · rw [h]; exact (X.isDG i).smul_mem r (mem i)
    · rw [unit_deg o m k, map_zero]; exact zero_mem _
  · change f j _ = X.map φ (f i _)
    rw [ZMod.map_smul (U.map φ), o.map_one, h, h, ZMod.map_smul, nat]
  · change d (f i _) = f i _
    rw [unit_d o, h, (X.isDG i).d_smul, cl, map_zero, smul_zero]

theorem unit_fund : ∃ f, IsDiagramQuasiIso U (lc p (𝟙_ _)) f ∧ ∀ i (r : ZMod p), f i (r • o.one i) = r • fund p i := by
  obtain ⟨f, m, h⟩ := unit_map o (fund p) (fund_mem p) (d_fund p) (map_fund p)
  refine ⟨f, ⟨m, fun i => ⟨fun x y _ e => ?_, fun y c => ?_⟩⟩, h⟩
  · obtain ⟨r, rfl⟩ := unit_surj o x
    exact ⟨0, by simp [(fund_spec p i).1 y r (e.trans (h i r))]⟩
  · obtain ⟨r, z, e⟩ := (fund_spec p i).2 y c
    exact ⟨_, z, unit_d o _, (h i r).trans e⟩

theorem witt_sphere : ∃ f, IsSphericalQuasiIso (sphericalWittLift o.toMeans) (fl p (𝟙_ _)) f ∧ ∀ i (r : ZMod p), f i (r • o.one i) = r • fund p i := by
  obtain ⟨f, q, h⟩ := unit_fund o
  refine ⟨f, ⟨?_, q.2⟩, h⟩
  obtain e | ⟨⟨j⟩⟩ := isEmpty_or_nonempty I
  · exact .null _ _ ⟨e.elim, ⟨e.elim, e.elim, @fun i => e.elim i⟩, e.elim⟩
  let U' : Cx p (Discrete Unit) := U.comap ((Functor.const _).obj j)
  let o' : U'.Unit := ⟨⟨fun _ => o.mean j, fun _ => o.deg j, fun _ => o.nat (𝟙 j), fun _ => o.emb j⟩, fun _ => o.one j, fun _ => o.bijective j,
    fun _ => o.map_one (𝟙 j), fun _ => o.mean_one j⟩
  have u : I ⥤ Discrete Unit := Functor.star I
  clear_value o' U'
  obtain ⟨f', q', h'⟩ := unit_fund o'
  obtain ⟨a, ha⟩ := GSph.exists_source (fl p (𝟙_ _)) q'.1 q'.2
  obtain ⟨g, m, hg⟩ := unit_map (X := U'.comap u) o (fun _ => o'.one _) (fun _ => o'.deg _ _) (fun _ => unit_d o' _) fun _ => o'.map_one _
  have := (sphericalWittLift_unit (u := u) o o' a (f := g) ⟨⟨m.add, m.deg, m.nat⟩, m.comm⟩ fun i => by simpa using hg i 1).comp (ha.comap u)
  refine sph_congr (g := f) this fun i x => ?_
  obtain ⟨r, rfl⟩ := unit_surj o x
  exact (congrArg (f' _) (hg i r)).trans ((h' _ r).trans (h i r).symm)
end LiftTensorProduct

theorem smashProductLift_one (β : U.Tens X X) (a) (h : ∀ i x, β.mul i (o.one i) x = x) : GSph (smashProductLift β (sphericalWittLift o.toMeans) a) a 0 fun _ z => z := by
  have ext {P Y : Cx p I} {f g} (hf : IsChainMapOverId (auxComplex U P) Y 0 f) (hg : IsChainMapOverId (auxComplex U P) Y 0 g) (e : ∀ i y, f i (o.one i ⊗ₜ y) = g i (o.one i ⊗ₜ y)) :
      ∀ i z, f i z = g i z := ext_tmul hf hg fun i x y => by
    obtain ⟨r, rfl⟩ := unit_surj o x
    rw [TensorProduct.smul_tmul, e]
  obtain ⟨A, P, w, s, t, hs, ht⟩ := exists_flat a
  obtain ⟨l, m, hl⟩ : ∃ l, IsChainMapOverId (auxComplex U P) P 0 l ∧ ∀ i y, l i (o.one i ⊗ₜ y) = y := by
    have this (i) : ∃ m : U.M i →ₗ[ZMod p] P.M i →ₗ[ZMod p] P.M i, IsTensorProduct m ∧ ∀ (r : ZMod p) y, m (r • o.one i) y = r • y :=
      let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod p) _ (o.one i)) (o.bijective i)
      ⟨LinearMap.lsmul _ _ ∘ₗ e.symm.toLinearMap, .of_equiv (e.symm.rTensor _ ≪≫ₗ TensorProduct.lid _ _) fun _ _ => rfl,
        fun r y => congrArg (· • y) (e.symm_apply_apply r)⟩
    choose m b hm using this
    refine ⟨_, (isDiagramQuasiIso_ofTens ⟨m, b, fun i k n x y u v => ?_, fun i k x y u => ?_, fun φ x y => ?_⟩).1,
      fun i y => show m i (o.one i) y = y by simpa using hm i 1 y⟩ <;> obtain ⟨r, rfl⟩ := unit_surj o x
    · obtain rfl | k := eq_or_ne k 0
      · rw [hm, zero_add]; exact (P.isDG i).smul_mem r v
      · rw [unit_deg o u k]; simp
    · obtain rfl | k := eq_or_ne k 0
      · rw [hm, hm, unit_d o, (P.isDG i).d_smul]; simp
      · rw [unit_deg o u k]; simp
    · rw [ZMod.map_smul (U.map φ), o.map_one, hm, hm, ZMod.map_smul]
  obtain ⟨f, q, hf⟩ := witt_sphere o
  have u := (q.smash hs).comp (smash_flat _ _)
  have v := ((IsSphericalQuasiIso.id (sphericalWittLift o.toMeans)).smash ht).comp (sq_smashProductLift β _ _)
  refine sq_source v ht.1 (sq_target u.1 hs m (spherical_flat_chain_map (λ_ A).hom) (ext (isMap_comp u.cx.1 (isChainMapOverId_flat_chain_map p _)) (isMap_comp m hs.cx.1) fun i y => ?_))
    (mp_id X) (ext v.cx.1 (isMap_comp m ht.cx.1) fun i y => ?_)
  · rw [hl, tensorComplexMap_tmul, show f i (o.one i) = fund p i by simpa using hf i 1, sh_unit]
  · rw [hl]; exact h i _

end ArtinAllFields.GammaSpaceModel
