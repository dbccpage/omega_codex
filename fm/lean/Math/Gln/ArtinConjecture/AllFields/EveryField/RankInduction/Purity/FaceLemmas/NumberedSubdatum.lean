import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FrameVariables
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Characters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.NumberedSubdatumExistence
open ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W A B : Type} [CommRing W] [CommRing A] [CommRing B] [IsScal p W] [IsCNL B]

theorem exists_sub {y : Datum N B S} (sm : y.Small) (nb : y.Numbered) (ix : Fin (n + 1) → Fin N) : ∃ z : Datum (n + 1) B S, z.Small ∧ z.Numbered ∧ ∀ i, z.δ i = y.δ (ix i) := by
  let r (v : Tame S) (i) : B := y.δ (ix i) v.φ
  have mo (v) := NumberedRoots.isMonicOfDegree_rt (r v)
  refine ⟨⟨fun i => y.δ (ix i), fun v i => (y.poly v %ₘ NumberedRoots.rt (r v)).coeff i, fun v => Sh.esym (r v)⟩, ⟨fun _ => sm.δ _, fun v i => (residue_eq_zero_iff _).1 ?_⟩,
    ⟨fun _ => rfl, fun v i => (nb.τ v _).trans (congrArg _ ?_)⟩, fun _ => rfl⟩
  · rw [← coeff_map, map_modByMonic _ (mo v).2]
    simp [Datum.poly, Polynomial.map_sum, (residue_eq_zero_iff _).2 (sm.η v _)]
  · have := as_sum_range_C_mul_X_pow' _ ((natDegree_modByMonic_lt (y.poly v) (mo v).2 fun h => by simpa [h] using (mo v).1).trans_eq (mo v).1)
    rw [Finset.sum_range] at this
    refine (eval₂_modByMonic_eq_self_of_root (f := .id B) ?_).symm.trans (congrArg (eval (r v i - 1)) this)
    rw [eval₂_id, NumberedRoots.rt, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [r])

theorem exists_hom (dp : S.IsDeep) (𝔣 : RankInduction₂.Frame W n S) [Algebra W B] (hp : (p : B) ∈ maximalIdeal B) {y : Datum (n + 1) B S} (sm : y.Small) (nb : y.Numbered)
    (tors : ∀ i a, IsOfFinOrder a → y.δ i a = 1) {x} (m : x ∈ maximalIdeal B) : ∃ φ : 𝔣.Λ →ₐ[W] B, IsLocalHom φ.toRingHom ∧ y.Same (𝔣.y.map φ.toRingHom) ∧ φ (.X 𝔣.w) = x := by
  let val : TCo F n → B := fun
    | .par .w => x
    | .par (.δ v g i) => y.δ i (S.loc v.1.place g.1) - 1
    | .η v i => if h : v.1 ∈ S.primes then y.η ⟨⟨_, h⟩, v.2⟩ i else 0
    | .a v i => (NumberedRoots.rt fun j => (y.δ j (S.loc v.1.place (Gal.frob v.1))).1).coeff i
  have mem : ∀ c, val c ∈ maximalIdeal B := fun
    | .par .w => m
    | .par (.δ ..) => sm.δ _ _
    | .η .. => by dsimp only [val]; split_ifs; exacts [sm.η _ _, zero_mem _]
    | .a v i => by
      have (j a : _) : residue B (y.δ j a) = 1 := Ideal.Quotient.eq.2 (sm.δ j a)
      dsimp only [val]
      rw [← residue_eq_zero_iff, ← coeff_map, NumberedRoots.map_rootPolynomial]; simp [this, NumberedRoots.rt, i.2.ne]
  have := NumberedRoots.scal_local (algebraMap W B) hp
  obtain ⟨f, l, hC, hX, -⟩ := NumberedRoots.ps_ex (algebraMap W B) (fun k => val (𝔣.var k)) fun _ => mem _
  suffices y.Same (𝔣.y.map f) from ⟨⟨f, hC⟩, l, this, (hX _).trans (congrArg val 𝔣.var_w)⟩
  refine ⟨fun i a => ?_, funext₂ fun v i => ?_, funext fun v => ?_⟩
  · have w := NumberedRoots.wild_gens 𝔣 i ((y.δ i).eqLocus ((𝔣.y.map f).δ i)) (NumberedRoots.closed_eq hp (sm.δ i) fun g => by have := map_nonunit f _ (𝔣.small.δ i g); rwa [map_sub, map_one] at this)
      (fun a o => (tors i a o).trans (by simp [Datum.map, 𝔣.tors i a o])) fun k v g e => Units.ext (.trans (by simp [hX, e, val]) (congrArg f (NumberedRoots.var_δ 𝔣 e)).symm)
    change NumberedRoots.wildProjection S a ∈ (y.δ i).eqLocus ((𝔣.y.map f).δ i)
    rw [← S.prod_incl_proj a, map_prod]
    refine prod_mem fun v _ => ?_
    obtain ⟨g, e⟩ := toCl_surjective _ _ (S.proj v a)
    rw [NumberedRoots.wildProjection_incl, ← e, ← cl_coe, ← S.loc_place]
    split_ifs with h
    exacts [w ⟨v, h⟩ ⟨⟨g, g.2.2⟩, g.2.1⟩, one_mem _]
  · change _ = f (𝔣.y.η v i)
    rw [NumberedRoots.y_η, hX, NumberedRoots.var_etaIndex]; exact Eq.symm (dif_pos v.1.2)
  · simp only [NumberedRoots.y_s, hX, NumberedRoots.var_aIndex, val]
    rw [NumberedRoots.qOf_coeff (NumberedRoots.isMonicOfDegree_rt _), NumberedRoots.sP_rt_eq_esym]; exact nb.s v

theorem exists_st [IsCNL A] (f : A →+* B) [IsLocalHom f] : ∃ (st : ∀ j, Sh.TruncatedStageRing A j →+* Sh.TruncatedStageRing B j) (oo : OO A →+* OO B), (∀ j z, st j (algebraMap A _ z) = algebraMap B _ (f z)) ∧
    IsLocalHom oo ∧ ∀ z, oo (Sh.lim _ z) = Sh.lim _ fun i => st i.1 (z i) :=
  ⟨fun _ => Ideal.quotientMap _ f ((Ideal.pow_right_mono (map_nonunit f) _).trans (Ideal.le_comap_pow ..)), ArtinSoluble.UltraRing.map (ArtinSoluble.UltraRing.map f), fun _ _ => rfl,
    inferInstanceAs (IsLocalHom (ArtinSoluble.UltraRing.map (ArtinSoluble.UltraRing.map f))), (Sh.red_surjective A).forall.2 fun z => (congrArg _ (Sh.lim_red A z)).trans (Sh.lim_red B (f ∘ z)).symm⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.NumberedSubdatumExistence
