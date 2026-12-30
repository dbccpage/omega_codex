import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.GaloisAction
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.HeckePolynomial
noncomputable section
open scoped Classical
namespace ArtinAllFields.Cx.StageConjugation
open Matrix hiding comp_apply compl
open Ch Lc Function NumberField
open scoped SphereSpectrum.EquivariantOperator
open SphereSpectrum.EquivariantOperator (finiteAdeleEmbeddingMap_galois_bijective adelicGeneralLinearMap_bijective generalLinearEmbeddingMap_bijective mat_bij galPt val_adelicGeneralLinearMap_galois)
variable {p N : ℕ} {K R W G : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [Group G] [MulSemiringAction G K] {X : Side p K}
  {S T : Set (Pl K)} (σ τ : G)

@[scoped simp] theorem below_below₂ (w : Pl K) : below (gal K σ) (below (gal K τ) w) = below (gal K (τ * σ)) w := by rw [gal_mul, below_comp]
@[scoped simp] theorem sub_sub (F : CoordSubspace K N) : subspaceBaseChange (gal K σ) (subspaceBaseChange (gal K τ) F) = subspaceBaseChange (gal K (σ * τ)) F := by rw [gal_mul, FieldEmbedding.subspaceBaseChange_comp]

theorem below_bijective : Bijective (below (gal K σ)) := bijective_iff_has_inverse.2 ⟨below (gal K σ⁻¹), fun _ => by simp, fun _ => by simp⟩
theorem sub_bij : Bijective (subspaceBaseChange (N := N) (gal K σ)) := bijective_iff_has_inverse.2 ⟨subspaceBaseChange (gal K σ⁻¹), fun _ => by simp, fun _ => by simp⟩
theorem sub_bot {F : CoordSubspace K N} : subspaceBaseChange (gal K σ) F = ⊥ ↔ F = ⊥ := (sub_bij σ).1.eq_iff' (by simp)
theorem sub_top {F : CoordSubspace K N} : subspaceBaseChange (gal K σ) F = ⊤ ↔ F = ⊤ := (sub_bij σ).1.eq_iff' (by simp)

theorem val_gal (w : Pl K) (x) : ArtinSoluble.Z.K.Ad.val w (finiteAdeleEmbeddingMap (gal K σ) x) = ArtinSoluble.Z.K.Ad.val (below (gal K σ) w) x := by
  obtain ⟨e, -, h⟩ := FieldEmbedding.val_finiteAdeleEmbeddingMap (gal K σ) w
  obtain ⟨y, hy⟩ := (finiteAdeleEmbeddingMap_galois_bijective σ).2 (unif w).val
  have := congrArg WithZero.log (h y)
  rw [hy, valuation_unif, if_pos rfl, WithZero.log_exp, WithZero.log_pow, nsmul_eq_mul] at this
  rw [h, show e = 1 by have := Int.eq_one_or_neg_one_of_mul_eq_neg_one this.symm; omega, pow_one]

theorem absNorm_gal (w : Pl K) : Ideal.absNorm (below (gal K σ) w).asIdeal = Ideal.absNorm w.asIdeal :=
  w.asIdeal.toAddSubgroup.index_comap_of_surjective (f := (RingOfIntegers.mapRingHom (gal K σ)).toAddMonoidHom)
    (RingOfIntegers.mapRingEquiv (MulSemiringAction.toRingEquiv G K σ)).surjective

theorem eps_gal [Fact p.Prime] [Algebra ℤ_[p] R] [IsTotallyComplex K] (h : below (gal K σ) ⁻¹' T = T) (x) : eps p T R (ideleMap (gal K σ) x) = eps p T R x := by
  refine Units.ext ?_
  rw [EpsilonCharacter.val_eps, EpsilonCharacter.val_eps (R := R)]
  refine congrArg _ (PadicInt.ext ?_)
  rw [EpsilonCharacter.eps_eq, EpsilonCharacter.eps_eq, show part T (ideleMap (gal K σ) x) = ideleMap (gal K σ) (part T x) by rw [ideleMap_part, h]]
  refine congrArg₂ (fun a (b : ℚ) => (a * b : ℚ_[p])) (EpsilonCharacter.eq_adelicPadicNorm (f := fun x => EpsilonCharacter.nm p (finiteAdeleEmbeddingMap (gal K σ) x)) (by fun_prop) (fun a => ?_) (part T x).val)
    (finprod_eq_of_bijective _ (below_bijective σ) fun w => by rw [absNorm_gal, ← val_gal]; rfl)
  rw [finiteAdeleEmbeddingMap_algebraMap, EpsilonCharacter.adelicPadicNorm_algebraMap]
  exact congrArg _ (Algebra.norm_eq_of_algEquiv (.ofBijective (gal K σ).toRatAlgHom (MulAction.bijective σ)) a)

def tr (f : GA K N → W) (a : GA K N) : W := f (adelicGeneralLinearMap (gal K σ) a)

@[scoped simp] theorem tr_tr (f : GA K N → W) : tr σ (tr τ f) = tr (τ * σ) f := funext fun _ => by simp [tr]
@[scoped simp] theorem tr_one (f : GA K N → W) : tr (1 : G) f = f := funext fun _ => by simp [tr]

variable (X S) in
structure Keeps : Prop where
  side : below (gal K σ) ⁻¹' X.P = X.P
  stable : below (gal K σ) ⁻¹' S = S

namespace Keeps
variable {σ} (h : Keeps X S σ) {π : Submodule R (GA K N → W)} {f : GA K N → W}
include h

theorem mem_P (v) : below (gal K σ) v ∈ X.P ↔ v ∈ X.P := Set.ext_iff.1 h.side v
theorem mem_S (v) : below (gal K σ) v ∈ S ↔ v ∈ S := Set.ext_iff.1 h.stable v

theorem inv : Keeps X S σ⁻¹ := ⟨Set.ext fun _ => (h.mem_P _).symm.trans (by simp), Set.ext fun _ => (h.mem_S _).symm.trans (by simp)⟩

theorem part_adelicGeneralLinearMap (a : GA K N) : part S (adelicGeneralLinearMap (gal K σ) a) = adelicGeneralLinearMap (gal K σ) (part S a) ∧ part Sᶜ (adelicGeneralLinearMap (gal K σ) a) = adelicGeneralLinearMap (gal K σ) (part Sᶜ a) := by
  simp [adelicGeneralLinearMap_part, h.stable]

theorem loc {F : CoordSubspace K N} {w x} (m : x ∈ X.loc F (below (gal K σ) w)) : locMap (gal K σ) w ∘ x ∈ X.loc (subspaceBaseChange (gal K σ) F) w := by
  unfold Side.loc at m
  induction m using Submodule.span_induction with
  | zero => exact (congrArg (· ∈ _) (funext fun _ => map_zero _)).mpr (Submodule.zero_mem _)
  | add _ _ _ _ a b => exact (congrArg (· ∈ _) (funext fun _ => map_add _ _ _)).mpr (add_mem a b)
  | smul r _ _ a => exact (congrArg (· ∈ _) (funext fun _ => RingHom.map_mul _ _ _)).mpr (Submodule.smul_mem _ (locMap _ w r) a)
  | mem _ m =>
    obtain ⟨x, m, rfl⟩ := m
    refine Submodule.subset_span ⟨gal K σ ∘ x, ?_, funext fun j => by simp only [comp_apply]; rw [← ev_alg, ← finiteAdeleEmbeddingMap_algebraMap, ev_finiteAdeleEmbeddingMap, ev_alg]⟩
    rw [h.mem_P] at m
    split_ifs at m ⊢
    · exact (Surjective.comp_left (g := gal K σ) (MulAction.surjective σ)).forall.2 fun y k =>
        ((gal K σ).map_dotProduct x y).symm.trans (by rw [m y ((FieldEmbedding.comp_mem_subspaceBaseChange _).1 k), map_zero])
    · exact (FieldEmbedding.comp_mem_subspaceBaseChange _).2 m

theorem pos (F : CoordSubspace K N) (a) : X.pos (subspaceBaseChange (gal K σ) F) (adelicGeneralLinearMap (gal K σ) a) = X.pos F a ∘ below (gal K σ) := by
  let P (i : Fin N) F (a : GA K N) (v : Pl K) := ∃ x, a.val.map (ev v) *ᵥ x ∈ X.loc F v ∧ x i ≠ 0 ∧ ∀ j > i, x j = 0
  have k {σ : G} (h : Keeps X S σ) i F a w : P i F a (below (gal K σ) w) → P i (subspaceBaseChange (gal K σ) F) (adelicGeneralLinearMap (gal K σ) a) w := fun ⟨x, m, n⟩ =>
    ⟨locMap _ w ∘ x, by
      rw [show (adelicGeneralLinearMap (gal K σ) a).val.map (ev w) = (a.val.map (ev (below (gal K σ) w))).map (locMap (gal K σ) w) from Matrix.ext fun _ _ => ev_finiteAdeleEmbeddingMap _ _ _]
      simpa only [comp_def, RingHom.map_mulVec] using h.loc m, by simpa using n⟩
  have e i w : P i (subspaceBaseChange (gal K σ) F) (adelicGeneralLinearMap (gal K σ) a) w ↔ P i F a (below (gal K σ) w) := ⟨by
    simpa using k h.inv i (subspaceBaseChange (gal K σ) F) (adelicGeneralLinearMap (gal K σ) a) (below (gal K σ) w), k h i F a w⟩
  funext w
  simp only [Side.pos, comp_apply, Finset.map_inj]
  exact Finset.filter_congr fun i _ => iff_congr (e i w) (h.mem_P w).not.symm

theorem allow {𝓘} {I : Pos K} : I ∘ below (gal K σ) ∈ X.allow S 𝓘 ↔ I ∈ X.allow S 𝓘 :=
  and_congr (exists_congr fun _ => and_congr_right' (.trans (by simp only [Side.HasType, Side.Spec, Side.cnt, h.mem_S, h.mem_P, comp_apply]) (below_bijective σ).2.forall.symm))
    (forall_congr' fun _ => imp_congr_left (.trans (by simp only [IsStd, h.mem_S, comp_apply]) (below_bijective σ).2.forall.symm))

theorem isMap {𝒮 𝒮' : Submodule R (GA K N → W)} (m : ∀ f ∈ 𝒮', tr σ⁻¹ f ∈ 𝒮) (𝓘) :
    (X.sys 𝒮' (X.allow S 𝓘)).IsMap (X.sys 𝒮 (X.allow S 𝓘)) (generalLinearEmbeddingMap (gal K σ)) (vertexEmbeddingMap (gal K σ)) (tr σ⁻¹) :=
  ⟨vertexEmbeddingMap_smul _, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => funext fun _ => by simp [tr, adelicGeneralLinearMap_emb h.inv.side], fun _ _ => m,
    fun s _ f _ n => (adelicGeneralLinearMap_bijective σ).2.forall.2 fun a al => .trans (by simp [tr]) (n a fun F sh => by
      simpa only [Side.Allows, sub_bot, sub_top, h.pos, h.allow] using al (subspaceBaseChange (gal K σ) F) (List.forall_mem_map.2 fun v m => ⟨F, sh v m, rfl⟩))⟩

theorem sum_cosets (F : GA K N → W) (inv : ∀ u ∈ cong p K N, ∀ x, F (x * part Sᶜ u) = F x) :
    ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), F x.out = ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), F (adelicGeneralLinearMap (gal K σ) x.out) := by
  let E : Equiv.Perm (GA K N ⧸ (cong p K N).map (part Sᶜ)) := Quotient.congr (.ofBijective _ (adelicGeneralLinearMap_bijective σ)) fun x x' => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    exact (exists_congr fun u => by simp only [SetLike.mem_coe, Equiv.ofBijective_apply, adelicGeneralLinearMap_mem_cong, ← map_inv, ← map_mul, h.part_adelicGeneralLinearMap,
      (adelicGeneralLinearMap_bijective σ).1.eq_iff]).trans (adelicGeneralLinearMap_bijective σ).2.exists.symm
  refine (finsum_eq_of_bijective E E.bijective fun x => ?_).symm
  obtain ⟨⟨_, u, hu, rfl⟩, k⟩ := QuotientGroup.mk_out_eq_mul ((cong p K N).map (part Sᶜ)) (adelicGeneralLinearMap (gal K σ) x.out)
  rw [show E x = QuotientGroup.mk (adelicGeneralLinearMap (gal K σ) x.out) from congrArg E x.out_eq.symm, k, inv u hu]

theorem latAct (γ : GeneralLinearOver K N) (a) : adelicGeneralLinearMap (gal K σ) '' X.latAct γ a = X.latAct (generalLinearEmbeddingMap (gal K σ) γ) (adelicGeneralLinearMap (gal K σ) '' a) := by
  simp [Side.latAct, Set.image_smul_distrib, adelicGeneralLinearMap_emb h.side]

theorem good (a : Set (GA K N)) (g : a ∈ X.good) : adelicGeneralLinearMap (gal K σ) '' a ∈ X.good := by
  refine (congrArg IsNeat (Subgroup.ext fun γ => ?_)).mp (SphereSpectrum.EquivariantOperator.isNeat_comap_gal σ⁻¹ g)
  rw [Subgroup.mem_comap, Fn.mem_stab₁, Fn.mem_stab₁, ← (adelicGeneralLinearMap_bijective σ).1.image_injective.eq_iff, h.latAct]; simp

theorem idem_iff (y y' : Mat K N N) : idem S • y.map (finiteAdeleEmbeddingMap (gal K σ)) = idem S • y'.map (finiteAdeleEmbeddingMap (gal K σ)) ↔ idem S • y = idem S • y' := by
  simpa only [SphereSpectrum.EquivariantOperator.map_idem, h.stable] using (mat_bij σ).1.eq_iff (a := idem S • y) (b := idem S • y')

theorem zetaLattice_galois (j : SubspaceFlagVertex K N) (z) : X.zetaLattice S (cong p K N) (vertexEmbeddingMap (gal K σ) j) (galPt σ z) = adelicGeneralLinearMap (gal K σ) '' X.zetaLattice S (cong p K N) j z := by
  refine Set.ext ((adelicGeneralLinearMap_bijective σ).2.forall.2 fun x => ?_)
  rw [(adelicGeneralLinearMap_bijective σ).1.mem_set_image]
  refine (adelicGeneralLinearMap_bijective σ).2.exists.trans (exists_congr fun u => ?_)
  simp only [adelicGeneralLinearMap_mem_cong, galPt, vertexEmbeddingMap, Vx.map_g, ← adelicGeneralLinearMap_emb h.side, ← map_mul, h.part_adelicGeneralLinearMap, (adelicGeneralLinearMap_bijective σ).1.eq_iff, val_adelicGeneralLinearMap_galois, ← Matrix.map_mul, h.idem_iff]

variable [Fact p.Prime]

theorem unif_diag (lev : IsLev p S) {v} (hv : v ∉ S) (i : ℕ) : ∃ u ∈ cong p K N,
    adelicGeneralLinearMap (gal K σ) (diag fun j => if j.1 < i then (unif (below (gal K σ) v))⁻¹ else 1) = (diag fun j => if j.1 < i then (unif v)⁻¹ else 1) * part Sᶜ u := by
  obtain ⟨x, hx⟩ : ∃ x, x = unif v / ideleMap (gal K σ) (unif (below (gal K σ) v)) := ⟨_, rfl⟩
  have a : part {v} x = x := by
    simp only [hx, unif, map_div, ideleMap_part, part_part, Set.inter_self, show below (gal K σ) ⁻¹' {below (gal K σ) v} = {v} from Set.ext fun _ => (below_bijective σ).1.eq_iff]
  have b w : ArtinSoluble.Z.K.Ad.val w x.val = 1 := by
    rw [hx, div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, mul_inv_eq_one₀ (EpsilonCharacter.val_ne _ _)]
    exact .trans (by simp only [valuation_unif, (below_bijective σ).1.eq_iff]) (val_gal σ w _).symm
  have m (x : (Af K)ˣ) (b : ∀ w, ArtinSoluble.Z.K.Ad.val w x.val = 1) (k l : Fin N) : (diag fun j => if j.1 < i then x else 1 : GA K N).val k l ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
    rw [val_diag, diagonal_apply]; split_ifs; exacts [fun w => (b w).le, one_mem _, zero_mem _]
  refine ⟨_, part_mem_cong_of_tame (T := {v}) (by rintro _ rfl; exact mt (lev.wild ·) hv) (mem_cong_one.2 ⟨m x b, ?_⟩), ?_⟩
  · simpa only [← map_inv, Pi.inv_def, apply_ite Inv.inv, inv_one] using m x⁻¹ fun w => by rw [map_units_inv, b, inv_one]
  rw [part_part, show Sᶜ ∩ {v} = {v} by simpa, part_diag, ← map_mul, FieldEmbedding.adelicGeneralLinearMap_diag]
  refine congrArg _ (funext fun j => ?_)
  simp only [comp_apply, Pi.mul_apply]
  split_ifs
  · rw [a, hx, map_inv, div_eq_mul_inv, inv_mul_cancel_left]
  · simp only [map_one, mul_one]

theorem hecke (lev : IsLev p S) {v} (hv : v ∉ S) (i) (m : f ∈ coef S (cong p K N) π) : tr σ (heckeP v i f) = heckeP (below (gal K σ) v) i (tr σ f) := by
  let P (v : Pl K) (x : GA K N) := ∃ u₁ ∈ cong p K N, ∃ u₂ ∈ cong p K N, x = part Sᶜ u₁ * (diag fun j => if j.1 < i then (unif v)⁻¹ else 1) * part Sᶜ u₂
  have k {σ : G} (h : Keeps X S σ) {v} (hv : v ∉ S) x : P (below (gal K σ) v) x → P v (adelicGeneralLinearMap (gal K σ) x) := by
    rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨u, hu, e⟩ := h.unif_diag (N := N) lev hv i
    exact ⟨_, (adelicGeneralLinearMap_mem_cong (gal K σ)).2 ha, _, mul_mem hu ((adelicGeneralLinearMap_mem_cong (gal K σ)).2 hb), by simp only [map_mul, h.part_adelicGeneralLinearMap, e, mul_assoc]⟩
  have hw := mt (h.mem_S v).1 hv
  funext a
  rw [tr, ← sum_heckeFn (R := R) lev hv m.2.1, ← sum_heckeFn (R := R) lev hw fun u hu x => by
      simp only [tr, map_mul, ← (h.part_adelicGeneralLinearMap u).2, m.2.1 _ ((adelicGeneralLinearMap_mem_cong _).2 hu)],
    h.sum_cosets (fun x => heckeFn p R S v i x • f (adelicGeneralLinearMap (gal K σ) a * x)) fun u hu x => by
      rw [← mul_assoc, m.2.1 u hu, ← heckeFn_inv 1 (one_mem _) u hu x, map_one, one_mul]]
  refine finsum_congr fun x => congrArg₂ (· • f ·) (if_congr (and_congr_right' ⟨?_, k h hv _⟩) (by rw [absNorm_gal]) rfl) (map_mul ..).symm
  change P _ _ → P _ _
  simpa using k h.inv hw (adelicGeneralLinearMap (gal K σ) x.out)

variable [Algebra ℤ_[p] R]

theorem ps {δ δ' : Fin N → (Af K)ˣ →* Rˣ} (e : ∀ k x, δ k (ideleMap (gal K σ) x) = δ' k x) : f ∈ X.ps W S δ → tr σ f ∈ X.ps W S δ' := fun ⟨a, b, c, C, k, o⟩ => by
  have co := isClosedEmbedding_adelicGeneralLinearMap (N := N) (gal K σ)
  have := X.totallyComplex
  refine ⟨fun x u t tri y => ?_, fun u hu x => ?_, ((co.continuous.tendsto' 1 1 (map_one _)).eventually c).mono fun x e a => by simp only [tr, map_mul, e],
    _, co.isCompact_preimage k, fun a n => o _ (by rwa [(h.part_adelicGeneralLinearMap a).2])⟩
  · have w : X.wt S δ (ideleMap (gal K σ) ∘ t) = X.wt S δ' t := by
      have k x : part S (ideleMap (gal K σ) x) = ideleMap (gal K σ) (part S x) := by rw [ideleMap_part, h.stable]
      simp only [Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, comp_apply, k, MonoidHom.inv_apply, MonoidHom.mul_apply,
        MonoidHom.pow_apply, e, eps_gal σ h.side, eps_gal σ (T := X.Pᶜ) (congrArg compl h.side)]
    simpa only [tr, map_mul, h.part_adelicGeneralLinearMap, w] using a (adelicGeneralLinearMap (gal K σ) x) _ _ ((isTri_adelicGeneralLinearMap h.side).2 tri) (adelicGeneralLinearMap (gal K σ) y)
  · simp only [tr, map_mul, ← (h.part_adelicGeneralLinearMap u).2, b _ ((adelicGeneralLinearMap_mem_cong _).2 hu)]

theorem zetaKernel_galois {c : Ker N N K R} {la} (Z : X.IsZetaDatum S (cong p K N) (cong p K N) stdTest c la) (m : f ∈ coef S (cong p K N) π) (z) :
    X.zetaKernel S (cong p K N) stdTest la f (galPt σ z) = X.zetaKernel S (cong p K N) stdTest (la ∘ ideleMap (gal K σ)) (tr σ f) z := by
  obtain ⟨a, y⟩ := z
  have := X.totallyComplex
  rw [galPt, Cv.zetaKernel_eq_finsum, Cv.zetaKernel_eq_finsum, h.sum_cosets (fun x => Cv.term X S stdTest la _ _ x • f x) fun u hu x => by
    rw [m.2.1 u hu, Cv.term_inv X Z.lev Z.cls.unram isLv_congruence_group (fun u hu m => by simpa using Z.inv 1 (one_mem _) u hu m) _ _ u hu]]
  have k (y : Mat K N N) : stdTest (idem Sᶜ • y.map (finiteAdeleEmbeddingMap (gal K σ))) = (stdTest (idem Sᶜ • y) : R) :=
    if_congr (forall₂_congr fun i j => .trans (by simp [finiteAdeleEmbeddingMap_idem, h.stable]) (finiteAdeleEmbeddingMap_mem_ints_iff (gal K σ))) rfl rfl
  simp only [Cv.term, Side.orientationGenerator, cls_adelicGeneralLinearMap h.side, ← map_div (ideleMap _), ← map_pow (ideleMap _), eps_gal σ h.side, ← map_inv, val_adelicGeneralLinearMap_galois, ← Matrix.map_mul,
    h.idem_iff, k, tr, comp_apply]

end ArtinAllFields.Cx.StageConjugation.Keeps
