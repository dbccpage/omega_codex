import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Supports
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Transfer
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.ClassFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem tendsto_lim {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (f : ℕ → X) : Tendsto f NatHyperfilter (nhds (limUnder NatHyperfilter f)) :=
  tendsto_nhds_limUnder ⟨_, (NatHyperfilter.map f).le_nhds_lim⟩

theorem StageUltrafilter₃.fst : Tendsto Prod.fst (StageUltrafilter₃ : Filter StageIndex₂) NatHyperfilter := fun _ h => eventually_stageUltrafilter_iff.2 (Eventually.mono h fun _ h => .of_forall fun _ => h)

theorem nil_quot (j : ℕ) : IsNilpotent (p : W ⧸ Ideal.span {(p : W) ^ j}) := ⟨j, Ideal.Quotient.mk_singleton_self ((p : W) ^ j)⟩

theorem ideleLimit_const (x : F.IdeleSequence) : ideleLimit S (fun i => x i.2) = S.localArtinSymbol x := (tendsto_const_nhds (x := S.localArtinSymbol x)).limUnder_eq

theorem limCl_const (x : F.IdeleSequence) : limCl S (fun i => x i.2) = S.recCl x := (tendsto_const_nhds (x := S.recCl x)).limUnder_eq

theorem limCl_mul (x y : ∀ i, StageIdeles F i) : limCl S (fun i => x i * y i) = limCl S x * limCl S y :=
  (((tendsto_lim _).mul (tendsto_lim _)).congr fun j => (S.recCl.map_mul (fun m => x (j, m)) fun m => y (j, m)).symm).limUnder_eq

theorem lower_limCl (h : S ≤ T) (x : ∀ i, StageIdeles F i) : lower h (limCl T x) = limCl S x := by
  refine ((((map_continuous (lower h)).tendsto _).comp (tendsto_lim _)).congr fun j => ?_).limUnder_eq.symm
  obtain ⟨g, e, -⟩ := Fld.exists_artin (F := F) fun m => x (j, m)
  rw [Function.comp_apply, e, e]; exact congrArg S.toCl (Subtype.ext (by simp))

variable (S) in
theorem isCharacter_toFiniteTorus (j : ℕ) : S.IsChrH (QuotientGroup.mk' (pw S.H j).toSubgroup) fun m => toH S (j, m) :=
  S.isChrH ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)

variable (S) in
theorem isChr_toCl (j : ℕ) : S.IsChrCl (QuotientGroup.mk' (pw S.LevelClassGroup j).toSubgroup) fun m => toCl S (j, m) :=
  S.isChrCl ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)

theorem cls_toCl {Y : Type} (i : StageIndex₂) (f : Qt S.LevelClassGroup i.1 → Y) : IsClassFn (S.st i.2) fun x => f (toCl S i x) :=
  cls_comp ((isChr_toCl S i.1).cls i.2) f

variable (S) in
theorem eventually_toFiniteTorus_eq (x : ∀ i, StageIdeles F i) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, toH S i (x i) = (S.localArtinSymbol fun m => x (i.1, m) : Qt S.H i.1) :=
  StageUltrafilter₃.of_forall fun j => (isCharacter_toFiniteTorus S j).lim fun m => x (j, m)

variable (S) in
theorem toCl_eq (x : ∀ i, StageIdeles F i) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, toCl S i (x i) = (S.recCl fun m => x (i.1, m) : Qt S.LevelClassGroup i.1) :=
  StageUltrafilter₃.of_forall fun j => (isChr_toCl S j).lim fun m => x (j, m)

theorem chr_part (δ : S.Tor N →ₜ* Γ) (i k x) : chr W δ i k (part (S.st i.2) x) = chr W δ i k x :=
  congrArg (fun q => StageRing.of W (Qt.map i.1 (δ.comp (S.emb k)) q)) ((isCharacter_toFiniteTorus S i.1).part i.2 x)

variable (W) in
theorem isChar (δ : S.Tor N →ₜ* Γ) (i : StageIndex₂) : ArtinAllFields.Cx.IsChar p (S.st i.2) (chr W δ i) := by
  refine ⟨S.isLev_st _, StageRing.nil, fun k => ?_⟩
  rw [show chr W δ i k ∘ ArtinAllFields.Cx.part (S.st i.2) = chr W δ i k from funext (chr_part δ i k)]
  exact ((isCharacter_toFiniteTorus S i.1).smooth i.2).comp fun q => StageRing.of W (Qt.map i.1 (δ.comp (S.emb k)) q)

variable (W) in
theorem isClassFn_chrCl (χ : S.LevelClassGroup →ₜ* Γ) (i : StageIndex₂) : IsClassFn (S.st i.2) (chrCl W χ i) := cls_toCl i fun q => StageRing.of W (Qt.map i.1 χ q)

theorem lim_chr (δ : S.Tor N →ₜ* Γ) (k) (x : ∀ i, StageIdeles F i) : (lim W Γ fun i => chr W δ i k (x i)) = of (OO W) (δ (S.emb k (ideleLimit S x))) :=
  ((isLim W Γ).congr ((eventually_toFiniteTorus_eq S x).mono fun i e => congrArg (fun q => (StageRing.of W (Qt.map i.1 (δ.comp (S.emb k)) q)).val) e)).trans
    (lim_of (((map_continuous (δ.comp (S.emb k))).tendsto _).comp ((tendsto_lim fun j => S.localArtinSymbol fun m => x (j, m)).comp StageUltrafilter₃.fst)))

variable (W) in
theorem approx_chrCl (χ : S.LevelClassGroup →ₜ* Γ) : Approx (fun g => of (OO W) (χ g)) fun i x => chrCl W χ i x :=
  ⟨fun i => cls_comp (isClassFn_chrCl W χ i) _, fun x =>
    ((isLim W Γ).congr ((toCl_eq S x).mono fun i e => congrArg (fun q => (StageRing.of W (Qt.map i.1 χ q)).val) e)).trans
      (lim_of (((map_continuous χ).tendsto _).comp ((tendsto_lim fun j => S.recCl fun m => x (j, m)).comp StageUltrafilter₃.fst)))⟩

theorem out_toCl (U : OpenSubgroup S.LevelClassGroup) (x : ∀ i, StageIdeles F i) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ((toCl S i (x i)).out : S.LevelClassGroup ⧸ U.toSubgroup) = limCl S x := by
  have := (QuotientGroup.continuous_mk (N := U.toSubgroup)).continuousAt.tendsto.comp
    ((tendsto_lim fun j => S.recCl fun m => x (j, m)).comp StageUltrafilter₃.fst)
  rw [nhds_discrete (S.LevelClassGroup ⧸ U.toSubgroup), tendsto_pure] at this
  filter_upwards [this, toCl_eq S x, eventually_powerSubgroup_le U] with i a b le
  exact (QuotientGroup.eq.2 (le (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans b)))).trans a

theorem approx_step (U : OpenSubgroup S.LevelClassGroup) (c : S.LevelClassGroup ⧸ U.toSubgroup → ∀ i : StageIndex₂, StageRing W Γ i.1) :
    Approx (fun g : S.LevelClassGroup => lim W Γ (c g)) fun i x => c (toCl S i x).out i :=
  ⟨fun i => cls_toCl i fun q : Qt S.LevelClassGroup i.1 => c q.out i, fun x => (isLim W Γ).congr ((out_toCl U x).mono fun i e => congrArg (c · i) e)⟩

variable {l l' : T.LevelClassGroup → Iwasawa (OO W) Γ} {la la' : ∀ i, StageIdeles F i → StageRing W Γ i.1}

theorem exists_step (h : IsLetter l) (n : ℕ) : ∃ (U : OpenSubgroup T.LevelClassGroup) (c : T.LevelClassGroup ⧸ U.toSubgroup → ∀ i : StageIndex₂, StageRing W Γ i.1),
    ∀ g : T.LevelClassGroup, l g - lim W Γ (c g) ∈ IsLocalRing.maximalIdeal _ ^ n := by
  obtain ⟨U, k⟩ := h n
  choose s hs using (isLim W Γ).surj
  refine ⟨U, fun q => s (l q.out), fun g => ?_⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  rw [hs, e, sub_mem_comm_iff]; exact k g _ u.2

protected theorem Approx.approx (h : Approx l la) : Approx l (approx l) := by rw [approx, dif_pos ⟨la, h⟩]; exact Exists.choose_spec _

theorem approx_spec (h : IsLetter l) : Approx l (approx l) := by
  choose U c hc using exists_step h
  obtain ⟨J, e⟩ := (isLim W Γ).exists_limit (X := StageIdeles F) (fun n i x => c n (toCl T i x).out i) (fun x => l (limCl T x)) fun n x => by
    rw [(approx_step (U n) (c n)).lim, sub_mem_comm_iff]; exact hc ..
  exact Approx.approx (la := fun i x => c (J i) (toCl T i x).out i) ⟨fun i => (approx_step _ (c (J i))).cls i, e⟩

theorem approx_const (a : ∀ i : StageIndex₂, StageRing W Γ i.1) : Approx (fun _ : T.LevelClassGroup => lim W Γ a) fun i _ => a i := ⟨fun _ => cls_const _, fun _ => rfl⟩

theorem Approx.add (h : Approx l la) (k : Approx l' la') : Approx (fun g => l g + l' g) fun i x => la i x + la' i x :=
  ⟨fun i => cls_comp₂ (h.cls i) (k.cls i) _, fun x => by rw [← h.lim, ← k.lim, ← map_add]; rfl⟩

theorem Approx.mul (h : Approx l la) (k : Approx l' la') : Approx (fun g => l g * l' g) fun i x => la i x * la' i x :=
  ⟨fun i => cls_comp₂ (h.cls i) (k.cls i) _, fun x => by rw [← h.lim, ← k.lim, ← map_mul]; rfl⟩

theorem Approx.left (h : Approx l la) (y : ∀ i, StageIdeles F i) : Approx (fun g => l (limCl T y * g)) fun i x => la i (y i * x) :=
  ⟨fun i => by simpa only [mul_comm] using Zeta.RankOneMeasure.classFn_mul (h.cls i) (y i), fun x => by rw [h.lim, limCl_mul]⟩

protected theorem Approx.lower (h : Approx l la) (le : T ≤ S) : Approx (fun g => l (lower le g)) la :=
  ⟨fun i => cls_mono (h.cls i) (T.st_mono S le _) (S.isLev_st _).finite, fun x => by rw [h.lim, lower_limCl]⟩

theorem Approx.exists_sum (h : Approx l la) (k : Approx l' la') {𝔟 : Ideal (Iwasawa (OO W) Γ)} (m : ∀ g, l g - l' g ∈ 𝔟) :
    ∃ (r : ℕ) (g : Fin r → ∀ i : StageIndex₂, StageRing W Γ i.1) (f : Fin r → ∀ i, StageIdeles F i → StageRing W Γ i.1), (∀ t, Pat.lim W Γ (g t) ∈ 𝔟) ∧
      (∀ (i : StageIndex₂) t, IsClassFn (T.st i.2) (f t i)) ∧ ∀ i, la i = ∑ t, g t i • f t i + la' i := by
  obtain ⟨r, g, hg, e⟩ := (isLim W Γ).exists_gen (𝔟 := 𝔟) (f := fun i x => la i x - la' i x) fun x => by
    have := m (limCl T x)
    rwa [← h.lim, ← k.lim, ← map_sub] at this
  let c (i : StageIndex₂) := Function.invFun fun c : Fin r → StageRing W Γ i.1 => ∑ t, c t * g t i
  refine ⟨r, g, fun t i x => c i (la i x - la' i x) t, hg, fun i t => cls_comp₂ (h.cls i) (k.cls i) fun a b => c i (a - b) t,
    fun i => funext fun x => eq_add_of_sub_eq ?_⟩
  rw [Finset.sum_apply]
  exact (Function.invFun_eq (Ideal.mem_span_range_iff_exists_fun.1 (e i x))).symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)

theorem isKernel_ker (i : StageIndex₂) : (F.side i.2).IsKernel (κ.ker F (StageRing W Γ i.1) N i.2) := by rw [← κ.zetaKernel_eq_ker]; exact Zeta.isKernel ..

theorem isStdZ {i : StageIndex₂} {la : StageIdeles F i → StageRing W Γ i.1} (h : IsClassFn (T.st i.2) la) :
    (F.side i.2).IsStdZ (T.st i.2) (κ.ker F _ (n + 1) i.2) la := ArtinAllFields.Cx.Side.isStdZ (T.isLev_st _) StageRing.nil (isKernel_ker κ i) h

variable (W) in
theorem isOrd (le : S ≤ T) (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮 : Set (S.Fam (n + 1))) (i : StageIndex₂) :
    (F.side i.2).IsOrd (T.st i.2) ((F.side i.2).ord (S.st i.2) (chr W δ i) (supp 𝒮 i.2) (StageRing W Γ i.1)) :=
  ArtinAllFields.Cx.Side.IsPair.mono (.sys _ _ (isSupp_supp _ _)) (S.st_mono T le _) (T.isLev_st _).finite (by apply ArtinAllFields.Cx.isLv_congruence_group)

theorem clsLin_Z (le : S ≤ T) (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮 : Set (S.Fam (n + 1))) (i : StageIndex₂) :
    ClsLin (T.st i.2) (ordinaryZetaOperator (F.side i.2) (S.st i.2) (chr W δ i) (supp 𝒮 i.2) (T.st i.2) (κ.ker F _ _ i.2)) :=
  clsLin_zeta _ (fun _ => isStdZ κ) (isOrd W le δ 𝒮 i)

theorem Approx.Z_eq (h : Approx l la) (le : S ≤ T) (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮) :
    ((real κ).ch δ).Z 𝒮 T l = patchedMap (Pat.lim W Γ) (stZ κ δ 𝒮 T la) := by
  obtain ⟨r, g, f, z, c, e⟩ := h.approx.exists_sum h (𝔟 := ⊥) fun _ => sub_self _
  have : stZ κ δ 𝒮 T (Pat.approx l) = fun i => ∑ t, g t i • stZ κ δ 𝒮 T (f t) i + stZ κ δ 𝒮 T la i :=
    funext fun i => (clsLin_Z κ le δ 𝒮 i).sum _ (c i) (h.cls i) (e i)
  refine (congrArg (patchedMap (Pat.lim W Γ)) this).trans ?_
  rw [patchedMap_add, patchedMap_sum, Finset.sum_eq_zero, zero_add]
  intro t _
  rw [patchedMap_smul, Ideal.mem_bot.1 (z t), zero_smul]

variable (W Γ) in
def StageRing.const (j : ℕ) : W ⧸ Ideal.span {(p : W) ^ (j + 1)} →ₐ[ℤ_[p]] StageRing W Γ j := MonoidAlgebra.singleOneAlgHom

variable (F) in
theorem exists_kr₀ (i : StageIndex₂) : ∃ κ₀, ∀ (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ],
    Zeta.IsKroneckerKernelImage (StageRing.const W Γ i.1).toRingHom κ₀ (κ.kr F Γ i) := by
  obtain ⟨κ₀, e⟩ := Zeta.exists_kernel_eq_map (κ F i.2) (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(p : W) ^ (i.1 + 1)}))
  refine ⟨κ₀, fun Γ _ _ _ a b s U => ?_⟩
  rw [e]; exact (Zeta.exists_kernel_eq_map (κ F i.2) (IsScalarTower.toAlgHom ℤ_[p] W (StageRing W Γ i.1))).choose_spec a b s U

variable (T Γ) in
theorem clsLin_one (i : StageIndex₂) : ClsLin (T.st i.2) (Zeta.zetaOne (κ.kr F Γ i) (T.st i.2)) :=
  fun _ _ => Zeta.zetaOne_lin _ (T.isLev_st _) StageRing.nil

variable (T) in
theorem exists_mass (i : StageIndex₂) : ∃ (s : Finset (Qt T.LevelClassGroup i.1)) (w : Qt T.LevelClassGroup i.1 → W), ∀ (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
    (f : Qt T.LevelClassGroup i.1 → StageRing W Γ i.1), (Zeta.zetaOne (κ.kr F Γ i) (T.st i.2) fun x => f (toCl T i x)) = ∑ q ∈ s, algebraMap W _ (w q) * f q := by
  obtain ⟨κ₀, k⟩ := exists_kr₀ F κ i
  have := Fintype.ofFinite (Qt T.LevelClassGroup i.1)
  choose w hw using fun q => Ideal.Quotient.mk_surjective (Zeta.zetaOne κ₀ (T.st i.2) fun x => if toCl T i x = q then 1 else 0)
  refine ⟨.univ, w, fun Γ _ _ _ f => ?_⟩
  rw [(clsLin_one T Γ κ i).sum f (fun q => cls_toCl i fun a => StageRing.const W Γ i.1 (if a = q then 1 else 0)) (cls_const 0)
    (funext fun x => by simp [apply_ite]), (clsLin_one T Γ κ i).zero, add_zero]
  refine Finset.sum_congr rfl fun q _ => (mul_comm ..).trans (congrArg (· * f q) ?_)
  exact (Zeta.zetaOne_map κ₀ (T.isLev_st _) (nil_quot _) (StageRing.const W Γ i.1) (k Γ 1 1) (cls_toCl i fun a => if a = q then 1 else 0)).trans
    (congrArg (StageRing.const W Γ i.1) (hw q).symm)

theorem katz_eq : (real κ).katz T = lim W T.LevelClassGroup fun i => Zeta.zetaOne (κ.kr F T.LevelClassGroup i) (T.st i.2) fun x => (StageRing.of W (toCl T i x)).val := by
  simp only [real]

theorem lim_zetaOne_step (U : OpenSubgroup T.LevelClassGroup) (c : T.LevelClassGroup ⧸ U.toSubgroup → ∀ i : StageIndex₂, StageRing W Γ i.1) :
    (lim W Γ fun i => Zeta.zetaOne (κ.kr F Γ i) (T.st i.2) fun x => c (toCl T i x).out i) =
      (Iwasawa.proj U (mapCoeff _ (algebraMap _ (Iwasawa (OO W) Γ)) ((real κ).katz T))).coeff.sum fun g a => a * lim W Γ (c g) := by
  choose s w e using exists_mass T κ
  have := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  have k : (real κ).katz T = limitIwasawa W _ fun i => ∑ q ∈ s i, w i q • of W q.out := by
    rw [← lim_red, katz_eq]
    refine congrArg (lim W T.LevelClassGroup) (funext fun i : StageIndex₂ => ?_)
    rw [e i T.LevelClassGroup fun q => (StageRing.of W q).val]
    simp only [map_sum, Algebra.smul_def, map_mul, red_algebraMap, red_of, QuotientGroup.out_eq']
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _, k]
  simp only [proj_mapCoeff, MonoidAlgebra.coeff_mapRingHom, coeff_limitIwasawa, ← lim_algebraMap (W := W) (Γ := Γ), ← map_mul, ← map_sum]
  refine congrArg (lim W Γ) (funext fun i : StageIndex₂ => ?_)
  rw [e i Γ fun q => c q.out i]
  simp [Finsupp.single_apply, Finset.sum_mul, apply_ite (algebraMap W _), Finset.sum_comm (s := Finset.univ)]

theorem Approx.integ (h : Approx l la) (hl : IsLetter l) : (Pat.lim W Γ fun i => Zeta.zetaOne (κ.kr F Γ i) (T.st i.2) (la i)) =
    integ (mapCoeff _ (algebraMap _ (Iwasawa (OO W) Γ)) ((real κ).katz T)) l := by
  refine sub_eq_zero.1 (IsHausdorff.haus' (I := IsLocalRing.maximalIdeal (Iwasawa (OO W) Γ)) _ fun n => SModEq.zero.2 ?_)
  obtain ⟨U, c, hc⟩ := exists_step hl n
  obtain ⟨r, g, f, z, cl, e⟩ := h.exists_sum (approx_step U c) hc
  rw [smul_eq_mul, Ideal.mul_top, ← Submodule.sub_mem_iff_left _ (Ideal.sum_mem _ (t := .univ) fun t _ =>
    Ideal.mul_mem_right (Pat.lim W Γ fun i => Zeta.zetaOne (κ.kr F Γ i) (T.st i.2) (f t i)) _ (z t)), sub_right_comm, sub_mem_comm_iff]
  convert hl.integ_spec (mapCoeff _ (algebraMap _ (Iwasawa (OO W) Γ)) ((real κ).katz T)) n U (fun g => Pat.lim W Γ (c g)) hc using 2
  rw [← lim_zetaOne_step, sub_eq_iff_eq_add']
  simp only [← map_mul, ← map_sum, ← map_add]
  refine congrArg _ (funext fun i => ?_)
  rw [Pi.add_apply, Finset.sum_apply]
  exact (clsLin_one T Γ κ i).sum _ (cl i) ((approx_step U c).cls i) (e i)

theorem Approx.down (h : Approx l la) (hl : IsLetter l) (le : S ≤ T) (χ : S.LevelClassGroup →ₜ* Γ) :
    Approx (conv (shift (χ.comp (lower le)) ((real κ).katz T)) l) fun i => down (κ.kr F Γ i) (T.st i.2) (chrCl W χ i) (la i) := by
  refine ⟨fun i => cls_translates (F.side i.2) (T.isLev_st _) (h.cls i) fun f => Zeta.zetaOne (κ.kr F Γ i) (T.st i.2) fun y => f y * chrCl W χ i y, fun x => ?_⟩
  have k := LetterLinearForms.left hl (limCl T x)
  rw [conv, PolarWords.integ_shift _ _ k]
  refine .trans ?_ ((((approx_chrCl W χ).lower le).mul (h.left x)).integ κ (PolarWords.letter_mul (χ.comp (Fld.Lev.lower le)) k))
  simp only [Pat.down, mul_comm (la _ _)]

end ArtinAllFields.Pat
