import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Operators
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Basic
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.BaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem exists_contributionIdeal (h : S.Ample) (δ : S.Tor N →ₜ* Γ) (J : S.Fam N) {b} (m : b ∈ S.famIdeal (OO W) J) : ∃ r, lim W Γ r = push (OO W) δ b ∧
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ I : ArtinAllFields.Cx.Pos (F.StageField i.2), famOf S N I = J → r i ∈ ArtinAllFields.Cx.contributionIdeal (S.st i.2) (chr W δ i) I := by
  induction m using Submodule.span_induction with
  | zero => exact ⟨0, by simp, .of_forall fun _ _ _ => Ideal.zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨r, e, a⟩, s, e', b⟩ := And.intro a b
    exact ⟨r + s, by simp [e, e'], (a.and b).mono fun _ k I e => Ideal.add_mem _ (k.1 I e) (k.2 I e)⟩
  | smul c _ _ a =>
    obtain ⟨⟨r, e, a⟩, s, e'⟩ := And.intro a ((isLim W Γ).surj (push _ δ c))
    exact ⟨s * r, by simp [e, e'], a.mono fun _ k I e => Ideal.mul_mem_left _ _ (k I e)⟩
  | mem _ m =>
    obtain ⟨_, ⟨a, m, rfl⟩, rfl⟩ := m
    obtain ⟨u, hu, rfl⟩ := (S.mem_U_iff_st (by
      rw [S.art.toMonoidHom.range_eq_top_of_surjective h.surj]; infer_instance) a).1 m
    let x (k : Fin N) : F.IdeleSequence := fun m => part ((fun v : S.primes => v.1.st m) '' {v | k ∈ J v}) (princ (u m))
    refine ⟨(∏ k, fun i : StageIndex₂ => (chr W δ i k (x k i.2)).val) - 1, ?_, (StageUltrafilter₃.snd S.bijOn_st).mono fun i bij I e => Ideal.subset_span ⟨_, hu i.2, ?_⟩⟩
    · simp only [map_sub, map_one, map_prod, lim_chr, ideleLimit_const, push_of]
      simp only [x, reciprocity_part_image, ← map_prod]
      exact congrArg (fun t => of (OO W) (δ t) - 1) (Finset.univ_prod_mulSingle (S.torusElementOfFamily J _))
    · have : ∀ k : Fin N, (fun v : S.primes => v.1.st i.2) '' {v | k ∈ J v} = {v ∈ S.st i.2 | k.1 ∈ I v} := fun k => by
        simp only [← e, famOf, Finset.mem_filter_univ, ← bij.image_eq]
        exact Set.ext fun _ => ⟨fun ⟨v, a, e⟩ => e ▸ ⟨⟨_, v.2, rfl⟩, a⟩, by rintro ⟨⟨v, m, rfl⟩, a⟩; exact ⟨⟨v, m⟩, a, rfl⟩⟩
      simp only [Pi.sub_apply, Finset.prod_apply, Pi.one_apply, x, this]

theorem null_of_htpy {A : Type} [CommRing A] {X Y : CyclicPatchedModules.Cx A} {f g : X ⟶ Y} (h : OperatorCalculus.Htpy f g) : Null ⊥ 0 (mat (f - g)) := by
  obtain ⟨H⟩ := h
  intro i j e
  obtain rfl : i = j := by omega
  refine ⟨(H.hom _ _).hom, (H.hom _ _).hom, ?_⟩
  rw [mat_same, HomologicalComplex.sub_f_apply, H.comm i, dNext_eq _ (i' := i + 1) (by simp), prevD_eq _ (j' := i - 1) (by simp)]
  simp [dif]

variable (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮 : Set (S.Fam (n + 1)))

theorem chains_euler (le : S ≤ T) {w} (hw : w ∉ T) {φ : F.G} (fr : w.IsFrob F.G φ) {l : T.LevelClassGroup → Iwasawa (OO W) Γ} (h : IsLetter l) :
    OperatorCalculus.Htpy ((chains κ δ).Z 𝒮 (T.add w) fun g => l (lower (T.le_add w) g))
      (∑ k ∈ Finset.range (n + 1 + 1), (chains κ δ).Z 𝒮 T (fun g => l (g * T.toCl φ ^ k)) ≫ (chains κ δ).hecke 𝒮 (F.prime w) k) := by
  have a : ∀ k : ℕ, Approx (fun g => l (g * T.toCl φ ^ k)) fun (i : StageIndex₂) x => approx l i (x * unif ((F.prime w).st i.2) ^ k) := fun k => by
    have := (approx_spec h).left fun i : StageIndex₂ => ((fun m => unif ((F.prime w).st m) : F.IdeleSequence) ^ k) i.2
    rw [limCl_const, map_pow, T.isRecCl.frob w hw φ fr] at this
    simpa only [mul_comm, Pi.pow_apply] using this
  rw [((approx_spec h).lower (T.le_add w)).chains_Z κ (le.trans (T.le_add w)), Finset.sum_congr rfl fun k _ =>
    (congrArg (· ≫ (chains κ δ).hecke 𝒮 (F.prime w) k) ((a k).chains_Z κ le δ 𝒮)).trans (patchedMap_comp₂ _ _).symm, ← patchedMap_sum]
  refine (isLim W Γ).htpy ((st_notMem hw).mono fun i m => ?_)
  dsimp only [stZ, stT]
  rw [T.st_add]
  exact ord_euler (isChar W δ i) (isSupp_supp _ _) (isKernel_ker κ i) (S.st_mono T le _) (T.isLev_st _) ((approx_spec h).cls i) m

theorem isFamily_famOf {m} {I : ArtinAllFields.Cx.Pos (F.StageField m)} (h : ArtinAllFields.Cx.IsFamily N I) : (∀ v, I v ⊆ .range N) ∧ S.IsFamily (famOf S N I) :=
  let ⟨k, a, b, c⟩ := h
  ⟨fun v => (c v).1, k, a, b, fun v => by rw [← (c (v.1.st m)).2, famOf_spec (fun v => (c v).1) v, Finset.card_map]⟩

theorem chains_strata (full : S.Ample) (h : S.IsSupport 𝒮) (𝒮') (le : 𝒮' ⊆ 𝒮) (h' : S.IsSupport 𝒮') :
    ∃ (K : CyclicPatchedModules.Cx (Iwasawa (OO W) Γ)) (f : K ⟶ (chains κ δ).Y 𝒮) (g : (chains κ δ).Y 𝒮 ⟶ (chains κ δ).Y 𝒮'),
    IsSplit f g ∧ (∀ a : Name S S _, (chains κ δ).op 𝒮 a ≫ g = g ≫ (chains κ δ).op 𝒮' a) ∧
      ∀ b, (∀ I ∈ 𝒮, I ∉ 𝒮' → S.IsFamily I → b ∈ S.famIdeal (OO W) I) → ∃ k : ℕ, OperatorCalculus.Htpy (push (OO W) δ b ^ k • 𝟙 K) 0 := by
  choose K f g sp cm nl using fun i : StageIndex₂ => ord_split (isChar W δ i) (isSupp_supp i.2 𝒮) (isKernel_ker κ i) (isSupp_supp i.2 𝒮')
    fun _ ⟨J, m, k⟩ => ⟨J, le m, k⟩
  refine ⟨_, _, _, isSplit_patchedMap sp, fun a => ?_, fun b hb => ?_⟩
  · rw [op_eq, op_eq, ← patchedMap_comp₂, ← patchedMap_comp₂]; exact congrArg _ (funext fun i => cm i _)
  obtain ⟨e, H⟩ := ArtinAllFields.Cx.strata (n + 1) S.primes.card F.d
  let ι := {I // I ∈ 𝒮 ∧ I ∉ 𝒮' ∧ S.IsFamily I}
  choose r hr mem using fun I : ι => exists_contributionIdeal full δ I.1 (hb _ I.2.1 I.2.2.1 I.2.2.2)
  suffices ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, OperatorCalculus.Htpy (((∏ I, r I) ^ e) i • 𝟙 (K i)) 0 by
    have := (isLim W Γ).htpy this
    rw [patchedMap_smul, patchedMap_id, patchedMap_zero, map_pow, map_prod, Finset.prod_eq_pow_card fun I _ => hr I, ← pow_mul] at this
    exact ⟨_, this⟩
  filter_upwards [eventually_all.2 mem, StageUltrafilter₃.snd S.bijOn_st, StageUltrafilter₃.snd F.deg_st, StageUltrafilter₃.snd (mem_supp h), StageUltrafilter₃.snd (mem_supp h')] with i mem bij dg a a'
  refine nl i _ (H p _ _ _ _ _ _ (isChar W δ i) (by rw [← bij.ncard_eq]; simp) dg.le _ _ (isSupp_supp _ _) (isSupp_supp _ _) ((∏ I, r I) i) fun I m fa => ?_)
  obtain ⟨b, fa⟩ := isFamily_famOf (S := S) fa
  rw [Finset.prod_apply]
  exact Ideal.prod_mem _ (Finset.mem_univ (⟨_, (a I b).1 m.1, mt (a' I b).2 m.2, fa⟩ : ι)) (mem _ I rfl)

theorem chains_central (full : S.Ample) (a) (m : a ∈ S.U) : Null ⊥ 0 ((of (OO W) (δ fun _ => a) - 1) • mat (𝟙 ((chains κ δ).Y 𝒮))) := by
  obtain ⟨r, e, mem⟩ := exists_contributionIdeal (W := W) full δ (fun _ => .univ) (b := of _ (fun _ => a) - 1)
    (Ideal.subset_span ⟨fun _ => a, ⟨a, m, funext fun _ => by simp [torusElementOfFamily]⟩, rfl⟩)
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, OperatorCalculus.Htpy (r i • 𝟙 (stY W δ 𝒮 i)) 0 := mem.mono fun i k =>
    htpy_scalar _ (ArtinAllFields.Cx.central _ (isChar W δ i) _ (k _ (funext fun _ => Finset.filter_true_of_mem fun j _ => Finset.mem_range.2 j.2)))
  have := null_of_htpy ((isLim W Γ).htpy this)
  rwa [patchedMap_smul, patchedMap_id, patchedMap_zero, sub_zero, mat_smul, e, map_sub, map_one, push_of] at this

theorem real_basic (full : S.Ample) (h : S.IsSupport 𝒮) : (real κ).Basic δ 𝒮 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rintro _ _ _ _ φ _ rfl; exact real_ext κ δ 𝒮 φ⟩ <;> rw [real_chains_eq]
  · intro j pos
    have : ∀ i, Subsingleton ((stY W δ 𝒮 i).X j) := fun i => subsingleton_complex_of_pos _ pos
    have : Subsingleton ((OperatorCalculus.pi (stY W δ 𝒮)).X j) := inferInstanceAs (Subsingleton (∀ i, (stY W δ 𝒮 i).X j))
    exact ModuleCat.subsingleton_of_isZero ((OperatorCalculus.tens (lim W Γ)).F.map_isZero (ModuleCat.isZero_of_subsingleton ((OperatorCalculus.pi (stY W δ 𝒮)).X j)))
  · intro T le c l l' a b
    obtain ⟨c, rfl⟩ := (isLim W Γ).surj c
    refine ((((approx_const c).mul (approx_spec a)).add (approx_spec b)).chains_Z κ le δ 𝒮).trans ?_
    dsimp only
    rw [← patchedMap_smul, ← patchedMap_add]
    exact congrArg _ (funext fun i => clsLin_Z κ le δ 𝒮 i _ _ ((approx_spec a).cls i) ((approx_spec b).cls i) (c i))
  · intro w hw
    dsimp only
    rw [← patchedMap_id, ← patchedMap_zero]
    refine ⟨?_, fun k l => ?_⟩ <;> refine (isLim W Γ).map_congr ((st_notMem hw).mono fun i m => ?_)
    exacts [ordinaryHeckeOperator_zero (isChar W δ i) (isSupp_supp i.2 𝒮) m, ordinaryHeckeOperator_eq_zero_of_lt (isChar W δ i) (isSupp_supp i.2 𝒮) m l]
  · intro w hw k a
    have := null_of_htpy ((isLim W Γ).htpy ((st_notMem hw).mono fun i m =>
      ord_comm (isChar W δ i) (isSupp_supp i.2 𝒮) (isKernel_ker κ i) m k (stName i a)))
    rw [patchedMap_comp₂, patchedMap_comp₂, mat_sub, mat_comp, mat_comp] at this
    rw [op_eq]; exact this
  · exact fun T le w hw φ fr l h => null_of_htpy (chains_euler κ δ 𝒮 le hw fr h)
  · exact chains_central κ δ 𝒮 full
  · exact chains_strata κ δ 𝒮 full h

end ArtinAllFields.Pat
