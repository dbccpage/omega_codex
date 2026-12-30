import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.TensorPatching
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open ArtinAllFields.OperatorCalculus.CoefficientChange (one)
variable {p j : ℕ} {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem null_pi {ι T B : Type} [Fintype T] {R : ι → Type} [∀ i, CommRing (R i)] [CommRing B] (x : (∀ i, R i) →+* B) {Y : ∀ i, OperatorCalculus.Cx (R i)}
    (g : T → ∀ i, R i) (z : ∀ t, x (g t) = 0) (f : ∀ i, End (Y i))
    (m : ∀ i, (f i).asHom ∈ Ideal.span (Set.range (g · i)) • (⊤ : Submodule (R i) (Y i ⟶ Y i))) : OperatorCalculus.Null x (OperatorCalculus.piEnd Y f) := by
  have ex (i) : ∃ u : T → (Y i ⟶ Y i), (f i).asHom = ∑ t, g t i • u t := by
    refine Submodule.smul_induction_on (m i) (fun r m u _ => ?_) ?_
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
      exact ⟨(c · • u), by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩
  choose u e using ex
  rw [show f = ∑ t, fun i => End.of (g t i • u i t) by rw [Finset.sum_fn]; exact funext e, map_sum]
  exact Finset.sum_induction _ (OperatorCalculus.Null x) (fun _ _ a b i => (a i).add (b i))
    ((zero_smul (∀ i, R i) (𝟙 (OperatorCalculus.pi Y))).subst (OperatorCalculus.null_smul x.map_zero _)) fun t _ => OperatorCalculus.null_smul (z t) (OperatorCalculus.piMap (u · t))

theorem Model.exists_op [Fact p.Prime] [StableData p] [Stable p] [Pat.ChainData p] {O A A' B J K α : Type} [CommRing O] [PComplete p O] [CommRing A] [CommRing A']
    [CommGroup B] [SmallCategory J] [SmallCategory K] [Algebra (ZMod p) A] [Algebra (ZMod (p ^ j)) A'] {G : Grid Γ J} {Y : OperatorCalculus.Cx (Iwasawa O Γ)}
    {Z : α → End Y} {v : J ⥤ K} {π : A' →+* A} {β' x} {β : B →* A} {L : Pat.Layer p β K α} (M : Model j G Z v π β' x L)
    {s : Tens G (mapCoeff Γ π) ((OperatorCalculus.tens x.taylor).cx.obj Y) (L.X.comap v)}
    (hs : ∀ c n (r : Iwasawa A' Γ) y f, s.b c n (r • one x.taylor (Y.X n) y) f = M.dn.b c n y (G.act A c (mapCoeff Γ π r) f)) (z : List α) :
    ∃ w, (OperatorCalculus.tens x.taylor).cx.map (z.map Z).prod - w ∈ RingHom.ker (π.comp (aug A' Γ).toRingHom) • (⊤ : Submodule (Iwasawa A' Γ) _) ∧
      ∀ c n y f, L.word z (v.obj c) (s.b c n y f) = s.b c n ((w.f n).hom y) f := by
  induction z with
  | nil => exact ⟨𝟙 _, by simp [End.one_def], fun _ _ _ _ => rfl⟩
  | cons a z ih =>
  obtain ⟨w, m, hw⟩ := ih
  obtain ⟨D, _, μ, Z', cg, op⟩ := M.op a
  let T := (OperatorCalculus.tens x.taylor).cx
  set N := RingHom.ker (π.comp (aug A' Γ).toRingHom) • (⊤ : Submodule (Iwasawa A' Γ) ((OperatorCalculus.tens x.taylor).cx.obj Y ⟶ (OperatorCalculus.tens x.taylor).cx.obj Y))
  have sm (r : Iwasawa O Γ) (f : Y ⟶ Y) : T.map (r • f) = x.taylor r • T.map f := HomologicalComplex.hom_ext _ _ fun i => (OperatorCalculus.tens _).smul r (f.f i)
  let u := ∑ d, algebraMap A' (Iwasawa A' Γ) (x (μ d)) • T.map (Z' d)
  have k : T.map (Z a).asHom - u ∈ N := by
    rw [← sub_add_sub_cancel _ (T.map (∑ d, μ d • Z' d)), ← T.map_sub, T.map_sum, ← Finset.sum_sub_distrib]
    refine add_mem (Submodule.smul_induction_on cg (fun r m f _ => ?_) fun _ _ a b => by rw [T.map_add]; exact add_mem a b) (sum_mem fun d _ => ?_)
    swap
    · rw [sm]; exact Submodule.smul_mem_smul (by simpa [Pt.map_apply, x.aug_taylor] using m) trivial
    · rw [sm, ← sub_smul]; exact Submodule.smul_mem_smul (by simp [x.aug_taylor]) trivial
  refine ⟨w ≫ u, ?_, fun c n y f => (congrArg (L.z a _) (hw ..)).trans ?_⟩
  · have := N.add_mem (Submodule.smul_top_le_comap_smul_top _ (Linear.rightComp (Iwasawa A' Γ) _ (T.map (Z a).asHom)) m)
      (Submodule.smul_top_le_comap_smul_top _ (Linear.leftComp (Iwasawa A' Γ) _ w) k)
    rw [Linear.rightComp_apply, Linear.leftComp_apply, Preadditive.sub_comp, Preadditive.comp_sub, sub_add_sub_cancel, ← T.map_comp] at this
    exact this
  show _ = s.b c n ((u.f n).hom ((w.f n).hom y)) f
  refine tens_ind (fun r y => ?_) (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]) ((w.f n).hom y)
  rw [hs, op]
  refine (Finset.sum_congr rfl fun d _ => ?_).trans (map_sum (AddMonoidHom.mk' (fun u : T.obj Y ⟶ T.obj Y =>
    s.b c n ((u.f n).hom (r • one x.taylor (Y.X n) y)) f) fun _ _ => LinearMap.congr_fun ((s.b c n).map_add _ _) f) _ _).symm
  show _ = s.b c n (algebraMap A' (Iwasawa A' Γ) _ • ((T.map (Z' d)).f n).hom (r • one x.taylor (Y.X n) y)) f
  rw [(s.is c).bal, RingHom.comp_apply, mapCoeff_algebraMap, G.act_algebraMap, LinearMap.map_smul, LinearMap.map_smul, ← hs]; rfl

variable [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W : Type} [CommRing W] [IsCoef p W]

theorem isLetter_mono {a : S.LevelClassGroup → W} {t : S.LevelClassGroup → Γ} (ha : IsLocallyConstant a) (ht : Continuous t) : CyclicPatchedModules.IsLetter fun g => a g • of W (t g) := fun n => by
  obtain ⟨U, hU⟩ := CyclicPatchedModules.isLetter_of (Λ := W) (G := Γ) n
  obtain ⟨f, lc, e⟩ : ∃ f : S.LevelClassGroup → W × Γ ⧸ U.toSubgroup, IsLocallyConstant f ∧ ∀ g h, f g = f h → a g = a h ∧ (t g)⁻¹ * t h ∈ U :=
    ⟨_, ha.prodMk ((IsLocallyConstant.iff_continuous fun g => (t g : Γ ⧸ U.toSubgroup)).2 (QuotientGroup.continuous_mk.comp ht)),
      fun _ _ e => (Prod.ext_iff.1 e).imp id QuotientGroup.eq.1⟩
  let V : Subgroup S.LevelClassGroup := ⟨⟨⟨{h | ∀ g, f (g * h) = f g}, fun a b g => by rw [← mul_assoc, b, a]⟩, fun g => by rw [mul_one]⟩,
    fun a g => by rw [← a, inv_mul_cancel_right]⟩
  have o : IsOpen {z : S.LevelClassGroup × S.LevelClassGroup | f (z.2 * z.1) = f z.2} :=
    (lc.comp_continuous (continuous_snd.mul continuous_fst)).prodMk (lc.comp_continuous continuous_snd) {z | z.1 = z.2}
  refine ⟨⟨V, V.isOpen_of_mem_nhds (g := 1) ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun h g => f (g * h) = f g)
    fun g _ => o.mem_nhds (congrArg f (mul_one g))).mono fun _ h g => h g trivial)⟩, fun g h m => ?_⟩
  obtain ⟨e, m⟩ := e _ _ (m g).symm
  simpa only [mul_inv_cancel_left, smul_sub, ← e] using Submodule.smul_of_tower_mem _ (a g) (hU (t g) _ m)

open ArtinAllFields.Pat in
theorem Z_sum [Algebra ℤ_[p] W] (κ : KroneckerClassFamily E W) {N : ℕ} (δ : S.Tor (N + 1) →ₜ* Γ) (𝒮) {D : Type} [Fintype D] (μ : D → Iwasawa (OO W) Γ) {l}
    (h : CyclicPatchedModules.IsLetter l) {l' : D → S.LevelClassGroup → Iwasawa (OO W) Γ} {la : D → _} (ap : ∀ d, Approx (l' d) (la d)) {I : Ideal (Iwasawa (OO W) Γ)}
    (m : ∀ g, l g - ∑ d, μ d * l' d g ∈ I) :
    patchedMap (ArtinAllFields.Pat.lim W Γ) (stZ κ δ 𝒮 S (approx l)) - ∑ d, μ d • patchedMap (ArtinAllFields.Pat.lim W Γ) (stZ κ δ 𝒮 S (la d)) ∈
      I • (⊤ : Submodule (Iwasawa (OO W) Γ) _) := by
  obtain ⟨μ, rfl⟩ := (isLim W Γ).surj.comp_left μ
  have k (s : Finset D) : Approx (fun g => ∑ d ∈ s, ArtinAllFields.Pat.lim W Γ (μ d) * l' d g) fun i x => ∑ d ∈ s, μ d i * la d i x := by
    induction s using Finset.cons_induction with
    | empty => simpa using approx_const (T := S) (W := W) (Γ := Γ) 0
    | cons d s _ ih => simpa only [Finset.sum_cons] using ((approx_const (μ d)).mul (ap d)).add ih
  obtain ⟨r, g, f, z, c, e⟩ := (approx_spec h).exists_sum (k .univ) m
  have : stZ κ δ 𝒮 S (approx l) = fun i => ∑ t, g t i • stZ κ δ 𝒮 S (f t) i + ∑ d, μ d i • stZ κ δ 𝒮 S (la d) i := funext fun i => by
    have lin := clsLin_Z κ le_rfl δ 𝒮 i
    refine (lin.sum _ (c i) ((k _).cls i) (e i)).trans (congrArg _ ((lin.sum (μ · i) (fun d => (ap d).cls i) (cls_const 0) (by ext1; simp)).trans ?_))
    rw [lin.zero, add_zero]
  rw [this, patchedMap_add, patchedMap_sum, patchedMap_sum]
  simp only [patchedMap_smul, Function.comp_apply, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul (z t) trivial

end ArtinAllFields.SphereSpectrum.Lim
