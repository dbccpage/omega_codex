import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Shift
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Compression
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz
namespace ArtinAllFields.CyclicPatchedModules.PolarWords
open CategoryTheory
variable {A R ι : Type} [CommRing A] [CommRing R] {x : A →+* R} {𝔟 : Ideal A} {X Y : Cx A}

theorem smul_top_map {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] {𝔞 : Ideal A} (le : 𝔟 ≤ 𝔞) (f : M →ₗ[A] N) {a}
    (m : a ∈ 𝔟 • (⊤ : Submodule A M)) : f a ∈ 𝔞 • (⊤ : Submodule A N) := Submodule.smul_top_le_comap_smul_top 𝔞 f (Submodule.smul_mono_left le m)
theorem null_of_mem (le : 𝔟 ≤ RingHom.ker x) {f : X ⟶ Y} (m : f ∈ 𝔟 • (⊤ : Submodule A (X ⟶ Y))) : OperatorCalculus.Null x f :=
  Submodule.smul_induction_on m (fun _ m f _ => OperatorCalculus.null_smul (le m) f) fun _ _ a b i => (a i).add (b i)
theorem null_of_null (le : 𝔟 ≤ RingHom.ker x) {f : X ⟶ Y} (h : Null 𝔟 0 (mat f)) : OperatorCalculus.Null x f := fun i => by
  obtain ⟨a, b, m⟩ := h i i (add_zero i)
  rw [mat_same] at m
  exact OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.rankAt ⟨_, ⟨ModuleCat.ofHom a, ModuleCat.ofHom b, rfl⟩, .of_mem (smul_top_map le (ModuleCat.homLinearEquiv (S := A)).symm.toLinearMap m)⟩

def wd (Z : ι → (X ⟶ X)) (z : List ι) : X ⟶ X := (z.map fun l => End.of (Z l)).prod
theorem wd_cons (Z : ι → (X ⟶ X)) (l z) : wd Z (l :: z) = wd Z z ≫ Z l := rfl
theorem wd_congr {Z : ι → (X ⟶ X)} {l l'} (h : OperatorCalculus.Null x (Z l - Z l')) (s t) : OperatorCalculus.Null x (wd Z (s ++ l :: t) - wd Z (s ++ l' :: t)) := fun i => by
  induction s with
  | nil => simpa [wd_cons] using (h i).precomp (wd Z t)
  | cons a s ih => simpa [wd_cons] using ih.postcomp (Z a)

theorem riesz_one (ff : IsTermwiseFiniteFree Y) (π : X ⟶ Y) (Z : ι → (X ⟶ X)) {z : List ι} (ev : ∀ l ∈ z, ∃ c, IsUnit (x c) ∧ OperatorCalculus.Null x (Z l ≫ π - c • π))
    {l} (m : l ∈ z) {t} (po : OperatorCalculus.Null x (Z l - π ≫ t)) : OperatorCalculus.Riesz x (wd Z z) := by
  obtain ⟨⟨c, u, e⟩, k⟩ : (∃ c, IsUnit (x c) ∧ OperatorCalculus.Null x (wd Z z ≫ π - c • π)) ∧ (l ∈ z → ∃ t, OperatorCalculus.Null x (wd Z z - π ≫ t)) := by
    clear m
    induction z with
    | nil => exact ⟨⟨1, by simp, OperatorCalculus.Htpy.null x ⟨.ofEq (one_smul A π).symm⟩⟩, by simp⟩
    | cons a z ih =>
      obtain ⟨⟨c, u, e⟩, k⟩ := ih fun l m => ev l (.tail _ m)
      obtain ⟨d, v, f⟩ := ev a (.head _)
      refine ⟨⟨c * d, map_mul x c d ▸ u.mul v, fun i => OperatorCalculus.RieszCalculus.of_eq (((f i).precomp (wd Z z)).add ((e i).smul d)) (by simp [wd_cons, smul_sub, smul_smul, mul_comm])⟩, fun m => ?_⟩
      obtain rfl | m := List.mem_cons.1 m
      · exact ⟨c • t, fun i => OperatorCalculus.RieszCalculus.of_eq (((po i).precomp (wd Z z)).add ((e i).postcomp t)) (by simp [wd_cons])⟩
      · obtain ⟨t, k⟩ := k m
        exact ⟨t ≫ Z a, fun i => OperatorCalculus.RieszCalculus.of_eq ((k i).postcomp (Z a)) (by simp [wd_cons])⟩
  obtain ⟨t, k⟩ := k m
  have r : OperatorCalculus.Riesz x (algebraMap A (End Y) c) := OperatorCalculus.riesz_of_eigenvalue u (fun i => let ⟨_, _⟩ := ff i; ⟨1, OperatorCalculus.exists_rankAt ..⟩)
    fun i => ⟨1, by rw [sub_self, mul_zero, pow_one]; exact OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.rankAt (.hasRankModIdealHomotopy_of_rankModIdeal .zero)⟩
  exact r.of_factor (n := 1) π t k (.inl e)

theorem riesz_step {r p : ℕ} {Φ : Frame r Y X} {u g V dV} (h : Φ.Laws p u g V dV) (sp : IsSplit (Φ.incl false) Φ.proj) (le : spanPSupIU p u ≤ RingHom.ker x)
    (f : ι → Φ.FrameOperator) (Z : ι → (X ⟶ X)) (Z' : ι → (Y ⟶ Y)) {s t l b} (hf : ∀ a ∈ s ++ l :: t, (f a).IsZeta p u g ∧ (f a).onX = Z a ∧ (f a).onE = Z' a)
    (po : (f l * ((t ++ s).map f).prod * f l).IsPolar p u g b) (hE : OperatorCalculus.Riesz x (wd Z' (s ++ l :: t))) : OperatorCalculus.Riesz x (wd Z (s ++ l :: t)) := by
  have ze (w : List ι) (m : ∀ a ∈ w, a ∈ s ++ l :: t) : (w.map f).prod.IsZeta p u g := h.isZeta_prod (List.forall_mem_map.2 fun a k => (hf a (m a k)).1)
  have p1 := (h.isPolar_mul (b := b) (ze (l :: t ++ s ++ [l]) (by grind)) (by simpa [mul_assoc] using po) (ze s (by grind))).1
  have p2 := (h.isPolar_mul (b := b) (ze (s ++ l :: t ++ s ++ [l]) (by grind)) (by simpa [mul_assoc] using p1) (ze t (by grind))).2
  have p3 : (((s ++ l :: t) ++ (s ++ l :: t)).map f).prod.IsPolar p u g b := by simpa [mul_assoc] using p2
  generalize s ++ l :: t = z at hf hE ze p3 ⊢
  have k := h.riesz (x := x) sp (ze (z ++ z) (by simp)) p3 fun a m => ⟨1, (pow_one _).trans (le m)⟩
  rw [List.map_append, List.prod_append] at k
  have e : wd Z z = (z.map f).prod.onX ∧ wd Z' z = (z.map f).prod.onE := by
    clear * - hf
    induction z with
    | nil => exact ⟨rfl, rfl⟩
    | cons a z ih =>
      obtain ⟨u, v⟩ := ih fun l m => hf l (.tail _ m)
      rw [wd_cons, wd_cons, u, v, ← (hf a (.head _)).2.1, ← (hf a (.head _)).2.2]; exact ⟨rfl, rfl⟩
  rw [e.2] at hE
  rw [e.1]
  exact (OperatorCalculus.riesz_pow two_ne_zero).1 (k ((OperatorCalculus.riesz_pow two_ne_zero).2 hE)).1

open ArtinSoluble Iwasawa in
theorem kills_congr {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
    {𝔟 : Ideal (Iwasawa O Γ)} {χ : S.LevelClassGroup →ₜ* Γ} {l} (h : Kills 𝔟 χ l) (hp : (p : Iwasawa O Γ) ∈ 𝔟) :
    ∃ l', Kills (Ideal.span {(p : Iwasawa O Γ)}) χ l' ∧ ∀ g, l g - l' g ∈ 𝔟 := by
  obtain ⟨k, a, b, c⟩ := PolarWords.exists_congr (O := O) (PolarWords.letter_mul χ h.1) ((Ideal.span_singleton_le_iff_mem _).2 hp) (by simp [IsCoef.maximalIdeal_eq (O := O)])
  refine ⟨fun g => of O (χ g)⁻¹ * k g, ⟨PolarWords.letter_mul χ⁻¹ a, fun j m => ?_⟩, fun g => ?_⟩
  · rw [PolarWords.integ_shift_inv χ j a]; exact c j (PolarWords.integ_shift χ j h.1 ▸ h.2 j m)
  · simpa only [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] using 𝔟.mul_mem_left (of O (χ g)⁻¹) (b g)

open ArtinSoluble in
theorem adapted_down {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
    {Pa : Patched E O} {δ : S.Tor (N + 1) →ₜ* Γ} {𝔟 𝔰 z} (h : Pa.IsAdapted δ 𝔟 𝔰 z) : Pa.IsAdapted (δ.comp (S.trunc N)) 𝔟 𝔰 (Pa.down δ N z) := by
  refine ⟨List.forall_mem_map.2 fun l m => (h.letter l m).conv _, List.forall_mem_map.2 fun l m => ?_, fun i => ?_⟩
  · rw [(h.letter l m).integ_conv, mul_comm, ← PolarWords.tail_trunc _ _ _ N.zero_le]; exact h.unit l m
  · obtain ⟨_, m', k⟩ := h.polar i.castSucc
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 m'
    have : (δ.comp (S.trunc N)).comp (S.glob i) = δ.comp (S.glob i.castSucc) := by ext; exact congrArg δ (Fld.Lev.trunc_emb i _)
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem m), by rwa [← (h.letter l m).conv_mul, ← PolarWords.tail_trunc _ _ _ i.2, this]⟩

end ArtinAllFields.CyclicPatchedModules.PolarWords
