import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Vector
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Characters
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Splitting
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone ParabolicBundle RealFiltration
open scoped NNReal RealInnerProductSpace

namespace Matrix

variable {R σ τ α : Type} [CommRing R] {w : σ → α} {v : τ → α}

def IsGraded (M : Matrix σ τ R) (w : σ → α) (v : τ → α) : Prop := ∀ i k, M i k ≠ 0 → w i = v k

theorem isGraded_selectionMatrix (f : σ → τ) (eq : ∀ i, w i = v (f i)) :
    (selectionMatrix R f).IsGraded w v := by
  simp +contextual [IsGraded, selectionMatrix, eq]

end Matrix

noncomputable section

namespace ModP

open CenteredFamily

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p] {ϱ : ℝ≥0}
  {s t : Kˣ}

local notation "fibre" x:max => harderNarasimhanFibre (zeroOneInfty K) x (t : K)

namespace SpectralMeasure

open DigitProfile Matrix IsSelfAbsorbing ValuedModule MetricLattice

variable {S : SpectralMeasure W p} {n : ℕ} {σ τ : Type} {a : σ → Profile} {b : τ → Profile}

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {M : Matrix τ σ (ZMod (p ^ n))} {E : SampleSpace → σ → ZMod (p ^ n)}

local notation "ζ" a:max => S.piFiltration n (onAllDigits ∘ a)
local notation "ζᶜ" ϱ:max a:max => ζ fun s => Profile.const ϱ - a s

omit [DecidableEq σ] in
theorem piFiltration_coneAdd_sub (le : ∀ s μ, a s μ ≤ ϱ) : ζ a ∔ ζᶜ ϱ a = ϱ • 1 := by
  have weights : onAllDigits ∘ a + onAllDigits ∘ (.const ϱ - a ·) = ϱ • 1 := by
    ext
    simp [le]
  rw [← piFiltration_add, weights, piFiltration_smul, piFiltration_one_eq]

theorem piFiltration_onAllDigits_leAlong (le : ∀ j i, M j i ≠ 0 → a i ≤ b j) :
    (ζ a).LeAlong M.vecMulLinear (ζ b) :=
  piFiltration_leAlong _ fun i j ne _ => le j i (by simpa using ne)

variable {δ : Profile} {w w' : σ → ℕ} {v : τ → ℕ}

local notation "u" w:max => ζ (w · • δ)
local notation "uᶜ" ϱ:max w:max => ζᶜ ϱ (w · • δ)

section Splitting

variable (hE : Uniform E)

local notation "o" => Exists.choose (Uniform.exists_isOppositeInfo W.M.Filtration hE)
local notation "ho" => Exists.choose_spec (Uniform.exists_isOppositeInfo W.M.Filtration hE)

omit [DecidableEq σ] in
theorem isOpposite_piFiltration (le : ∀ s μ, a s μ ≤ ϱ) :
    IsOpposite ((ζ a) E) ((ζᶜ ϱ a) E ∔ ϱ • o) :=
  (ho).isOpposite_of_coneAdd_eq (dependsOnVar _ hE) (dependsOnVar _ hE)
    (by simpa [hE] using congr($(piFiltration_coneAdd_sub le) E))

variable (S δ w) in
def splitting : Splitting (W.M.Sub Unit) :=
  have bounded := Profile.exists_uniform_bound_of_finite (w · • δ)
  { up := (u w) E
    down := (uᶜ bounded.choose w) E ∔ bounded.choose • o
    isOpposite := isOpposite_piFiltration hE bounded.choose_spec }

local notation "N" w:max => S.splitting δ w hE

omit [DecidableEq σ] in
theorem splits_of_inner_coneAdd {z} (hz : Splits (info _ E) o z)
    (additive : ∀ A B, ⟪z, S.piFiltration n A E ∔ S.piFiltration n B E⟫ =
      ⟪z, S.piFiltration n A E⟫ + ⟪z, S.piFiltration n B E⟫) : (N w).Splits z := by
  have bounded := Profile.exists_uniform_bound_of_finite (w · • δ)
  have sum : (u w) E ∔ (uᶜ bounded.choose w) E = bounded.choose • info _ E := by
    simpa [hE] using congr($(piFiltration_coneAdd_sub bounded.choose_spec) E)
  exact (hz.smul_pair _).of_inner_le (N w).isOpposite (sum ▸ (additive _ _).le)

omit [DecidableEq σ] in
theorem splits_piFiltration (A) : (N w).Splits (S.piFiltration n A E) :=
  splits_of_inner_coneAdd hE ((ho).splits (dependsOnVar _ hE)) fun B C => by
    simp only [← CenteredFamily.add_apply, inner_apply, ← piFiltration_add, inner_piFiltration_add]

omit [DecidableEq σ] in
theorem splits_piFiltration_coneAdd (A) : (N w).Splits (S.piFiltration n A E ∔ ϱ • o) := by
  have digits (A) : Splits o (info _ E) (S.piFiltration n A E) :=
    ((ho).splits (dependsOnVar _ hE)).symm
  have opposite : (N w).Splits o := splits_of_inner_coneAdd hE (ho).isOpposite.splits_right
    fun A B => (digits A).inner_left_coneAdd (ho).isOpposite.symm (digits B)
  exact (splits_piFiltration hE A).coneAdd (N w).isOpposite (opposite.smul ϱ)

variable (w w') in
omit [DecidableEq σ] in
theorem commute_splitting : (N w).Commute (N w') :=
  ⟨splits_piFiltration .., splits_piFiltration_coneAdd ..⟩

omit [DecidableEq σ] in
theorem splitting_down (le : ∀ s μ, (w s • δ) μ ≤ ϱ) : (N w).down = (uᶜ ϱ w) E ∔ ϱ • o :=
  (splits_piFiltration_coneAdd ..).eq_of_isOpposite (N w).isOpposite (isOpposite_piFiltration hE le)

omit [DecidableEq σ] in
theorem splitting_add :
    (N (w + w')).up = (N w).up ∔ (N w').up ∧ (N (w + w')).down = (N w).down ∔ (N w').down := by
  have up : (N (w + w')).up = (N w).up ∔ (N w').up := by
    simp only [splitting, Pi.add_apply, add_smul, ← CenteredFamily.add_apply, ← piFiltration_add]
    rfl
  have additive (v) :
      ⟪(N v).down, (N (w + w')).down⟫ = ⟪(N v).down, (N w).down⟫ + ⟪(N v).down, (N w').down⟫ := by
    have upper : ⟪(N v).down, (N w).up ∔ (N w').up⟫ =
        ⟪(N v).down, (N w).up⟫ + ⟪(N v).down, (N w').up⟫ :=
      (commute_splitting ..).up.symm.inner_left_coneAdd (N v).isOpposite.symm
        (commute_splitting ..).up.symm
    simp only [(commute_splitting _ v hE).down.inner_eq_neg, up, upper, neg_add]
  exact ⟨up, eq_coneAdd_of_inner_eq_add (additive _) (additive _) (additive _)⟩

omit [DecidableEq σ] in
theorem splitting_smul (k : ℕ) :
    (N (k • w)).up = (k : ℝ≥0) • (N w).up ∧ (N (k • w)).down = (k : ℝ≥0) • (N w).down := by
  have up : (N (k • w)).up = (k : ℝ≥0) • (N w).up := by
    simp only [splitting, Pi.smul_apply, smul_assoc, ← nnreal_smul_apply, ← piFiltration_smul,
      Nat.cast_smul_eq_nsmul]
    rfl
  exact ⟨up, ((commute_splitting ..).down.smul k).eq_of_isOpposite (N (k • w)).isOpposite
    (up ▸ (N w).isOpposite.smul k)⟩

theorem apply_eq_orbitMap (le : ∀ s μ, (w s • δ) μ ≤ ϱ) {x y}
    (sum : y ∔ ϱ • 1 = fibre ![uᶜ ϱ w, x, u w]) : y E = (N w).orbitMap t (x E) := by
  have opposite := (ho).isOpposite.smul ϱ
  have splits (z : CenteredFamily W.M.Filtration _) : Splits (ϱ • o) (ϱ • info _ E) (z E) :=
    ((ho).splits (z.dependsOnVar hE)).symm.smul_pair ϱ
  let z := ![(uᶜ ϱ w) E, x E, (u w) E]
  have tight : ⟪fibre z, ϱ • o⟫ ≤ ∑ v, ⟪z v, ϱ • o⟫ := opposite.symm.inner_le_sum_inner_of_splits
    (fun | 0 | 1 | 2 => splits _) (sum_inner_le_inner_harderNarasimhanFibre ..)
  calc _ = y E ∔ ϱ • info _ E ∔ ϱ • o := ((splits y).symm.coneAdd_coneAdd_eq_self opposite).symm
    _ = (fibre ![uᶜ ϱ w, x, u w]) E ∔ ϱ • o := by simp [← sum, hE, -nsmul_eq_mul]
    _ = fibre z ∔ ϱ • o := by
        rw [harderNarasimhanFibre_apply _ _ _ hE]
        exact congrArg (fibre · ∔ _) (funext fun | 0 | 1 | 2 => rfl)
    _ = fibre ![(uᶜ ϱ w) E ∔ ϱ • o, x E, (u w) E] := (harderNarasimhanFibre_triple_coneAdd tight).symm
    _ = _ := by rw [← splitting_down hE le]; rfl

end Splitting

variable (S t) in
theorem exists_coneAdd_eq_harderNarasimhanFibre (le : ∀ s μ, a s μ ≤ ϱ) (x) :
    ∃ y, y ∔ ϱ • 1 = fibre ![ζᶜ ϱ a, x, ζ a] := by
  let ends : Fin 2 ↪ Fin 3 := ⟨![2, 0], by decide⟩
  have fewer : harderNarasimhanFibre (ends.trans _) ![ζ a, ζᶜ ϱ a] _ ≤ fibre ![ζᶜ ϱ a, x, ζ a] :=
    .harderNarasimhanFibre_of_embedding _ _ _ fun | 0 | 1 => (S.isSelfAbsorbing_piFiltration _).le_self
  have above : ϱ • 1 ≤ fibre ![ζᶜ ϱ a, x, ζ a] := by
    simpa [harderNarasimhanFibre_fin_two, piFiltration_coneAdd_sub le] using fewer
  exact ⟨_, above.subSmulOne_add injective_id⟩

variable (S n δ) in
abbrev characters := characterModule (S.filtration n (onAllDigits δ))

variable {x x' y y' : (S.characters n δ).Sub σ} {z z' : (S.characters n δ).Sub τ}

variable (t w x) in
theorem exists_family_apply_eq_orbitMap : ∃ y : (S.characters n δ).Sub σ,
    ∀ E (hE : Uniform E), y.family E = (S.splitting δ w hE).orbitMap t (x.family E) := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  choose N sum using S.exists_coneAdd_eq_harderNarasimhanFibre t le
  have mono {y} (below : x.family ≤ y) : N x.family ≤ N y := by
    refine .of_add_smul_one (θ := ϱ) ?_
    rw [sum, sum]
    exact .harderNarasimhanFibre _ _ fun
      | 0 | 2 => (S.isSelfAbsorbing_piFiltration _).le_self
      | 1 => below
  let T := ζ fun _ : σ => δ
  have fixed : N T = T := ext fun E hE => (apply_eq_orbitMap hE le (sum T)).trans
    (Splitting.orbitMap_eq_of_splits (splits_piFiltration ..) t)
  have bounded : N x.family ≤ .pi fun _ => S.filtration n (onAllDigits δ) :=
    (mono family_le).trans_eq fixed
  have : (N x.family).IsSelfAbsorbing := ⟨mono le_self, exists_le.imp fun _ => le_trans bounded⟩
  obtain ⟨y, eq⟩ := exists_family_eq bounded
  exact ⟨y, fun E hE => eq ▸ apply_eq_orbitMap hE le (sum _)⟩

def orbitMap (w : σ → ℕ) (t : Kˣ) (x : (S.characters n δ).Sub σ) : (S.characters n δ).Sub σ :=
  (exists_family_apply_eq_orbitMap t w x).choose

local notation "N" => orbitMap

theorem family_orbitMap_apply (hE : Uniform E) :
    (N w t x).family E = (S.splitting δ w hE).orbitMap t (x.family E) :=
  (exists_family_apply_eq_orbitMap ..).choose_spec E hE

attribute [irreducible] orbitMap

theorem family_orbitMap_coneAdd (le : ∀ s μ, (w s • δ) μ ≤ ϱ) :
    (N w t x).family ∔ ϱ • 1 = fibre ![uᶜ ϱ w, x.family, u w] := by
  obtain ⟨y, sum⟩ := S.exists_coneAdd_eq_harderNarasimhanFibre t le x.family
  have same : (N w t x).family = y :=
    ext fun _ hE => (family_orbitMap_apply hE).trans (apply_eq_orbitMap hE le sum).symm
  rwa [same]

theorem orbitMap_eq
    (h : ∀ E (hE : Uniform E), (S.splitting δ w hE).orbitMap t (x.family E) = y.family E) :
    N w t x = y :=
  family_injective (ext fun E hE => (family_orbitMap_apply hE).trans (h E hE))

theorem mem_hom_orbitMap (graded : M.IsGraded v w) (maps : M ∈ x.hom z) :
    M ∈ (N w t x).hom (N v t z) := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (Sum.elim w v · • δ)
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_coneAdd (w := w) (le <| .inl ·),
    family_orbitMap_coneAdd (w := v) (le <| .inr ·)]
  exact .harderNarasimhanFibre _ _ fun
    | 0 | 2 => piFiltration_onAllDigits_leAlong fun j i ne => by simp only [graded j i ne, le_rfl]
    | 1 => mem_hom_iff_leAlong.1 maps

@[gcongr] theorem orbitMap_mono (le : x ≤ y) : N w t x ≤ N w t y :=
  Sub.one_mem_hom_iff_le.1 <| mem_hom_orbitMap (by simp +contextual [IsGraded, Matrix.one_apply])
    (Sub.one_mem_hom_iff_le.2 le)

theorem val_orbitMap : val (N w t x) = val x := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  have mass : ⟪1, (N w t x).family ∔ ϱ • 1⟫ = ⟪1, uᶜ ϱ w⟫ + val x + ⟪1, u w⟫ := by
    rw [family_orbitMap_coneAdd le, inner_one_harderNarasimhanFibre, val_eq]
    exact Fin.sum_univ_three _
  rw [← S.piFiltration_coneAdd_sub le, inner_one_add, inner_one_add, ← val_eq] at mass
  linarith

theorem orbitMap_of_family_eq {A} (eq : x.family = S.piFiltration n A) : N w t x = x :=
  orbitMap_eq fun _ _ => Splitting.orbitMap_eq_of_splits (eq ▸ splits_piFiltration ..) t

theorem orbitMap_zero : N 0 t x = x :=
  orbitMap_eq fun _ hE =>
    have ends := splitting_smul (S := S) (δ := δ) (w := 0) hE 0
    Splitting.orbitMap_eq_of_splits (by simp_all [Splits, EuclideanCone.zero_smul]) t

structure IsTranslate (w : σ → ℕ) (t : Kˣ) (x y : (S.characters n δ).Sub σ) : Prop where
  forth : N w t x = y
  back : N w t⁻¹ y = x

namespace IsTranslate

theorem of_le (forth : N w t x ≤ y) (back : N w t⁻¹ y ≤ x) : IsTranslate w t x y :=
  ⟨eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back),
    eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)⟩

theorem of_ge (forth : y ≤ N w t x) (back : x ≤ N w t⁻¹ y) : IsTranslate w t x y :=
  ⟨(eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back)).symm,
    (eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)).symm⟩

theorem zero : IsTranslate 0 t x x := ⟨orbitMap_zero, orbitMap_zero⟩

theorem map (h : IsTranslate w t x y) (graded : M.IsGraded v w) :
    IsTranslate v t (x.map M) (y.map M) :=
  have le (t x) : (N w t x).map M ≤ N v t (x.map M) :=
    Sub.map_le_iff_forall_onTuples_mem.2 (mem_hom_orbitMap graded (x.mem_hom_mapSup M ⊥))
  of_ge (h.forth ▸ le t x) (h.back ▸ le t⁻¹ y)

theorem comap (h : IsTranslate v t z z') (graded : M.IsGraded v w) :
    IsTranslate w t (z.comap M) (z'.comap M) :=
  have le (t z) : N w t (z.comap M) ≤ (N v t z).comap M :=
    Sub.le_infComap_iff.2 ⟨le_top, mem_hom_orbitMap graded (Sub.mem_hom_infComap ⊤ M z)⟩
  of_le (h.forth ▸ le t z) (h.back ▸ le t⁻¹ z')

theorem inf (h : IsTranslate w t x y) (h' : IsTranslate w t x' y') :
    IsTranslate w t (x ⊓ x') (y ⊓ y') :=
  have le (t x x') : N w t (x ⊓ x') ≤ N w t x ⊓ N w t x' :=
    Monotone.map_inf_le (fun _ _ => orbitMap_mono) x x'
  of_le (h.forth ▸ h'.forth ▸ le t x x') (h.back ▸ h'.back ▸ le t⁻¹ y y')

theorem finset_inf {ι : Type} {x y : ι → (S.characters n δ).Sub σ} {I : Finset ι}
    (h : ∀ i ∈ I, IsTranslate w t (x i) (y i)) : IsTranslate w t (I.inf x) (I.inf y) :=
  of_le (Finset.le_inf fun i mem => by grw [Finset.inf_le mem, (h i mem).forth])
    (Finset.le_inf fun i mem => by grw [Finset.inf_le mem, (h i mem).back])

end IsTranslate

abbrev HasOrbit (x : (S.characters n δ).Sub σ) (w : σ → ℕ) : Prop := IsTranslate w 1 x x

namespace HasOrbit

variable (h : HasOrbit x w)
include h

theorem splitting (hE : Uniform E) : (S.splitting δ w hE).HasOrbit (x.family E) := by
  rw [Splitting.HasOrbit, ← family_orbitMap_apply, h.forth]

theorem add (h' : HasOrbit x w') : HasOrbit x (w + w') :=
  have fixed : N (w + w') 1 x = x := orbitMap_eq fun _ hE => (h.splitting hE).coneAdd_of_commute
    (h'.splitting hE) (commute_splitting ..) (splitting_add hE).1 (splitting_add hE).2
  ⟨fixed, by simpa⟩

theorem orbitMap_orbitMap (k : ℕ) : N (k • w) s (N w t x) = N w (t * s ^ k) x :=
  orbitMap_eq fun _ hE => by
    simp only [family_orbitMap_apply hE]
    exact (h.splitting hE).orbitMap_orbitMap (splitting_smul hE k).1 (splitting_smul hE k).2 s t

theorem isTranslate (k : ℕ) : IsTranslate (k • w) t x (N w (t ^ k) x) where
  forth := by simpa [h.forth] using h.orbitMap_orbitMap (t := 1) k
  back := by simpa [h.forth] using h.orbitMap_orbitMap (s := t⁻¹) (t := t ^ k) k

end HasOrbit

end SpectralMeasure

end ModP
