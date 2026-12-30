import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Spans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.NearlyRegularApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.ThickStableModule

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Covers
open Grand.Variety (late emb)
open Far.Fine (Shape FillsRow)
open scoped Grand.Volume NNReal

variable {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Half X₀ X π}
  {Q : ℕ → P₀ → ℝ} {H : (convex P).Convex}

theorem up_of_wide (Y : X.Over) {D φ} (cv : IsConvex D) : φ ∈ Far.Halves.wide X D → up Y φ ∈ Y.wideSec D := fun ⟨z, lim, e⟩ => up_mem Y .univ cv ⟨z, tendsto_inf.2
  ⟨tendsto_comap_iff.2 ((Summit.Model.Over.hasBasis_nearby D).tendsto_right_iff.2 fun ε p => (Summit.Model.tendsto_systems.1 lim ε p).mono fun _ k => 
    Summit.Model.IsSystem.isNearly k rfl), by simp⟩, e⟩

theorem up_const (Y : X.Over) : ∀ c, up Y (emb (UltraPower X.k tripleUltrafilter) _ c) ∈ Set.range (emb Y.flat.C Y.flat.Fn) := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun z => by
  rw [Variety.emb_mk, up_mk]
  have (k : Y.K) : ∃ c : Y.C, emb Y.C Y.Fn c = Y.embed (emb _ _ k) := 
    ⟨UltraPower.mk late fun _ => UltraPower.mk late fun _ => k, (Variety.emb_mk ..).trans (congrArg _ (funext fun _ => Variety.emb_mk ..))⟩
  choose c e using this
  exact ⟨_, (Summit.emb_mk₃ (F := Y.Fn) (c <| Y.change.j <| z ·)).trans (congrArg _ (funext fun _ => (e _).trans (congrArg Y.embed (Y.change.const _).symm)))⟩

variable [NeZero d]

theorem exists_margin {S : Loom X} (weaves : half.IsFreeOverOtherHalf S) {U D₀ D₁} (cU : IsConvex U) (c₀ : IsConvex D₀) (c₁ : IsConvex D₁) {ε : ℝ} (pos : 0 < ε) : ∃ b ≥ (0 : ℝ),
    ∀ ⦃ι : Type⦄ ⦃Y : X.Over⦄ ⦃p : Parts _ _ ι⦄ (o : IsOdd (Diagonal.flatGroundFieldEmbedding Y) S p) ⦃ρ v w x M g g'⦄, (∀ φ, o.j φ = up Y φ) → o.ρ = ρ → w ∈ half.cone → IsConvex v → v ≤ π U + w →
      Shape (𝒜 := X.self.all.deg H) S.pairing (UltraPower X.k tripleUltrafilter) Y.flat.C S.gens (fun x => Variety.ev (X.self.fn (X.self.all.value x))) p ρ
        (Y.wideSec (b • π half.B.Z + w)).toAddSubmonoid (Y.wideSec (b • π half.B.Z)) (π D₀) (π D₁) ε x M g g' → v ≤ ↑(g' - g) →
          FillsRow (𝕋 := Diagonal.flatGroundFieldEmbedding Y) ((Transport.Frame.rowModuleFunctor _ _).obj M) v g g' (.ofReal x) := by
  obtain ⟨b, b0, bases⟩ := weaves.bases (Divisors.sup_mem (cU.add c₀) c₁) pos
  have box := half.cone.smul_mem b0 half.box
  refine ⟨b, b0, ?_⟩
  rintro ι Y p o _ v w x M g g' eq rfl mem cv le shape
  exact shape.fillsRow o (weaves.pure.gains fun z => (eq _).trans (up_mk Y z)) (fun c => eq _ ▸ up_const Y c) bases half.cone.zero_mem ⟨w, mem⟩
    (fun φ m => eq φ ▸ up_of_wide Y (half.convex (add_mem box mem)) m) (fun φ m => eq φ ▸ up_of_wide Y (half.convex box) m) cv
    (by grw [le, add_right_comm, ← map_add]; exact add_le_add_left (half.mono le_sup_left) _) (half.mono le_sup_right)

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} (R : Net half Q H) (B : half.AveragingModelData 𝔠.M.X Q true)
  {F : Level → Type} [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] {U : Set (X.self.all.Alg H)} {Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))}
  {own : ∀ j, ∃ D, IsConvex D ∧ B.Z.W j = π D} {N k : ℕ} {𝓑 : R.Rows N} {c : Numbers} {T : ℚ} {ε : ℝ}

set_option maxHeartbeats 1600000 in
theorem Net.eventually_fills {v : Level → Deg H} {w : Level → P → ℝ} {r s κ δ₂ : ℝ≥0} {α t₀ t : ℚ} {x : ℝ} (cQ : ∀ j, IsConvex (Q j)) (t0 : 0 < t₀) (le : t₀ ≤ t)
    (split : ∀ i, ∃ D, IsConvex D ∧ ∀ m, IsConvex (v (i, m)).1 ∧ w (i, m) ∈ half.cone ∧ (v (i, m)).1 ≤ π D + w (i, m))
    (lt : κ * (((t : ℝ) ^ (2 * frank n - 2) - (t₀ : ℝ) ^ (2 * frank n - 2)) * s + (t : ℝ) ^ (2 * frank n - 2) * (r + δ₂)) < x) : letI := B.consts
    ∀ (A : Setting (R.scene B F U Z own 𝓑) H c T k ∅ ε) {a} {b : A.scene.window} {j τ} {S : (A.input freeCoverPerm).Sheet} {M : Formal 𝔠.R S.k} {C u} {g : Level → Deg H},
      (∀ i φ, A.coeff.hom i φ = φ) →
      (∀ y ≥ (0 : ℝ), ∀ i, ∀ θ > (0 : ℝ), ∀ᶠ m in late, y • π half.B.Z ≤ ↑(θ • (A.r (i, m)).Z)) →
      (∀ y : ℕ × ℕ → ℝ, (∀ i, 0 ≤ y i) → Far.Fine.IsThin (A.input freeCoverPerm) (fun q => (A.Y' q).flat.C) (A.all freeCoverPerm)
        (fun q => ((A.Y' q).wideSec (y q.1 • π half.B.Z + w q)).toAddSubmonoid) a b j α τ r s) →
      S.IsBuilt → M.Fits (Blur.ModuleRanks.sections _) u → M.IsCore C → S.IsProduct (A.scene.terms.lift ⟨0, M.gen, C⟩) → S.LengthBoundedModThick (A.scene.terms.lift ⟨0, M.gen, C⟩) j α τ κ δ₂ →
      (∀ᶠ q in levels, ((t₀ : ℝ) • R.ω q.1 + 𝓑.base a q).1 ≤ ((R.exists_regraded_reading q).choose (g q - v q)).1 ∧ (R.exists_regraded_reading q).choose (g q) = (t : ℝ) • R.ω q.1 + 𝓑.base b.1 q) →
      ∀ᶠ q in levels, FillsRow (𝕋 := Diagonal.flatGroundFieldEmbedding (A.Y' q)) ((Transport.Frame.rowModuleFunctor _ _).obj (read S (A.scene.terms.lift M) q)) (v q) (g q - v q) (g q) (.ofReal x) := by
  letI := B.consts
  intro A a b j τ S M C u g same narrow thin built fits core prod rests rows
  obtain ⟨ε, ε0, shape⟩ := Far.Fine.eventually_shape (E := A.scene) (D := A.input freeCoverPerm) (S := S) (B := M) (R := C)
    (K := fun q => (A.Y' q).flat.C) (ρ := A.all freeCoverPerm) (a := a) (b := b) built fits core prod rests t0 le lt
  choose D cD split using split
  choose y y0 key using fun i : ℕ × ℕ => exists_margin (H := H) (D₀ := (t₀ : ℝ) • Q i.2) (D₁ := (t : ℝ) • Q i.2) (B.weaves i.1) (cD i) ((cQ i.2).const_mul (Rat.cast_nonneg.2 t0.le))
    ((cQ i.2).const_mul (Rat.cast_nonneg.2 (t0.le.trans le))) ε0
  filter_upwards [rows, shape (thin y y0) (𝒪 := fun q => (A.Y' q).wideSec (y q.1 • π half.B.Z))
    (fun q k ψ m => by simpa using Summit.Model.Over.mul_mem_wideSec (Setting.const_wide _ k) m)
    (A.isStable freeCoverPerm built rfl (fun i θ p => (narrow (y i) (y0 i) i θ p).mono fun _ l => Summit.Model.Over.wideSec_mono l) _)] with q rows shape
  obtain ⟨cv, mem, l⟩ := split q.1 q.2
  exact key q.1 (isOdd_net (R := R) (B := B) A same S.ω q) (fun _ => rfl) rfl mem cv l (by rw [π.map_smul, π.map_smul]; exact (shape rows.1 rows.2).some) (by rw [sub_sub_cancel])

end FormsAsCovers.Summit.Robustness.Whole
