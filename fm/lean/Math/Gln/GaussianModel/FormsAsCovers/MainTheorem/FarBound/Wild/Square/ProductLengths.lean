import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LosTheorem

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open MulOpposite (op)
open Submodule (span subset_span span_le mem_iSup_of_mem)
open scoped Pointwise ENNReal

variable {P R N : Type} [Divisors P] {d n : ℕ} {X : Model P d} {D c E E' : P → ℝ} {𝒞 : Set (P → ℝ)} {ε δ : ℝ} {ω : ℝ≥0∞}
  [Ring R] [AddCommGroup N] [Module R N] [Module (UltraPower X.F tripleUltrafilter) N] [SMulCommClass (UltraPower X.F tripleUltrafilter) R N] (G : Gauge R) {W Y Y₀ : Submodule R N}

local notation "𝚽" => UltraPower X.F tripleUltrafilter
local notation "𝕂" => UltraPower X.k tripleUltrafilter

theorem wide_mono (l : E ≤ E') : wide X E ⊆ wide X E' := image_mono fun _ h => Tendsto.mono_right h (systems_mono l)

theorem wide_both (a b) {φ} : φ ∈ wide X E → emb 𝕂 𝚽 a * φ * emb 𝕂 𝚽 b ∈ wide X E := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (UltraPower.mk_surjective _ a) (UltraPower.mk_surjective _ b)
  rintro ⟨p, lim, rfl⟩
  exact ⟨(fun q => emb X.k X.F (a q)) * p * fun q => emb X.k X.F (b q), systems_of lim (.of_forall fun q _ k => (k.const (a q)).of_span (finite_singleton _)
    (singleton_subset_iff.2 (Submodule.smul_mem _ (op (b q)) (subset_span ⟨_, rfl, rfl⟩)))), by simp only [map_mul, emb_mk]⟩

theorem wide_add {φ ψ} : φ ∈ wide X E → ψ ∈ wide X E → φ + ψ ∈ wide X E
  | ⟨p, a, e⟩, ⟨q, b, f⟩ => ⟨p + q, systems_span (systems_union a b) (.of_forall fun _ => ⟨finite_singleton _,
    singleton_subset_iff.2 (add_mem (subset_span (.inl rfl)) (subset_span (.inr rfl)))⟩), by rw [map_add, e, f]⟩

theorem one_mem_wide (l : 0 ≤ E) : 1 ∈ wide X E := wide_mono l ⟨1, tendsto_systems.2 fun _ p => .of_forall fun _ => isSystem_one p, map_one _⟩

variable (X) in
def core (E : P → ℝ) (Y : Submodule R N) : Submodule R N := ⨅ φ ∈ wide X E, Y.comap (DistribSMul.toLinearMap R N φ)

theorem mem_core {ξ} : ξ ∈ core X E Y ↔ ∀ φ ∈ wide X E, φ • ξ ∈ Y := by simp [core]

def free (e : Fin n → 𝕂) (Y : Submodule R N) : Submodule R (Fin n → N) := .pi univ fun j => emb 𝕂 𝚽 (e j) • Y

theorem free_le (e : Fin n → 𝕂) (full : IsFull 𝕂 𝚽 Y) (fin : G Y ⊥ ≠ ∞) : G (free e Y) ⊥ ≤ .ofReal (∑ j, ‖e j‖) * G Y ⊥ := by
  rw [free, ← Submodule.pi_univ_bot, G.pi, ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
    (((continuous_const_add ‖e j‖).tendsto' 0 _ (add_zero _)).mono_left nhdsWithin_le_nhds)) (.inr fin)) (eventually_mem_nhdsWithin.mono fun _ p => ?_)
  exact (exists_smul_le 𝚽 N G (e j) p).choose_spec.2 Y fun c _ => Submodule.map_le_iff_le_comap.2 (full c)

namespace Loom

variable (S : Loom X)

variable (R N) in
abbrev product : S.pairing.Product R N := S.pairing.product R N

def row (𝒞 : Set (P → ℝ)) (D : P → ℝ) (c : P → ℝ) (Y : Submodule R N) : Submodule R (S.product R N).A :=
  ⨆ p ∈ {p : 𝒞 × S.U | p.2 ∈ S.lat (D + p.1)}, (core X (c + p.1) Y).map ((S.product R N).mul p.2)

theorem prod_le_row (E : 𝒞) (l : W ≤ core X (c + E) Y) : (S.product R N).prod (S.lat (D + E)) W ≤ S.row 𝒞 D c Y :=
  iSup₂_le fun u m => le_iSup₂_of_le (E, u) m (Submodule.map_mono l)

theorem le_prod (L : Set S.U) (full : IsFull 𝕂 𝚽 Y) : Rk (span 𝚽ᵐᵒᵖ L) ⊥ * G Y ⊥ ≤ G ((S.product R N).prod L Y) ⊥ :=
  (S.isPlain.positive G L ⊥ (forall_mem_range.2 full)).trans (G.anti_right bot_le)

variable (R N) in
def sum (u : Fin n → S.U) : (Fin n → N) →ₗ[R] (S.product R N).A := ∑ j, (S.product R N).mul (u j) ∘ₗ .proj j

theorem sum_smul (u : Fin n → S.U) (x : Fin n → 𝚽) (ξ : N) : S.sum R N u (x · • ξ) = (S.product R N).mul (∑ j, op (x j) • u j) ξ := by
  simp only [sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => ((S.product R N).mul_smul ..).symm

theorem core_le (u : Fin n → S.U) (e : Fin n → 𝕂) {x : Fin n → 𝚽} (m : ∀ j, x j ∈ wide X E) :
    (core X E Y).map ((S.product R N).mul (∑ j, op (emb 𝕂 𝚽 (e j) * x j) • u j)) ≤ (free e Y).map (S.sum R N u) :=
  Submodule.map_le_iff_le_comap.2 fun ξ k => ⟨_, fun j _ => ⟨_, mem_core.1 k _ (m j), (mul_smul ..).symm⟩, S.sum_smul u _ ξ⟩

namespace HasBases

variable {S} in
theorem weak (b : S.HasBases 𝒞 D ε c) {ι : Type} [Finite ι] {E : ι → 𝒞} {v : ι → S.U} (m : ∀ i, v i ∈ S.near (D + E i)) :
    ∃ (n : ℕ) (u : Fin n → S.U) (e : Fin n → 𝕂), .ofReal (∑ j, ‖e j‖) ≤ Rk (.span 𝚽ᵐᵒᵖ (range v)) ⊥ + .ofReal ε ∧
      ∀ i, ∃ x : Fin n → 𝚽, (∀ j, x j ∈ wide X (c + E i)) ∧ v i = ∑ j, op (emb 𝕂 𝚽 (e j) * x j) • u j :=
  let ⟨n, u, e, sum, k⟩ := b m; ⟨n, u, e, sum, fun i => (k i).imp fun _ => .imp_left fun m j => within_subset (m j)⟩

variable {S} (b : S.HasBases 𝒞 D ε c) (full : IsFull (UltraPower X.k tripleUltrafilter) (UltraPower X.F tripleUltrafilter) Y) (fin : G Y ⊥ ≠ ∞)
include b full fin

theorem row_le : G (S.row 𝒞 D c Y) ⊥ ≤ (S.rank 𝒞 D + .ofReal ε) * G Y ⊥ := gauge_biSup_le G fun A sub f => by
  have := f.to_subtype
  obtain ⟨n, u, e, sum, k⟩ := b.weak (E := fun p : A => p.1.1) (v := (·.1.2)) (S.lat_subset _ <| sub ·.2)
  grw [rank, ← Rk.mono_left (Submodule.span_mono (range_subset_iff.2 fun p : A => mem_iUnion_of_mem p.1.1 (sub p.2))), ← sum, ← free_le G e full fin]
  exact le_trans (G.mono (iSup₂_le fun p m => let ⟨_, i, (eq : p.2 = _)⟩ := k ⟨p, m⟩; eq ▸ S.core_le u e i) (Submodule.map_bot _).le) (G.map_le ..)

variable {K Ψ ι J : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Module Ψ N] [SMulCommClass Ψ R N] [Fintype ι] [Fintype J]

theorem le_prod {g : 𝚽 →ₒ Ψ} (same : ∀ φ (ξ : N), g φ • ξ = φ • ξ) {𝒲 : AddSubmonoid Ψ} (both : ∀ a b, ∀ φ ∈ 𝒲, emb K Ψ a * φ * emb K Ψ b ∈ 𝒲) (w : IsFull K Ψ W)
    (y : IsFull K Ψ Y₀) (y' : IsFull 𝕂 𝚽 Y₀) (le : Y₀ ≤ Y) (finW : G W ⊥ ≠ ∞) (into : ∀ ψ ∈ 𝒲, ∀ ξ ∈ W, ψ • ξ ∈ Y) (p : 0 < δ)
    (thick : ∀ ψ ∈ 𝒲, 1 - δ ≤ ‖ψ‖ → ω ≤ G (ψ • W) Y₀) {E : 𝒞} {a : ι → Ψ} (has : ∀ i, ∀ φ ∈ wide X (c + E), g φ * a i ∈ 𝒲) {v : ι → J → S.U}
    (sub : ∀ i l, v i l ∈ S.lat (D + E)) {r} (spans : S.Spans g v a r) :
    r * ω ≤ G (⨆ l, W.map (∑ i, (S.product R N).mul (v i l) ∘ₗ DistribSMul.toLinearMap R N (a i))) (S.row 𝒞 D c Y₀) + .ofReal ε * G Y ⊥ := by
  classical
  have finite : G (⨆ l, W.map (∑ i, (S.product R N).mul (v i l) ∘ₗ DistribSMul.toLinearMap R N (a i))) ⊥ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ne_top_of_le_ne_top finW ((G.anti_right (Submodule.map_bot _).le).trans (G.map_le ..))) (G.iSup_le_sum ..)
  refine tsub_le_iff_right.1 (not_lt.1 fun lt => ?_)
  obtain ⟨A, mem, fA, lt⟩ := exists_finite_right G finite lt
  have := fA.to_subtype
  obtain ⟨n, u, e, sum, k⟩ := b.weak (E := Sum.elim (fun _ : ι × J => E) fun p : A => p.1.1) (v := Sum.elim v.uncurry (·.1.2))
    (Sum.rec (fun _ => S.lat_subset _ (sub ..)) (S.lat_subset _ <| mem ·.2))
  choose x wide eq using k
  let φ : Matrix (Fin n) J Ψ := .of fun j l => ∑ i, g (emb 𝕂 𝚽 (e j) * x (.inl (i, l)) j) * a i
  have val (ξ) : mat R N φ ξ = ∑ l, ∑ i, fun j => (emb 𝕂 𝚽 (e j) * x (.inl (i, l)) j) • a i • ξ l := by ext; simp [φ, Finset.sum_smul, mul_smul, same]
  have ker : G (free e Y ⊓ (S.sum R N u).ker) ⊥ ≤ .ofReal ε * G Y ⊥ := by
    have all := (G.map_add_ker (S.sum R N u) (free e Y)).trans_le (free_le G e full fin)
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (by finiteness) (le_self_add.trans all)) (all.trans ?_)
    grw [sum, add_mul]
    refine add_le_add (le_trans (mul_le_mul_left (Rk.mono_left (span_le.2 (range_subset_iff.2 fun i => ?_))) _)
      ((S.le_prod G (range fun j => op (emb 𝕂 𝚽 (e j)) • u j) full).trans (G.mono_left (iSup₂_le (forall_mem_range.2 fun j => ?_))))) le_rfl
    · rw [eq i]
      exact Submodule.sum_mem _ fun j _ => by rw [MulOpposite.op_mul, mul_smul]; exact Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
    · rintro _ ⟨ξ, m, rfl⟩
      refine ⟨Pi.single j (emb 𝕂 𝚽 (e j) • ξ), Submodule.le_comap_single_pi _ ⟨ξ, m, rfl⟩, .trans ?_ ((S.product R N).mul_smul ..).symm⟩
      simp [Loom.sum, Pi.single_apply, apply_ite]
  refine lt.not_ge (tsub_le_iff_right.2 ((mul_le_mul_left (spans u _ fun i l => eq (.inl (i, l))) _).trans ((le_reach G both w y thick p (φ := φ)
    fun j l => 𝒲.sum_mem fun i _ => has i _ (by simpa using wide_both (e j) 1 (wide (.inl (i, l)) j))).trans
    ((G.anti_right (Submodule.pi_mono fun j _ => Submodule.map_le_iff_le_comap.2 (y' (e j)))).trans ((gauge_le_inside G (Y := free e Y₀) ?_
      (Submodule.pi_mono fun _ _ => Submodule.map_mono le) _).trans (add_le_add ((G.map_map ..).ge.trans (G.mono ?_ ?_)) ker))))))
  · rintro _ ⟨ξ, m, rfl⟩
    rw [val]
    exact Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun i _ j _ => ⟨_, into _ (has i _ (wide (.inl (i, l)) j)) _ (m l trivial), by simp [mul_smul, same]⟩
  · rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    rw [val, map_sum]
    refine Submodule.sum_mem_iSup fun l => ⟨_, m l trivial, ?_⟩
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (congrArg ((S.product R N).mul · (a i • ξ l)) (eq (.inl (i, l)))).trans (S.sum_smul ..).symm
  · exact iSup₂_le fun p m => (show p.2 = _ from eq (.inr ⟨p, m⟩)) ▸ S.core_le u e (wide (.inr ⟨p, m⟩))

end HasBases

end Loom

end FormsAsCovers.Summit.Far.Halves
