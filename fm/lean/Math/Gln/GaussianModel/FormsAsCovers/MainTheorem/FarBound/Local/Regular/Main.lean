import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.RegularRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ZeroEstimate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibreTorusProduct

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_sup_left mem_sup_right)
open scoped Pointwise

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {B : Fibration X} {B' : Fibration X'} {γ μ s : ℝ}

variable (B) in
abbrev ratAlgebra : Algebra ℚ B.L := ((exists_restrict (.id X.F) fun a => B.ground_le ⟨a, rfl⟩).choose.comp (algebraMap ℚ X.k)).toAlgebra' fun q x => emb_injective (F := X.F) <| by
  simp only [map_mul, RingHom.comp_apply, (exists_restrict (.id X.F) fun a => B.ground_le ⟨a, rfl⟩).choose_spec]
  exact @Algebra.commutes ℚ X.F _ _ (algebraAlong ℚ (emb X.k X.F)) q _

theorem thick_of_cover {S : B.Square} {C : S.Slight} {R A t : Set X.F} (h : C.Thick γ R μ) (u : Under B.L (γ / 2) R (tens A t)) (size : HasFewFunctions B.L 0 s t) (s0 : 0 < s) :
    C.Thick (γ / 2) A (2 * μ / s) := fun N f n w nw => by
  obtain ⟨⟨l, y, g, ny, u⟩, π, e⟩ := And.intro u exists_assoc
  obtain ⟨⟨θ, k⟩, -, o, zero, size⟩ := And.intro (exists_halves (F := S.G) 1 g) (S.hasFewFunctions_image size)
  obtain ⟨z, a, b, sum⟩ := exists_ideal_sup X.k (od l * (θ * π) • ev w) (od y)
  let ψ := MulSemiringAction.toRingHom 𝔖 X.F (θ * π)
  let Ψ : S.G →ₛₗ[ψ.op] S.G := ⟨⟨(S.x (od l) * (θ * π) • ·), by simp [mul_add]⟩, by simp [ψ, smul_mul', mul_assoc, map_smul]⟩
  let Y := span X.Fᵐᵒᵖ (tens N (range S.x)) ⊔ ideal X.F (S.x z)
  have rank := Rk_tens_le (S := S.x '' (od '' A)) (Y := span X.Fᵐᵒᵖ (tens N (range S.x)) ⊔ ideal X.F (S.x w)) (W := Y.comap Ψ)
    ((Submodule.forall_mem_sup ..).2 fun p m q d => forall_mem_image.2 fun v _ => by
      rw [map_add, add_mul]
      refine add_mem (ev_mul_mem (tens_subset.2 fun r i => forall_mem_range.2 fun c => mem_sup_left (subset_span (mem_tens.2
        ⟨r, i, _, ⟨l * g • (ev c * od v), rfl⟩, ?_⟩))) m) (mem_sup_right ((map_dvd S.x (mem_ideal.1 (a dvd_rfl))).trans ?_))
      · simp [Ψ, mul_smul, smul_mul', e, k, map_smul S.x, ev_left_comm r, mul_assoc]
      obtain ⟨q, rfl⟩ := d
      exact ⟨(θ * π) • (ev q * od (S.x v)), by simp [Ψ, smul_mul', map_smul S.x, mul_assoc]⟩) (by simp [norm_le_zero_iff.1 zero]) size
  have low := h N f (C.mono (by linarith [norm_nonneg w]) subset_rfl n) z (by grw [sum, rank_mul_le_right, rank_smul, norm_hom, norm_hom, ny, nw, add_halves])
  rw [show γ / 2 * (2 * μ / s) = γ * μ / s by ring, ENNReal.ofReal_div_of_pos s0]
  refine ENNReal.div_le_of_le_mul' (low.trans ((Rk.mono_left ?_).trans ((Rk.sup_self ..).trans_le
    ((Rk_image_le ψ Ψ.toAddMonoidHom (fun c => Ψ.map_smulₛₗ (.op c)) _ (Y' := Y) (Y := Y.comap Ψ) fun _ => id).trans rank))))
  refine span_le.2 (image_subset_iff.2 (image_subset_iff.2 fun r m => ?_))
  obtain ⟨c, i, d⟩ := u r m
  have mem := mul_mem_span (S.x (od l)) (od_mem_span_image (copy_mem_span g (S.mem_span i)))
  rw [← sup_assoc]
  refine mem_share.2 ⟨_, mem_sup_left (Submodule.span_mono ?_ mem), by simpa [map_smul S.x] using map_dvd S.x (mem_ideal.1 (b (map_dvd od d)))⟩
  simp only [image_image]
  exact image_subset_iff.2 (tens_subset.2 fun p i q j => ⟨_, mul_mem_tens ⟨p, i, rfl⟩ ⟨q, j, rfl⟩, by simp [Ψ, mul_smul, smul_mul', e, k]⟩)

theorem under_image {K K' F F' : Type} [OpField K] [OpField K'] [OpField F] [OpField F'] [Consts K F] [Consts K' F'] {A R : Set F} (φ : F →ₒ F')
    (h : ∀ a, φ (emb K F a) ∈ range (emb K' F')) : Under K γ A R → Under K' γ (φ '' A) (φ '' R) := fun ⟨l, y, g, n, k⟩ =>
  ⟨φ l, φ y, g, (norm_hom φ.toRingHom y).trans_le n, forall_mem_image.2 fun a m => by
    obtain ⟨b, m, d⟩ := k a m
    refine ⟨φ b, Submodule.span_induction (fun x m => subset_span ⟨x, m, rfl⟩) (by simp) (fun _ _ _ _ a b => by simpa using add_mem a b) (fun c x _ m => ?_) m,
      by simpa [map_smul φ] using map_dvd φ d⟩
    obtain ⟨c, e⟩ := h c.unop
    simpa [e] using Submodule.smul_mem _ (MulOpposite.op c) m⟩

variable (B B') in
structure Keeps (f : X.F →ₒ X'.F) : Prop where
  const (a) : f (emb B.L X.F a) ∈ range (emb B'.L X'.F)
  le {N : Set X.F} {Λ : ℝ} : N.Finite → 0 < Λ → excess B.L Λ N ∅ ≤ excess B'.L Λ (f '' N) ∅

@[simp] theorem image_opId {F : Type} [OpField F] (A : Set F) : OpHom.id F '' A = A := image_id A

variable (B) in
theorem Keeps.id : Keeps B B (.id _) := ⟨(⟨·, rfl⟩), by simp⟩

def IsWhole (Z : B.Seed) (γ : ℝ) : Prop := ∃ (g : Germ B (γ / 2)) (V : _), g.Fills V ∧ Z.A = (fun m => tens (V m) (g.Y m)) ∧ Z.κ = g.κ

theorem exists_whole {Q} (G : B.Grows Q) (Φ : Flows B) (p : 0 < γ) (l : γ ≤ 1) : ∃ Z : B.Seed, IsWhole Z γ :=
  let ⟨g⟩ := nonempty_germ G Φ (half_pos p) (by linarith); g.exists_seed.imp fun _ h => ⟨g, h⟩

namespace IsWhole

variable {Z : B.Seed} {Z' : B'.Seed} {f : X.F →ₒ X'.F} {ε : ℝ}

theorem isRegular (h : IsWhole Z ε) (k : Keeps B B' f) (a : Z'.A = (f '' Z.A ·)) (b : Z'.κ = Z.κ) (S) : IsRegular Z' S f :=
  let ⟨_, _, fills, e, κ⟩ := h; Germ.Carries.isRegular S ⟨b.trans κ, k.1, k.2⟩ fills (by rw [a, e])

theorem like (h : IsWhole Z ε) (k : Keeps B B' f) {S : B'.Square} {C : S.Slight} (G : B.Grows fun A => C.Thick γ (f '' A)) (p : 0 < ε) (l : 10 * ε ≤ γ) :
    ∃ K > 0, ∀ᶠ m in late, B'.Like X' (C.Thick (γ / 2)) univ (γ / 2 / 2) K (Z.κ m) (f '' Z.A m) := by
  obtain ⟨⟨g, V, fills, e, κ⟩, W, K, K0, like⟩ := And.intro h (G.exists_seed univ_mem p)
  obtain ⟨⟨μ, μ0, rich⟩, r, few⟩ := And.intro g.rich (W.exists_eventually_few_tensor (isBig_chart X B.stage).1)
  obtain ⟨s, one, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (mul_pos μ0 p)).eventually_gt_atTop r)).exists
  obtain ⟨c, c0, small⟩ := exists_between (show 0 < min μ (2 / (K * s)) by positivity)
  rw [lt_min_iff] at small
  refine ⟨c⁻¹, by positivity, ?_⟩
  filter_upwards [rich, g.tendsto_Y.eventually (few ε p), (systems_span (B := fun m => insert 0 (g.Y m)) g.tendsto_Y (.of_forall fun m =>
    ⟨(g.finite_Y m).insert 0, insert_subset (zero_mem _) subset_span⟩)).eventually (B.descends (isBig_chart X B.stage).1 (half_pos p))] with m rich few down
  have κ0 := g.pos m; have Λ0 : 0 < μ * g.κ m := by positivity
  replace rich : 1 - ε ≤ excess B.L (μ * g.κ m) (g.Y m) ∅ := not_lt.1 fun lt => rich <| by
    have : excess B.Ω (μ * g.κ m) (g.Y m) ∅ ≤ excess B.L (μ * g.κ m) (g.Y m) ∅ + ε / 2 := by simpa [excess] using down 0 (.inl rfl) _ Λ0
    exact (HasFewFunctions.of_excess Λ0.le (this.trans_lt (by linarith))).weaken le_rfl (mul_le_of_le_one_right Λ0.le (by linarith))
  obtain ⟨n, few, R, -, -, ν, thick, le, -, u, -⟩ := (few.and like).exists
  have n0 := W.pos n
  have : Serves B.L X.F := ((True.swaps_range X.k X.F).mono B.ground_le).serves (.id _)
  let _ : Algebra ℚ B.L := ratAlgebra B
  obtain ⟨t, -, size, cover⟩ := exists_under (s := s * W.κ n / g.κ m) (g.finite_Y m) (W.finite n) rich few Λ0 p (by dsimp at lt; field_simp; linarith)
  have sub : od '' g.Y m ⊆ Z.A m := e ▸ one_tens.ge.trans (tens_mono (fills.one m) le_rfl)
  replace cover := under_image f k.const ((((u.up B.ground_le).trans cover).right
    (((Under.under_move_image odd (g.finite_Y m)).left (.of_subset sub)).tens_right t)).weaken (δ := γ / 2) (by linarith))
  rw [image_tens] at cover
  have γ0 : 0 < γ := by linarith
  have same : Under X'.k (γ / 2 / 2) (f '' Z.A m) _ := (Under.of_subset le_rfl).weaken (by positivity)
  refine ⟨_, trivial, (Z.finite m).image f, c * g.κ m, fun N fN slight w nw => le_trans (ENNReal.ofReal_le_ofReal ?_)
    (thick_of_cover thick cover (few_image_of_few f k.const size) (by positivity) N fN slight w nw), by rw [κ, inv_mul_cancel_left₀ c0.ne'], ?_, same, same⟩
  · grw [small.2]; field_simp; exact le
  rw [← excess_image_oddEmbedding (g.finite_Y m) finite_empty, image_empty] at rich
  exact le_trans (by linarith) (rich.trans ((excess_mono (by grw [small.1]) sub le_rfl).trans (k.le (Z.finite m) (by positivity))))

theorem exists_contacts (h : IsWhole Z ε) (k : Keeps B B' f) (a : Z'.A = (f '' Z.A ·)) (b : Z'.κ = Z.κ) {S : B'.Square} (C : S.Slight)
    (G : B.Grows fun A => C.Thick γ (f '' A)) (p : 0 < ε) (l : 10 * ε ≤ γ) : ∃ T : (Z'.pairing S).Contacts, T.Slight = C.Exact := by
  obtain ⟨K, K0, like⟩ := h.like k G p l
  have z : 0 < γ / 2 := by linarith
  exact ⟨⟨C.Exact, .empty, fun l k h => h.mono l k, .union, fun γ _ _ h => h.copy γ, _, lt_min (half_pos z) (div_pos z K0), 0, fun r h => by
    grw [zero_smul, min_le_right, C.le_Rk_ker Z' (U := univ) z K0 (by rwa [a, b]) r (h.mono (min_le_left ..))]⟩, rfl⟩

end IsWhole

theorem act_id (Z : B.Seed) (S s) : act Z S (.id X.F) s = (Z.pairing S).act ((Z.pairing S).x s) := by
  obtain ⟨z, rfl⟩ := mk₂_surjective s
  exact congrArg (fun s => (Z.pairing S).act (twice S.x s)) (twice_mk (.id X.F) z)

theorem rows_id (Z : B.Seed) (S D) : rows Z S (.id X.F) D = (Z.pairing S).gen D := by simp only [rows, act_id]; rfl

end FormsAsCovers.Summit.Far.Regular
