import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag Set

variable {α β ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {K X Y : α}

def cork (K : α) : ℝ := rk (⊤ : α) - rk K

theorem jetCorank_nonneg (K : α) : 0 ≤ cork K := sub_nonneg.2 (rk_le_top K)

theorem corank_pos_iff_ne_top : 0 < cork K ↔ K ≠ ⊤ :=
  ⟨fun h e => by simp [cork, e] at h, fun h => sub_pos.2 (rk_strictMono h.lt_top)⟩

@[simp] theorem jetCorank_top : cork (⊤ : α) = 0 := sub_self _

@[gcongr] theorem jetCorank_anti (h : X ≤ Y) : cork Y ≤ cork X := sub_le_sub_left (rk_mono h) _

theorem excess_top_left₂ (K : α) : exc ⊤ K = cork K := by simp [exc, cork]

theorem excess_eq_corank_sub (X K : α) : exc X K = cork K - cork (X ⊔ K) := by simp [exc, cork]

theorem exc_le_jetCorank (X K : α) : exc X K ≤ cork K := by linarith [excess_eq_corank_sub X K, jetCorank_nonneg (X ⊔ K)]

theorem corank_inf_add_sup (X Y : α) : cork (X ⊓ Y) + cork (X ⊔ Y) = cork X + cork Y := by
  simp only [cork]; linarith [rk_sup_add_inf X Y]

def sh (K X : α) : ℝ := exc X K / cork K

theorem corank_mul_share (K X : α) : cork K * sh K X = exc X K := by
  obtain rfl | h := eq_or_ne K ⊤
  · simp [excess_eq_zero₂.2 (le_top (a := X))]
  · exact mul_div_cancel₀ _ (corank_pos_iff_ne_top.2 h).ne'

theorem sh_nonneg (K X : α) : 0 ≤ sh K X := div_nonneg (exc_nonneg ..) (jetCorank_nonneg K)

theorem sh_le_one (K X : α) : sh K X ≤ 1 := div_le_one_of_le₀ (exc_le_jetCorank ..) (jetCorank_nonneg K)

@[gcongr] theorem sh_mono (h : X ≤ Y) : sh K X ≤ sh K Y := div_le_div_of_nonneg_right (excess_mono₃ h le_rfl) (jetCorank_nonneg K)

@[simp] theorem sh_sup_self (K X : α) : sh K (X ⊔ K) = sh K X := by simp [sh, exc]

theorem sh_top (h : K ≠ ⊤) : sh K ⊤ = 1 := by rw [sh, excess_top_left₂, div_self (corank_pos_iff_ne_top.2 h).ne']

theorem sh_of_le (h : X ≤ K) : sh K X = 0 := by rw [sh, excess_eq_zero₂.2 h, zero_div]

theorem sh_le_add (K X Y : α) : sh K X ≤ sh K Y + exc X Y / cork K := by
  rw [sh, sh, ← add_div, add_comm]; exact div_le_div_of_nonneg_right (excess_triangle₄ ..) (jetCorank_nonneg K)

theorem abs_sh_sub_le (K X Y : α) : |sh K X - sh K Y| ≤ dist X Y / cork K := by
  have a := div_le_div_of_nonneg_right (excess_le_dist₂ X Y) (jetCorank_nonneg K)
  have b := div_le_div_of_nonneg_right ((excess_le_dist₂ Y X).trans_eq (dist_comm ..)) (jetCorank_nonneg K)
  exact abs_sub_le_iff.2 ⟨by linarith [sh_le_add K X Y], by linarith [sh_le_add K Y X]⟩

@[ext] structure Jets (K : α) where
  val : α
  ge : K ≤ val

namespace Jets

instance : PartialOrder (Jets K) := .lift val fun _ _ => Jets.ext

instance : Lattice (Jets K) where
  inf X Y := ⟨X.1 ⊓ Y.1, le_inf X.ge Y.ge⟩
  sup X Y := ⟨X.1 ⊔ Y.1, le_sup_of_le_left X.ge⟩
  inf_le_left _ _ := inf_le_left (α := α)
  inf_le_right _ _ := inf_le_right (α := α)
  le_inf _ _ _ := le_inf (α := α)
  le_sup_left _ _ := le_sup_left (α := α)
  le_sup_right _ _ := le_sup_right (α := α)
  sup_le _ _ _ := sup_le (α := α)

instance : BoundedOrder (Jets K) where
  bot := ⟨K, le_rfl⟩
  top := ⟨⊤, le_top⟩
  bot_le := ge
  le_top _ := le_top (α := α)

theorem le_def {X Y : Jets K} : X ≤ Y ↔ X.1 ≤ Y.1 := .rfl
@[simp] theorem val_inf (X Y : Jets K) : (X ⊓ Y).1 = X.1 ⊓ Y.1 := rfl
@[simp] theorem val_sup (X Y : Jets K) : (X ⊔ Y).1 = X.1 ⊔ Y.1 := rfl
@[simp] theorem val_bot : (⊥ : Jets K).1 = K := rfl
@[simp] theorem val_top : (⊤ : Jets K).1 = ⊤ := rfl

instance : RankLattice (Jets K) where
  rk X := sh K X.1
  rk_bot := sh_of_le le_rfl
  rk_sup_add_inf X Y := by
    simp only [sh, ← add_div, excess_of_ge₂ (ge _)]; congr 1; simp only [val_inf, val_sup]; linarith [rk_sup_add_inf X.1 Y.1]
  rk_strictMono X Y h := by
    have h : X.1 < Y.1 := h
    simp only [sh, excess_of_ge₂ (ge _)]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (rk_strictMono h) _) (corank_pos_iff_ne_top.2 (X.ge.trans_lt h).ne_top)

theorem rk_def (X : Jets K) : rk X = sh K X.1 := rfl

theorem rk_top (h : K ≠ ⊤) : rk (⊤ : Jets K) = 1 := sh_top h

theorem rk_le_one (X : Jets K) : rk X ≤ 1 := sh_le_one ..

theorem corank_mul_rank (X : Jets K) : cork K * rk X = rk X.1 - rk K := (corank_mul_share ..).trans (excess_of_ge₂ X.ge)

theorem excess_jets_eq_div_corank (X Y : Jets K) : exc X Y = exc X.1 Y.1 / cork K := by
  rw [exc, rk_def, rk_def, sh, sh, excess_of_ge₂ (ge _), excess_of_ge₂ (ge _), ← sub_div, sub_sub_sub_cancel_right]; rfl

theorem dist_def (X Y : Jets K) : dist X Y = dist X.1 Y.1 / cork K := by simp only [dist_eq_excess_add_excess, excess_jets_eq_div_corank, add_div]

theorem corank_mul_dist (X Y : Jets K) : cork K * dist X Y = dist X.1 Y.1 := by
  simp only [dist_eq_rk, mul_sub, corank_mul_rank, val_inf, val_sup, sub_sub_sub_cancel_right]

theorem lipschitz_val : LipschitzWith ⟨cork K, jetCorank_nonneg K⟩ (val : Jets K → α) := .of_dist_le_mul fun X Y => (corank_mul_dist X Y).ge

@[fun_prop] theorem continuous_val : Continuous (val : Jets K → α) := lipschitz_val.continuous

instance instCompleteSpace [CompleteSpace α] : CompleteSpace (Jets K) := by
  have a : AntilipschitzWith ⟨(cork K)⁻¹, inv_nonneg.2 (jetCorank_nonneg K)⟩ (val : Jets K → α) :=
    .of_le_mul_dist fun X Y => ((dist_def X Y).trans (div_eq_inv_mul ..)).le
  refine (a.isUniformInducing lipschitz_val.uniformContinuous).completeSpace (IsClosed.isComplete ?_)
  convert isClosed_Ici (a := K)
  exact Set.ext fun X => ⟨fun ⟨Y, e⟩ => e ▸ Y.ge, fun h => ⟨⟨X, h⟩, rfl⟩⟩

end Jets

def jet (K : α) : Flag.Map α (Jets K) :=
  ⟨fun X => ⟨X ⊔ K, le_sup_right⟩, fun _ _ h => sup_le_sup_right h K, by ext; simp, by ext; simp, (cork K)⁻¹, fun a b l => by
    simp only [Jets.rk_def, sh_sup_self]; rw [← excess_of_ge₂ l, ← div_eq_inv_mul]; linarith [sh_le_add K b a]⟩

@[simp] theorem val_jet (K X : α) : (jet K X).1 = X ⊔ K := rfl
@[simp] theorem rk_jet (K X : α) : rk (jet K X) = sh K X := sh_sup_self K X
@[simp] theorem jet_val (X : Jets K) : jet K X.1 = X := Jets.ext (sup_eq_left.2 X.ge)

theorem jet_sup (K X Y : α) : jet K (X ⊔ Y) = jet K X ⊔ jet K Y := Jets.ext (sup_sup_distrib_right ..)

theorem jet_le_iff {Y : Jets K} : jet K X ≤ Y ↔ X ≤ Y.1 := by simp [Jets.le_def, Y.ge]

theorem jet_inf (X : α) (h : K ≤ Y) : jet K (X ⊓ Y) = jet K X ⊓ jet K Y := by
  have := RankLattice.isModular (α := α)
  ext; simp only [val_jet, Jets.val_inf, sup_eq_left.2 h]; rw [sup_comm X, sup_inf_assoc_of_le _ h, sup_comm]

def Jets.map {f : Flag.Map α β} (h : f.IsSpec) (K : α) : Flag.Map (Jets K) (Jets (f K)) :=
  .ofRk (fun X => ⟨f X.1, f.mono X.ge⟩) (fun _ _ l => f.mono l) (by ext; simp) fun X => by
    simp only [Jets.rk_def, sh, excess_of_ge₂ X.ge, excess_of_ge₂ (f.mono X.ge), cork, ← f.top, h.rk_eq]

@[simp] theorem Jets.val_map {f : Flag.Map α β} (h : f.IsSpec) (X : Jets K) : (Jets.map h K X).1 = f X.1 := rfl

theorem Jets.isSpec_map {f : Flag.Map α β} (h : f.IsSpec) (K : α) : (Jets.map h K).IsSpec := ⟨fun X => by
  simp only [Jets.rk_def, val_map, sh, excess_of_ge₂ X.ge, excess_of_ge₂ (f.mono X.ge), cork, ← f.top, h.rk_eq]⟩

variable {s : Finset ι} {k N N' : ι → α}

theorem jetCorank_finsetInf_le (s : Finset ι) (k : ι → α) : cork (s.inf k) ≤ ∑ i ∈ s, cork (k i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.inf_cons, Finset.sum_cons]; linarith [corank_inf_add_sup (k i) (s.inf k), jetCorank_nonneg (k i ⊔ s.inf k)]

theorem excess_finsetInf_le_sum₆ (s : Finset ι) (N k : ι → α) : exc (s.inf N) (s.inf k) ≤ ∑ i ∈ s, exc (N i) (k i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => simp only [Finset.inf_cons, Finset.sum_cons]; linarith [excess_inf_inf (N i) (s.inf N) (k i) (s.inf k)]

structure Splits (K : α) (s : Finset ι) (k : ι → α) : Prop where
  le : ∀ i ∈ s, K ≤ k i
  inf_eq : s.inf k = K
  sum_jetCorank : ∑ i ∈ s, cork (k i) = cork K

def glue (s : Finset ι) (k N : ι → α) : α := s.inf fun i => N i ⊔ k i

theorem glue_le {i} (m : i ∈ s) : glue s k N ≤ N i ⊔ k i := Finset.inf_le (f := fun i => N i ⊔ k i) m

theorem le_glue_iff : X ≤ glue s k N ↔ ∀ i ∈ s, X ≤ N i ⊔ k i := Finset.le_inf_iff

theorem glue_mono (h : ∀ i ∈ s, N i ≤ N' i ⊔ k i) : glue s k N ≤ glue s k N' :=
  le_glue_iff.2 fun i m => (glue_le m).trans (sup_le (h i m) le_sup_right)

theorem le_glue_self (s : Finset ι) (k : ι → α) (X : α) : X ≤ glue s k fun _ => X := le_glue_iff.2 fun _ _ => le_sup_left

theorem glue_inf (s : Finset ι) (k N N' : ι → α) : glue s k N ⊓ glue s k N' = glue s k fun i => (N i ⊔ k i) ⊓ (N' i ⊔ k i) := by
  rw [glue, glue, glue, ← Finset.inf_inf]; congr 1; ext i; exact (sup_eq_left.2 (le_inf le_sup_right le_sup_right)).symm

namespace Splits
variable (h : Splits K s k)
include h

theorem le_glue (N : ι → α) : K ≤ glue s k N := le_glue_iff.2 fun i m => le_sup_of_le_right (h.le i m)

theorem excess_glue (N : ι → α) : exc (glue s k N) K = ∑ i ∈ s, exc (N i) (k i) := by
  have a := excess_finsetInf_le_sum₆ s (fun i => N i ⊔ k i) k
  have b := jetCorank_finsetInf_le s fun i => N i ⊔ k i
  rw [h.inf_eq, ← glue] at a; rw [← glue] at b
  simp only [excess_eq_corank_sub, sup_assoc, sup_idem, Finset.sum_sub_distrib, h.sum_jetCorank, sup_eq_left.2 (h.le_glue N)] at a ⊢
  linarith

theorem rk_glue (N : ι → α) : rk (glue s k N) = rk K + ∑ i ∈ s, exc (N i) (k i) := by
  rw [← h.excess_glue, excess_of_ge₂ (h.le_glue N)]; ring

theorem corank_glue₂ (N : ι → α) : cork (glue s k N) = ∑ i ∈ s, cork (N i ⊔ k i) := by
  have a := h.excess_glue N
  simp only [excess_eq_corank_sub, Finset.sum_sub_distrib, h.sum_jetCorank, sup_eq_left.2 (h.le_glue N)] at a
  linarith

theorem glue_sup (N N' : ι → α) : glue s k N ⊔ glue s k N' = glue s k fun i => N i ⊔ N' i := by
  refine eq_of_le_of_rk_le (sup_le (glue_mono fun _ _ => le_sup_of_le_left le_sup_left) (glue_mono fun _ _ => le_sup_of_le_left le_sup_right)) ?_
  have a := rk_sup_add_inf (glue s k N) (glue s k N')
  have e i : exc (N i ⊔ N' i) (k i) + exc ((N i ⊔ k i) ⊓ (N' i ⊔ k i)) (k i) = exc (N i) (k i) + exc (N' i) (k i) := by
    rw [excess_of_ge₂ (a := _ ⊓ _) (le_inf le_sup_right le_sup_right)]; simp only [exc]
    rw [sup_sup_distrib_right]; linarith [rk_sup_add_inf (N i ⊔ k i) (N' i ⊔ k i)]
  have e := Finset.sum_congr (s₁ := s) rfl fun i _ => e i
  simp only [glue_inf, h.rk_glue, Finset.sum_add_distrib] at a e ⊢
  linarith

theorem glue_sup_cell (N : ι → α) {i} (m : i ∈ s) : glue s k N ⊔ k i = N i ⊔ k i := by
  classical
  have e (X : α) : glue s k (fun j => if j = i then X else ⊤) = X ⊔ k i :=
    le_antisymm ((glue_le m).trans (by simp)) (le_glue_iff.2 fun j _ => by split_ifs with e <;> simp [e])
  have := h.glue_sup N fun j => if j = i then ⊥ else ⊤
  rw [e, bot_sup_eq] at this
  rw [this, ← e]; congr 1; ext j; split_ifs with e <;> simp [e]

end Splits
end FiniteCoverTheory
