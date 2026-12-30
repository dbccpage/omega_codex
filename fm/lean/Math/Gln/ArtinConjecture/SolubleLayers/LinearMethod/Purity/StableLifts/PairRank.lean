import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StableLifts.Tensor
noncomputable section
namespace ArtinSoluble.L.Purity₂.StableLifts
open PreBlocks
set_option linter.unusedSectionVars false
variable {k Γ ι E : Type} [Field k] [CharZero k] [Group Γ] [AddCommGroup E] [Module k E] {B : Blocks k Γ} {N M L : Subgroup Γ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {f : B.Pt → k} {T : Set B.S} {x y e W : B.Pt} {φ ψ : B.X → k} {G : B.Mat} {s s' : B.S}
  (Λ : Lines B) [Fintype ι] [DecidableEq ι]

theorem unit_eq : Λ.unit L s = cut (orb L s) (Λ.slope 1) := funext fun r => by
  by_cases a : B.slot r ∈ orb L s <;> by_cases b : B.slot r ∈ Λ.Q <;> simp [Lines.unit, Lines.slope, a, b]
theorem sat_lines : Sat Λ.Q := fun g s => ⟨fun h => by simpa using Λ.smul_mem g⁻¹ _ h, Λ.smul_mem g s⟩
theorem inv_slope : Inv L (Λ.slope 1) := fun l _ r => by by_cases b : B.slot r ∈ Λ.Q <;> simp [Lines.slope, b, B.slot_smul, sat_lines Λ l]
theorem unit_col (L s) : B.IsCol L 1 s (Λ.unit L s) := unit_eq Λ ▸ cut_col Λ.mem (inv_slope Λ) s
theorem one_row (L) (s : B.S) : B.IsRow L 1 s (cut (orb L s) 1) := cut_row (fun _ _ _ => rfl) s
theorem one_unit : cut (orb L s) (1 : B.X → k) • Λ.unit L s = Λ.unit L s := by rw [unit_eq, cut_mul, one_smul]

def lineMatrix₂ (G : B.Mat) (L : Subgroup Γ) (w : ι → B.S) : Matrix ι ι k := .of fun i j => G (w i) (Λ.unit L (w i)) (cut (orb L (w j)) 1)

theorem sum_smul_unit_mem_dirs {w : ι → B.S} (m : ∀ i, w i ∈ T) (t : ι → k) : ∑ i, t i • Λ.unit L (w i) ∈ B.dirs L 1 T :=
  sum_mem fun i _ => Submodule.smul_mem _ _ (by rw [← one_unit]; exact (one_row L _).smul_mem_directions_of_mem (unit_col Λ L _) (m i))

theorem lifts_lines (l : B.Lifts L 1 T f x G) {w : ι → B.S} (m : ∀ i, w i ∈ T) (t : ι → k) :
    f (x + ∑ i, t i • Λ.unit L (w i)) = f x * (1 + Matrix.diagonal t * lineMatrix₂ Λ G L w).det :=
  .trans (by simp [Coords.pt, Matrix.diagonal_apply, one_unit])
    (Coords.lifts (σ := ι) ⟨w, id, id, _, _, fun i => one_row L (w i), fun i => unit_col Λ L (w i)⟩ m l (w := .diagonal t) fun _ _ => Matrix.diagonal_apply_ne t)

theorem rank_le [M.FiniteIndex] {R : Module.End k (B.X → k)} (h : ∀ ψ, Inv M ψ → Inv M (R ψ) ∧ ∀ r, y r = x r → R ψ r = ψ r) {κ : Type} [Fintype κ] (ρ : κ → B.X)
    (cov : ∀ a, y a ≠ x a → ∃ i, a ∈ orb M (ρ i)) (w : ι → B.S) : (lineMatrix₂ Λ (loc N fun s => (G s).compl₂ R) M w - lineMatrix₂ Λ (loc N G) M w).rank ≤ Fintype.card κ := by
  obtain ⟨n, v, m, inj, surj⟩ := B.exists_row_reps M (.range ρ)
  choose c ec using m
  have ex : ∀ ψ, Inv M ψ → R ψ - ψ = ∑ a, (R ψ - ψ) (v a) • (orb M (v a)).indicator 1 := fun ψ i => funext fun r => by
    by_cases! o : ∃ a, r ∈ orb M (v a)
    · obtain ⟨a, o⟩ := o
      rw [Finset.sum_apply, Fintype.sum_eq_single a fun b n => by simp [show r ∉ orb M (v b) from fun o' => n (inj _ _ (orb_subset o (orb_symm o')))], ((h ψ i).1.sub i).eq o]
      simp [o]
    · simp [o, (h ψ i).2 r (by_contra fun n => (cov r n).elim fun i k => (surj _ ⟨i, rfl⟩).elim fun a j => o a (orb_subset j k))]
  let p := fun i => loc N G (w i) (Λ.unit M (w i))
  refine le_trans (le_of_eq (congrArg _ ?_)) (((Matrix.rank_mul_le_left (.of fun i a => p i ((orb M (v a)).indicator 1))
    (.of fun a j => (R (cut (orb M (w j)) 1) - cut (orb M (w j)) (1 : B.X → k)) (v a))).trans (Matrix.rank_le_card_width _)).trans
      (Fintype.card_le_of_injective c fun a b e => inj a b (by rw [← ec, ← ec, e]; exact mem_orb_self)))
  ext i j
  refine ((map_sub (p i) _ _).symm.trans (congrArg (p i) (ex _ (row_inv (one_row M (w j)))))).trans ?_
  simp [Matrix.mul_apply, mul_comm]

end ArtinSoluble.L.Purity₂.StableLifts
