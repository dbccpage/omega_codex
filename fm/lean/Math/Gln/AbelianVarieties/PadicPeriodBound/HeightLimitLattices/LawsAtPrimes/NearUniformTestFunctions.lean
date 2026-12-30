import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba

variable {Ω Γ Γ' Y : Type}
def avg [Finite Ω] (f : Ω → ℝ) : ℝ := letI := Fintype.ofFinite Ω; (∑ ω, f ω) / card Ω
theorem avg_eq [Fintype Ω] (f : Ω → ℝ) : avg f = (∑ ω, f ω) / card Ω := by unfold avg; congr!
variable [Finite Ω] [Finite Γ] [Finite Γ'] [Finite Y]
theorem avg_equiv (e : Ω ≃ Γ) (f : Γ → ℝ) : avg (fun ω => f (e ω)) = avg f := by
  cases nonempty_fintype Ω; cases nonempty_fintype Γ
  rw [avg_eq, avg_eq, e.sum_comp, card_congr e]
theorem avg_prod (f : Ω × Γ → ℝ) : avg f = avg fun a => avg fun b => f (a, b) := by
  cases nonempty_fintype Ω; cases nonempty_fintype Γ
  simp only [avg_eq, Fintype.sum_prod_type, card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm]
theorem avg_comm (f : Ω → Γ → ℝ) : (avg fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b := by
  rw [← avg_prod (fun p : Ω × Γ => f p.1 p.2), ← avg_prod (fun p : Γ × Ω => f p.2 p.1)]
  exact avg_equiv (Equiv.prodComm Ω Γ) fun p => f p.2 p.1
theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  cases nonempty_fintype Ω
  have : (card Ω : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero
  rw [avg_eq]; simp
theorem avg_le [Nonempty Ω] {f g : Ω → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ g ω + c) : avg f ≤ avg g + c := by
  cases nonempty_fintype Ω
  rw [← avg_const (Ω := Ω) c, avg_eq, avg_eq, avg_eq, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)
theorem abs_avg [Nonempty Ω] {f : Ω → ℝ} (h : ∀ ω, |f ω| ≤ 1) : |avg f| ≤ 1 := by
  have a := avg_le (f := f) (g := fun _ => 0) (c := 1) fun ω => by linarith [(abs_le.1 (h ω)).2]
  have b := avg_le (g := f) (f := fun _ => 0) (c := 1) fun ω => by linarith [(abs_le.1 (h ω)).1]
  rw [avg_const] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

def IsNearUniformOnTestFunctions (ε : ℝ) (f : Ω → Γ) : Prop := ∀ h : Γ → ℝ, (∀ a, |h a| ≤ 1) → avg (fun ω => h (f ω)) ≤ avg h + ε
theorem IsNearUniformOnTestFunctions.mono {ε δ : ℝ} {f : Ω → Γ} (h : IsNearUniformOnTestFunctions ε f) (l : ε ≤ δ) : IsNearUniformOnTestFunctions δ f := fun t ht => (h t ht).trans (by linarith)
theorem IsNearUniformOnTestFunctions.nu {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {ε : ℝ} {f : Ω → Γ} (h : IsNearUniformOnTestFunctions ε f) : IsNearUniform ε f := by
  classical
  let d : Γ → ℝ := fun a => ((Finset.univ.filter fun ω => f ω = a).card : ℝ) / card Ω - 1 / card Γ
  let t : Γ → ℝ := fun a => if 0 ≤ d a then 1 else -1
  have := h t fun a => by simp only [t]; split_ifs <;> simp
  rw [avg_eq, avg_eq, ← Finset.sum_fiberwise Finset.univ f] at this
  have e : ∀ a, ∑ ω ∈ Finset.univ.filter (fun ω => f ω = a), t (f ω) =
      (Finset.univ.filter fun ω => f ω = a).card * t a := fun a => by
    rw [Finset.sum_congr rfl fun ω hω => congrArg t (Finset.mem_filter.1 hω).2]; simp
  simp only [e] at this
  rw [← sub_le_iff_le_add', Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) this
  change |d a| = _
  have : |d a| = t a * d a := by
    simp only [t]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  rw [this]; simp only [d]; ring
theorem testNearUniform_equiv (e : Ω ≃ Γ) : IsNearUniformOnTestFunctions 0 e := fun t _ => by rw [avg_equiv, add_zero]
theorem IsNearUniformOnTestFunctions.comp {ε δ : ℝ} {f : Ω → Γ} {g : Γ → Γ'} (h : IsNearUniformOnTestFunctions ε f) (h' : IsNearUniformOnTestFunctions δ g) : IsNearUniformOnTestFunctions (ε + δ) fun ω => g (f ω) :=
  fun t ht => by
    have a := h (fun a => t (g a)) fun _ => ht _
    linarith [h' t ht]
theorem IsNearUniformOnTestFunctions.post {ε : ℝ} {f : Ω → Γ} (h : IsNearUniformOnTestFunctions ε f) (e : Γ ≃ Γ') : IsNearUniformOnTestFunctions ε fun ω => e (f ω) := by
  simpa using h.comp (testNearUniform_equiv e)

structure Lens (Ω Y : Type) where
  get : Ω → Y
  set : Ω → Y → Ω
  gs : ∀ ω y, get (set ω y) = y
  ss : ∀ ω y, set (set ω y) (get ω) = ω
theorem Lens.avg [Nonempty Y] (l : Lens Ω Y) (f : Ω → ℝ) : avg f = avg fun ω => avg fun y => f (l.set ω y) := by
  let i : Ω × Y → Ω × Y := fun p => (l.set p.1 p.2, l.get p.1)
  have hi : Function.Involutive i := fun p => Prod.ext (l.ss _ _) (l.gs _ _)
  have := avg_equiv hi.toPerm fun p => f p.1
  rw [avg_prod, avg_prod] at this
  simp only [avg_const] at this
  exact this.symm
theorem Lens.pair [Nonempty Ω] (l : Lens Ω Y) {ε δ : ℝ} {φ : Ω → Γ} {ψ : Ω → Γ'} (h : ∀ ω, IsNearUniformOnTestFunctions ε fun y => φ (l.set ω y))
    (h' : IsNearUniformOnTestFunctions δ ψ) (e : ∀ ω y, ψ (l.set ω y) = ψ ω) : IsNearUniformOnTestFunctions (ε + δ) fun ω => (φ ω, ψ ω) := fun t ht => by
  have : Nonempty Y := .map l.get inferInstance
  have : Nonempty Γ := .map φ inferInstance
  rw [l.avg, avg_prod t, avg_comm fun a b => t (a, b)]
  simp only [e]
  have a := avg_le fun ω => h ω (fun a => t (a, ψ ω)) fun _ => ht _
  have b := h' (fun b => Ba.avg fun a => t (a, b)) fun b => abs_avg fun _ => ht _
  linarith
theorem Lens.one [Nonempty Ω] (l : Lens Ω Y) {ε : ℝ} {φ : Ω → Γ} (h : ∀ ω, IsNearUniformOnTestFunctions ε fun y => φ (l.set ω y)) : IsNearUniformOnTestFunctions ε φ :=
  fun t ht => by
    have : Nonempty Y := .map l.get inferInstance
    rw [l.avg]
    have a := avg_le (g := fun _ => Ba.avg t) fun ω => h ω t ht
    rwa [avg_const] at a
theorem testNearUniform_of_surjective_hom [AddCommGroup Ω] [AddCommGroup Γ] (f : Ω →+ Γ) (hf : Function.Surjective f) : IsNearUniformOnTestFunctions 0 f := fun t _ => by
  have a : ∀ y, avg (fun ω => t (f ω)) = avg fun ω => t (f ω + y) := fun y => by
    obtain ⟨x, rfl⟩ := hf y
    simp only [← map_add]
    exact (avg_equiv (Equiv.addRight x) fun ω => t (f ω)).symm
  rw [← avg_const (Ω := Γ) (avg fun ω => t (f ω)), funext a, avg_comm, add_zero]
  have b : ∀ ω, (avg fun y => t (f ω + y)) = avg t := fun ω => avg_equiv (Equiv.addLeft (f ω)) t
  simp only [b, avg_const, le_refl]
theorem testNearUniform_pi [Nonempty Ω] {ε : ℝ} {f : Ω → Γ} (h : IsNearUniformOnTestFunctions ε f) : ∀ n : ℕ, IsNearUniformOnTestFunctions (n * ε) fun (x : Fin n → Ω) i => f (x i)
  | 0 => by
    convert testNearUniform_equiv (Equiv.ofUnique (Fin 0 → Ω) (Fin 0 → Γ))
    simp
  | n + 1 => by
    let l : Lens (Ω × (Fin n → Ω)) Ω := ⟨Prod.fst, fun ω y => (y, ω.2), fun _ _ => rfl, fun _ _ => rfl⟩
    let l' : Lens (Ω × (Fin n → Ω)) (Fin n → Ω) := ⟨Prod.snd, fun ω y => (ω.1, y), fun _ _ => rfl, fun _ _ => rfl⟩
    have a := l.pair (φ := fun ω => f ω.1) (ψ := fun ω i => f (ω.2 i)) (fun _ => h)
      (l'.one fun _ => testNearUniform_pi h n) fun _ _ => rfl
    have b := ((testNearUniform_equiv (Fin.consEquiv fun _ => Ω).symm).comp a).post (Fin.consEquiv fun _ => Γ)
    convert b using 1
    · push_cast; ring
    · funext x i
      refine Fin.cases rfl (fun _ => rfl) i
theorem testNearUniform_natCast_fin (M P : ℕ) [NeZero M] [NeZero P] : IsNearUniformOnTestFunctions (2 * P / M) fun x : Fin M => ((x : ℕ) : ZMod P) := fun t ht => by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have bd : ∀ (g : ℕ → ZMod P) n, |∑ i ∈ Finset.range n, t (g i)| ≤ n := fun g n =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.range n) fun i _ => ht (g i))
  have a : ∀ y : ZMod P, (avg fun x : Fin M => t (x : ℕ)) ≤ (avg fun x : Fin M => t ((x : ℕ) + y)) + 2 * P / M := fun y => by
    rw [avg_eq, avg_eq, card_fin, ← add_div, Fin.sum_univ_eq_sum_range (fun x => t x),
      Fin.sum_univ_eq_sum_range (fun x => t (x + y))]
    refine div_le_div_of_nonneg_right ?_ hM.le
    have e₁ := Finset.sum_range_add (fun x => t x) M y.val
    have e₂ := Finset.sum_range_add (fun x => t x) y.val M
    rw [add_comm y.val, e₁] at e₂
    have b₁ := abs_le.1 (bd (fun i => (M + i : ℕ)) y.val)
    have b₂ := abs_le.1 (bd (fun i => i) y.val)
    have : (y.val : ℝ) ≤ P := by exact_mod_cast y.val_lt.le
    have e₃ : ∀ x : ℕ, ((y.val + x : ℕ) : ZMod P) = x + y := fun x => by simp [add_comm]
    simp only [e₃] at e₂
    linarith [b₁.1, b₂.2]
  have b := avg_le a
  rw [avg_const, avg_comm] at b
  have c : ∀ x : Fin M, (avg fun y => t (((x : ℕ) : ZMod P) + y)) = avg t := fun x => avg_equiv (Equiv.addLeft _) t
  simpa only [c, avg_const] using b
theorem testNearUniform_zmod_val (M P : ℕ) [NeZero M] [NeZero P] : IsNearUniformOnTestFunctions (2 * P / M) fun x : ZMod M => (x.val : ZMod P) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  exact testNearUniform_natCast_fin (m + 1) P

end Ba
end HeightLimitLattices
