import Gln.ArtinConjecture.AllFields.Chains.Cuts.ShuffleProduct
noncomputable section
open scoped Classical
open Function
open ArtinSoluble.Z.K hiding ExactAt
namespace ArtinAllFields.Ch.Cut
open Models Shuffle
variable {G G' I J M N : Type} [Group G] [Group G'] [AddCommGroup M] [AddCommGroup N] {𝔉 : Fib G I} {𝔊 : Fib G' J}

structure Full (𝔉 : Fib G I) : Prop where
  valid : 𝔉.Valid
  ok : ∀ s, 𝔉.ok s
  bd : ∀ s, ¬ 𝔉.bd s

theorem exists_eqv [Nonempty J] (v : 𝔉.Valid) (w : 𝔊.Valid) (q : G ≃* G') : ∃ π : I → J, ∀ γ i, π (𝔉.act γ i) = 𝔊.act (q γ) (π i) :=
  (Fn.eqv_choice 𝔉.act (fun γ => 𝔊.act (q γ)) v.act_one v.act_mul (by simp [w.act_mul]) (fun _ _ => True) (by simp)
    fun i => ⟨Classical.arbitrary J, trivial, fun γ e => by rw [v.free γ i e, map_one, w.act_one]⟩).imp fun _ => And.right

theorem Full.dual [Nonempty I] [Nonempty J] (a : Full 𝔉) (b : Full 𝔊) (q : G ≃* G') {D z} (h : Dual 𝔉 D z) : ∃ z, Dual 𝔊 D z := by
  obtain ⟨π, e⟩ := exists_eqv a.valid b.valid q
  obtain ⟨π', e'⟩ := exists_eqv b.valid a.valid q.symm
  refine ⟨_, h.map (π := π) (π' := π') b.valid q ?_ ?_ ?_ ?_⟩ <;> constructor <;> simp [e, e', a.ok, a.bd, b.ok, b.bd]

def tor (V : Type) [AddCommGroup V] : Fib (Multiplicative V) V := ⟨fun u v => u.toAdd + v, fun _ => True, fun _ => False⟩

theorem full_tor : Full (tor N) := ⟨by constructor <;> simp [tor, add_assoc], fun _ => trivial, fun _ => id⟩

theorem Full.d_gen (a : Full 𝔉) {ρ : Representation ℤ G M} (s b) : d (gen 𝔉 ρ s b) = cob (gen 𝔉 ρ · b) s := Cut.d_gen a.valid (a.ok s)

theorem dual_of_retract (v : 𝔉.Valid) (s : List I) {D : ℤ} (l : s.length = D + 1) (cl : d (gen 𝔉 triv s 1) = 0)
    (h : ∀ {M : Type} [AddCommGroup M] (ρ : Representation ℤ G M), (∃ α : C 𝔉 ρ →+ M, (∀ x, α (d x) = 0) ∧ ∀ a, α (gen 𝔉 ρ s a) = a) ∧
      (∀ a, d (gen 𝔉 ρ s a) = 0 → Fix ρ a) ∧ ∀ x, d x = 0 → ∃ a y, x - (gen 𝔉 ρ s a + d y) ∈ DifferentialGrading.X (D - 1)) : Dual 𝔉 D (gen 𝔉 triv s 1) := by
  have k {M : Type} [AddCommGroup M] {ρ : Representation ℤ G M} {n} (x) (m : x ∈ DifferentialGrading.X n) (cl : d x = 0) (le : D ≤ n) :
      ∃ a y, x = (if D = n then gen 𝔉 ρ s a else 0) + d y := by
    obtain ⟨a, y, e⟩ := (h ρ).2.2 x cl
    have := proj_apply_of_mem_grading (n := n) e
    rw [if_neg (by omega), map_sub, sub_eq_zero, proj_eq_self_of_mem_grading m, map_add, proj_d v, proj_apply_of_mem_grading (gen_mem l)] at this
    exact ⟨a, _, this⟩
  refine ⟨v, gen_mem l, cl, fun {M _} ρ n lt x m cl => ?_, fun {M _ ρ} x m cl => ?_, fun {M _ ρ a} f y e => ?_⟩
  · obtain ⟨a, y, e⟩ := k x m cl lt.le; exact ⟨y, by simp [e, lt.ne]⟩
  · obtain ⟨a, y, e⟩ := k x m cl le_rfl
    have f := (h ρ).2.1 a (by simpa [e, dd v] using cl)
    exact ⟨a, f, y, by simp [e, f.eqv.gen]⟩
  · obtain ⟨α, p, q⟩ := (h ρ).1
    simpa [e, f.eqv.gen, q] using p y

theorem dual_point [Subsingleton G] (F : Full 𝔉) (i : I) : Dual 𝔉 0 (gen 𝔉 triv [i] 1) := by
  refine dual_of_retract F.valid _ rfl (by simp [F.d_gen, cob_cons]) fun {M _} ρ => ?_
  obtain ⟨α, p⟩ := IsInvariantCochain₄.exists (𝔉 := 𝔉) (ρ := ρ) (η := fun s a => e1 s • a) ⟨by simp, by simp, by simp [F.bd], fun s _ γ => by simp [Subsingleton.elim γ 1]⟩
  obtain ⟨H, q⟩ := IsInvariantCochain₄.exists (𝔉 := 𝔉) (ρ := ρ) (η := fun s a => gen 𝔉 ρ (i :: s) a - e0 s • gen 𝔉 ρ [i] a)
    ⟨by simp, by simp [add_sub_add_comm], by simp [F.bd], fun s _ γ => by simp [Subsingleton.elim γ 1, Fn.mv_one F.valid]⟩
  have e : ∀ x, gen 𝔉 ρ [i] (α x) + d (H x) + H (d x) = x := C.ind (by simp)
    (fun s a _ _ _ => by simp [F.d_gen, map_cob, p, q, F.ok, cob_cons, cob_sub, cob_e0]; abel)
    fun x y a b => by simp only [map_add]; linear_combination (norm := abel) a + b
  refine ⟨⟨α, C.ind (by simp) (by simp [F.d_gen, map_cob, p, F.ok, cob_e1]) (by simp +contextual), by simp [p, F.ok]⟩,
    fun a _ γ => by simp [Subsingleton.elim γ 1], fun x cl => ⟨α x, H x, ?_⟩⟩
  have := e x
  rw [cl, map_zero, add_zero] at this; simp [this]

def ray (x : ℤ) : FreeAbelianGroup ℤ := ∑ i ∈ .range x.toNat, .of (i : ℤ) - ∑ i ∈ .range (-x).toNat, .of (-i - 1 : ℤ)

theorem ray_succ (x : ℤ) : ray (x + 1) = ray x + .of x := by
  obtain l | l := le_or_gt 0 x
  · rw [ray, ray, show (x + 1).toNat = x.toNat + 1 by omega, show (-(x + 1)).toNat = (-x).toNat by omega, Finset.sum_range_succ, Int.toNat_of_nonneg l]; abel
  · rw [ray, ray, show (x + 1).toNat = x.toNat by omega, show (-x).toNat = (-(x + 1)).toNat + 1 by omega, Finset.sum_range_succ,
      show (-(-(x + 1)).toNat - 1 : ℤ) = x by omega]; abel

theorem ev_ray_sub_ray_telescope (g : ℤ → N) (x y) : ev (fun i => g (i + 1) - g i) (ray y - ray x) = g y - g x := by
  have p : Periodic (fun x => ev (fun i => g (i + 1) - g i) (ray x) - g x) 1 := fun x => by simp only [ray_succ, map_add, ev_of]; abel
  have := (p.int_mul_eq y).trans (p.int_mul_eq x).symm
  rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; simpa using this

theorem ray_shift (g : ℤ → N) (n x y) : ev g (ray (n + y) - ray (n + x)) = ev (fun i => g (n + i)) (ray y - ray x) := by
  simpa [← add_assoc, ray_succ] using (ev_ray_sub_ray_telescope (fun i => ev g (ray (n + i))) x y).symm

def lineHomotopy (c : List ℤ → N) : List ℤ → N
  | [] => 0
  | [x] => c [x, x]
  | x :: y :: s => c (x :: x :: y :: s) - ev (fun i => c (i :: (i + 1) :: y :: s)) (ray y - ray x)

def line₁ (g : ℤ → N) : List ℤ → N | [x, y] => ev g (ray y - ray x) | _ => 0
def line₀ (g : ℤ → N) : List ℤ → N | [x] => g x | _ => 0

theorem line_htpy (c : List ℤ → N) (n : c [] = 0) (s) :
    line₀ (fun i => c [i]) s + line₁ (fun i => c [i, i + 1]) s + lineHomotopy (cob c) s + cob (lineHomotopy c) s = c s := by
  rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩
  · simp [line₀, line₁, lineHomotopy, n]
  · simp [line₀, line₁, lineHomotopy, cob_cons]
  have t := ev_ray_sub_ray_telescope (fun i => c (i :: y :: s)) x y
  have k (g : List ℤ → ℤ → N) (w s) : cob (fun t => ev (fun i => g t i) w) s = ev (fun i => cob (g · i) s) w := by
    induction s generalizing g <;> simp [cob_cons, ev_sub, *]
  cases s <;> simp only [line₀, line₁, lineHomotopy, cob_cons, cob_nil, cob_sub, k, ev_sub, map_sub, ev_zero] at t ⊢ <;>
    linear_combination (norm := abel) -t

theorem dual_line : Dual (tor ℤ) 1 (gen _ triv [0, 1] 1) := by
  have F := full_tor (N := ℤ)
  have act (u x) : (tor ℤ).act u x = u.toAdd + x := rfl
  refine dual_of_retract F.valid _ rfl (by simpa [F.d_gen, cob_cons, sub_eq_zero, act] using gen_act (ρ := triv) F.valid (.ofAdd 1) [0] 1) fun {M _} ρ => ?_
  have cs {P : List ℤ → Prop} (a : P []) (b : ∀ x, P [x]) (c : ∀ x y, P [x, y]) (e : ∀ x y z s, P (x :: y :: z :: s)) : ∀ s, P s := by
    rintro (_ | ⟨x, _ | ⟨y, _ | _⟩⟩) <;> apply_assumption
  obtain ⟨β, p₀⟩ := IsInvariantCochain₄.exists (𝔉 := tor ℤ) (ρ := ρ) (η := fun s a => line₀ (fun i => ρ (Multiplicative.ofAdd i)⁻¹ a) s)
    ⟨fun _ => rfl, by apply cs <;> simp [line₀], by simp [F.bd], by apply cs <;> simp [line₀, act]⟩
  obtain ⟨α, p₁⟩ := IsInvariantCochain₄.exists (𝔉 := tor ℤ) (ρ := ρ) (η := fun s a => line₁ (fun i => ρ (Multiplicative.ofAdd i)⁻¹ a) s)
    ⟨fun _ => rfl, by apply cs <;> simp [line₁, ev_add, -map_sub], by simp [F.bd], by apply cs <;> simp [line₁, act, ray_shift, -map_sub]⟩
  obtain ⟨H, q⟩ := IsInvariantCochain₄.exists (𝔉 := tor ℤ) (ρ := ρ) (η := fun s a => lineHomotopy (gen (tor ℤ) ρ · a) s)
    ⟨fun _ => rfl, by apply cs <;> simp [lineHomotopy, ev_add, add_sub_add_comm, -map_sub], by simp [F.bd], fun s _ γ a => by
      rw [← funext (gen_act F.valid γ · a)]; rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩ <;> simp [lineHomotopy, act, ray_shift, add_assoc, -map_sub]⟩
  simp only [F.ok, forall_const] at p₀ p₁ q
  have g (s i a) : gen (tor ℤ) ρ s (ρ (Multiplicative.ofAdd i)⁻¹ a) = gen _ ρ (s.map (i + ·)) a := by
    rw [← gen_act F.valid (.ofAdd i), Representation.self_inv_apply]; rfl
  have e : ∀ x, gen _ ρ [0] (β x) + gen _ ρ [0, 1] (α x) + d (H x) + H (d x) = x := by
    refine C.ind (by simp) (fun s a _ _ _ => .trans ?_ (line_htpy (gen _ ρ · a) gen_nil s))
      fun x y a b => by simp only [map_add]; linear_combination (norm := abel) a + b
    simp only [F.d_gen, map_cob, p₀, p₁, q, add_left_inj]
    rcases s with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [line₀, line₁, lineHomotopy, map_ev, g, F.d_gen]
  refine ⟨⟨α, ?_, by simp [p₁, line₁, ray]⟩, fun a cl γ => ?_, fun x cl => ⟨α x, H x, ?_⟩⟩
  · refine C.ind (by simp) (fun s a _ _ _ => ?_) (by simp +contextual)
    simp only [F.d_gen, map_cob, p₁]
    rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp [line₁, cob_cons]
  · have h : ρ (Multiplicative.ofAdd 1)⁻¹ a = a := by simpa [F.d_gen, cob_cons, p₀, line₀, sub_eq_zero] using congrArg β cl
    have p : Periodic (fun i : ℤ => ρ (Multiplicative.ofAdd i)⁻¹ a) 1 := fun i => by rw [add_comm]; simp [h]
    simpa using p.int_mul_eq (-γ.toAdd)
  · have := e x
    rw [cl, map_zero, add_zero, add_assoc, ← eq_sub_iff_add_eq] at this
    rw [← this]; exact gen_mem rfl

theorem dual_tor (r : ℕ) : ∃ z, Dual (tor (Fin r → ℤ)) r z := by
  induction r with
  | zero => exact ⟨_, dual_point full_tor 0⟩
  | succ r ih =>
    obtain ⟨z, h⟩ := ih
    obtain ⟨x, k, -⟩ := h.prod dual_line (Γ := Multiplicative (Fin (r + 1) → ℤ))
      ((Fin.consLinearEquiv ℤ fun _ => ℤ).symm.toAddEquiv.toMultiplicative.trans ((MulEquiv.prodMultiplicative _ _).trans .prodComm))
    exact Full.dual ⟨k.valid, fun _ => ⟨trivial, trivial⟩, fun _ h => h.elim id id⟩ full_tor (.refl _) k

end ArtinAllFields.Ch.Cut
