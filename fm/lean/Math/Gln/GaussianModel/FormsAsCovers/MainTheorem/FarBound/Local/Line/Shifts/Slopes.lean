import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Product

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Transport Filter Topology Finset

theorem exists_limit : ∃ L : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ {u c}, Tendsto u late (𝓝 c) → L u = c := by
  let C : Submodule ℝ (ℕ → ℝ) := ⟨⟨⟨{u | ∃ c, Tendsto u late (𝓝 c)}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩⟩, _, tendsto_const_nhds⟩, fun c _ ⟨_, a⟩ => ⟨_, a.const_mul c⟩⟩
  choose c h using fun u : C => u.2
  obtain ⟨L, e⟩ := LinearMap.exists_extend (⟨⟨c, fun a b => tendsto_nhds_unique (h _) ((h a).add (h b))⟩, fun r a => tendsto_nhds_unique (h _) ((h a).const_mul r)⟩ : C →ₗ[ℝ] ℝ)
  exact ⟨L, fun {u _} k => (LinearMap.congr_fun e ⟨u, _, k⟩).trans (tendsto_nhds_unique (h _) k)⟩

theorem tendsto_div (c : ℝ) : Tendsto (fun t : ℕ => c / (t + 1)) late (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop

section
variable {E α : Type} [AddCommGroup E] [Module ℚ E] [Fintype α] {Q : Val E → ℝ} (q : IsPolytope Q)
include q

theorem polytope_le {c : α → ℝ} (p : ∀ a, 0 ≤ c a) {G G' : Val E} {V : α → Val E} (e : ∀ φ, G' φ = G φ + ∑ a, V a φ * c a) : Q G' ≤ Q G + ∑ a, Q (V a) * c a := by
  obtain ⟨s, le, ge⟩ := isPolytope_iff.1 q
  obtain ⟨φ, m, k⟩ := ge G'
  rw [← k, e]; gcongr <;> first | exact le φ m _ | exact p _

theorem tendsto_polytope (G V : Val E) : Tendsto (fun t : ℕ => Q (G + (t + 1 : ℝ) • V) / (t + 1)) late (𝓝 (Q V)) := by
  refine (sub_zero (Q V) ▸ (tendsto_div (Q (-G))).const_sub _).squeeze (zero_add (Q V) ▸ (tendsto_div (Q G)).add_const _) (fun t => ?_) fun t => ?_ <;>
    have p := t.cast_add_one_pos (α := ℝ) <;> obtain ⟨s, le, ge⟩ := isPolytope_iff.1 q
  · obtain ⟨φ, m, k⟩ := ge V
    dsimp; grw [← k, ← le φ m, ← le φ m]; simp [field, add_comm]
  · obtain ⟨φ, m, k⟩ := ge (G + (t + 1 : ℝ) • V)
    dsimp; grw [← k, ← le φ m, ← le φ m]; simp [field]

end

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {D D' : P' → ℝ} {ε : ℝ}

def sign (b : Bool) : ℚ := bif b then 1 else -1

namespace Product
variable (f : Product ι X X')

@[simps!] def dir (n : ℕ) (e : ι × Bool) : Val (X'.E n) := .mk' (fun φ => sign e.2 * f.weight n e.1 φ) (by simp [mul_add])

def unit : AddChar (ι → ℚ) X'.self.Ring := ((Pi.constRingHom ..).comp (UltraPower.diag late).toRingHom).toMonoidHom.compAddChar f.x

theorem fixed_mem (Y : X'.Over) (w) : Transport.fixed Y (f.x w) ∈ Y.all.sec (∑ i, (w i : ℝ) • f.υ i) := by
  obtain ⟨φ, a, b⟩ := f.new 0 w
  simpa [f.scalar, f.val, a, b, sum_fn] using Twist.fixed_mem Y φ

theorem convex_unit (c : ℝ) (i) : IsConvex (c • f.υ i) := by
  classical
  obtain ⟨φ, a, b⟩ := f.new 0 (Pi.single i 1)
  exact Divisors.unit_mem (Submodule.smul_mem _ c (by simpa [f.val, a, b, Pi.single_apply, apply_ite] using X'.unit 0 φ))

variable [DecidableEq ι] [Nonempty P]

def ray (e : ι × Bool) (t : ℕ) : P' := f.pair (Classical.arbitrary P) (Pi.single e.1 (sign e.2 * (t + 1)))

def slope : (P' → ℝ) →ₗ[ℝ] ι × Bool → ℝ := .pi fun e => exists_limit.choose ∘ₗ .pi fun t : ℕ => (t + 1 : ℝ)⁻¹ • .proj (f.ray e t)

theorem slope_eq {e c} (h : Tendsto (fun t : ℕ => D (f.ray e t) / (t + 1)) late (𝓝 c)) : f.slope D e = c :=
  exists_limit.choose_spec (h.congr fun _ => div_eq_inv_mul ..)

theorem slope_near {Q} (q : IsPolytope Q) (l : ∀ p, |Q (X'.val n p) - D p| ≤ ε * X'.weak p) (e) :
    Tendsto (fun t : ℕ => D (f.ray e t) / (t + 1)) late (𝓝 (f.slope D e)) ∧ |Q (f.dir n e) - f.slope D e| ≤ ε := by
  have a : Tendsto (fun t : ℕ => Q (X'.val n (f.ray e t)) / (t + 1)) late (𝓝 (Q (f.dir n e))) :=
    (tendsto_polytope q (X'.val n (f.pair (Classical.arbitrary P) 0)) _).congr fun t => by congr 2; ext φ; simp [ray, f.val, Pi.single_apply]; ring
  have b := zero_add ε ▸ (tendsto_div (ε * X.weak (Classical.arbitrary P))).add_const ε
  have k (t : ℕ) : |(Q (X'.val n (f.ray e t)) - D (f.ray e t)) / (t + 1)| ≤ ε * X.weak (Classical.arbitrary P) / (t + 1) + ε := by
    have p := t.cast_add_one_pos (α := ℝ)
    have s : |(sign e.2 : ℝ)| = 1 := by cases e.2 <;> simp [sign]
    grw [abs_div, l]; simp [ray, f.weak, Pi.single_apply, apply_ite, s, abs_of_pos p, field]
  obtain ⟨c, -, h : Tendsto ..⟩ := (isCompact_Icc (a := -(ε + 1)) (b := ε + 1)).ultrafilter_le_nhds' (late.map _)
    ((b.eventually_le_const (lt_add_one ε)).mono fun t l => abs_le.1 ((k t).trans l))
  have t : Tendsto (fun t : ℕ => D (f.ray e t) / (t + 1)) late _ := (a.sub h).congr fun _ => by ring
  rw [f.slope_eq t, sub_sub_cancel]; exact ⟨t, le_of_tendsto_of_tendsto' h.abs b k⟩

theorem tendsto_dir {Q} (h : X'.Near D Q) (e) : Tendsto (fun n => Q n (f.dir n e)) late (𝓝 (f.slope D e)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (h.3 ε p).mono fun n l => (f.slope_near (h.2 n) l e).2

theorem slope_mono (a : IsConvex D) (b : IsConvex D') (l : D ≤ D') : f.slope D ≤ f.slope D' := fun e => by
  obtain ⟨⟨_, _, p, h⟩, _, _, q, k⟩ := And.intro (X'.dense a 1 one_pos) (X'.dense b 1 one_pos)
  exact le_of_tendsto_of_tendsto' (f.slope_near p h e).1 (f.slope_near q k e).1 fun _ => by grw [l _]

theorem slope_le {H : (Summit.convex P').Convex} {g : Deg H} (a : IsConvex D) (l : D ≤ g.1) : f.slope D ≤ f.slope g := by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex g).exists
  have := f.slope_mono (D := n • H.1 + D) (D' := n • H.1 + g.1) (Divisors.add_mem (nsmul_mem H.2 n) a) c (add_le_add le_rfl l)
  rwa [map_add, map_add, add_le_add_iff_left] at this

theorem le_slope (cv : IsConvex D) {p q} {c : ι × Bool → ℝ} (z : ∀ e, 0 ≤ c e) (a : f.fst q = f.fst p) (b : ∀ i, f.υ i q = f.υ i p + c (i, true) - c (i, false)) :
    D q ≤ D p + ∑ e, f.slope D e * c e := by
  obtain ⟨Q, h⟩ := X'.exists_near cv
  have lim p : Tendsto (fun n => Q n (X'.val n p)) late (𝓝 (D p)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z =>
    (h.3 _ (div_pos z (X'.weak_pos p))).mono fun n l => (l p).trans (div_mul_cancel₀ _ (X'.weak_pos p).ne').le
  refine le_of_tendsto_of_tendsto' (lim q) ((lim p).add (tendsto_finsetSum _ fun e _ => (f.tendsto_dir h e).mul_const _)) fun n => polytope_le (h.2 n) z fun φ => ?_
  simp only [f.val, a, b, Fintype.sum_prod_type, add_assoc, ← sum_add_distrib]
  congr! 2; simp [sign]; ring

abbrev lines : Lines ι X X' where
  fst := f.fst
  υ := f.υ
  zero := (f.pair · 0)
  hom := f.hom
  slope := f.slope
  unit := f.unit
  fst_zero := by simp
  υ_zero := by simp
  convex_unit := f.convex_unit
  convex_zero := f.convex
  slope_fst A := funext fun e => f.slope_eq (by simpa [ray] using tendsto_div _)
  slope_pole := fun (i, a) => funext fun (j, b) => f.slope_eq <| tendsto_const_nhds.congr fun t => by
    have p := t.cast_add_one_pos (α := ℝ)
    rw [eq_div_iff p.ne']
    obtain rfl | n := eq_or_ne j i <;> cases a <;> cases b <;> simp [pole, ray, sign, *] <;> linarith
  width {D} i c := by
    simpa [Fintype.sum_prod_type, sum_add_distrib] using f.le_slope c (p := f.ray (i, true) 0) (c := fun e => if e.1 = i then 1 else 0) (fun _ => by positivity) rfl (by simp)
  le_prod c p := by
    simpa using f.le_slope c (p := f.pair (f.fst p) 0) (q := p) (c := (pole f.υ · p)) (fun _ => le_sup_right) (by simp) (by simp [pole])
  prod_le c p := by
    simpa [Fintype.sum_prod_type, add_comm] using f.le_slope c (q := f.pair (f.fst p) 0) (p := p) (c := fun e => pole f.υ (e.1, !e.2) p) (fun _ => le_sup_right) (by simp)
      fun i => by simp [pole]; grind
  central w := Subring.mem_center_iff.2 fun s => funext fun n => (Apart.commute (.of_fixed fun g =>
    (map_smul (UltraPower.diag late) g _).symm.trans (congrArg _ (f.fixed g w)))).symm
  unit_mem := f.fixed_mem X'.self

end Product
end FormsAsCovers.Summit.Far.Line
