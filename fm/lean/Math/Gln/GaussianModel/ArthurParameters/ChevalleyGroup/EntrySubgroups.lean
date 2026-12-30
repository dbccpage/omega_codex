import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.GroupScheme

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (α : C.Root) (ν : ι → ℤ)

structure Gauge (ι R : Type) [CommRing R] where
  toFun : (ι → ℤ) → AddSubgroup R
  mul {μ μ' c d} : c ∈ toFun μ → d ∈ toFun μ' → c * d ∈ toFun (μ + μ')

instance : CoeFun (Gauge ι R) fun _ => (ι → ℤ) → AddSubgroup R := ⟨Gauge.toFun⟩

variable {F F' : Gauge ι R} {X Y : Matrix n n R} {μ : ι → ℤ}

namespace Gauge
def Acts (F F' : Gauge ι R) : Prop := ∀ {μ μ' c d}, c ∈ F μ → d ∈ F' μ' → c * d ∈ F' (μ + μ')

def order (F : Gauge ι R) : Gauge ι R where
  toFun μ :=
    { carrier := {c | ∀ μ' d, d ∈ F μ' → c * d ∈ F (μ + μ')}
      zero_mem' := by simp
      add_mem' := by simp +contextual [add_mul, add_mem]
      neg_mem' := by simp }
  mul p q _ _ h := by rw [mul_assoc, add_assoc]; exact p _ _ (q _ _ h)

theorem one_mem_order : 1 ∈ F.order 0 := fun _ _ => by simp
theorem mem_order {c} (h : c ∈ F μ) : c ∈ F.order μ := fun _ _ => F.mul h
theorem order_acts : F.order.Acts F := fun h => h _ _

def only (p : (ι → ℤ) → Prop) (h : ∀ μ μ', p μ → p μ' → p (μ + μ')) : Gauge ι R where
  toFun μ := { carrier := {c | ¬p μ → c = 0}, zero_mem' := by simp, add_mem' := by simp +contextual, neg_mem' := by simp }
  mul {μ μ'} _ _ a b no := by
    by_cases k : p μ
    exacts [mul_eq_zero_of_right _ (b (mt (h _ _ k) no)), mul_eq_zero_of_left (a k) _]

@[simp] theorem mem_only {p h} {c : R} : c ∈ (only p h : Gauge ι R) μ ↔ ¬p μ → c = 0 := .rfl

theorem prod_mem {J : Type} (one : 1 ∈ F 0) {c : J → R} {μ : J → ι → ℤ} (h : ∀ j, c j ∈ F (μ j)) (s : Finset J) : ∏ j ∈ s, c j ∈ F (∑ j ∈ s, μ j) := by
  induction s using Finset.cons_induction <;> simp [F.mul, *]

theorem pow_mem {c} (h : c ∈ F μ) (k : ℕ) : c ^ (k + 1) ∈ F ((k + 1) • μ) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ, succ_nsmul]; exact F.mul ih h
end Gauge

def Fits (F : Gauge ι R) (X : Matrix n n R) : Prop := ∀ a b, X a b ∈ F (G.wt a - G.wt b)

theorem fits_diagonal {z : n → R} (h : ∀ a, z a ∈ F 0) : G.Fits F (diagonal z) := fun a b => by by_cases e : a = b <;> simp [e, h]
theorem fits_one (h : 1 ∈ F 0) : G.Fits F 1 := G.fits_diagonal fun _ => h

namespace Fits
variable {G}
theorem add (p : G.Fits F X) (q : G.Fits F Y) : G.Fits F (X + Y) := fun a b => add_mem (p a b) (q a b)
theorem sub (p : G.Fits F X) (q : G.Fits F Y) : G.Fits F (X - Y) := fun a b => sub_mem (p a b) (q a b)

theorem left (h : F.Acts F') (p : G.Fits F X) (q : G.Fits F' Y) : G.Fits F' (X * Y) := fun a b =>
  sum_mem fun c _ => by simpa using h (p a c) (q c b)

theorem right (h : F.Acts F') (p : G.Fits F X) (q : G.Fits F' Y) : G.Fits F' (Y * X) := fun a b =>
  sum_mem fun c _ => by simpa [mul_comm] using h (p c b) (q a c)

theorem mul (p : G.Fits F X) (q : G.Fits F Y) : G.Fits F (X * Y) := p.left F.mul q

theorem order (h : F.Acts F') (p : G.Fits F (X - 1)) : G.Fits F'.order X := by
  simpa using add (F := F'.order) (X := X - 1) (fun a b _ _ => h (p a b)) (G.fits_one Gauge.one_mem_order)

theorem adjugate (one : 1 ∈ F 0) (p : G.Fits F X) : G.Fits F X.adjugate := fun a b => by
  rw [adjugate_apply, det_apply]
  refine sum_mem fun σ _ => zsmul_mem ?_ _
  have (i j : _) : X.updateRow b (Pi.single a 1) i j ∈ F ((G.wt i + if i = b then G.wt a - G.wt b else 0) - G.wt j) := by
    by_cases e : i = b <;> by_cases f : j = a <;> simp [e, f, one, p _ _]
  convert F.prod_mem one (fun j => this (σ j) j) .univ using 2
  rw [Finset.sum_sub_distrib, σ.sum_comp _ (fun i => G.wt i + if i = b then G.wt a - G.wt b else 0) (by simp)]
  simp [Finset.sum_add_distrib]

theorem det (p : G.Fits F (X - 1)) : X.det - 1 ∈ F 0 := by
  rw [← det_one (n := n), det_apply, det_apply, ← Finset.sum_sub_distrib]
  refine sum_mem fun σ _ => ?_
  have (s : Finset n) : ∏ i ∈ s, X (σ i) i - ∏ i ∈ s, (1 : Matrix n n R) (σ i) i ∈ F (∑ i ∈ s, (G.wt (σ i) - G.wt i)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      have := F.order.prod_mem Gauge.one_mem_order (fun i => G.fits_one Gauge.one_mem_order (σ i) i) s _ _ (p (σ i) i)
      rw [add_comm] at this
      rw [Finset.sum_cons]
      convert add_mem (p.order F.mul (σ i) i _ _ ih) this using 1
      simp only [Finset.prod_cons, Matrix.sub_apply]; ring
  rw [← smul_sub]
  exact zsmul_mem (by simpa [Equiv.sum_comp σ G.wt] using this .univ) _

theorem inv {g : GL n R} (p : G.Fits F (g.1 - 1)) (h : Ring.inverse g.1.det ∈ F.order 0) : G.Fits F (g⁻¹.1 - 1) := by
  have : G.Fits F.order g⁻¹.1 := fun a b => by
    simpa [Matrix.inv_def] using F.order.mul h ((p.order F.mul).adjugate Gauge.one_mem_order a b)
  have := this.left Gauge.order_acts p
  rw [mul_sub, Units.inv_mul, mul_one] at this
  exact fun a b => sub_mem_comm_iff.1 (this a b)
end Fits

def group (F : Gauge ι R) : Subgroup (GL n R) where
  carrier := {g | g ∈ G.scheme R ∧ G.Fits F (g.1 - 1)}
  one_mem' := by simp [Fits]
  mul_mem' p q := ⟨mul_mem p.1 q.1, by convert ((p.2.mul q.2).add p.2).add q.2 using 1; rw [Units.val_mul]; noncomm_ring⟩
  inv_mem' p := ⟨inv_mem p.1, p.2.inv (by simp [G.det_eq_one p.1, Gauge.one_mem_order])⟩

theorem mem_group (one : 1 ∈ F 0) {g} : g ∈ G.group F ↔ g ∈ G.scheme R ∧ G.Fits F g :=
  and_congr_right' ⟨fun h => by simpa using h.add (G.fits_one one), (·.sub (G.fits_one one))⟩

theorem group_mono (h : ∀ μ, F μ ≤ F' μ) : G.group F ≤ G.group F' := fun _ p => ⟨p.1, fun a b => h _ (p.2 a b)⟩

theorem map_mem_group (f : R →+* S) {F' : Gauge ι S} (h : ∀ μ, ∀ c ∈ F μ, f c ∈ F' μ) {g} (m : g ∈ G.group F) :
    GeneralLinearGroup.map f g ∈ G.group F' := ⟨G.map_mem_scheme f m.1, fun a b => by simpa [one_apply] using h _ _ (m.2 a b)⟩

theorem conj_mem_group (h : F.Acts F') {g u} (p : g ∈ G.group F) (q : u ∈ G.group F') : g * u * g⁻¹ ∈ G.group F' := by
  refine ⟨mul_mem (mul_mem p.1 q.1) (inv_mem p.1), ?_⟩
  have := ((inv_mem p).2.order h).right Gauge.order_acts ((p.2.order h).left Gauge.order_acts q.2)
  rwa [mul_sub, sub_mul, mul_one, Units.mul_inv] at this

theorem torus_mem_group {z} (h : ∀ a, (char (G.wt a) z).1 - 1 ∈ F 0) : G.torus z ∈ G.group F :=
  ⟨G.points_le_scheme (G.torus_mem z), by rw [coe_torus, ← diagonal_one, diagonal_sub]; exact G.fits_diagonal h⟩

def coord : Matrix n n R →ₗ[R] R := traceLinearMap n R R ∘ₗ LinearMap.mulRight R (intMap R (G.isTriple α).trace_e.choose) ∘ₗ G.part α.wt

theorem coord_apply : G.coord α X = trace (G.part α.wt X * intMap R (G.isTriple α).trace_e.choose) := rfl

theorem coord_E (β) : G.coord α (intMap R (G.E β)) = if β = α then 1 else 0 := by
  rw [coord_apply, G.part_eq (X := intMap R _) ((G.homog_E β).map (Int.castRingHom R))]
  by_cases e : β = α
  · simpa [e, trace, mul_apply, E] using congr((($((G.isTriple α).trace_e.choose_spec) : ℤ) : R))
  · simp [e, Root.wt_injective.ne e]

theorem coord_mem {H : AddSubgroup R} (h : ∀ a b, G.wt a - G.wt b = α.wt → X a b ∈ H) : G.coord α X ∈ H :=
  sum_mem fun a _ => sum_mem fun b _ => by
    change (if G.wt a - G.wt b = α.wt then X a b else 0) * ((_ : ℤ) : R) ∈ H
    rw [← zsmul_eq_mul']
    exact zsmul_mem (by split_ifs with e; exacts [h a b e, zero_mem H]) _

theorem coord_eq_zero (h : ∀ a b, G.wt a - G.wt b = α.wt → X a b = 0) : G.coord α X = 0 := G.coord_mem α (H := ⊥) h
theorem Fits.coord {G : Chevalley C n} (h : G.Fits F X) (α) : G.coord α X ∈ F α.wt := G.coord_mem α fun a b e => e ▸ h a b
theorem map_coord (f : R →+* S) : f (G.coord α X) = G.coord α (X.map f) := by simp [coord_apply, trace, mul_apply, part_apply, apply_ite f]

theorem x_sub_one (c : R) : (G.x α c).1 - 1 =
    c • intMap R (G.E α) + ∑ k ∈ Finset.range (Fintype.card n), c ^ (k + 2) • intMap R (dpow (G.E α) (k + 2)) := by
  rw [coe_x, exp_def, Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ 2)), Finset.sum_range_succ', Finset.sum_range_succ']
  · simp [add_comm]; ring_nf
  · intro k _ h
    ext; simp [dpow, pow_eq_zero_of_le (show Fintype.card n ≤ k by simpa using h) (G.divided_E α).pow_card]

theorem x_mem_group {F : Gauge ι R} {c} : G.x α c ∈ G.group F ↔ c ∈ F α.wt := by
  refine ⟨fun h => ?_, fun h => ⟨G.sl_mem _ _, fun a b => ?_⟩⟩
  · have (k : ℕ) : G.coord α (intMap R (dpow (G.E α) (k + 2))) = 0 := G.coord_eq_zero α fun a b e => by
      rw [intMap_apply, ((G.homog_E α).dpow _).eq_zero, Int.cast_zero]
      intro f
      have := congr($(e.symm.trans f) ⬝ᵥ α.co)
      rw [smul_dotProduct, Root.wt_co, nsmul_eq_mul] at this; omega
    simpa [x_sub_one, coord_E, this] using h.2.coord α
  · have (k : _) : c ^ (k + 1) * dpow (G.E α) (k + 1) a b ∈ F (G.wt a - G.wt b) := by
      by_cases e : dpow (G.E α) (k + 1) a b = 0
      · simp [e]
      · rw [(G.homog_E α).dpow _ a b e, ← zsmul_eq_mul']; exact zsmul_mem (F.pow_mem h k) _
    rw [x_sub_one, Matrix.add_apply, Matrix.sum_apply]
    exact add_mem (by simpa using this 0) (sum_mem fun k _ => this _)

theorem sl_mem_group (one : 1 ∈ F 0) {m : SL(2, R)} (d : ∀ i, m i i ∈ F 0) (b : m 0 1 ∈ F α.wt) (c : m 1 0 ∈ F (-α).wt) : G.sl α m ∈ G.group F := by
  have p := ((G.mem_group one).1 ((G.x_mem_group α).2 b)).2
  have q := ((G.mem_group one).1 ((G.x_mem_group _).2 c)).2
  rw [coe_x] at p q
  rw [E_neg] at q
  have pow (i) (k : ℕ) : m i i ^ k ∈ F 0 := by simpa using F.prod_mem one (fun _ : Fin k => d i) .univ
  refine (G.mem_group one).2 ⟨G.sl_mem α m, fun a b => ?_⟩
  rw [sl, Triple.coe_sl, Triple.mat, of_apply, ← zero_add (G.wt a - _)]
  split_ifs
  exacts [F.mul (pow _ _) (q.mul p a b), F.mul (pow _ _) (p.mul q a b)]

variable (R)
def P : Subgroup (GL n R) := G.group (.only (0 ≤ · ⬝ᵥ ν) fun _ _ => by simp only [add_dotProduct]; omega)
def U : Subgroup (GL n R) := G.group (.only (0 < · ⬝ᵥ ν) fun _ _ => by simp only [add_dotProduct]; omega)
variable {R}

theorem x_mem_U (h : 0 < α.wt ⬝ᵥ ν) (c) : G.x α c ∈ G.U R ν := (G.x_mem_group α).2 (absurd h)
theorem x_mem_P (h : 0 ≤ α.wt ⬝ᵥ ν) (c) : G.x α c ∈ G.P R ν := (G.x_mem_group α).2 (absurd h)
theorem sl_mem_P (h : α.wt ⬝ᵥ ν = 0) (m) : G.sl α m ∈ G.P R ν := by apply G.sl_mem_group <;> simp [h]
theorem torus_mem_P (z) : G.torus z ∈ G.P R ν := G.torus_mem_group (by simp)
theorem U_le_P : G.U R ν ≤ G.P R ν := G.group_mono fun _ _ h no => h (mt le_of_lt no)
theorem map_mem_U (f : R →+* S) {g} (h : g ∈ G.U R ν) : GeneralLinearGroup.map f g ∈ G.U S ν := G.map_mem_group f (by simp +contextual) h
theorem map_mem_P (f : R →+* S) {g} (h : g ∈ G.P R ν) : GeneralLinearGroup.map f g ∈ G.P S ν := G.map_mem_group f (by simp +contextual) h

theorem conj_mem_U {p u} (hp : p ∈ G.P R ν) (hu : u ∈ G.U R ν) : p * u * p⁻¹ ∈ G.U R ν :=
  G.conj_mem_group (by intro μ μ' c d; simp only [Gauge.mem_only, add_dotProduct]; grind) hp hu

end ArthurParameters.Chevalley
