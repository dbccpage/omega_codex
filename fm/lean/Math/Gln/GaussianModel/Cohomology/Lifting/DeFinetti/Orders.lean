import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.IndependentOperators
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.SumOverOrders

noncomputable section
namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Laurent Filter Topology MulOpposite
open RamanujanBound.DeFinettiTheory (moved orders eventually_mem_orders)

section
variable (N : Type) [Ring N] [Norm N] [Neumann N] {ι : Type}

abbrev spaces : Lin where
  M := N
  IsSub {ι} X := ∃ A : Submodule N (ι → N), Module.Finite N A ∧ A.toAddSubgroup = X
  top := ⟨⊤, inferInstance, rfl⟩
  inf := by rintro ι _ _ _ ⟨A, _, rfl⟩ ⟨B, _, rfl⟩; exact ⟨A ⊓ B, inferInstance, rfl⟩
  map := by rintro ι κ _ _ f _ ⟨A, _, rfl⟩; exact ⟨A.map (f.linearMap N), inferInstance, rfl⟩
  comap := by rintro ι κ _ _ f _ ⟨A, _, rfl⟩; exact ⟨A.comap (f.linearMap N), inferInstance, rfl⟩

variable {N} in
def submodule (X : (spaces N).Sub ι) : Submodule N (ι → N) :=
  { X.group with smul_mem' := by obtain ⟨_, A, _, rfl⟩ := X; exact A.smul_mem' }

instance (X : (spaces N).Sub ι) : Module.Finite N (submodule X) := by
  obtain ⟨A, h, e⟩ := X.isSub; rwa [← Submodule.toAddSubgroup_injective (a₂ := submodule X) e]

instance : Ranked (spaces N) := .of (fun X => rdim N (submodule X)) ((realModuleDim_top (M := Unit → N)).trans (by simp))
  (fun f X => by
    rw [show submodule (X ⊓ Lin.Sub.ker f) = submodule X ⊓ (f.linearMap N).ker from SetLike.ext fun _ => .rfl,
      show submodule (X.map f) = (submodule X).map (f.linearMap N) from SetLike.ext fun _ => .rfl, realModuleDim_inf_ker_add_map])
  fun {_} _ X Y l => not_le.1 fun h => l.not_ge (eq_of_le_of_realDim_le (A := submodule X) (B := submodule Y) l.le h).ge

theorem exists_action_op : ∃ f : Nᵐᵒᵖ →+* Op (spaces N), ∀ x, ‖f x‖ = ‖x.unop‖ := by
  let f (x : Nᵐᵒᵖ) : Op (spaces N) := ⟨AddMonoidHom.mulRight x.unop, ⟨_, N ∙ (Sum.elim (fun _ => 1) fun _ => x.unop), inferInstance, rfl⟩, fun v w =>
    Submodule.mem_span_singleton.trans (Iff.trans (b := v () * x.unop = w ()) (by simp [funext_iff, Unique.forall_iff])
      ⟨fun h => funext fun _ => h, (congrFun · ())⟩)⟩
  refine ⟨.mk' ⟨⟨f, Op.ext (mul_one (M := N))⟩, fun _ _ => Op.ext fun a => (mul_assoc (G := N) a ..).symm⟩ fun _ _ => Op.ext fun a => mul_add (R := N) a .., fun x => ?_⟩
  have : submodule (f x).range = (Matrix.of fun (_ _ : Unit) => x.unop).vecMulLinear.range := by
    ext v; refine (Op.mem_range (L := spaces N)).trans (Iff.trans (b := ∃ a, a * x.unop = v ()) .rfl ?_)
    simp [exists_unit_fun, unit_fun_eq, Matrix.vecMul, dotProduct]
  refine (dite_eq_left (c := Finite Unit) inferInstance).trans ?_
  change rdim N (submodule (f x).range) = _
  rw [this]; exact mrank_unique _

theorem exists_action : ∃ (M : Lin) (_ : Ranked M) (f : N →+* Op M), ∀ x, ‖f x‖ = ‖x‖ :=
  let ⟨f, h⟩ := exists_action_op Nᵐᵒᵖ; ⟨_, inferInstance, f.comp (RingEquiv.opOp N).toRingHom, fun _ => h _⟩
end

section
variable {G : Type} [Group G] [DecidableEq G] (H : Subgroup G) (N : Type) [Ring N] {π σ : G}

def shift (σ : G) : Matrix H H N := .of fun a b => if a.1 * σ = b then 1 else 0

variable {H N}

theorem shift_one : shift H N 1 = 1 := by ext; simp [shift, Matrix.one_apply]

variable [Fintype H] (m : π ∈ H)

theorem shift_mul_apply (B : Matrix H H N) (a b) : (shift H N π * B) a b = B (a * ⟨π, m⟩) b :=
  (Fintype.sum_eq_single (a * ⟨π, m⟩) fun c n => by simp [shift, show a.1 * π ≠ c from fun e => n (Subtype.ext e.symm)]).trans (by simp [shift])

include m in
theorem shift_mul : shift H N π * shift H N σ = shift H N (π * σ) := by ext; rw [shift_mul_apply m]; simp [shift, mul_assoc]

include m in
theorem shift_diagonal (x : G → N) : shift H N π * .diagonal (fun a : H => x a) = .diagonal (fun a : H => x (a * π)) * shift H N π := by
  ext; rw [shift_mul_apply m]; simp [shift, Matrix.diagonal_apply, Subtype.ext_iff]
end

theorem exists_orders {J : Type} (l : Filter J) [l.NeBot] (N : J → Type) [∀ j, Ring (N j)] [∀ j, Norm (N j)] [∀ j, Neumann (N j)] :
    ∃ (M : Lin) (_ : Ranked M) (Ψ : (∀ a : Laurent.Sym × J, N a.2) →+* Op M) (τ : Laurent.Sym → Op M), IsMean (.curry ⊤ l) Ψ ∧ τ 1 = 1 ∧
      (∀ π σ, (moved π).Finite → (moved σ).Finite → τ π * τ σ = τ (π * σ)) ∧
      ∀ π x, (moved π).Finite → τ π * Ψ x = Ψ (fun a => x (a.1 * π, a.2)) * τ π := by
  classical
  obtain ⟨U, ev⟩ : ∃ U : Ultrafilter (Finset Site × J), ∀ {p : Finset Site × J → Prop}, (∀ᶠ I in atTop, ∀ᶠ j in l, p (I, j)) → ∀ᶠ j in U, p j :=
    ⟨(Ultrafilter.of atTop).bind fun I => (Ultrafilter.of l).map (I, ·), fun h => Ultrafilter.of_le atTop (h.mono fun _ h => Ultrafilter.of_le l h)⟩
  have all {p : Laurent.Sym × J → Prop} (h : ∀ᶠ a in .curry ⊤ l, p a) : ∀ᶠ j : Finset Site × J in U, ∀ π : orders j.1, p (π, j.2) :=
    ev (.of_forall fun I => eventually_all.2 fun π : orders I => eventually_curry_iff.1 h π.1)
  let A (j : Finset Site × J) := Matrix (orders j.1) (orders j.1) (N j.2)
  obtain ⟨M, _, ψ, eq, lim⟩ : ∃ (M : Lin) (_ : Ranked M) (ψ : (∀ j, A j) →+* Op M), (∀ {x y}, (∀ᶠ j in U, x j = y j) → ψ x = ψ y) ∧
      ∀ x, Tendsto (fun j => ‖x j‖) U (𝓝 ‖ψ x‖) :=
    let ⟨M, _, f, h⟩ := exists_action (Neumann.Ultra U A)
    ⟨M, ‹_›, f.comp (Neumann.Ultra.mk U), fun e => congrArg f (Neumann.Ultra.mk_congr U e), fun x => by
      rw [RingHom.comp_apply, h]; exact Neumann.Ultra.tendsto_norm U x⟩
  let D : (∀ a : Laurent.Sym × J, N a.2) →+* ∀ j, A j :=
    RingHom.pi fun j => (Matrix.diagonalRingHom ..).comp (RingHom.pi fun π => Pi.evalRingHom (fun a : Laurent.Sym × J => N a.2) (π.1, j.2))
  have d (x j) : D x j = Matrix.diagonal fun π : orders j.1 => x (π, j.2) := rfl
  refine ⟨M, ‹_›, ψ.comp D, fun σ => ψ fun j => shift (orders j.1) (N j.2) σ, ⟨fun h => eq ((all h).mono fun j h => ?_), fun {x y c} h => ?_⟩,
    (congrArg ψ (funext fun _ => shift_one)).trans ψ.map_one, fun π σ f _ => ?_, fun π x f => ?_⟩
  · exact congrArg Matrix.diagonal (funext h)
  · refine tendsto_nhds_unique_of_eventuallyEq (lim (D x)) ((lim (D y)).const_mul c) ((all h).mono fun j h => ?_)
    simp only [d]; rw [norm_matrix, norm_matrix]; simp only [mrank_diagonal, h, ← Finset.mul_sum, mul_div_assoc]
  · rw [← ψ.map_mul]
    exact eq (ev ((eventually_mem_orders f).mono fun I m => .of_forall fun j => shift_mul m))
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← ψ.map_mul, ← ψ.map_mul]
    refine eq (ev ((eventually_mem_orders f).mono fun I m => .of_forall fun j => ?_))
    rw [Pi.mul_apply, Pi.mul_apply, d, d]; exact shift_diagonal (N := N j) m fun g => x (g, j)

end GaussianCohomology.DeFinettiTheory
