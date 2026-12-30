import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LinesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Defect
noncomputable section
namespace ArtinSoluble.L.Purity₂.StableLifts
open PreBlocks
set_option linter.unusedSectionVars false
variable {k Γ ι E : Type} [Field k] [CharZero k] [Group Γ] [AddCommGroup E] [Module k E] {B : Blocks k Γ} {N M L : Subgroup Γ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {f : B.Pt → k} {T : Set B.S} {x y e W : B.Pt} {φ ψ : B.X → k} {G : B.Mat} {s s' : B.S}

section
variable {U : Submodule k E} {u v q : E → k} {z w d : E}

def Pol (U : Submodule k E) (u : E → k) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ α β : k → k, (fun t => u (a + α t • b + β t • c)) ∈ Algebra.adjoin k {α, β}
theorem Pol.const (c : k) : Pol U fun _ => c := fun _ _ _ _ _ _ _ _ => Subalgebra.algebraMap_mem _ c
theorem Pol.mul (h : Pol U u) (h' : Pol U v) : Pol U fun z => u z * v z := fun a i b j c l α β => mul_mem (h a i b j c l α β) (h' a i b j c l α β)
theorem Pol.sub (h : Pol U u) (h' : Pol U v) : Pol U fun z => u z - v z := fun a i b j c l α β => sub_mem (h a i b j c l α β) (h' a i b j c l α β)
theorem Pol.mono {V} (h : Pol U u) (le : V ≤ U) : Pol V u := fun a i b j c l => h a (le i) b (le j) c (le l)
theorem Pol.comp {E' : Type} [AddCommGroup E'] [Module k E'] {V : Submodule k E'} (h : Pol U u) (m : z ∈ U) (p : E' →ₗ[k] E) (le : ∀ a ∈ V, p a ∈ U) :
    Pol V fun a => u (z + p a) := fun a i b j c l => by simpa [add_assoc] using h _ (add_mem m (le a i)) _ (le b j) _ (le c l)
theorem Pol.shift (h : Pol U u) (m : z ∈ U) : Pol U fun a => u (a + z) := by simpa [add_comm] using h.comp m .id (V := U) fun _ => id
theorem Pol.mem (h : Pol U u) (a : z ∈ U) (b : w ∈ U) (c : d ∈ U) {A : Subalgebra k (k → k)} {α β} (i : α ∈ A) (j : β ∈ A) : (fun t => u (z + α t • w + β t • d)) ∈ A :=
  Algebra.adjoin_le (Set.pair_subset i j) (h z a w b d c α β)
theorem Pol.line (h : Pol U u) (a : z ∈ U) (b : w ∈ U) : ∃ P : Polynomial k, ∀ t, u (z + t • w) = P.eval t :=
  (h.mem a b b (A := (Pi.algHom k _ fun t : k => Polynomial.aeval (R := k) t).range) ⟨.X, rfl⟩ (zero_mem _)).imp fun _ e t => by simpa using (congrFun e t).symm
theorem Pol.polyOn (h : Pol U u) : PolyOn U 0 u := fun _ a _ b => by simpa using h.line a b
theorem Pol.cancel (h : Pol U u) (h' : Pol U v) (m : z ∈ U) (n : u z ≠ 0) (e : ∀ a ∈ U, u a * v a = 0) : ∀ a ∈ U, v a = 0 := by
  simpa using h.polyOn.cancel h'.polyOn ⟨z, m, by simpa⟩ (by simpa using e)

theorem project (hu : Pol U u) (hv : Pol U v) (hq : Pol U q) (hw : w ∈ U) (hd : d ∈ U) (u0 : u w = 0) (u1 : u (w + d) ≠ 0) (v0 : v w ≠ 0) (hz : z ∈ U) (q0 : q z ≠ 0) :
    ∃ z ∈ U, ∃ τ : k, u z + τ * (u (z + d) - u z) = 0 ∧ v (z + τ • d) ≠ 0 ∧ q z ≠ 0 := by
  have m := sub_mem hz hw
  obtain ⟨P, eP⟩ := hu.line hw m
  obtain ⟨Q, eQ⟩ := ((hu.shift hd).sub hu).line hw m
  obtain ⟨R, eR⟩ := hq.line hw m
  let A : Subalgebra k (k → k) := {
    carrier := {a | ∃ (n : ℕ) (S : Polynomial k), ∀ t, Q.eval t ≠ 0 → S.eval t = a t * Q.eval t ^ n}
    add_mem' := fun ⟨n, S, a⟩ ⟨m, T, b⟩ => ⟨n + m, S * Q ^ m + T * Q ^ n, fun t h => by simp [a t h, b t h]; ring⟩
    mul_mem' := fun ⟨n, S, a⟩ ⟨m, T, b⟩ => ⟨n + m, S * T, fun t h => by simp [a t h, b t h]; ring⟩
    algebraMap_mem' := fun c => ⟨0, .C c, by simp⟩ }
  obtain ⟨n, S, eS⟩ := hv.mem hw m hd (A := A) (α := fun t => t) (β := fun t => -P.eval t / Q.eval t) ⟨0, .X, by simp⟩ ⟨1, -P, fun t h => by simp [h]⟩
  have Q0 : Q.eval 0 ≠ 0 := by simpa [← eQ, u0] using u1
  have nz : ∀ (P : Polynomial k) t, P.eval t ≠ 0 → P ≠ 0 := fun P t h e => h (by simp [e])
  obtain ⟨t, h⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero _)
    (mul_ne_zero (nz Q 0 Q0) (mul_ne_zero (nz S 0 (by simp [eS 0 Q0, Q0, ← eP, u0, v0])) (nz R 1 (by simpa [← eR] using q0)))))
  simp only [Polynomial.eval_mul, mul_eq_zero, not_or] at h
  rw [eS t h.1, ← eR] at h
  exact ⟨_, add_mem hw (U.smul_mem t m), -P.eval t / Q.eval t, by rw [eQ, eP]; simp [h.1], left_ne_zero_of_mul h.2.1, h.2.2⟩
end

theorem pol {χ} (h : B.IsForm L χ f) : Pol (pts B L) f := fun a i b j c l α β => by
  simpa [add_assoc] using h.mem_subalgebra (Algebra.adjoin k {α, β}) i (y := (cond · b c)) (Bool.rec l j) (a := (cond · α β))
    (fun i => Algebra.subset_adjoin (by cases i <;> simp)) .univ

theorem form (t : B.Tower N ⊤ 1 F) (le : N ≤ M) (r : Reach ⊤ M) : B.IsForm M 1 (F M 1) := by simpa using t.isForm M 1 le r .one

theorem reach (t : B.Tower N ⊤ 1 F) (le : N ≤ M) : Reach M N := by
  have : ∀ {N}, Reach ⊤ N → Reach M (N ⊓ M) := fun h => by
    induction h with
    | refl => rw [top_inf_eq]; exact .refl
    | tail _ a ih => exact ih.tail ⟨inf_le_inf_right _ a.1, le_inf ((Subgroup.commutator_mono inf_le_left inf_le_left).trans a.2) ((Subgroup.commutator_le_self _).trans inf_le_right)⟩
  simpa [le] using this t.reach

theorem divides [IsAlgClosed k] (t : B.Tower N ⊤ 1 F) (r : Reach ⊤ L) (r' : Reach L M) (le : N ≤ M) : ∃ Ψ, Pol (pts B L) Ψ ∧ ∀ x, Inv L x → F M 1 x = F L 1 x * Ψ x := by
  classical
  induction r' with
  | refl => exact ⟨_, .const 1, by simp⟩
  | @tail A M r' a ih =>
    obtain ⟨Ψ, p, e⟩ := ih (le.trans a.1)
    have := (form t le ((r.trans r').tail a)).finite
    obtain ⟨ι, _, θ, li, out, all⟩ := WreathDefect.exists_lists a.1 a.2 (1 : Γ → kˣ)
    obtain ⟨i, hi⟩ := all 1 .one
    have one : θ i = 1 := funext fun g => (em _).elim (hi g) (out i g)
    obtain ⟨c, ar⟩ := t.artin A M 1 le (r.trans r') .one ι θ li
    refine ⟨_, p.mul (Finset.prod_induction (s := {i}ᶜ) (fun j => F A (θ j)) (Pol (pts B L)) (fun _ _ => .mul) (.const 1) fun j _ =>
      (pol (t.isForm A _ (le.trans a.1) (r.trans r') ⟨(li.char j).1, fun g m => (li.char j).2 g (le m)⟩)).mono fun _ h => Inv.mono h (Reach.le r')) |>.mul
        (.const c), fun x hx => (ar x (hx.mono (Reach.le r'))).trans ?_⟩
    simp only [Fintype.prod_eq_mul_prod_compl i, one_mul, one, e x hx, Finset.prod_apply]; ring

def cut (T : Set B.S) : (B.X → E) →ₗ[k] B.X → E := DistribSMul.toLinearMap k _ (T.indicator (1 : B.S → k) ∘ B.slot)
variable {u : B.X → E}
@[simp] theorem cut_in {r} (h : B.slot r ∈ T) : cut T u r = u r := by simp [cut, h]
@[simp] theorem cut_out (r) (h : B.slot r ∉ T) : cut T u r = 0 := by simp [cut, h]
theorem cut_eq (h : B.VanishesOutsideSlots T u) : cut T u = u := funext fun r => (em _).elim cut_in fun n => (cut_out r n).trans (h r n).symm
theorem cut_inv (h : Inv L u) (st : ∀ l ∈ L, ∀ s, l • s ∈ T ↔ s ∈ T) : Inv L (cut T u) := fun l m r => by
  by_cases i : B.slot r ∈ T <;> simp [i, B.slot_smul, st l m, h l m]
theorem eig_one : Eig L (1 : Γ → kˣ) u ↔ Inv L u := by simp [Eig, Inv]
theorem row_inv (h : B.IsRow L 1 s φ) : Inv L φ := eig_one.1 h.eig
theorem col_inv (h : B.IsCol L 1 s e) : Inv L e := eig_one.1 h.eig
theorem cut_row (h : Inv L φ) (s) : B.IsRow L 1 s (cut (orb L s) φ) := ⟨eig_one.2 (cut_inv h fun _ m _ => smul_mem_orb m), cut_out⟩
theorem cut_col (m : e ∈ B.cols) (h : Inv L e) (s) : B.IsCol L 1 s (cut (orb L s) e) := ⟨B.cols_mul _ _ m, eig_one.2 (cut_inv h fun _ m _ => smul_mem_orb m), cut_out⟩
theorem cut_mul : cut T φ • cut T e = cut T (φ • e) := funext fun r => by by_cases i : B.slot r ∈ T <;> simp [i]
theorem cut_cut {S} (h : S ⊆ T) : cut S (cut T u) = cut S u := funext fun r => by by_cases i : B.slot r ∈ S; exacts [by simp [i, h i], by simp [i]]
theorem cut_compl : cut T u + cut Tᶜ u = u := funext fun r => by by_cases i : B.slot r ∈ T <;> simp [i]
theorem cut_sum (N : Subgroup Γ) [N.FiniteIndex] (h : B.VanishesOutsideSlots T u) : ∃ (n : ℕ) (v : Fin n → B.S), (∀ a, v a ∈ T) ∧ (∀ s ∈ T, n ≠ 0) ∧ ∑ a, cut (orb N (v a)) u = u := by
  obtain ⟨n, v, m, inj, surj⟩ := B.exists_slot_reps N T
  refine ⟨n, v, m, fun s i => (surj s i).elim fun a _ => a.pos.ne', funext fun r => ?_⟩
  by_cases i : B.slot r ∈ T
  · obtain ⟨a, o⟩ := surj _ i
    rw [Finset.sum_apply, Fintype.sum_eq_single a fun b n => cut_out (T := orb N (v b)) (u := u) r fun o' => n (inj _ _ (orb_subset o (orb_symm o'))), cut_in o]
  · simp [cut, h r i]
theorem orb_smul (ga : Galois N ⊤) (g : Γ) : g • s' ∈ orb N (g • s) ↔ s' ∈ orb N s :=
  ⟨fun ⟨l, m, e⟩ => ⟨_, ga.2 g⁻¹ trivial l m, by simp [mul_smul, e]⟩, fun ⟨l, m, e⟩ => ⟨_, ga.2 g trivial l m, by simp [mul_smul, e]⟩⟩
theorem cut_tr (ga : Galois N ⊤) (g : Γ) : cut (orb N (g • s)) (tr g u) = tr g (cut (orb N s) u) := funext <| (MulAction.surjective g).forall.2 fun r => by
  by_cases i : B.slot r ∈ orb N s <;> simp [tr, i, B.slot_smul, orb_smul ga]

def Sat (T : Set B.S) : Prop := ∀ (g : Γ) s, g • s ∈ T ↔ s ∈ T
theorem Sat.orb (h : Sat T) (m : s ∈ T) : orb L s ⊆ T := fun _ ⟨l, _, e⟩ => e ▸ (h l s).2 m
theorem Sat.on (h : Sat T) (m : y ∈ B.dirs L 1 T) : B.VanishesOutsideSlots T y :=
  dirs_induction_row_smul_col (P := B.VanishesOutsideSlots T) m (fun _ _ => rfl) (fun _ _ _ _ => VanishesOutsideSlots.add) fun _ m φ _ _ b => (b.on.smul_left φ).mono (h.orb m)
theorem orb_top (g : Γ) : orb (⊤ : Subgroup Γ) (g • s) = orb (⊤ : Subgroup Γ) s := orb_eq ⟨g, trivial, rfl⟩
theorem sat (c : ∀ s ∈ T, ∀ s', B.Coupled ⊤ f s s' ↔ s' ∈ T) : Sat T := fun g s => by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t, m⟩
  exacts [.rfl, by simp only [← c t m, Coupled, orb_top]]

theorem freeze (h : B.IsForm ⊤ 1 f) (c : ∀ s ∈ T, ∀ s', B.Coupled ⊤ f s s' ↔ s' ∈ T) (hx : x ∈ pts B ⊤) (ne : f x ≠ 0) (hy : y ∈ pts B ⊤) :
    ∃ a, ∀ d ∈ B.dirs ⊤ 1 T, f (y + d) = a * f (x + cut T (y - x) + d) := ⟨f (x + cut Tᶜ (y - x)) / f x, fun d m => by
  have := h.mix_eq_zero (T := T) (T' := Tᶜ) (fun s i s' n => mt (c s i s').1 n) hx ((cut_inv (sub_mem hy hx) fun l _ => sat c l).add (dirs_le_pts m))
    (cut_inv (T := Tᶜ) (sub_mem hy hx) fun l _ s => (sat c l s).not) (VanishesOutsideSlots.add cut_out ((sat c).on m)) cut_out
  rw [mix, ← add_assoc x, add_right_comm _ d, add_assoc x _ (cut _ _), cut_compl, add_sub_cancel] at this
  field_simp; linear_combination this⟩

theorem linear_term (h : B.IsForm L 1 f) {s : ι → B.S} {φ : ι → B.X → k} {e : ι → B.Pt} (ok : ∀ i, B.IsRow L 1 (s i) (φ i) ∧ B.IsCol L 1 (s i) (e i)) (S : Finset ι) (hx : Inv L x) :
    ∃ P : Polynomial k, P.eval 0 = ∑ i ∈ S, (f (x + φ i • e i) - f x) ∧ ∀ t, f (x + t • ∑ i ∈ S, φ i • e i) = f x + t * P.eval t := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i S n ih =>
    obtain ⟨P, P0, eP⟩ := ih
    have m := fun i => (ok i).1.inv_smul (ok i).2
    have ms := Inv.sum (S := S) fun i _ => m i
    obtain ⟨Q, eQ⟩ := (((pol h).shift (m i)).sub (pol h)).line hx ms
    refine ⟨Q + P, by rw [Finset.sum_insert n, Polynomial.eval_add, P0, ← eQ]; simp, fun t => ?_⟩
    rw [Finset.sum_insert n, smul_add, ← add_assoc, add_right_comm, h.affine _ _ _ _ (hx.add (ms.smul t)) (ok i).1 (ok i).2, eQ, eP, Polynomial.eval_add]; ring

theorem coeff_one {P Q : Polynomial k} (h : ∀ t, P.eval t = t * Q.eval t) : P.coeff 1 = Q.eval 0 := by
  rw [show P = .X * Q from Polynomial.funext (by simpa using h), Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]

theorem deriv_iff (t : B.Tower N ⊤ 1 F) (le : N ≤ M) (h : B.IsForm M 1 f) {Ψ} (p : Pol (pts B M) Ψ) (eq : ∀ x, Inv M x → F N 1 x = f x * Ψ x) (hW : Inv M W) (z : f W = 0)
    (a : B.IsRow M 1 s φ) (b : B.IsCol M 1 s e) : F N 1 (W + cut (orb N s) (φ • e)) ≠ 0 ↔ f (W + φ • e) ≠ 0 ∧ Ψ W ≠ 0 := by
  have := (WreathDefect.top t).finite
  have m := a.inv_smul b
  obtain ⟨n, v, hv, n0, sum⟩ := cut_sum N (b.on.smul_left φ)
  obtain ⟨P, P0, eP⟩ := linear_term (WreathDefect.top t) (fun i => ⟨cut_row ((row_inv a).mono le) (v i), cut_col b.mem ((col_inv b).mono le) (v i)⟩) .univ (hW.mono le)
  obtain ⟨Q, eQ⟩ := p.line hW m
  have same : ∀ i, F N 1 (W + cut (orb N (v i)) (φ • e)) = F N 1 (W + cut (orb N s) (φ • e)) := fun i => by
    obtain ⟨g, i, k⟩ := hv i
    rw [← t.conj N 1 le_rfl t.reach .one g trivial (fun l m => ⟨t.galois.2 g trivial l m, rfl⟩) _ ((hW.mono le).add (cut_inv (T := orb N s) (m.mono le) fun _ m _ => smul_mem_orb m))]
    change _ = F N 1 (tr g W + tr g (cut (orb N s) (φ • e)))
    rw [← cut_tr t.galois, k, hW.tr_eq i, m.tr_eq i]
  simp only [cut_mul, sum, same, eq W hW, z, zero_mul, zero_add, sub_zero] at P0 eP
  have := (coeff_one (P := .X * P) (Q := P) (by simp)).symm.trans (coeff_one (Q := .C (f (W + φ • e)) * Q) fun t => by
    simp [← eP, eq _ (hW.add (m.smul t)), h.affine _ _ _ _ hW a b, z, eQ, mul_assoc])
  simpa [P0, ← eQ, n0 s mem_orb_self] using congrArg (· ≠ 0) this

variable (N F T W) in
structure Good : Prop where
  inv : Inv (⊤ : Subgroup Γ) W
  zero : F ⊤ 1 W = 0
  nonempty : T.Nonempty
  cofactor : ∃ Ψ, Pol (pts B ⊤) Ψ ∧ (∀ x, Inv (⊤ : Subgroup Γ) x → F N 1 x = F ⊤ 1 x * Ψ x) ∧ Ψ W ≠ 0
  existsRowColNeZero : ∀ s ∈ T, ∃ e φ, B.IsRow ⊤ 1 s φ ∧ B.IsCol ⊤ 1 s e ∧ F ⊤ 1 (W + φ • e) ≠ 0

variable [IsAlgClosed k]

theorem Good.at (g : Good N F T W) (t : B.Tower N ⊤ 1 F) (le : N ≤ M) (r : Reach ⊤ M) (a : B.IsRow ⊤ 1 s φ) (b : B.IsCol ⊤ 1 s e) (ne : F ⊤ 1 (W + φ • e) ≠ 0) :
    F M 1 W = 0 ∧ F M 1 (W + cut (orb M s) (φ • e)) ≠ 0 ∧ ∃ Ψ, Pol (pts B M) Ψ ∧ (∀ x, Inv M x → F N 1 x = F M 1 x * Ψ x) ∧ Ψ W ≠ 0 := by
  obtain ⟨Ψ₀, p₀, e₀, n⟩ := g.cofactor
  obtain ⟨Ψ, p, eq⟩ := divides t r (reach t le) le_rfl
  have z : F M 1 W = 0 := (divides t .refl r le).elim fun _ h => by rw [h.2 W g.inv, g.zero, zero_mul]
  have := deriv_iff t le (form t le r) p eq (g.inv.mono le_top) z (cut_row ((row_inv a).mono le_top) s) (cut_col b.mem ((col_inv b).mono le_top) s)
  rw [cut_mul, cut_cut (orb_mono le), deriv_iff t le_top (form t le_top .refl) p₀ e₀ g.inv g.zero a b] at this
  exact ⟨z, (this.1 ⟨ne, n⟩).1, Ψ, p, eq, (this.1 ⟨ne, n⟩).2⟩

theorem exists_good (t : B.Tower N ⊤ 1 F) (c : ∀ s ∈ T, ∀ s', B.Coupled ⊤ (F ⊤ 1) s s' ↔ s' ∈ T) (z : B.SimpleZero T (F ⊤ 1) (F N 1) x) : ∃ d, B.VanishesOutsideSlots T d ∧ Good N F T (x + d) := by
  obtain ⟨hx, z, y, P, hy, on, P1, eP⟩ := z
  obtain ⟨Ψ, p, eq⟩ := divides t .refl t.reach le_rfl
  have h := form t le_top .refl
  obtain ⟨Ψ0, s₀, φ₀, e₀, ⟨m₀, a₀, b₀⟩, ne⟩ : Ψ x ≠ 0 ∧ ∃ s φ e, (s ∈ T ∧ B.IsRow ⊤ 1 s φ ∧ B.IsCol ⊤ 1 s e) ∧ F ⊤ 1 (x + φ • e) ≠ 0 := by
    obtain ⟨d, m, nl⟩ := exists_mem_dirs_sub_mem_null .one hy on
    obtain ⟨n, s, φ, e, ok, ed⟩ := exists_sum_row_smul_col_of_mem_dirs m
    obtain ⟨Q, Q0, eQ⟩ := linear_term h (fun i => (ok i).2) .univ hx
    obtain ⟨R, eR⟩ := p.line hx hy
    rw [coeff_one (P := P) (Q := Q * R) fun t => by
      rw [← eP, eq _ (hx.add (hy.smul t)), h.null _ _ (hx.add (hy.smul t)) (hx.add (Inv.smul (dirs_le_pts m) t))
        fun r => by simpa [smul_sub] using Submodule.smul_mem _ t (nl r), ← ed, eQ]
      simp [z, eR, mul_assoc], Polynomial.eval_mul, mul_ne_zero_iff, Q0, ← eR] at P1
    obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero P1.1
    exact ⟨by simpa using P1.2, _, _, _, ok i, by simpa [z] using n⟩
  have hu := a₀.inv_smul b₀
  have du := a₀.smul_mem_directions_of_mem b₀ m₀
  have af := fun x hx => h.affine x _ _ _ hx a₀ b₀
  have key : ∀ s ∈ T, ∃ φ e, B.IsRow ⊤ 1 s φ ∧ B.IsCol ⊤ 1 s e ∧ ∃ d ∈ B.dirs ⊤ 1 T, mix (F ⊤ 1) (x + d) (φ • e) (φ₀ • e₀) ≠ 0 := fun s i => by
    obtain ⟨w, y, y', hw, hy, hy', o, o', n⟩ := (c s i s₀).2 m₀
    obtain ⟨d, m, φ, e, φ', e', a, b, a', b', n⟩ := h.exists_rankOne hw hy hy' o o' n
    obtain ⟨w, hw, n⟩ := h.exists_mix (hw.add (dirs_le_pts m)) (a.inv_smul b) a' b' n hx hu a₀ b₀ (by simpa [mix, z] using ne)
    obtain ⟨κ, fr⟩ := freeze h c (hx.add hu) ne hw
    obtain ⟨d, m, ed⟩ := h.exists_dir (cut_inv (hw.sub (hx.add hu)) fun l _ => sat c l) cut_out
    have fr : ∀ v ∈ B.dirs ⊤ 1 T, F ⊤ 1 (w + v) = κ * F ⊤ 1 (x + (φ₀ • e₀ + d) + v) := fun v k => by
      rw [fr v k, add_right_comm _ _ v, ed _ ((hx.add hu).add (dirs_le_pts k)), add_right_comm _ v, add_assoc x]
    have f0 := fr 0 (zero_mem _)
    simp only [add_zero] at f0
    refine ⟨φ, e, a, b, _, add_mem du m, fun k => n ?_⟩
    rw [mix, add_assoc _ (φ • e)] at k ⊢
    rw [fr _ du, fr _ (a.smul_mem_directions_of_mem b i), fr _ (add_mem (a.smul_mem_directions_of_mem b i) du), f0]
    linear_combination κ ^ 2 * k
  obtain ⟨n, v, m, -, surj⟩ := B.exists_slot_reps ⊤ T
  choose φ e a b nz using fun i => key _ (m i)
  have iv := fun i => (a i).inv_smul (b i)
  obtain ⟨d, hd, nz⟩ := PolyOn.exists_ne (fun i => h.polyOn_mix hx dirs_le_pts (iv i) hu) nz
  have sh : ∀ {u}, Pol (pts B ⊤) u → Pol (B.dirs ⊤ 1 T) fun d => u (x + d) := fun p => p.comp hx .id fun _ m => dirs_le_pts m
  obtain ⟨d, hd, τ, z, nΨ, nz⟩ := project (sh (pol h)) (sh p) (sh (Finset.prod_induction (s := .univ) (fun i z => mix (F ⊤ 1) z (φ i • e i) (φ₀ • e₀)) (Pol (pts B ⊤)) (fun _ _ => .mul) (.const 1)
    fun i _ => ((pol h).mul (((pol h).shift hu).shift (iv i))).sub (((pol h).shift (iv i)).mul ((pol h).shift hu)))) (zero_mem _) du (by simpa using z) (by simpa using ne) (by simpa using Ψ0)
    hd (by simpa [Finset.prod_eq_zero_iff] using nz)
  have hd' := hx.add (dirs_le_pts hd)
  refine ⟨_, (sat c).on (add_mem hd (Submodule.smul_mem _ τ du)), ?_⟩
  rw [← add_assoc] at z nΨ ⊢
  refine ⟨hd'.add (hu.smul τ), (af _ hd' τ).trans z, ⟨_, m₀⟩, ⟨Ψ, p, eq, nΨ⟩, fun s k => ?_⟩
  obtain ⟨i, o⟩ := surj s k
  refine ⟨_, _, (a i).of_mem (orb_symm o), (b i).of_mem (orb_symm o), fun k => nz ((Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ i) ?_))⟩
  rw [add_right_comm, af _ (hd'.add (iv i))] at k
  rw [mix]; linear_combination (F ⊤ 1 (x + d + φ i • e i + φ₀ • e₀) - F ⊤ 1 (x + d + φ i • e i)) * z - (F ⊤ 1 (x + d + φ₀ • e₀) - F ⊤ 1 (x + d)) * k

end ArtinSoluble.L.Purity₂.StableLifts
