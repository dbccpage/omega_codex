import Gln.GaussianModel.ArthurParameters.Satake.DivisorNilpotence
import Gln.GaussianModel.ArthurParameters.Satake.Stalk

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι I m : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [DecidableEq I] [Fintype m] [DecidableEq m] {l : Level C} {V : Rep C m} {P : Matrix m m ℂ}
  {M : Mod C I} {d : ℤ} {q : ℕ} {u u' : List C.Node}

theorem IsHom.eq_zero {A} (h : IsHom (H u) (H u') d A) (lt : u.length + d < 0) : A = 0 := Matrix.ext fun y x => by
  obtain ⟨r, c, p, ne, m⟩ := exists_single (a := Node.aff) x
  simpa [show r ≠ 0 from fun e => ne (p.unique (by rw [e]; exact .zero))] using forms_neg (word_forms (h.maps m) y)

theorem IsMap.lift {B} (h : IsMap (l.word u) (l.word u') d B) : ∃ A, IsHom (H u) (H u') d A ∧ Close A B := h.1.exists_lift (l.isMap_word.1 h).2

theorem IsHom.flat {A} (h : IsHom (H u) (H u') d A) (l : Level C) : ∃ B, IsMap (l.word u) (l.word u') d B ∧ Close A B :=
  let ⟨B, p, k, c⟩ := h.exists_flat; ⟨B, l.isMap_word.2 ⟨p, k⟩, c⟩

theorem Close.pow {A B : Matrix I I (Frac ι)} (h : Close A B) (n : ℕ) : Close (A ^ n) (B ^ n) := by induction n; exacts [.one, .mul ‹_› h]

theorem IsRefl.exists_double {i n φ} (h : IsRefl M (C.simple i) n) (l : Level C) (fix : n * fin (C.s i) • φ = φ * n) :
    ∃ (A : Bool → Matrix _ _ _) (B : Bool → Matrix _ _ _), ∑ b, A b * φ * B b = whisker (flat (.inl i : C.Node)) φ ∧
      ∀ b, IsMap M (l.cons (.inl i) M) b.toNat (A b) ∧ IsMap (l.cons (.inl i) M) M (-b.toNat) (B b) ∧ B b * whisker (flat (.inl i : C.Node)) φ * A b = φ := by
  obtain ⟨A, B, p, r, one, e⟩ := exists_split (s := .inl i) h l
  have e : A * whisker (flat (.inl i : C.Node)) φ * B = 1 ⊗ₖ φ := by rw [e]; ext ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp [blocks, demazure, Node.aff, fix, mul_assoc φ, h.invol]
  let J (b : Bool) : Matrix (Bool × I) I (Frac ι) := of fun y x => if y = (b, x) then 1 else 0
  refine ⟨(B * J ·), fun b => (J b)ᵀ * A, .trans (b := B * (∑ b, J b * φ * (J b)ᵀ) * A) (by simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]) ?_, fun b =>
    ⟨r.mul (j := b.toNat) ⟨⟨by simp +contextual [J], fun m => Obj.mem_free_tensor.2 fun c => ?_⟩, ?_⟩,
      .mul (i := -b.toNat) ⟨⟨by simp +contextual [J], fun m => Obj.congr (Obj.mem_free_tensor.1 m b) (by simp [J, mulVec, dotProduct])⟩, ?_⟩ p, ?_⟩⟩
  · rw [show ∑ b, J b * φ * (J b)ᵀ = 1 ⊗ₖ φ by ext ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp [J, mul_apply], ← e]
    simp [← mul_assoc B A, mul_assoc, mul_eq_one_comm.1 one]
  · by_cases e : c = b; exacts [Obj.congr m (by simp [J, e, mulVec, dotProduct]) (by simp [e]), Obj.congr (zero_mem _) (by simp [J, e, mulVec, dotProduct]) rfl]
  · ext ⟨c, y⟩ x; simp [J, mul_apply]; simp [Mod.tensor_op, Node.aff, one_apply, ite_and]
  · ext y ⟨c, x⟩; simp [J, mul_apply]; simp [Mod.tensor_op, Node.aff, one_apply, ite_and, eq_comm (a := b)]
  · rw [Matrix.mul_assoc _ A, Matrix.mul_assoc, ← Matrix.mul_assoc _ B, e]; ext; simp [J, mul_apply]

namespace Level

variable (l V) in
theorem exists_refl : ∃ σ τ, IsMap (l.S V) ((l.Z V).tensor (flag C)) 0 σ ∧ IsMap ((l.Z V).tensor (flag C)) (l.S V) 0 τ ∧ τ * σ = 1 ∧
    ∀ i, ∃ n, IsRefl ((l.Z V).tensor (flag C)) (C.simple i) n ∧ ∀ P, V.Maps V P →
      n * fin (C.s i) • (σ * along (fun _ : C.Weyl => cst ι P) * τ) = σ * along (fun _ : C.Weyl => cst ι P) * τ * n := by
  obtain ⟨σ, τ, s, t, inv, comm⟩ := l.exists_swap V
  have iso : Iso ((l.Z V).tensor (flag C)) (l.S' V) (.prodComm ..) := ⟨⟨by simp, by simp [Obj.mem_free_tensor, Obj.mem_tensor_free]⟩, by simp [Mod.tensor_op, along, one_apply]⟩
  refine ⟨_, _, s.submatrix (.refl _) iso, t.submatrix iso (.refl _), by rw [submatrix_mul_equiv, mul_eq_one_comm.1 inv]; rfl,
    fun i => ⟨_, .tensor (l.isTurn V _) (isRefl_flag _), fun P h => ?_⟩⟩
  rw [show σ.submatrix (Equiv.prodComm ..) (Equiv.refl _) * along (fun _ : C.Weyl => cst ι P) * τ.submatrix (Equiv.refl _) (Equiv.prodComm ..) = cst ι P ⊗ₖ 1 from
    show (σ * along (fun _ : C.Weyl => cst ι P) * τ).submatrix Prod.swap Prod.swap = _ by rw [comm P h, mul_assoc, inv]; ext; simp [along, one_apply],
    show fin (C.s i) • cst ι P ⊗ₖ (1 : Matrix C.Weyl C.Weyl (Frac ι)) = cst ι P ⊗ₖ 1 by ext; simp]
  simp [← mul_kronecker_mul, ((l.isTwist V _).natural h).eq]

variable (l V P u) in
structure Summand where
  {i : ℤ}
  {α : Matrix (C.Weyl × m) (Sub u) (Frac ι)}
  {β : Matrix (Sub u) (C.Weyl × m) (Frac ι)}
  left : IsMap (l.word u) (l.S V) i α
  right : IsMap (l.S V) (l.word u) (-i) β
  mul : α * β = along fun _ => cst ι P

theorem Summand.cons (S : l.Summand V P u) (h : V.Maps V P) (s : C.Node) : ∃ i, Nonempty (l.Summand V P (.inl i :: s :: u)) := by
  obtain ⟨i, ne⟩ := Function.ne_iff.1 s.aff.root.wt_ne_zero
  obtain ⟨σ, τ, hσ, hτ, inv, refl⟩ := l.exists_refl V
  obtain ⟨n, r, fix⟩ := refl i
  generalize (l.Z V).tensor (flag C) = N at hσ hτ r
  have step {u i j α β} (s) (a : IsMap (l.word u) N i α) (b : IsMap N (l.word u) j β) :
      ∃ α' β', IsMap (l.word (s :: u)) (l.cons s N) i α' ∧ IsMap (l.cons s N) (l.word (s :: u)) j β' ∧ α' * β' = whisker (flat s) (α * β) :=
    ⟨_, _, (a.whisker l s).submatrix (l.iso_cons ..).symm (.refl _), (b.whisker l s).submatrix (.refl _) (l.iso_cons ..).symm, by simp [whisker_mul, -whisker_apply]⟩
  obtain ⟨α, β, a, b, e⟩ := step s (hσ.mul S.left rfl) (S.right.mul hτ rfl)
  obtain ⟨A, B, hA, hB, dots⟩ := exists_dots l N s
  obtain ⟨α', β', a, b, e'⟩ := step (.inl i) (hA.mul a rfl) (b.mul hB rfl)
  obtain ⟨A', B', hA, hB, dem⟩ := r.exists_demazure l
  refine ⟨i, ⟨((hτ.mul hA rfl).mul a rfl).smul (s.aff.root.wt i)⁻¹, b.mul (hB.mul hσ rfl), ?_⟩⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc σ, S.mul] at e
  rw [← Matrix.mul_assoc, Matrix.mul_assoc A, e, dots] at e'
  have : A' * (α' * β') * B' = (s.aff.root.wt i : ℂ) • (σ * along (fun _ : C.Weyl => cst ι P) * τ) := by
    rw [e', dem, demazure, act_smul, mul_smul_comm (_ • wt _), fix P h, smul_mul_assoc (_ • wt _), mul_assoc _ n, r.invol, mul_one, ← sub_smul, smul_smul]
    simp [Root.refl_wt, -zsmul_eq_mul, show wt (C.A i) ≠ 0 from wt_ne_zero (C.simple i), Int.cast_smul_eq_zsmul]
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc τ σ, inv, show s.aff.root.wt i ≠ 0 from ne] using congr((s.aff.root.wt i : ℂ)⁻¹ • (τ * $this * σ))

theorem Good.exists_summand (good : l.Good V) (min : V.IsMinimal P) : ∃ u, (∀ s, s ∈ u) ∧ ∃ S : l.Summand V P u, S.α * S.β * S.α = S.α := by
  have p := l.isMap_along min.maps
  have idem : along (fun _ : C.Weyl => cst ι P) * along (fun _ => cst ι P) = along fun _ => cst ι P := by simp [along_mul, ← cst_mul, min.idem]
  have key {A} (t : l.Through (l.S V) (l.S V) 0 A) : (∃ u, Nonempty (l.Summand V P u)) ∨ along (fun _ => cst ι P) * A * along (fun _ => cst ι P) = 0 := by
    induction t with
    | add _ _ p r => exact p.elim .inl fun p => r.imp_right fun r => by simp [mul_add, add_mul, p, r]
    | mk u a b e =>
      obtain ⟨B, h, k, -⟩ := exists_along (a.mul b e) le_rfl
      obtain ⟨c, e⟩ := min.scalar h
      obtain rfl | ne := eq_or_ne c 0
      · right; simp only [k, along_mul, ← cst_mul, e]; ext; simp [along]
      refine .inl ⟨u, ⟨(p.mul a rfl).smul c⁻¹, b.mul p, ?_⟩⟩
      rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (along _), k]; simp only [along_mul, ← cst_mul, e]; ext; simp [along, ne, -cst_apply]
  have pad (L : List C.Node) : ∃ u, L ⊆ u ∧ Nonempty (l.Summand V P u) := by
    induction L with
    | nil => simpa using (key good.soergel).resolve_right fun z => min.ne_zero (by rw [mul_one, idem] at z; ext a b; simpa [along] using congr($z (1, a) (1, b)))
    | cons s L ih => obtain ⟨u, sub, ⟨S⟩⟩ := ih; obtain ⟨i, S⟩ := S.cons min.maps s; exact ⟨_, by grind, S⟩
  obtain ⟨u, sub, ⟨S⟩⟩ := pad Finset.univ.toList
  exact ⟨u, fun s => sub (by simp), ⟨p.mul S.left (zero_add _), S.right, by rw [Matrix.mul_assoc, S.mul, idem]⟩, by
    dsimp only; rw [Matrix.mul_assoc _ S.α, S.mul, ← Matrix.mul_assoc, idem, idem]⟩

namespace Summand
variable (S : l.Summand V P u) {x : Mat u u}

theorem exists_primitive (min : V.IsMinimal P) (fix : S.α * S.β * S.α = S.α) : ∃ x, IsPrimitive x ∧ Close x (S.β * S.α) := by
  have idem : IsIdempotentElem (S.β * S.α) := by rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc S.α, fix]
  obtain ⟨x, hom, id, c⟩ : ∃ x, IsHom (H u) (H u) 0 x ∧ x * x = x ∧ Close x (S.β * S.α) := by
    obtain ⟨x, h, c⟩ := (S.right.mul S.left (d := 0)).lift
    obtain ⟨E, k, e⟩ := h.div_δ (h.pow 2).cast (c.trans (idem.pow_succ_eq 1 ▸ c.pow 2).symm)
    refine ⟨_, IsHom.one.sub ((IsHom.one.sub (h.pow _).cast).pow _).cast, isIdempotentElem_one_sub_one_sub_pow_pow x (u.length + 1) ?_, ?_⟩
    · rw [sub_eq_of_eq_add' e, smul_pow, (k.pow _).eq_zero (by omega), smul_zero]
    have sub {A B : Mat u u} (c : Close A B) : Close (1 - A) (1 - B) := fun _ _ => (Close.one ..).sub (c ..)
    simpa only [idem.pow_succ_eq, idem.one_sub.pow_succ_eq, sub_sub_cancel] using sub ((sub (c.pow (u.length + 1))).pow (u.length + 1))
  have step {d ψ} (h : IsHom (H u) (H u) d ψ) (le : d ≤ 0) : ∃ (z : ℂ) (E : _), IsHom (H u) (H u) (d - 1) E ∧ x * ψ * x = z • x + (δ : Frac ι) • (x * E * x) ∧ (d < 0 → z = 0) := by
    obtain ⟨φ, p, k⟩ := h.flat l
    obtain ⟨B, b, e, z⟩ := exists_along ((S.left.mul p rfl).mul S.right (d := d)) le
    obtain ⟨r, e'⟩ := min.scalar b
    have z (lt : d < 0) : r = 0 := by simpa [z lt, min.ne_zero] using e'.symm
    have : S.α * S.β * (S.α * φ * S.β) * (S.α * S.β) = r • (S.α * S.β) := by simp only [e, S.mul, along_mul, ← cst_mul, e']; ext; simp [along, -cst_apply]
    have : S.β * S.α * φ * (S.β * S.α) = r • (S.β * S.α) := by rw [← idem]; simpa [Matrix.mul_assoc] using congr(S.β * $this * S.α)
    obtain ⟨E, p, e⟩ := ((hom.mul h rfl).mul hom (d := d)).div_δ (B := r • x) (le.lt_or_eq.elim (fun lt => by simpa [z lt] using .zero) fun _ => (hom.smul r).cast)
      (((c.mul k).mul c).trans (this ▸ fun _ _ => (c ..).symm.smul r))
    exact ⟨r, E, p, by simpa [mul_add, add_mul, mul_assoc, ← mul_assoc x x, id] using congr(x * $e * x), z⟩
  have neg {d ψ} (h : IsHom (H u) (H u) d ψ) (lt : d < 0) : x * ψ * x = 0 := by
    induction d using Int.strongRec (m := -u.length) generalizing ψ with
    | lt d _ => simp [h.eq_zero (by omega)]
    | ge d _ ih => obtain ⟨z, E, p, e, k⟩ := step h lt.le; simp [e, k lt, ih _ (by omega) p (by omega)]
  exact ⟨x, ⟨hom, id, fun h => let ⟨z, E, p, e, _⟩ := step h le_rfl; ⟨z, by simp [e, neg p]⟩, neg⟩, c⟩

variable (maps : V.Maps V P) (prim : IsPrimitive x) (c : Close x (S.β * S.α))
include maps

theorem exists_action (fix : S.α * S.β * S.α = S.α) (b) : ∃ Φ, Action l V b (l.word u) Φ ∧ (∀ A, Keeps (l.word u).toObj (l.word u).toObj (Φ A)) ∧
    ∀ k : ℕ, Φ (l.op V ^ k * cst ι P) = (l.word u).op ^ k * (S.β * S.α) := by
  let Φ (A : Matrix m m (Frac ι)) := along fun w : C.Weyl => view b (fin w) • A
  have keep (A) : Keeps (l.S V).toObj (l.S V).toObj (Φ A) := by simp +contextual [Keeps, along, Φ]
  let M : Mod C _ := ⟨_, _, keep (l.op V)⟩
  have act : Action l V b M Φ := ⟨fun _ _ => by ext; simp [Φ, along, ite_add_ite], fun _ _ => by ext; simp [Φ, M, along, mul_comm], fun h => isHom_along fun y x => by
    cases b; exacts [const_mem_classes (smul_mem_forms 1 (isHom_free.1 h y x)), inv_mem_classes (const_mem_classes (isHom_free.1 h y x))], by simp [M, Φ, along_mul, add_comm]⟩
  rw [S.mul] at fix
  obtain ⟨α, β, p, r, e⟩ : ∃ α β, IsMap (l.word u) M S.i α ∧ IsMap M (l.word u) (-S.i) β ∧ β * Φ (cst ι P) * α = S.β * S.α := by
    obtain ⟨σ, τ, s, t, inv, comm⟩ := l.exists_swap V
    cases b
    · rw [show M = l.S' V by simp [M, Φ, view]]
      exact ⟨_, _, s.mul S.left, S.right.mul t, by
        simp only [Φ, act_cst]; rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ σ, ← comm P maps]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc τ σ, mul_eq_one_comm.1 inv, fix]⟩
    · rw [show M = l.S V by simp only [M, Φ, view, Bool.cond_true, ← S_op]]; exact ⟨_, _, S.left, S.right, by simp [Φ, Matrix.mul_assoc, fix]⟩
  refine ⟨_, act.conj p r, fun A => (r.1.keeps.mul (keep A)).mul p.1.keeps, fun k => ?_⟩
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', pow_succ', mul_assoc (l.word u).op, ← ih]; simp only [← Matrix.mul_assoc, r.2]; simp [Matrix.mul_assoc β, M, Φ, along_mul, mul_assoc]

include c

theorem isPower (fix : S.α * S.β * S.α = S.α) (k : ℕ) (w) (e : w = u ++ u.reverse) : IsPower l V k P w u.length fun ε => l.κ (walk u ε.1).shift ^ k * correspondenceCycle x w ε := by
  subst e
  obtain ⟨Φ, act, keep, pow⟩ := S.exists_action maps fix false
  obtain ⟨v, p, near⟩ := ((IsHom.one (M := H u)).onCore rfl).exists_vec l
  refine (((act.left keep _).iso (l.iso_append ..).symm).exists_map p).imp fun γ h => ⟨h.1, ?_⟩
  simp only [h.2, pow, submatrix_mulVec_equiv, Sub.append.surjective.forall, Prod.forall, Sub.reverse.surjective.forall]
  intro a b
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, Level.word, diagonal_pow, mul_assoc] using
    Near.sum (S := .univ) fun a' => ((Near.of_form (l.mem (walk u a.1).shift)).pow k).mul ((c a a').mul (near (.append (a', b.reverse))))

include prim

theorem isPower_dual (fix : S.α * S.β * S.α = S.α) (k : ℕ) (w) (e : w = u.reverse ++ u.reverse.reverse) :
    IsPower l V k P w u.reverse.length fun ε => l.κ (walk u.reverse ε.1).shift ^ k * correspondenceCycle (dual x) w ε := by
  have core := (IsHom.one.smul ((-1) ^ k)).onCore e
  rw [List.reverse_reverse] at e; subst e
  obtain ⟨Φ, act, -, pow⟩ := S.exists_action maps fix true
  obtain ⟨v, p, near⟩ := core.exists_vec l
  refine (((act.right _).iso (l.iso_append ..).symm).exists_map p).imp fun γ h => ⟨h.1, ?_⟩
  simp only [h.2, pow, submatrix_mulVec_equiv, Sub.append.surjective.forall, Prod.forall, Sub.reverse.surjective.forall]
  intro a b
  have bent (A : Mat u.reverse u.reverse) (y) (b : Sub u) : correspondenceCycle A _ (.append (y, b)) = A y b.reverse * walls u.reverse b.1.reverse := by
    simp [correspondenceCycle, show Sub.of u.reverse (b.1.reverse ++ y.1.reverse) = b.reverse from Sub.of_append b.reverse]
  have wall (b : Sub u) : walls u.reverse b.1.reverse = (walk u b.1)⁻¹ • walls u b.1 / (-1) ^ (walk u b.1).length := by
    rw [← euler_reverse, euler, show sign b.1.reverse = sign b.1 by simp [sign], sign_eq]; simp
  have sum := Near.sum (S := .univ) fun b' => ((((Near.of_form (l.mem (walk u b.1).shift)).pow k).mul (c b b')).act (x := (walk u a.1)⁻¹) (y := fin (walk u a.1)⁻¹.lin) rfl).mul
    (near (.append (a.reverse, b')))
  convert Near.trans (r := l.κ (walk u a.1)⁻¹.shift ^ k * correspondenceCycle (dual x) _ (.append (a.reverse, b))) ?_ sum using 1
  · rw [Sub.moves_append, walk_left]; simp
  · rw [← walk_reverse, ← Sub.moves_reverse, ← walk_flat]; simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, Level.word, diagonal_pow, wordOf_endpoint]
  by_cases z : x b a = 0
  · simpa [bent, one_apply, flip, z] using .zero
  have e : walk u b.1 = walk u a.1 := by simpa [wordOf_endpoint] using prim.hom.ep b a z
  convert (((Near.of_form (l.mem (-(walk u a.1).shift))).act (x := fin (walk u a.1).lin⁻¹) (y := (walk u a.1)⁻¹) rfl).pow k).mul
    (.of_form (word_forms (prim.dual.hom.onCore (w := u.reverse ++ u) (by simp)).mem (.append (a.reverse, b)))) using 1
  · rw [l.smul]; simp
  have : (walk u a.1)⁻¹ • walls u b.1 ≠ 0 := by simp [smul_eq_zero_iff_eq]
  simp [bent, one_apply, flip, wall, e, neg_pow (_ • _ : Frac ι)]; simp [Algebra.smul_def (R := ℂ)]; field_simp

theorem ranks (f : C.AffWeyl → Frac ι) : ∑ ε : Sub u, x ε ε * f (walk u ε.1) = ∑ w : C.Weyl, ∑ a, P a a • f ⟨-V.wt a, w⟩ := by
  classical
  have flat (w : C.Weyl) (f : _ → Frac ι) : ∑ ε : Sub u, (if (walk u ε.1).lin = w then (S.β * S.α) ε ε else 0) * f (walk u ε.1).shift = ∑ a, P a a • f (-V.wt a) := by
    rw [← l.sum_weights maps w (f <| -·)]; simp only [Algebra.smul_def, ← l.inj.extend_apply f 0]
    refine sum_eq_of_pow (fun k => ?_) _
    have : S.α * diagonal (fun ε : Sub u => if (walk u ε.1).lin = w then l.κ (walk u ε.1).shift ^ k else 0) = along (fun y => if y = w then fin y • l.op V ^ k else 0) * S.α := by
      induction k with
      | zero =>
        ext ⟨y, a⟩ ε; have := S.left.1.keeps.swap (fun x => if x.lin = w then 1 else 0) (y, a) ε
        refine .trans (by simp [wordOf_endpoint, walk_flat]) (this.symm.trans ?_)
        by_cases e : y = w <;> simp [along, mul_apply, Fintype.sum_prod_type, e, one_apply]
      | succ k ih =>
        have := congr((l.S V).op * $ih)
        rw [← Matrix.mul_assoc, S.left.2, Matrix.mul_assoc, ← Matrix.mul_assoc (l.S V).op, S_op, along_mul] at this; simpa [Level.word, pow_succ'] using this
    have := congr(($this * S.β).trace)
    rw [trace_mul_cycle, Matrix.mul_assoc (along _), S.mul, trace_mul_comm (along _), along_mul] at this
    generalize S.β * S.α = X at this
    trans fin w • (cst ι P * l.op V ^ k).trace
    · rw [← trace_smul]; simpa [trace, along, Fintype.sum_prod_type, apply_ite (fun A : Matrix m m (Frac ι) => A _ _), -trace_smul, Matrix.ite_apply] using this
    simp [(l.tri V).trace_pow (l.isMap_cst maps).2, Finset.smul_sum, l.smul]
  have one (y : C.AffWeyl) : ∑ ε : Sub u with walk u ε.1 = y, x ε ε = ∑ a with -V.wt a = y.shift, P a a • (1 : Frac ι) := by
    obtain ⟨r, e, -⟩ := exists_block_trace prim.idem (fun ε => walk u ε.1 = y) fun a b ne => by have := prim.hom.ep a b ne; simp only [wordOf_endpoint] at this; simp only [walk, this]
    have near := Near.sum (S := {ε : Sub u | walk u ε.1 = y}) fun ε => c ε ε
    rw [show ∑ ε : Sub u with walk u ε.1 = y, (S.β * S.α) ε ε = ∑ a with -V.wt a = y.shift, P a a • (1 : Frac ι) by
      simpa [Finset.sum_filter, AffWeyl.ext_iff, ite_and] using flat y.lin fun ν => if ν = y.shift then 1 else 0] at near
    exact HasValue.unique (by rw [e]; simpa [Nat.cast_smul_eq_nsmul] using (HasValue.one (φ := frac.comp spP)).smul r) (near.sp (.sum _ fun a _ => .smul _ .one))
  let T : Finset C.AffWeyl := .image (fun ε : Sub u => walk u ε.1) .univ ∪ .image (fun p : C.Weyl × m => ⟨-V.wt p.2, p.1⟩) .univ
  rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (g := fun ε : Sub u => walk u ε.1) (t := T) (by simp [T]),
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : C.Weyl × m => ⟨-V.wt p.2, p.1⟩) (t := T) (by simp [T])]
  congr! 1 with y
  trans (∑ ε : Sub u with walk u ε.1 = y, x ε ε) * f y
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl (by simp +contextual)
  rw [one]; obtain ⟨ν, w⟩ := y; simp +contextual [Finset.sum_filter, Fintype.sum_prod_type_right, ite_and, Finset.sum_mul]


end Summand
end Level
end ArthurParameters.Satake
