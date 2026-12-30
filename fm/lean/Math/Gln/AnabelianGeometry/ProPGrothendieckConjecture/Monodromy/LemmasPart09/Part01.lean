import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Reductions

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module
section
variable {C Γ V H : Type} [Field C] [Group Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [AddCommGroup H] [Module C H] (ρ : Γ →* End C V) (η : Γ →* End C H)
theorem exists_ne_zero_intertwiner_of_ker_le (ss : ∀ W : Submodule C V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') : (∀ x, (∀ e, Commute x (ρ e)) → ∃ b, (∀ e, Commute b (ρ e)) ∧ x * b * x = x) ∧
    (∀ y, (∀ x, (∀ e, Commute x (ρ e)) → Commute y x) → y ∈ Submodule.span C (Set.range ρ)) ∧ (∀ y, (∀ x, (∀ e, Commute x (ρ e)) → Commute y x) → ∃ b, (∀ x, (∀ e, Commute x (ρ e)) → Commute b x) ∧ y * b * y = y) ∧
    ((∀ r, MonoidAlgebra.lift C _ Γ ρ r = 0 → MonoidAlgebra.lift C _ Γ η r = 0) → Nontrivial H → ∃ S ≠ (0 : V →ₗ[C] H), ∀ e, S ∘ₗ ρ e = η e ∘ₗ S) := by
  classical
  let a := MonoidAlgebra.lift C (End C V) Γ ρ
  let b := MonoidAlgebra.lift C (End C H) Γ η
  let _ : Module (MonoidAlgebra C Γ) V := Module.compHom V a.toRingHom
  let _ : Module (MonoidAlgebra C Γ) H := Module.compHom H b.toRingHom
  have : IsScalarTower C (MonoidAlgebra C Γ) V := ⟨fun c r v => DFunLike.congr_fun (map_smul a c r) v⟩
  have : IsScalarTower C (MonoidAlgebra C Γ) H := ⟨fun c r v => DFunLike.congr_fun (map_smul b c r) v⟩
  have ga : ∀ e (v : V), MonoidAlgebra.of C Γ e • v = ρ e v := fun e v => DFunLike.congr_fun (MonoidAlgebra.lift_of ρ e) v
  have gb : ∀ e (v : H), MonoidAlgebra.of C Γ e • v = η e v := fun e v => DFunLike.congr_fun (MonoidAlgebra.lift_of η e) v
  have up : ∀ {M N : Type} [AddCommGroup M] [Module C M] [Module (MonoidAlgebra C Γ) M] [IsScalarTower C (MonoidAlgebra C Γ) M] [AddCommGroup N] [Module C N] [Module (MonoidAlgebra C Γ) N] [IsScalarTower C (MonoidAlgebra C Γ) N]
      (f : M →ₗ[C] N), (∀ e v, f (MonoidAlgebra.of C Γ e • v) = MonoidAlgebra.of C Γ e • f v) → ∃ g : M →ₗ[MonoidAlgebra C Γ] N, g.restrictScalars C = f := fun f h =>
    ⟨⟨f.toAddHom, fun r v => by
      show f (r • v) = r • f v
      induction r using MonoidAlgebra.induction_on with
      | of e => exact h e v
      | add r s i j => rw [add_smul, add_smul, map_add, i, j]
      | smul c r i => rw [smul_assoc, smul_assoc, map_smul, i]⟩, rfl⟩
  have : IsSemisimpleModule (MonoidAlgebra C Γ) V := (isSemisimpleModule_iff _ _).2 ⟨fun W => by
    obtain ⟨W', h, c⟩ := ss (W.restrictScalars C) (by rintro e _ ⟨v, m, rfl⟩; exact ga e v ▸ W.smul_mem _ m)
    exact ⟨⟨W'.toAddSubmonoid, fun r v m => by
      show r • v ∈ W'
      induction r using MonoidAlgebra.induction_on with
      | of e => exact ga e v ▸ h e ⟨v, m, rfl⟩
      | add r s i j => exact add_smul r s v ▸ add_mem i j
      | smul c r i => exact smul_assoc c r v ▸ W'.smul_mem c i⟩, (Submodule.isCompl_restrictScalars_iff C).1 c⟩⟩
  have cm : ∀ x : End (MonoidAlgebra C Γ) V, ∀ e, Commute (x.restrictScalars C) (ρ e) := fun x e => LinearMap.ext fun v => by simp [← ga]
  have : Module.Finite (MonoidAlgebra C Γ) V := .of_restrictScalars_finite C _ _
  refine ⟨fun x h => ?_, fun y h => ?_, fun y h => ?_, fun h _ => ?_⟩
  · obtain ⟨x, rfl⟩ := up x fun e v => by rw [ga, ga]; exact DFunLike.congr_fun (h e) v
    obtain ⟨π, u⟩ := IsSemisimpleModule.extension_property _ x.range.subtype_injective .id
    obtain ⟨c, w⟩ := IsSemisimpleModule.lifting_property _ x.surjective_rangeRestrict π
    exact ⟨_, cm c, LinearMap.ext fun v => show x (c (x v)) = x v from (congrArg Subtype.val (DFunLike.congr_fun w (x v))).trans (congrArg Subtype.val (DFunLike.congr_fun u ⟨_, v, rfl⟩))⟩
  · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C) (M := V)
    obtain ⟨r, u⟩ := jacobson_density (R := MonoidAlgebra C Γ) ⟨y.toAddHom, fun x v => DFunLike.congr_fun (h _ (cm x)) v⟩ s
    rw [show y = a r from LinearMap.ext_on hs u]
    clear u
    induction r using MonoidAlgebra.induction_on with
    | of e => exact Submodule.subset_span ⟨e, (MonoidAlgebra.lift_of ρ e).symm⟩
    | add r s i j => exact map_add a r s ▸ add_mem i j
    | smul c r i => exact map_smul a c r ▸ Submodule.smul_mem _ c i
  · have : IsSemisimpleRing (End (MonoidAlgebra C Γ) V) := IsSemisimpleRing.moduleEnd _ _
    let x : End (End (MonoidAlgebra C Γ) V) V := ⟨y.toAddHom, fun x v => DFunLike.congr_fun (h _ (cm x)) v⟩
    obtain ⟨π, u⟩ := IsSemisimpleModule.extension_property _ x.range.subtype_injective .id
    obtain ⟨c, w⟩ := IsSemisimpleModule.lifting_property _ x.surjective_rangeRestrict π
    have k : ∀ z : End C V, (∀ e, Commute z (ρ e)) → ∀ v, c (z v) = z (c v) := fun z m v => by
      obtain ⟨z, rfl⟩ := up z fun e v => by rw [ga, ga]; exact DFunLike.congr_fun (m e) v
      exact c.map_smul z v
    exact ⟨⟨c.toAddHom, fun t v => k (t • 1) (fun e => (Commute.one_left _).smul_left t) v⟩, fun z m => LinearMap.ext (k z m),
      LinearMap.ext fun v => show x (c (x v)) = x v from (congrArg Subtype.val (DFunLike.congr_fun w (x v))).trans (congrArg Subtype.val (DFunLike.congr_fun u ⟨_, v, rfl⟩))⟩
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := C) (M := V)
  obtain ⟨w, w0⟩ := exists_ne (0 : H)
  let f := LinearMap.toSpanSingleton (MonoidAlgebra C Γ) _ s
  obtain ⟨g, u⟩ := IsSemisimpleModule.extension_property (f.ker.liftQ f le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    (f.ker.liftQ (LinearMap.toSpanSingleton _ _ w) fun r m => DFunLike.congr_fun (h r (LinearMap.ext_on_range hs fun i => congrFun m i)) w)
  by_contra! c
  have : g = 0 := LinearMap.pi_ext fun i v => by
    by_contra o
    obtain ⟨e, z⟩ := c ((g ∘ₗ LinearMap.single _ (fun _ => V) i).restrictScalars C) fun z => o (DFunLike.congr_fun z v)
    exact z (LinearMap.ext fun v => by rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ga, ← gb, LinearMap.restrictScalars_apply, map_smul]; rfl)
  subst this
  exact w0 ((one_smul (MonoidAlgebra C Γ) w).symm.trans (DFunLike.congr_fun u (Submodule.Quotient.mk 1)).symm)
theorem exists_dual_eq_trace_mul (M : Submodule C (End C V)) (nd : ∀ x ∈ M, (∀ b ∈ M, (x * b).trace C V = 0) → x = 0) (φ : Dual C (End C V)) : ∃ z ∈ M, ∀ b ∈ M, φ b = (z * b).trace C V := by
  let T : M →ₗ[C] Dual C M := ((LinearMap.mul C _).compr₂ (LinearMap.trace C V)).domRestrict₁₂ M M
  obtain ⟨z, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero T).2 fun x h => Subtype.ext (nd _ x.2 fun b m => DFunLike.congr_fun h ⟨b, m⟩)) (φ ∘ₗ M.subtype)
  exact ⟨z, z.2, fun b m => (DFunLike.congr_fun h ⟨b, m⟩).symm⟩
omit [FiniteDimensional C V] in
theorem trace_mul_eq_zero_of_mem_span {s : Set (End C V)} {x : End C V} (h : ∀ b ∈ s, (x * b).trace C V = 0) : ∀ b ∈ Submodule.span C s, (x * b).trace C V = 0 := fun _ m =>
  (Submodule.span_le (p := LinearMap.ker (LinearMap.trace C V ∘ₗ LinearMap.mulLeft C x))).2 h m
omit [FiniteDimensional C V] in
theorem trace_commutator_mul : ∀ z a b : End C V, ((z * a - a * z) * b).trace C V = (z * (a * b - b * a)).trace C V := fun z a b => by
  rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc a, LinearMap.trace_mul_comm C a, mul_assoc]
variable [CharZero C]
theorem trace_vanishing_transfer {A : Subring (End C V)} (rt : ∀ b ∈ A, ∃ t : ℚ, b.trace C V = t) (r : ∀ b, (∀ e, Commute b (ρ e)) ↔ b ∈ Submodule.span C (A : Set (End C V))) (ss : ∀ W : Submodule C V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W')
    (R) (hR : R = Subalgebra.centralizer C (Set.range ρ)) (s : Set (End C V)) (hs : s = {x | ∃ a ∈ A, ∃ b ∈ A, x = a * b - b * a}) : (∀ x ∈ R, (∀ b ∈ R, (x * b).trace C V = 0) → x = 0) ∧ (∀ y ∈ Submodule.span C (Set.range ρ), (∀ e, (y * ρ e).trace C V = 0) → y = 0) ∧
    (∀ z ∈ R, (∀ x ∈ s, (z * x).trace C V = 0) → z ∈ Submodule.span C (Set.range ρ)) ∧ (∀ (l : C →+ C) {I : Type} (t : Finset I) (c : I → C) (a : I → End C V), (∀ i, a i ∈ A) → ∀ b ∈ A, ((∑ i ∈ t, l (c i) • a i) * b).trace C V = l (((∑ i ∈ t, c i • a i) * b).trace C V)) ∧
    (∀ (l : C →+ C), ∀ x ∈ R, ∀ y ∈ R, (∀ b ∈ A, (y * b).trace C V = l ((x * b).trace C V)) → (∀ e, (x * ρ e).trace C V = 0) → ∀ e, (y * ρ e).trace C V = 0) := by
  subst hR hs
  obtain ⟨rg, bi, rb, -⟩ := exists_ne_zero_intertwiner_of_ker_le ρ ρ ss
  let R := Subalgebra.centralizer C (Set.range ρ)
  have sp := r
  replace r : ∀ {x}, x ∈ R ↔ ∀ e, Commute x (ρ e) := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
  replace sp : ∀ {x}, x ∈ R ↔ x ∈ Submodule.span C (A : Set (End C V)) := r.trans (sp _)
  have aR : ∀ {a}, a ∈ A → a ∈ R := fun m => sp.2 (Submodule.subset_span m)
  have i0 : ∀ x b : End C V, x * b * x = x → (x * b).trace C V = 0 → x = 0 := fun x b v h => by
    rw [← v, (LinearMap.IsIdempotentElem.trace_eq_zero_iff (show x * b * (x * b) = x * b by rw [← mul_assoc, v])).1 h, zero_mul]
  have nd : ∀ x ∈ R, (∀ b ∈ R, (x * b).trace C V = 0) → x = 0 := fun x m h => let ⟨b, u, v⟩ := rg x (r.1 m); i0 x b v (h b (r.2 u))
  have nA : ∀ x ∈ R, (∀ b ∈ A, (x * b).trace C V = 0) → x = 0 := fun x m h => nd x m fun b u => trace_mul_eq_zero_of_mem_span h b (sp.1 u)
  have nB : ∀ y ∈ Submodule.span C (Set.range ρ), (∀ e, (y * ρ e).trace C V = 0) → y = 0 := fun y m h => by
    obtain ⟨b, u, v⟩ := rb y fun x c => Submodule.span_induction (Set.forall_mem_range.2 fun e => (c e).symm) (.zero_left _) (fun _ _ _ _ => .add_left) (fun t _ _ i => i.smul_left t) m
    exact i0 y b v (trace_mul_eq_zero_of_mem_span (Set.forall_mem_range.2 h) b (bi b u))
  have tc := trace_commutator_mul (C := C) (V := V)
  let s : Set (End C V) := {x | ∃ a ∈ A, ∃ b ∈ A, x = a * b - b * a}
  have sA : ∀ x ∈ s, x ∈ A := by rintro _ ⟨a, u, b, v, rfl⟩; exact sub_mem (mul_mem u v) (mul_mem v u)
  have cn : ∀ z ∈ R, (∀ x ∈ s, (z * x).trace C V = 0) → z ∈ Submodule.span C (Set.range ρ) := fun z m h => bi z fun x c =>
    Submodule.span_induction (fun a u => sub_eq_zero.1 (nA _ (sub_mem (mul_mem m (aR u)) (mul_mem (aR u) m)) fun b v => (tc z a b).trans (h _ ⟨a, u, b, v, rfl⟩))) (.zero_right _) (fun _ _ _ _ => .add_right) (fun t _ _ i => i.smul_right t) (sp.1 (r.2 c))
  have ex : ∀ (l : C →+ C) {I : Type} (t : Finset I) (c : I → C) (a : I → End C V), (∀ i, a i ∈ A) → ∀ b ∈ A, ((∑ i ∈ t, l (c i) • a i) * b).trace C V = l (((∑ i ∈ t, c i • a i) * b).trace C V) := fun l I t c a u b v => by
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨q, h⟩ := rt _ (mul_mem (u i) v)
    rw [h, mul_comm, mul_comm (c i), ← Rat.smul_def, ← Rat.smul_def, map_rat_smul]
  have key : ∀ (l : C →+ C), ∀ x ∈ R, ∀ y ∈ R, (∀ b ∈ A, (y * b).trace C V = l ((x * b).trace C V)) → (∀ e, (x * ρ e).trace C V = 0) → ∀ e, (y * ρ e).trace C V = 0 := fun l x m y n h o e => by
    have : x ∈ Submodule.span C s := by_contra fun c => by
      obtain ⟨φ, u, v⟩ := (Submodule.span C s).exists_dual_map_eq_bot_of_notMem c inferInstance
      obtain ⟨z, w, hz⟩ := exists_dual_eq_trace_mul R.toSubmodule nd φ
      exact u (by rw [hz x m, LinearMap.trace_mul_comm]; exact trace_mul_eq_zero_of_mem_span (Set.forall_mem_range.2 o) z (cn z w fun a k => (hz a (aR (sA a k))).symm.trans (v.le ⟨a, Submodule.subset_span k, rfl⟩)))
    obtain ⟨k, c, a, rfl⟩ := Submodule.mem_span_set'.1 this
    rw [sub_eq_zero.1 (nA (y - ∑ i, l (c i) • (a i).1) (sub_mem n (sum_mem fun i _ => R.smul_mem (aR (sA _ (a i).2)) _)) fun b v => by rw [sub_mul, map_sub, h b v, ex l _ c _ (fun i => sA _ (a i).2) b v, sub_self]), LinearMap.trace_mul_comm]
    refine trace_mul_eq_zero_of_mem_span (s := s) ?_ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (a i).2))
    rintro _ ⟨a, u, b, v, rfl⟩
    rw [← tc, (r.1 (aR u) e).eq, sub_self, zero_mul, map_zero]
  exact ⟨nd, nB, cn, ex, key⟩
omit [CharZero C] in
theorem exists_commute_trace_eq (nB : (∀ y ∈ Submodule.span C (Set.range ρ), (∀ e, (y * ρ e).trace C V = 0) → y = 0)) (B : End C V) (h : ∀ e e', (B * ρ (e * e')).trace C V = (B * ρ (e' * e)).trace C V) : ∃ b, ∀ e, Commute b (ρ e) ∧ (B * ρ e).trace C V = (b * ρ e).trace C V := by
  obtain ⟨z, w, hz⟩ := exists_dual_eq_trace_mul (Submodule.span C (Set.range ρ)) (fun y m o => nB y m fun e => o _ (Submodule.subset_span ⟨e, rfl⟩)) (LinearMap.trace C V ∘ₗ LinearMap.mulLeft C B)
  replace hz : ∀ e, (B * ρ e).trace C V = (z * ρ e).trace C V := fun e => hz (ρ e) (Submodule.subset_span ⟨e, rfl⟩)
  refine ⟨z, fun e => ⟨?_, hz e⟩⟩
  show z * ρ e = ρ e * z
  refine sub_eq_zero.1 (nB _ ?_ fun e' => ?_)
  · clear hz
    induction w using Submodule.span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; exact sub_mem (Submodule.subset_span ⟨g * e, map_mul ρ _ _⟩) (Submodule.subset_span ⟨e * g, map_mul ρ _ _⟩)
    | zero => simp
    | add _ _ _ _ i j => rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem i j
    | smul t _ _ i => rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ t i
  rw [trace_commutator_mul, ← map_mul ρ, ← map_mul ρ, mul_sub, map_sub, ← hz, ← hz, h, sub_self]
theorem exists_ne_zero_intertwiner (ss : ∀ W : Submodule C V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') [FiniteDimensional C H] [Nontrivial H] (ir : Algebra.adjoin C (Set.range η) = ⊤) {b : End C V}
    (tr : ∀ e, (η e).trace C H = (b * ρ e).trace C V) : ∃ S ≠ (0 : V →ₗ[C] H), ∀ e, S ∘ₗ ρ e = η e ∘ₗ S := by
  have tl : ∀ x, (MonoidAlgebra.lift C _ Γ η x).trace C H = (b * MonoidAlgebra.lift C _ Γ ρ x).trace C V := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of e => rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, tr]
    | add r s i j => simp only [map_add, mul_add, i, j]
    | smul c r i => simp only [map_smul, mul_smul_comm, i]
  exact (exists_ne_zero_intertwiner_of_ker_le ρ η ss).2.2.2 (fun x h => by
    obtain ⟨y, v⟩ : ∃ y, MonoidAlgebra.lift C _ Γ η x * y * MonoidAlgebra.lift C _ Γ η x = MonoidAlgebra.lift C _ Γ η x :=
      ((exists_ne_zero_intertwiner_of_ker_le (1 : Γ →* End C H) η fun W _ => W.exists_isCompl.imp fun W' c => ⟨fun e => (Submodule.map_id W').le, c⟩).1 _ fun e => .one_right _).imp fun _ => And.right
    obtain ⟨y, rfl⟩ : y ∈ (MonoidAlgebra.lift C _ Γ η).range := (ir.ge.trans (Algebra.adjoin_le (S := (MonoidAlgebra.lift C _ Γ η).range) (Set.range_subset_iff.2 fun e => ⟨_, MonoidAlgebra.lift_of η e⟩))) trivial
    have := tl (x * y)
    rw [map_mul, map_mul (MonoidAlgebra.lift C _ Γ ρ), h, zero_mul, mul_zero, map_zero] at this
    exact v.symm.trans ((congrArg (· * _) ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (show _ * _ * (_ * _) = _ * _ by rw [← mul_assoc]; exact congrArg (· * _) v)).1 this)).trans (zero_mul _))) ‹_›
end
theorem rationalRelationsAndProjectors_holds : RationalRelationsAndProjectors := by
  intro C Γ V _ _ _ _ _ _ ρ A rt r ss
  obtain ⟨nd, nB, cn, ex, key⟩ := trace_vanishing_transfer ρ rt r ss _ rfl _ rfl
  let R := Subalgebra.centralizer C (Set.range ρ)
  have sp := r
  replace r : ∀ {x}, x ∈ R ↔ ∀ e, Commute x (ρ e) := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
  replace sp : ∀ {x}, x ∈ R ↔ x ∈ Submodule.span C (A : Set (End C V)) := r.trans (sp _)
  have aR : ∀ {a}, a ∈ A → a ∈ R := fun m => sp.2 (Submodule.subset_span m)
  let s : Set (End C V) := {x | ∃ a ∈ A, ∃ b ∈ A, x = a * b - b * a}
  have sA : ∀ x ∈ s, x ∈ A := by rintro _ ⟨a, u, b, v, rfl⟩; exact sub_mem (mul_mem u v) (mul_mem v u)
  refine ⟨fun c l h e => ?_, exists_commute_trace_eq ρ nB, fun H _ _ _ _ η Z b bZ ir tr => ?_⟩
  · simpa [Finsupp.sum, Finset.sum_mul] using key l _ (sum_mem fun i _ => R.smul_mem (aR i.2) _) _ (sum_mem fun i _ => R.smul_mem (aR i.2) _) (ex l c.support c _ fun i => i.2) (fun e => by simpa [Finsupp.sum, Finset.sum_mul] using h e) e
  obtain ⟨S, s0, hS⟩ := exists_ne_zero_intertwiner ρ η ss ir tr
  obtain ⟨-, -, -, ⟨T₀, t0, h₀⟩, n, T, Q, tq, fx⟩ := AbsoluteGenusZero.exists_intertwiners_sum_comp_eq ρ η ss ir s0 hS
  generalize hε : ∑ i, T i ∘ₗ Q i = ε at fx
  replace hε : ∀ x : End C V, x * ε = ∑ i, (x ∘ₗ T i) ∘ₗ Q i := fun x => hε ▸ Finset.mul_sum _ _ _
  have eR : ε ∈ R := r.2 fun e => by
    rw [Commute, SemiconjBy, hε, ← one_mul ε, hε, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [← ((tq i).2 e).1, LinearMap.comp_assoc (Q i) (η e), ← ((tq i).2 e).2]; rfl
  have le : ∀ x ∈ R, ε * x * ε = x * ε := fun x m => by
    rw [hε, hε]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ∘ₗ Q i) (fx (x ∘ₗ T i) fun e => by rw [LinearMap.comp_assoc, ((tq i).2 e).1]; exact congrArg (· ∘ₗ T i) (r.1 m e))
  have ce : ∀ x ∈ R, ε * x = x * ε := fun x m => sub_eq_zero.1 (nd _ (sub_mem (mul_mem eR m) (mul_mem m eR)) fun b u => by
    rw [← le x m, show (ε * x - ε * x * ε) * b = ε * (x * b - x * (ε * b)) by noncomm_ring, LinearMap.trace_mul_comm, sub_mul, mul_assoc, mul_assoc x, le b u, sub_self, map_zero])
  have te : ∀ e, (ρ e * ε).trace C V = n • (η e).trace C H := fun e => by
    rw [hε, map_sum, Finset.sum_congr rfl fun i _ => show _ = (η e).trace C H by
      rw [LinearMap.trace_comp_comm', ← ((tq i).2 e).1, ← LinearMap.comp_assoc, (tq i).1]; rfl]
    simp
  obtain ⟨k, c, a, h⟩ := Submodule.mem_span_set'.1 (sp.1 eR)
  obtain ⟨l, hl⟩ := (Algebra.linearMap Z C).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  replace hl : ∀ z : Z, l z = z := DFunLike.congr_fun hl
  let L : C →+ C := Z.subtype.toAddMonoidHom.comp l.toAddMonoidHom
  have hx := ex L Finset.univ c _ fun i => (a i).2
  have xZ : ∑ i, L (c i) • (a i).1 ∈ Submodule.span Z (A : Set (End C V)) := sum_mem fun i _ => Submodule.smul_mem _ (l (c i)) (Submodule.subset_span (a i).2)
  rw [h] at hx
  generalize ∑ i, L (c i) • (a i).1 = x at hx xZ
  have xR := sp.2 (Submodule.span_subset_span Z C _ xZ)
  have bR := sp.2 (Submodule.span_subset_span Z C _ bZ)
  have z0 : ∀ e, ((ε - n • b) * ρ e).trace C V = 0 := fun e => by rw [sub_mul, map_sub, LinearMap.trace_mul_comm, te, smul_mul_assoc, map_nsmul, tr, sub_self]
  have z1 := key L _ (sub_mem eR (nsmul_mem bR n)) _ (sub_mem xR (nsmul_mem bR n)) (fun y m => by
    have : (b * y).trace C V ∈ Z := Submodule.span_induction (fun b u => let ⟨q, h⟩ := rt _ (mul_mem u m); h ▸ SubfieldClass.ratCast_mem _ q) (by simp)
      (fun _ _ _ _ i j => by rw [add_mul, map_add]; exact add_mem i j) (fun t _ _ i => by rw [Subfield.smul_def, smul_mul_assoc, map_smul]; exact mul_mem t.2 i) bZ
    simp only [sub_mul, map_sub, smul_mul_assoc, map_nsmul, hx y m, show L _ = _ from congrArg Subtype.val (hl ⟨_, this⟩)]) z0
  have e0 : ∀ y ∈ s, (ε * y).trace C V = 0 := by
    rintro _ ⟨a, u, b, v, rfl⟩
    rw [← trace_commutator_mul, ce a (aR u), sub_self, zero_mul, map_zero]
  obtain rfl : x = ε := sub_eq_zero.1 (nB _ (sub_mem (cn x xR fun y m => by rw [hx y (sA y m), e0 y m, map_zero]) (cn ε eR e0)) fun e => by
    rw [show x - ε = x - n • b - (ε - n • b) by abel, sub_mul, map_sub, z0, z1, sub_self])
  refine ⟨x, xZ, by simpa using le 1 (one_mem _), fun z => t0 (by rw [← fx T₀ h₀, z, LinearMap.zero_comp]), le_antisymm ?_ (iSup₂_le fun U u => fx U u ▸ LinearMap.range_comp_le_range _ _)⟩
  rintro _ ⟨v, rfl⟩
  rw [← one_mul x, hε, LinearMap.sum_apply]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem (T i) (Submodule.mem_iSup_of_mem (fun e => ((tq i).2 e).1) ⟨_, rfl⟩)
end ProPGrothendieck.MonodromyTensorLemmas.V
