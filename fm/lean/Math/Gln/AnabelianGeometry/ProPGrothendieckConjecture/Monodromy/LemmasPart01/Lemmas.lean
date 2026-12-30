import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LieRadical

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Module Submodule Matrix Pointwise
section
variable {C Γ n k m : Type} [Field C] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
def MatrixEntrySpan (ρ : Γ → Matrix n n C) : Submodule C (Γ → C) := span C (Set.range fun (x : n × n) e => ρ e x.1 x.2)
omit [Fintype n] [DecidableEq n] in
theorem entry_mem_matrixCoeff (ρ : Γ → Matrix n n C) (i j) : (ρ · i j) ∈ MatrixEntrySpan ρ := subset_span ⟨(i, j), rfl⟩
theorem linear_comp_mem_matrixCoeff (ρ : Γ → Matrix n n C) (f : Matrix n n C →ₗ[C] C) : (f <| ρ ·) ∈ MatrixEntrySpan ρ := by
  rw [show (f <| ρ ·) = ∑ i, ∑ j, f (single i j 1) • (ρ · i j) from funext fun e => by
    conv_lhs => rw [matrix_eq_sum_single (ρ e)]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (f _)]; simp only [← smul_eq_mul, ← map_smul]; simp]
  exact sum_mem fun i _ => sum_mem fun j _ => smul_mem _ _ (entry_mem_matrixCoeff ρ i j)
theorem prod_mem_submodule_pow_card {A : Type} [CommRing A] [Algebra C A] {S : Submodule C A} {I : Type} (s : Finset I) {f : I → A} (h : ∀ i, f i ∈ S) : ∏ i ∈ s, f i ∈ S ^ s.card :=
  s.cons_induction (one_le.1 (pow_zero S).ge) fun i s _ o => by rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact mul_mem_mul (h i) o
theorem a_det {S : Submodule C (Γ → C)} {σ : Γ → Matrix m m C} (h : ∀ i j, (σ · i j) ∈ S) : (fun e => (σ e).det) ∈ S ^ Fintype.card m := by
  rw [show (fun e => (σ e).det) = ∑ s : Equiv.Perm m, (s.sign : C) • ∏ i, (σ · (s i) i) from funext fun e => by simp [det_apply']]
  exact sum_mem fun s _ => smul_mem _ _ (prod_mem_submodule_pow_card _ fun i => h _ _)
omit [Fintype n] [DecidableEq n] in
theorem comp_mem_matrixCoeff_pow {Γ' : Type} (φ : Γ' → Γ) {ρ : Γ → Matrix n n C} {a : ℕ} {g} (h : g ∈ MatrixEntrySpan ρ ^ a) : g ∘ φ ∈ MatrixEntrySpan (ρ ∘ φ) ^ a := by
  have := mem_map_of_mem (f := (Pi.algHom C _ fun e => Pi.evalAlgHom C _ (φ e)).toLinearMap) h
  rwa [Submodule.map_pow, MatrixEntrySpan, map_span, ← Set.range_comp] at this
variable [Monoid Γ] (ρ : Γ →* Matrix n n C) (a : ℕ)
def kp : Γ →* Matrix (Fin a → n) (Fin a → n) C where
  toFun e := of fun i j => ∏ t, ρ e (i t) (j t)
  map_one' := by ext i j; simp [one_apply, funext_iff, Finset.prod_boole]
  map_mul' x y := by ext i j; simp [mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
theorem ce_kp_eq_ce_pow : MatrixEntrySpan (kp ρ a) = MatrixEntrySpan ρ ^ a := by
  rw [MatrixEntrySpan, MatrixEntrySpan, span_pow]
  refine congrArg _ (Set.ext fun f => ⟨?_, fun o => ?_⟩)
  · rintro ⟨x, rfl⟩
    exact Set.mem_pow.2 ⟨fun t => ⟨_, (x.1 t, x.2 t), rfl⟩, funext fun e => by simp [List.prod_ofFn, kp]⟩
  obtain ⟨g, rfl⟩ := Set.mem_pow.1 o
  choose x h using fun t => (g t).2
  exact ⟨((x · |>.1), (x · |>.2)), funext fun e => by simp [List.prod_ofFn, kp, ← h]⟩
variable [CharZero C]
theorem a_nil {x : Matrix n n C} (h : ∀ i, (x ^ (i + 1)).trace = 0) : IsNilpotent x :=
  isNilpotent_toLin'_iff x |>.1 (VirtuallySolubleAction.isNilpotent_of_trace_pow_succ_eq_zero fun i => by rw [← toLin'_pow, trace_toLin'_eq, h])
variable {ρ a}
theorem matrixCoeff_le_pow_of_trace_eq {ρ' : Γ →* Matrix k k C} {σ : Γ →* Matrix m m C} (t : ∀ e, (ρ' e).trace = (ρ e).trace) (s : span C (Set.range σ) = ⊤) (h : MatrixEntrySpan σ ≤ MatrixEntrySpan ρ ^ a) : MatrixEntrySpan σ ≤ MatrixEntrySpan ρ' ^ a := by
  replace t e : (kp ρ' a e).trace = (kp ρ a e).trace := (Fintype.sum_pow _ a).symm.trans ((congrArg (· ^ a) (t e)).trans (Fintype.sum_pow _ a))
  rw [← ce_kp_eq_ce_pow] at h ⊢
  generalize kp ρ a = ρ, kp ρ' a = ρ' at t h
  let A := MonoidAlgebra.lift C _ Γ ρ
  let A' := MonoidAlgebra.lift C _ Γ ρ'
  let B := MonoidAlgebra.lift C _ Γ σ
  let φ : Dual C (MonoidAlgebra C Γ) →ₗ[C] Γ → C := .pi fun e => LinearMap.applyₗ (.single e 1)
  have φ0 f g (o : φ f = φ g) : f = g := MonoidAlgebra.lhom_ext' fun e => LinearMap.ext_ring (congrFun o e)
  have q {k : Type} [Fintype k] [DecidableEq k] (ρ : Γ →* Matrix k k C) : MatrixEntrySpan ρ = (span C (Set.range fun x : k × k => entryLinearMap C C x.1 x.2 ∘ₗ (MonoidAlgebra.lift C _ Γ ρ).toLinearMap)).map φ := by
    rw [map_span, ← Set.range_comp]; exact congrArg (span C <| Set.range ·) (funext fun x => funext fun e => by simp [φ])
  rw [q, q] at h ⊢
  refine Submodule.map_mono (span_le.2 (Set.range_subset_iff.2 fun i => mem_span_of_iInf_ker_le_ker fun x o => congrFun₂ (?_ : B x = 0) i.1 i.2))
  replace o : A' x = 0 := Matrix.ext fun i j => (mem_iInf _).1 o (i, j)
  refine ext_iff_trace_mul_right.2 fun y => ?_
  obtain ⟨y, rfl⟩ : y ∈ B.toLinearMap.range := (span_le (p := B.toLinearMap.range)).2 (Set.range_subset_iff.2 fun e => ⟨.single e 1, by simp [B]⟩) (s.ge trivial)
  obtain ⟨N, z⟩ := a_nil (x := A (x * y)) fun i => by
    have := LinearMap.congr_fun (φ0 (traceLinearMap _ C C ∘ₗ A'.toLinearMap) (traceLinearMap _ C C ∘ₗ A.toLinearMap) (funext fun e => by simp [φ, A, A', t])) ((x * y) ^ (i + 1))
    simpa [o] using this.symm
  rw [zero_mul, trace_zero]
  refine (isNilpotent_trace_of_isNilpotent ⟨N, Matrix.ext fun i j => ?_⟩).eq_zero
  simpa using (span_le (p := (LinearMap.applyₗ ((x * y) ^ N)).ker)).2 (Set.range_subset_iff.2 fun i => congrFun₂ ((map_pow A _ N).trans z) i.1 i.2) ((map_le_map_iff_of_injective φ0 ..).1 h (subset_span ⟨(i, j), rfl⟩))
end
section
variable {C V : Type} [Field C] [AddCommGroup V] [Module C V]
theorem a_ev [FiniteDimensional C V] {X : Type} (ev : X → Dual C V) (h : ∀ v, (∀ x, ev x v = 0) → v = 0) : ∃ (n : ℕ) (x : Fin n → X) (b : Basis (Fin n) C V), ∀ v i, b.repr v i = ev (x i) v := by
  obtain ⟨f, a, b, c⟩ := exists_fun_fin_finrank_span_eq C (Set.range ev)
  choose x hx using a
  exact ⟨_, x, (Basis.mk c (b.trans (span_eq_top_of_ne_zero fun v o => by simpa using mt (h v) o)).ge).dualBasis.map (evalEquiv C V).symm, fun v i => by simp [hx]⟩
theorem mem_span_inter_of_eventually_eigenvector {Z I : Type} {𝓕 : Filter Z} {T : Z → V →+ V} {s : Z → C →* C} (ts : ∀ z a v, T z (a • v) = s z a • T z v) {c : I → Z → C} {S : Set V} (hS : ∀ v, v ∈ S ↔ ∃ i, ∀ᶠ z in 𝓕, T z v = c i z • v) {W : Submodule C V}
    (h : ∀ v ∈ W, ∀ᶠ z in 𝓕, T z v ∈ W) {w} (m : w ∈ W) (o : w ∈ span C S) : w ∈ span C (S ∩ W) := by
  classical
  replace o := mem_span_finite_of_mem_span o
  obtain ⟨t, tS, o⟩ := o
  have k (t : Finset V) (x) (o : x ∈ span C (t : Set V)) : ∃ a : V → C, (∀ j ∈ t, x - a j • j ∈ span C (t.erase j : Set V)) ∧ ((∀ j ∈ t, a j = 0) → x = 0) := by
    obtain ⟨a, -, rfl⟩ := mem_span_finset.1 o
    exact ⟨a, fun j i => by rw [← Finset.add_sum_erase _ _ i, add_sub_cancel_left]; exact sum_mem fun _ i => smul_mem _ _ (subset_span i), fun z => Finset.sum_eq_zero fun j i => by simp [z j i]⟩
  induction t using Finset.strongInduction generalizing w with | _ t ih => ?_
  replace ih u (l : u ⊂ t) w m := @ih u l w m ((Finset.coe_subset.2 l.1).trans tS)
  obtain ⟨b, b1, b2⟩ := k t w o
  by_cases! e : ∃ u ⊂ t, ∃ x ∈ W, x ∈ span C (u : Set V) ∧ x ≠ 0
  · obtain ⟨u, l, x, x1, x2, x0⟩ := e
    obtain ⟨a, a1, a2⟩ := k u x x2
    obtain ⟨j, i, a0⟩ : ∃ j ∈ u, a j ≠ 0 := by simpa using mt a2 x0
    refine (sub_mem_iff_left _ (smul_mem _ (b j / a j) (ih u l x x1 x2))).1 (ih _ (t.erase_ssubset (l.1 i)) _ (sub_mem m (smul_mem _ _ x1)) ?_)
    simpa [smul_sub, smul_smul, a0] using sub_mem (b1 j (l.1 i)) (smul_mem _ (b j / a j) (span_mono (Finset.coe_subset.2 (Finset.erase_subset_erase j l.1)) (a1 j i)))
  by_cases! z : ∀ j ∈ t, b j = 0
  · exact b2 z ▸ zero_mem _
  obtain ⟨j, i, b0⟩ := z
  obtain ⟨n, q⟩ := (hS j).1 (tS i)
  have m' := smul_mem _ (b j)⁻¹ m
  have r := smul_mem _ (b j)⁻¹ (b1 j i)
  rw [smul_sub, inv_smul_smul₀ b0] at r
  refine (smul_mem_iff _ (inv_ne_zero b0)).1 (subset_span ⟨(hS _).2 ⟨n, ?_⟩, m'⟩)
  filter_upwards [q, h _ m', t.eventually_all.2 fun j i => ((hS j).1 (tS i)).elim fun n q => q.mono fun z o => (⟨_, o⟩ : ∃ a : C, T z j = a • j)] with z q1 q2 q3
  refine sub_eq_zero.1 (e _ (t.erase_ssubset i) _ (sub_mem q2 (smul_mem _ _ m')) ?_)
  simpa [smul_sub, q1] using sub_mem (span_induction (p := fun x _ => T z x ∈ span C (t.erase j : Set V)) (fun x o => (q3 x (t.mem_of_mem_erase o)).elim fun a u => u ▸ smul_mem _ _ (subset_span o)) (by simp)
    (fun _ _ _ _ a b => map_add (T z) _ _ ▸ add_mem a b) (fun _ _ _ a => ts z _ _ ▸ smul_mem _ _ a) r) (smul_mem _ (c n z) r)
open LieAlgebra LieModule in
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem a_y2 [CharZero C] [IsAlgClosed C] [FiniteDimensional C V] {L : Submodule C (End C V)} (br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) {x} (m : x ∈ L)
    (h : ∀ (S : Submodule C V) (k : ∀ y ∈ L, ∀ v ∈ S, y v ∈ S), (x.restrict (k x m)).trace C _ = finrank C S) : ∃ z ∈ L, ∀ a ∈ Algebra.adjoin C (L : Set (End C V)), IsNilpotent ((z - 1) * a) := by
  let g : LieSubalgebra C (End C V) := ⟨L, fun a b => br _ a _ b⟩
  have : FiniteDimensional C g := inferInstanceAs (FiniteDimensional C L)
  obtain ⟨r, r1, r2⟩ : ∃ r ∈ radical C g, (⟨x, m⟩ : g) - r ∈ ⁅(⊤ : LieIdeal C g), (⊤ : LieIdeal C g)⁆ := by
    have := VirtuallySolubleAction.sl_rad (C := C) (L := g)
    have : FiniteDimensional C (g ⧸ radical C g) := Module.Finite.quotient C (radical C g).toSubmodule
    obtain ⟨y, o⟩ := LieIdeal.mem_map_of_surjective (VirtuallySolubleAction.lieIdeal_quotient_map_surjective _) ((IsSemisimple.sSup_atoms_eq_top.ge.trans (sSup_le fun I a => (VirtuallySolubleAction.lie_self_eq_of_isAtom a).ge.trans ((LieSubmodule.lie_le_iff ..).2 fun y _ z _ => (VirtuallySolubleAction.lieIdeal_quotient_map_surjective _ y).elim fun y a => (VirtuallySolubleAction.lieIdeal_quotient_map_surjective _ z).elim fun z b =>
      a ▸ b ▸ LieHom.map_lie (VirtuallySolubleAction.sl_q (radical C g)) y z ▸ LieIdeal.mem_map (LieSubmodule.lie_mem_lie trivial trivial)))) (LieSubmodule.mem_top (VirtuallySolubleAction.sl_q (radical C g) ⟨x, m⟩)) :
      _ ∈ LieIdeal.map (VirtuallySolubleAction.sl_q _) ⁅(⊤ : LieIdeal C g), (⊤ : LieIdeal C g)⁆)
    exact ⟨⟨x, m⟩ - y, (VirtuallySolubleAction.sl_q0 (radical C g) _).1 (by rw [map_sub, o, sub_self]), by simp⟩
  obtain ⟨S, ⟨k, hk⟩, mx⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian C V) {S | (∀ y ∈ L, ∀ v ∈ S, y v ∈ S) ∧ ∃ k : ℕ, ∀ a ∈ Algebra.adjoin C (L : Set (End C V)), ∀ v ∈ S, (((r.1 - 1) * a) ^ k) v = 0} ⟨⊥, by simp, 0, by simp⟩
  let S' : LieSubmodule C g V := ⟨S, k _ (Subtype.prop _) _⟩
  have t (N : LieSubmodule C g V) : (toEnd C g N r).trace C _ = finrank C N := by
    have := VirtuallySolubleAction.mem_of_mem_lie_ideal_submodule (LinearMap.trace C N ∘ₗ (toEnd C g N).toLinearMap).ker (fun a _ b _ => by simp) r2
    exact (LinearMap.sub_mem_ker_iff.1 this).symm.trans (h N.toSubmodule fun y o _ => N.lie_mem (x := ⟨y, o⟩))
  obtain ⟨j, hj⟩ := hk
  obtain rfl | ne := eq_or_ne S ⊤
  · exact ⟨r, r.2, fun a o => ⟨j, LinearMap.ext fun v => hj a o v trivial⟩⟩
  have : Nontrivial (V ⧸ S') := Submodule.Quotient.nontrivial_iff.2 ne
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable C (radical C g) (V ⧸ S')
  let N := (weightSpaceOfIsLieTower C (V ⧸ S') χ : LieSubmodule C g _).comap (LieSubmodule.Quotient.mk' S')
  have le : S' ≤ N := fun v o => LieSubmodule.mem_comap.2 ((LieSubmodule.Quotient.mk_eq_zero S').2 o ▸ zero_mem _)
  have lt : S < N.toSubmodule := lt_of_le_of_ne le fun e => by
    obtain ⟨⟨⟨v⟩, o⟩, z⟩ := exists_ne (0 : weightSpace (V ⧸ S') χ)
    exact z (Subtype.ext ((LieSubmodule.Quotient.mk_eq_zero _).2 (e.ge o)))
  have q v (o : v ∈ N) : (r.1 - algebraMap _ _ (χ ⟨r, r1⟩)) v ∈ S := (Submodule.Quotient.eq S).1 ((mem_weightSpace ..).1 o ⟨r, r1⟩)
  have u := LinearMap.trace_comp_comm' ((r.1 - algebraMap _ _ (χ ⟨r, r1⟩)).restrict q) (Submodule.inclusion lt.le)
  replace u : (toEnd C g N r - χ ⟨r, r1⟩ • 1).trace C _ = (toEnd C g S' r - χ ⟨r, r1⟩ • 1).trace C _ := u
  simp only [map_sub, map_smul, t, LinearMap.trace_one, smul_eq_mul, ← one_sub_mul] at u
  rw [← eq_of_sub_eq_zero ((mul_eq_mul_left_iff.1 u).resolve_left (Nat.cast_injective.ne (finrank_lt_finrank_of_lt lt).ne')), map_one] at q
  exact absurd lt (mx _ ⟨fun y o _ => N.lie_mem (x := ⟨y, o⟩), j + 1, fun a o v i => hj a o _ (q _ (Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ N, a v ∈ N) (fun y o _ => N.lie_mem (x := ⟨y, o⟩)) (fun c _ => N.smul_mem c)
    (fun _ _ _ _ a b v i => add_mem (a v i) (b v i)) (fun _ _ _ _ a b v i => a _ (b v i)) o v i))⟩)
end
theorem character_mem_eigenvalues_pow {C Γ n : Type} [Field C] [IsAlgClosed C] [Monoid Γ] [Fintype n] [DecidableEq n] (ρ : Γ →* Matrix n n C) {a : ℕ} {θ : Γ →* C} (h : ⇑θ ∈ MatrixEntrySpan ρ ^ a) (e : Γ) : θ e ∈ {β : C | ∃ x ≠ 0, x ᵥ* ρ e = β • x} ^ a := by
  generalize hR : {β : C | _} = R
  let T : End C (Γ → C) := LinearMap.funLeft C C (e * ·)
  have ml (α β : C) (N : ℕ) : ∀ (i j : ℕ) f g, i + j = N → ((T - α • 1) ^ i : End C _) f = 0 → ((T - β • 1) ^ j : End C _) g = 0 → ((T - (α * β) • 1) ^ N : End C _) (f * g) = 0 := by
    induction N with
    | zero => intro i j f g o a _; obtain rfl : i = 0 := by omega
              simp [show f = 0 from a]
    | succ N ih =>
      rintro (_ | i) (_ | j) f g o a b
      any_goals simp [show f = 0 from a]
      · simp [show g = 0 from b]
      rw [pow_succ, End.mul_apply, show (T - (α * β) • 1 : End C _) (f * g) = (T - α • 1 : End C _) f * T g + α • (f * (T - β • 1 : End C _) g) from funext fun y => by simp [T]; ring, map_add, map_smul, ih _ j _ _ (by omega) a b, ih i (j + 1) _ _ (by omega) a, smul_zero, add_zero]
      rw [← End.mul_apply, (((Commute.refl T).sub_left ((Commute.one_left T).smul_left β)).pow_left _).eq, End.mul_apply, b, map_zero]
  have one : MatrixEntrySpan ρ ≤ ⨆ β ∈ R, T.maxGenEigenspace β := span_le.2 (Set.range_subset_iff.2 fun x => by
    let F : (n → C) →ₗ[C] Γ → C := .pi fun y => .proj x.2 ∘ₗ (ρ y).vecMulLinear
    have := (End.iSup_maxGenEigenspace_eq_top (ρ e).vecMulLinear).ge.trans (iSup_le (a := (⨆ β ∈ R, T.maxGenEigenspace β).comap F) fun β v o => (eq_or_ne v 0).elim (· ▸ zero_mem _) fun v0 => mem_iSup_of_mem β (mem_iSup_of_mem
      (hR.le ((End.hasEigenvalue_iff.2 ((End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (k := ⊤) (by simp)).1 fun z => v0 (z.le o))).exists_hasEigenvector.imp fun _ o => ⟨o.2, o.apply_eq_smul⟩))
      ((End.mem_maxGenEigenspace ..).2 (((End.mem_maxGenEigenspace ..).1 o).imp fun N o => (LinearMap.congr_fun (End.commute_pow_left_of_commute (f := F) (g := (ρ e).vecMulLinear - β • 1) (LinearMap.ext fun v => funext fun y => by simp [T, F]) N) v).trans
        ((congrArg F o).trans (map_zero F)))))) (mem_top (x := Pi.single x.1 1))
    exact (show F (Pi.single x.1 1) = (ρ · x.1 x.2) from funext fun y => by simp [F]) ▸ mem_comap.1 this)
  have all : MatrixEntrySpan ρ ^ a ≤ ⨆ β ∈ R ^ a, T.maxGenEigenspace β := by
    clear h
    induction a with
    | zero => exact one_le.2 (mem_iSup_of_mem 1 (mem_iSup_of_mem rfl ((End.mem_maxGenEigenspace ..).2 ⟨1, funext fun y => by simp [T]⟩)))
    | succ a ih =>
      refine (mul_le_mul' ih one).trans ?_
      simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, mul_le, End.mem_maxGenEigenspace]
      exact fun β b α o f ⟨i, u⟩ g ⟨j, v⟩ => mem_iSup_of_mem (α * β) (mem_iSup_of_mem (pow_succ R a ▸ Set.mul_mem_mul o b) ((End.mem_maxGenEigenspace ..).2 ⟨_, ml α β _ i j f g rfl u v⟩))
  by_contra o
  simpa using congrFun (disjoint_def.1 ((End.independent_maxGenEigenspace T).disjoint_biSup o) θ ((End.mem_maxGenEigenspace ..).2 ⟨1, funext fun y => by simp [T]⟩) (all h)) 1
end ProPGrothendieck.MonodromyTensorLemmas.A
