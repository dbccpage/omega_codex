import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.UnipotentUntwist

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Seeds PartialClassEmbedding
open GaussianFoundations.TestsBoundedBy (even)
open scoped ENNReal NNReal

theorem exists_unmove (d b : ℕ) [NeZero d] : ∃ C : ℕ, ∀ {P R V : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {X : Model P d} {H}
    {T : Test (X.self.all.axes H)} {u v : X.self.Fn → Module.End R V} (h : IsAction (secs X) u) (k : IsAction (secs X) v) {j N η x}, T.IsPlain → v = (u <| QuaternionForms.move j ·) →
      IsLattice u N → T.Has (k.exact H 1).hom C N η x → T.Has (h.exact H 1).hom b N (C * η) x := by
  obtain ⟨L, eq⟩ : ∃ L : ℝ≥0, ∀ η, more d (Test.wider d b) * (2 ^ (d + 1) * (3 * d + 5) * η) = L * η := by simp only [← mul_assoc]; exact ⟨_, fun _ => rfl⟩
  obtain ⟨C, far, cost⟩ := ((eventually_ge_atTop (more d (Test.wider d b) + width d)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (L + (sumCost d + 1) * (1 + L)))).exists
  refine ⟨C, fun {P R V _ _ _ _ _ _ X H T u v} h k j N η x plain e lattice has => ?_⟩
  subst e
  have fair := (has.isNearlyRegularLattice_of_has ((IsAction.keeps _).2 fun _ _ _ m => lattice _ (smul_mem_sections₃ _ (fn_mem m)))).mono (le_self_add.trans far) le_rfl
  have same : (k.exact H 1).hom.comp (X.self.all.axes H).toSpace.ring = (h.exact H 1).hom.comp (X.self.all.axes H).toSpace.ring := MvPolynomial.ringHom_ext (by simp) fun i => by
    rw [RingHom.comp_apply, RingHom.comp_apply, show (X.self.all.axes H).toSpace.ring (.X i) = _ from (X.self.all.axes H).toSpace.ring_x i]
    simp only [IsAction.hom_eq _ ((X.self.all.axes H).mem i)]
    exact congrArg u (smul_center (Subring.mem_center_iff.2 fun s => (axis_commute i s).symm) _)
  obtain ⟨y, test⟩ := (plain.acts (h.exact H 1)).exists_has ((IsAction.keeps _).2 fun _ _ _ m => lattice _ (fn_mem m)) ⟨fair.1, same ▸ fair.2⟩
  rw [eq] at test
  have near := (has.mono (le_add_self.trans far) le_rfl).unique ((test.mono le_add_self le_rfl).move (k := h) plain j (k.exact H 1))
  refine (test.congr (δ := ‖y - x‖₊) le_rfl).mono le_self_add (NNReal.coe_le_coe.1 ?_)
  push_cast at near ⊢
  grw [Real.norm_eq_abs, abs_sub_comm, near, ← cost]; exact le_of_eq (by ring)

namespace Pairing

theorem Contacts.State.off {P : Type} [Divisors P] {d} {X : Model P d} {S : Pairing X} {C : S.Contacts} (s : C.State) : S.Off (.range even) s.p.ker :=
  .of_lies fun f m => (s.on.rel f m).mono (disjoint_halves.mono_right s.subset).subset_compl_left

theorem Product.Starts.zone {P R N : Type} [Divisors P] {d} {X : Model P d} {H} [Ring R] [BigLength R] [AddCommGroup N] [Module R N] {S : Pairing X} [Module S.Φ N]
    [SMulCommClass S.Φ R N] {Q : S.Product R N} {A i} {φ : X.self.Fn →ₒ X.self.Fn} {mem : ∀ {D s}, s ∈ secs X D → φ s ∈ allDegreeSections X} {j : Zone X A} {δ core η ℓ W W' r f}
    {M : Deg H → _} (s : Q.Starts (.of even φ mem) δ core η ℓ W W' r f M) (e : ∀ a, j.hom a = QuaternionForms.move (.trans i even) (φ a)) : Q.Starts j δ core η ℓ W W' r f M :=
  ⟨fun _ _ t m => by simp only [e, ← move_twice, move_hom φ i]; exact s.1 _ (smul_mem_sections₃ _ m), s.2, s.3, s.4, s.5, s.6⟩

theorem exists_plain (d b : ℕ) [NeZero d] : ∃ C : ℕ, ∀ {P R N : Type} [Divisors P] {X : Model P d} {H} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup N] [Module R N]
    {S : Pairing X} [Module S.Φ N] [SMulCommClass S.Φ R N] {Q : S.Product R N} {T : Test (X.self.all.axes H)} {A i} {φ : X.self.Fn →ₒ X.self.Fn}
    {mem : ∀ {D s}, s ∈ secs X D → φ s ∈ allDegreeSections X} {j : Zone X A} {θ : Twist X} {δ core η ℓ a K W W' r f M}, letI g := (convex P).polar H
      T.IsPlain → θ.IsUnipotent → (∀ a, j.hom a = QuaternionForms.move (.trans i even) (φ a)) → S.Off A W' → Q.Passes T j δ core η ℓ a C K θ W W' r → ∀ o : S.Off (.range even) W',
        Q.Starts (.of even φ mem) δ core η ℓ W W' r f M → (∀ n ≤ K, ParametrisedFamilies.gauge R (M (n • g + δ • g)) (Q.whole W') ≤ r * ℓ n + f) →
          T.Has ((Q.isAction_left (.of even φ mem) o).exact H 1).hom b (fun D => (M (D + δ • g)).map (Q.whole W').mkQ) (C * (K * f)) a := by
  obtain ⟨B, under_move_image⟩ := exists_unmove d b
  obtain ⟨C, untwist⟩ := exists_untwist d B
  refine ⟨C + B * C, fun {P R N _ X H _ _ _ _ _ S _ _ Q T A i φ mem j θ δ core η ℓ a K W W' r f M} plain unipotent e off passes o s size => ?_⟩
  have lattice {A} {j : Zone X A} (o : S.Off A W') (s : Q.Starts j δ core η ℓ W W' r f M) :
      IsLattice (Q.onX W' j) fun D => (M (D + δ • (convex P).polar H)).map (Q.whole W').mkQ := fun _ _ t m _ ⟨v, x, e⟩ =>
    ⟨_, s.1 t (by simpa using m) v x, e ▸ (onQuot_mk (Q.whole_keeps (o.keeps (j.x_mem m).1 (j.x_mem m).2)) v).symm⟩
  exact (under_move_image (Q.isAction_left (.of even φ mem) o) (Q.isAction_left j off) (j := i) plain (funext fun a => by simp only [Product.onX, e, ← move_twice, move_hom φ i]; rfl) (lattice o s)
    (untwist (h := Q.isAction_left j off) plain unipotent (lattice off (s.zone e)) ((passes off (s.zone e) size).mono le_self_add le_rfl))).mono le_rfl
      (by rw [← mul_assoc]; gcongr; simp)

end Pairing

end FormsAsCovers.Summit.Diagonal
