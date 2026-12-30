import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Cone

noncomputable section

namespace ArthurParameters.Ambient.Pair

open RamanujanBound

open Filter
open scoped MatrixGroups

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b : ℕ} {𝒯 : Kind F k n} {U : Set (Pair 𝒯)} {f : Marked 𝒯 → k}
  {B : Lat F.O F.K n}

theorem IsForm.extend_component (h : IsForm U a b f) (l : a < b) (l' : b < F.q * a) (u : Closed U) (B : Lat F.O F.K n) :
    ∃ (e : ℕ) (g : _), IsForm (U ∪ {z | z.LiesOnComponent B}) (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ m, m.pair ∈ U → g m = f m ^ F.p ^ e := by
  classical
  obtain ⟨ι, _, c, i⟩ := exists_embeds (𝒯 := 𝒯) l l' B
  have w := h.mono (Set.inter_subset_left (t := {z | z.LiesOnComponent B}))
  obtain ⟨e, _, g⟩ := i.eventually_eval l.pos (u.inter (closed_between _ B)) Set.inter_subset_right one_pos w.of_eq
  obtain ⟨G, d, g⟩ := exists_homogeneous (fun j => (i.isForm j).mono Set.inter_subset_right) l.pos (w.pow (F.p ^ e)) g
  exact ⟨e, fun m => if m.pair ∈ U then f m ^ F.p ^ e else G.eval (c · m), .union ((h.pow _).congr (by simp +contextual))
    ((isForm_eval i.isForm d).congr fun m o => by split_ifs with t; exacts [g m ⟨t, o⟩, rfl]) u (closed_between _ _), by simp +contextual⟩

theorem IsForm.extend (h : IsForm U a b f) (l : a < b) (l' : b < F.q * a) (u : Closed U) (I : Finset (Lat F.O F.K n))
    (all : ∀ z, z ∈ U ∨ ∃ B ∈ I, z.LiesOnComponent B) : ∃ (e : ℕ) (g : _), IsForm .univ (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ m, m.pair ∈ U → g m = f m ^ F.p ^ e := by
  induction I using Finset.cons_induction generalizing U a b f with
  | empty => exact ⟨0, f, (h.mono fun z _ => by simpa using all z).of_eq, by simp⟩
  | cons B I _ ih =>
    obtain ⟨e, g, h, p⟩ := h.extend_component l l' u B
    have := pow_pos F.p_pos e
    obtain ⟨e', g', h, q⟩ := ih h (by gcongr) (by nlinarith) (u.union (closed_between _ _)) (by simpa [or_assoc] using all)
    exact ⟨e + e', g', h.of_eq, fun m t => by rw [q m (.inl t), p m t]; ring⟩

variable (Γ : Subgroup SL(n, F.K))

structure IsModular (a b : ℕ) (f : Marked 𝒯 → k) : Prop extends IsForm .univ a b f where
  invariant : ∀ γ ∈ Γ, ∀ m, f (γ • m) = f m

variable {Γ} in
theorem IsModular.eq_zero (h : IsModular Γ a b f) {m m' : Marked 𝒯} {γ} (g : γ ∈ Γ) (e : γ • m.pair = m'.pair) : f m = 0 ↔ f m' = 0 := by
  rw [← h.invariant γ g m, h.weight.eq_zero (m' := γ • m) trivial e]

variable [IsSmallLattice Γ]

theorem IsForm.poincare (h : IsForm U a b f) (l : a < b) (l' : b < F.q * a) (u : Closed U) (o : ∀ z ∈ U, z.LiesOnComponent B) {J : Set (Lat F.O F.K n)}
    (meet : ∀ C ∈ J, ∃ z : Pair 𝒯, z.LiesOnComponent B ∧ z.LiesOnComponent C) (supp : ∀ m C, m.pair ∈ U → f m ≠ 0 → m.pair.LiesOnComponent C → C ∈ J) :
    ∀ᶠ e : ℕ in atTop, ∃ g, IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ (∀ m, m.pair ∈ U → g m = f m ^ F.p ^ e) ∧
      ∀ m, g m ≠ 0 → ∃ γ ∈ Γ, ∀ C, (γ • m.pair).LiesOnComponent C → C ∈ J := by
  classical
  obtain ⟨e, g, w, v⟩ := (union (U := {z | ∃ C ∈ Jᶜ, z.LiesOnComponent C}) (f := fun m => if m.pair ∈ U then f m else 0) (h.congr (by simp +contextual))
    (zero.congr fun m ⟨C, j, c⟩ => by split_ifs with t; exacts [(by_contra fun z => j (supp m C t z c) : f m = 0).symm, rfl]) u (closed_components Jᶜ)).extend
    l l' (u.union (closed_components _)) (.Icc (B.scale 1) (B.scale (-1))) fun z => (em' (z.top ∈ J)).imp (fun j => .inr ⟨_, j, z.on_top⟩)
      fun j => let ⟨_, p, q⟩ := meet _ j; ⟨_, p.mem_Icc q, z.on_top⟩
  have s {m C} (z : g m ≠ 0) (c : m.pair.LiesOnComponent C) : C ∈ J := by
    by_contra j
    obtain ⟨t, z⟩ : m.pair ∈ U ∧ f m ≠ 0 := by simpa [v m (.inr ⟨C, j, c⟩)] using z
    exact j (supp m C t z c)
  let P m := ∑ᶠ γ : Γ, g (γ.1 • m)
  have form : IsForm .univ (F.p ^ e * a) (F.p ^ e * b) P := of_components fun C => by
    have fin := (Finset.Icc ((B.scale 1).scale 1) ((B.scale (-1)).scale (-1))).finite_toSet.preimage (f := fun γ : Γ => γ.1 • C)
      fun γ _ δ _ (e : γ.1 • C = δ.1 • C) => inv_mul_eq_one.1 <| Subtype.ext <| IsSmallLattice.small _ (γ⁻¹ * δ).2 C <| by
        simpa [mul_smul, ← e] using C.scale_anti (by simp : (0 : ℤ) ≤ 4)
    refine (sum (I := fin.toFinset) fun γ _ => w.smul γ.1).congr fun m c => (Finset.sum_apply ..).trans (finsum_eq_sum_of_support_subset _ fun γ z => ?_).symm
    obtain ⟨_, p, q⟩ := meet _ (s z (on_smul.2 c))
    simpa using Finset.Icc_subset_Icc Lat.scale_le_self (Lat.scale_le_iff.1 Lat.scale_le_self) (p.mem_Icc q)
  filter_upwards [eventually_ge_atTop e] with _ le
  obtain ⟨j, rfl⟩ := exists_add_of_le le
  refine ⟨P ^ F.p ^ j, ⟨(form.pow _).of_eq, fun γ i m => congrArg (· ^ F.p ^ j : k → k) ?_⟩, fun m t => ?_, fun m z => ?_⟩
  · simpa [mul_smul] using finsum_comp_equiv (.mulRight (⟨γ, i⟩ : Γ)) (f := fun δ => g (δ.1 • m))
  · simp only [P, Pi.pow_apply]
    have one (γ : Γ) (z : g (γ.1 • m) ≠ 0) : γ = 1 := by
      obtain ⟨_, p, q⟩ := meet _ (s z (γ.1 • m).pair.on_top)
      rw [Marked.pair_smul] at q
      exact Subtype.ext (eq_one_of_on γ.2 p q (o _ t) (γ.1 • m.pair).on_top)
    rw [finsum_eq_single (fun γ : Γ => g (γ.1 • m)) 1 fun γ => not_imp_comm.1 (one γ)]
    simp [v m (.inl t), t, pow_add, pow_mul]
  · obtain ⟨γ, z⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero (ne_zero_pow (pow_ne_zero j F.p_ne_zero) z))
    exact ⟨γ, γ.2, fun _ => s z⟩

theorem IsForm.eventually_modular (h : IsForm {z | z.LiesOnComponent B} a b f) (l : a < b) (l' : b < F.q * a) :
    ∀ᶠ e : ℕ in atTop, ∃ g, IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ m, m.pair.LiesOnComponent B → g m = f m ^ F.p ^ e :=
  (h.poincare Γ l l' (closed_between _ _) (fun _ => id) (J := {C | ∃ z : Pair 𝒯, z.LiesOnComponent B ∧ z.LiesOnComponent C}) (fun _ => id)
    fun _ _ o _ c => ⟨_, o, c⟩).mono fun _ => .imp fun _ => .imp_right And.left

theorem exists_peak (l : a < b) (l' : b < F.q * a) (z : Pair 𝒯) : ∃ (e : ℕ) (g : Marked 𝒯 → k),
    IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ g z.mark ≠ 0 ∧ ∀ m, g m ≠ 0 → ∃ γ ∈ Γ, z.Near (γ • m.pair) := by
  obtain ⟨_, _, c, h⟩ := exists_embeds (𝒯 := 𝒯) l l' z.top
  obtain ⟨i, n⟩ := h.ne (m := z.mark) z.on_top
  have o : {z} ⊆ {w : Pair 𝒯 | w.LiesOnComponent z.top} := Set.singleton_subset_iff.2 z.on_top
  obtain ⟨e, g, w, p, q⟩ := (((h.isForm i).mono o).poincare Γ l l' (fun h => h.closed_eq (w := fun _ => z) ⟨Affine.spanned_const _, Affine.spanned_const _⟩) o
    (J := {C | z.LiesOnComponent C}) (fun _ c => by exact ⟨z, z.on_top, c⟩) fun m C (e : m.pair = z) _ c => e ▸ c).exists
  exact ⟨e, g, w, p z.mark rfl ▸ pow_ne_zero _ n, fun m z => (q m z).imp fun _ => .imp_right near_iff.2⟩

theorem IsForm.exists_modular (h : IsForm U a b f) (l : a < b) (l' : b < F.q * a) (u : Closed U)
    (inv : ∀ γ ∈ Γ, ∀ m : Marked 𝒯, m.pair ∈ U → (γ • m).pair ∈ U ∧ f (γ • m) = f m) :
    ∃ (e : ℕ) (g : _), IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ m, m.pair ∈ U → g m = f m ^ F.p ^ e := by
  obtain ⟨S, s⟩ := exists_components 𝒯 Γ
  suffices ∃ (e : ℕ) (g : _), IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ B ∈ S, ∀ m, m.pair ∈ U → m.pair.LiesOnComponent B → g m = f m ^ F.p ^ e by
    obtain ⟨e, g, w, v⟩ := this
    refine ⟨e, g, w, fun m t => ?_⟩
    obtain ⟨γ, i, s⟩ := s _ _ m.pair.on_top
    rw [← w.2 γ i, v _ s _ (inv γ i m t).1 (on_smul.2 m.pair.on_top), (inv γ i m t).2]
  clear s
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, 0, ⟨zero, by simp⟩, by simp⟩
  | cons B S _ ih =>
    obtain ⟨e, g, w, v⟩ := ih
    have := pow_pos F.p_pos e
    have := F.charP_closed k
    have form := ((h.pow (F.p ^ e)).add ((const (-1)).mul (w.mono U.subset_univ)).of_eq).mono (Set.inter_subset_left (t := {z | z.LiesOnComponent B}))
    obtain ⟨j, g', w', p, q⟩ := (form.poincare Γ (by gcongr) (by nlinarith) (u.inter (closed_between _ _)) (fun _ => And.right)
      (J := {C | (∃ z : Pair 𝒯, z.LiesOnComponent B ∧ z.LiesOnComponent C) ∧ ∀ γ ∈ Γ, γ • C ∉ S}) (fun _ => And.left) fun m C t n o => ⟨⟨_, t.2, o⟩, fun γ i s => n <| by
        simp [← w.2 γ i m, v _ s _ (inv γ i m t.1).1 (on_smul.2 o), (inv γ i m t.1).2]⟩).exists
    refine ⟨e + j, g ^ F.p ^ j + g', ⟨((w.pow _).add w'.1).of_eq, fun γ i m => by simp [w.2 γ i, w'.2 γ i]⟩,
      (Finset.forall_mem_cons ..).2 ⟨fun m t o => ?_, fun C s m t o => ?_⟩⟩
    · simp [p m ⟨t, o⟩, ← add_pow_char_pow, pow_add, pow_mul]
    · suffices g' m = 0 by simp [this, v C s m t o, pow_add, pow_mul]
      by_contra n
      obtain ⟨γ, i, q⟩ := q m n
      exact (q _ (on_smul.2 o)).2 _ (inv_mem i) (by simpa)

end ArthurParameters.Ambient.Pair
