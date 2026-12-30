import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Ends
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch EndAndLeviPositions
namespace Side
variable {p N n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {S S' : Set (Pl K)} {A : Set (Pos K)} {𝓘 : Types} {v : Pl K}

theorem card_pos (F : CoordSubspace K N) (a) : (X.pos F a v).card = Module.finrank K F := EndAndLeviPositions.card_pos ..
theorem pos_mono {F F' : CoordSubspace K N} (h : F ≤ F') (a) : X.pos F a ≤ X.pos F' a := EndAndLeviPositions.pos_mono X h a
theorem pos_move (γ : GeneralLinearOver K N) (F a) : X.pos (CoordSubspace.move γ F) (X.emb γ * a) = X.pos F a :=
  funext fun v => pos_nat X (rat γ) a fun _ => mulVec_mem_baseChange_move _ F γ
theorem pos_tri (F : CoordSubspace K N) (a) {b : GA K N} (h : ∀ i j, j < i → ev v (b.val i j) = 0) : X.pos F (a * b) v = X.pos F a v := by
  refine eq_of_jump rfl fun i ⟨x, m, ne, z⟩ => ?_
  have e (j) (l : i ≤ j) : (b.val.map (ev v) *ᵥ x) j = ev v (b.val j i) * x i :=
    Fintype.sum_eq_single i fun k q => mul_eq_zero.2 (Or.imp (h j k) (z k) (by omega))
  have d := (Lc.evG v b).det_ne_zero
  rw [det_of_upperTriangular (M := (Lc.evG v b).val) fun i j => h i j] at d
  refine ⟨b.val.map (ev v) *ᵥ x, by simpa [mem_localSubspaceInFrame] using m, ?_, fun j l => by rw [e j l.le, h j i l, zero_mul]⟩
  rw [e i le_rfl]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.1 d i (Finset.mem_univ _)) ne

theorem isClosed_allows (fin : S.Finite) (h : X.IsSupp S A) (F : CoordSubspace K N) : IsClosed {a | X.Allows A F a} :=
  isClosed_iff_frequently.2 fun a f => let ⟨_, al, s⟩ := (f.and_eventually (eventually_spec (X := X) fin F a)).exists
    Or.imp_right (.imp_right (h _ · _ s)) al
theorem isSupp_allow (h : IsLev p S) : X.IsSupp S (X.allow S 𝓘) := fun _ ⟨⟨T, m, t⟩, i⟩ _ sp =>
  ⟨⟨T, m, spec_trans t sp⟩, fun T' s => by obtain rfl := EndAndLeviPositions.type_unique h s (spec_trans t sp); exact i _ (std_of_spec t sp s)⟩
theorem isSupp_lines (h : X.P ⊆ S) : X.IsSupp S (X.lines n) := fun _ t _ s => spec_trans t fun v m => s v (h m)
theorem _root_.ArtinAllFields.Cx.isProper_fam (e n) : IsProper n (fam e n) ∧ (fam e n).all = .univ := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp [fam, IsProper]
  | more n _ ih =>
    have a : Finset.range (n + 2) ∩ .range (n + 1) = .range (n + 1) := by simp
    refine ⟨⟨?_, ?_⟩, by simp [fam, step, ih.2]⟩ <;> rintro (m | ⟨b, -, m⟩)
    · exact ih.1.1 (by simpa using m)
    · cases b <;> simp [endType] at m
    · exact ih.1.2 (by rwa [Set.mem_setOf, a] at m)
    · cases b <;> simpa [endType] using congrArg Finset.card m

theorem type_unique (h : IsLev p S) {I T T'} (s : IsStd S I T) (t : X.HasType S I T') : T' = T := EndAndLeviPositions.type_unique h s t

theorem allow_diff (h : IsLev p S) (pr : IsProper n 𝓘) (E) :
    X.allow S (step n 𝓘 E) \ X.allow S (step n 𝓘 ∅) = {I | ∃ b ∈ E, IsStd S I (endType n b)} := by
  refine Set.ext fun I => ⟨fun ⟨a, no⟩ => by_contra fun c => no ⟨a.1, fun T s => Or.imp_right ?_ (a.2 T s)⟩, fun ⟨b, m, s⟩ =>
    ⟨⟨⟨_, end_all b E, std_type s⟩, fun T t => X.type_unique h s (std_type t) ▸ (end_std pr).2 m⟩, fun a => (end_std pr).1 (a.2 _ s)⟩⟩
  rintro ⟨b, m, rfl⟩; exact (c ⟨b, m, s⟩).elim

theorem isStd_iff_cell (h : IsLev p S) (b) (a : GA K (n + 1)) : IsStd S (X.pos (endSub n K b) a) (endType n b) ↔
    ∃ w ∈ supportedOnPlaces (Fin n) (X.cellPlaces S b), ∃ m w', ∃ u ∈ cong p K _, a = X.cell b w m * part S (rad true w') * part Sᶜ u :=
  ⟨EndAndLeviPositions.exists_cell X h, by rintro ⟨w, hw, m, w', u, -, rfl⟩; exact EndAndLeviPositions.isStd_cell X hw m w' u⟩

theorem end_flag_iff_mem_alive_leviVx (h : IsLev p S) (pr : IsProper n 𝓘) {b E} (hb : b ∈ E) {s : List (SubspaceFlagVertex K (n + 1))} (ne : s ≠ []) (sh : Shares s (endSub n K b)) (w m) :
    X.cell b w m ∈ X.alive (X.allow S (step n 𝓘 E)) s ↔ m.1 ∈ X.alive (X.allow S 𝓘) (s.map fun v => (leviVertex₂ b v).1) := by
  obtain ⟨v, mv⟩ := s.exists_mem_of_ne_nil ne
  have key {F} (q : F ∈ v.fl) := allows_cell X h pr hb (v.chain.total q (sh v mv)) w m
  have fl {u} (mu : u ∈ s) : (leviVertex₂ b u).1.fl = Submodule.map EndAndLeviPositions.pr '' u.fl := by simp only [leviVertex₂, if_pos (sh u mu)]; rfl
  refine ⟨fun al F' q => ?_, fun al F q => (key (q v mv)).2 (al _ (List.forall_mem_map.2 fun u mu => (fl mu).ge ⟨F, q u mu, rfl⟩))⟩
  replace q : ∀ u ∈ s, ∃ F ∈ u.fl, F.map EndAndLeviPositions.pr = F' := fun u mu => (fl mu).le (q (leviVertex₂ b u).1 (List.mem_map.2 ⟨u, mu, rfl⟩))
  by_contra no
  have near {u F} (mu : u ∈ s) (r : F ∈ u.fl) (e : F.map EndAndLeviPositions.pr = F') : Near b F := by
    subst e
    rcases near_of_total (u.chain.total r (sh u mu)) with rfl | rfl | q
    exacts [(no (.inl (by simp))).elim, (no (.inr (.inl (top_unique (comap_le_map ⊤))))).elim, q]
  obtain ⟨F, mF, rfl⟩ := q v mv
  refine no ((key mF).1 (al F fun u mu => ?_))
  obtain ⟨G, mG, e⟩ := q u mu
  exact (near mu mG e).ext (near mv mF rfl) e ▸ mG

variable (S) in
def _root_.ArtinAllFields.Cx.Carries {N₁ N₂} (k : ℕ) (y : Mat K N₁ N₂) (a₁ : GA K N₁) (a₂ : GA K N₂) : Prop :=
  ∀ v ∈ S, ∀ i (j : Fin N₁), j < k → ev v ((a₂⁻¹.val * y * a₁.val) i j) = if i.1 = j.1 then 1 else 0

theorem jump_of_carries {N₁ N₂ k} {y : Mat K N₁ N₂} {a₁ a₂ F} (c : Carries S k y a₁ a₂) (st : X.Stable S F y) :
    ∀ v ∈ S, ∀ i < k, ∀ h₁ h₂, Jump (localSubspaceInFrame X F.1 a₁ v) ⟨i, h₁⟩ → Jump (localSubspaceInFrame X F.2 a₂ v) ⟨i, h₂⟩ := by
  rintro v s i l h₁ h₂ ⟨x, m, ne, z⟩
  have e (j : Fin N₂) (q : i ≤ j) : ((a₂⁻¹.val * y * a₁.val).map (ev v) *ᵥ x) j = (if j.1 = i then 1 else 0) * x ⟨i, h₁⟩ := by
    rw [← c v s j ⟨i, h₁⟩ l]
    exact Fintype.sum_eq_single (⟨i, h₁⟩ : Fin N₁) fun t ne =>
      mul_eq_zero.2 (ne.lt_or_gt.imp (fun lt : t.1 < i => (c v s j t (by omega)).trans (if_neg (by omega))) (z t))
  refine ⟨(a₂⁻¹.val * y * a₁.val).map (ev v) *ᵥ x, ?_, by rwa [e _ le_rfl, if_pos rfl, one_mul],
    fun j (q : i < j.1) => by rw [e j q.le, if_neg q.ne', zero_mul]⟩
  rw [mem_localSubspaceInFrame, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a₂.mul_inv, Matrix.one_mul, Matrix.map_mul, ← mulVec_mulVec]
  exact st v s _ m

theorem pos_stable {y : Mat K N N} {a₁ a₂ F} (c : Carries S N y a₁ a₂) (st : X.Stable S F y) (h : IsLev p S) (hv : v ∈ S) :
    X.pos F.1 a₁ v = X.pos F.2 a₂ v := by
  have j := X.jump_of_carries c st
  obtain ⟨⟨_, -, -, x⟩, _, -, -, y⟩ := squeeze h fun v m => dom_of_jump le_rfl le_rfl j v m N le_rfl
  simp only [lo_of_subset (pos_subset ..) le_rfl, EndAndLeviPositions.card_pos] at x y
  exact eq_of_jump (y.antisymm x) fun i => j v hv i i.2 _ _

theorem allows_down {y : Mat K (n + 1) n} {a₁ a₂ F} (c : Carries S (n + 1) y a₁ a₂) (st : X.Stable S F y) (h : IsLev p S) (pr : IsProper n 𝓘)
    (al : X.Allows (X.allow S (step n 𝓘 ∅)) F.1 a₁) : X.Allows (X.allow S 𝓘) F.2 a₂ :=
  (dom_of_jump n.le_succ le_rfl fun v m i l => X.jump_of_carries c st v m i (by omega)).down h al

theorem allows_up {y : Mat K n (n + 1)} {a₁ a₂ F} (c : Carries S n y a₁ a₂) (st : X.Stable S F y) (h : IsLev p S) (pr : IsProper n 𝓘)
    (al : X.Allows (X.allow S 𝓘) F.1 a₁) : X.Allows (X.allow S (step n 𝓘 .univ)) F.2 a₂ :=
  (dom_of_jump le_rfl n.le_succ (X.jump_of_carries c st)).up h al

theorem allows_bar {y : Mat K (n + 1) (n + 1)} {a₁ a₂ F} (c : Carries S n y a₁ a₂) (st : X.Stable S F y) (h : IsLev p S) (pr : IsProper n 𝓘)
    (al : X.Allows (X.allow S (step n 𝓘 ∅)) F.1 a₁) : X.Allows (X.allow S (step n 𝓘 .univ)) F.2 a₂ :=
  (dom_of_jump n.le_succ n.le_succ (X.jump_of_carries c st)).allows h le_rfl le_rfl (fun _ _ _ l e _ a => .up (e ▸ IsAllowedType.down a) l) al

theorem allows_mirror (h : IsLev p S) (pos : n ≠ 0) (pr : IsProper n 𝓘) (E) (F : CoordSubspace K (n + 1)) (m : GA K n × GA K 1) :
    X.Allows (X.allow S (step n 𝓘 E)) F (levi m) ↔ (F ≤ endSub n K true ∨ endSub n K false ≤ F) ∧ (∀ b, F = endSub n K b → b ∈ E) ∧
      X.Allows (X.allow S 𝓘) (F.map (LinearMap.funLeft K K Fin.castSucc)) m.1 := EndAndLeviPositions.mirror X h pos pr E F m

end ArtinAllFields.Cx.Side
