import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E]
variable (p) in
def smG (N : Subgroup E) (Λ : Type) : Prop := ∀ T O : Subgroup E, IsOpen (T : Set E) → IsOpen (O : Set E) → N ⊓ T ≤ O → ∃ x : Λ → E, (∀ i, x i ∈ T) ∧ ∀ M, O ⊓ T ≤ M → (∀ i, x i ∈ M) → (∀ g ∈ T, g ^ p ∈ M) → T ≤ M
theorem Sm_mono₂ {B B' : Subgroup (padicAbsGaloisGroup p)} (l : B ≤ B') (h : HasFewCyclicDegreePExtensions B) : HasFewCyclicDegreePExtensions B' := h.imp fun _ h H => le_trans (Set.encard_le_encard fun _ o => And.intro o.1 fun σ m => o.2 σ (l m)) (h H)
theorem small_map_of_small_range {f : E →* padicAbsGaloisGroup p} (c : Continuous f) (h : HasFewCyclicDegreePExtensions f.range) {N : Subgroup E} {Λ : Type} [Finite Λ] (g : smG p N Λ) : HasFewCyclicDegreePExtensions (N.map f) := by
  classical
  obtain ⟨D, h⟩ := h
  have := Fintype.ofFinite Λ
  refine ⟨D * Fintype.card (Λ → Multiplicative (ZMod p)), fun H => by_contra fun n => ?_⟩
  obtain ⟨F, l, e⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift F to Finset (H →* Multiplicative (ZMod p)) using Set.finite_of_encard_eq_coe (k := _ + 1) e
  obtain ⟨x, m, g⟩ := g (H.toSubgroup.comap f) (⨅ φ ∈ F, ((φ : H →* _).ker.map H.toSubgroup.subtype).comap f) (H.isOpen.preimage c) (by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun φ o => (H.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {1}).preimage (l o).1)).preimage c)
    (le_iInf₂ fun φ o t m => ⟨⟨_, m.2⟩, (l o).2 _ ⟨t, m.1, rfl⟩, rfl⟩)
  have := Finset.card_le_mul_card_image_of_maps_to (s := F) (t := Finset.univ) (f := fun φ i => φ ⟨_, m i⟩) (fun _ _ => Finset.mem_univ _) D fun b _ => by
    obtain o | ⟨ψ, o⟩ := (F.filter fun φ => (fun i => φ ⟨_, m i⟩) = b).eq_empty_or_nonempty
    · simp [o]
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine (Set.encard_le_encard_of_injOn (f := (· / ψ)) (fun φ q => ?_) (div_left_injective.injOn)).trans (h H)
    obtain ⟨o, o'⟩ := Finset.mem_filter.1 o
    obtain ⟨q, q'⟩ := Finset.mem_filter.1 q
    refine ⟨(continuous_of_discreteTopology (f := fun z : _ × _ => z.1 / z.2)).comp ((l q).1.prodMk (l o).1), ?_⟩
    rintro σ ⟨t, s⟩
    obtain ⟨τ, u, v⟩ := g (((φ.eqLocus ψ).map H.toSubgroup.subtype).comap f) (fun t m => by
      obtain ⟨a, u, v⟩ := iInf₂_le (f := fun φ (_ : φ ∈ F) => ((φ : H →* _).ker.map H.toSubgroup.subtype).comap f) φ q m.1
      obtain ⟨a', u', v'⟩ := iInf₂_le (f := fun φ (_ : φ ∈ F) => ((φ : H →* _).ker.map H.toSubgroup.subtype).comap f) ψ o m.1
      obtain rfl : a = a' := Subtype.ext (v.trans v'.symm)
      exact ⟨a, (u : _ = _).trans (u' : _ = _).symm, v⟩) (fun i => ⟨⟨_, m i⟩, congrFun (q'.trans o'.symm) i, rfl⟩) (fun t m => ⟨⟨_, m⟩ ^ p, by
        have : ∀ z : Multiplicative (ZMod p), z ^ p = 1 := fun z => by simpa using pow_card_eq_one (x := z)
        show _ = _
        rw [map_pow, map_pow, this, this], (map_pow f t p).symm⟩) (show f t ∈ H.toSubgroup from s ▸ σ.2)
    obtain rfl : τ = σ := Subtype.ext (v.trans s)
    exact div_eq_one.2 u
  rw [Set.encard_coe_eq_coe_finsetCard] at e
  exact (Nat.lt_succ_self _).not_ge ((Nat.cast_injective (R := ℕ∞) e.symm).trans_le this)
omit [TopologicalSpace E] in
theorem exists_choice_mem_subgroup_rel {Λ : Type} (T : Subgroup E) (R : Λ → E → Prop) : ∃ x : Λ → E, ∀ i, x i ∈ T ∧ ∀ t ∈ T, R i t → R i (x i) := by
  refine (Classical.skolem (p := fun i y => y ∈ T ∧ ∀ t ∈ T, R i t → R i y)).1 fun i => (em (∃ t ∈ T, R i t)).elim (fun ⟨t, a, b⟩ => ⟨t, a, fun _ _ _ => b⟩) fun o => ⟨1, one_mem _, fun t a b => (o ⟨t, a, b⟩).elim⟩
omit hp in
theorem smG_quotient (N : Subgroup E) : smG p N (E ⧸ N) := fun T O _ _ l => by
  obtain ⟨x, h⟩ := exists_choice_mem_subgroup_rel T fun (q : E ⧸ N) t => (t : E ⧸ N) = q
  refine ⟨x, fun i => (h i).1, fun M a b _ t m => ?_⟩
  have k := mul_mem (inv_mem (h t).1) m
  simpa using mul_mem (b t) (a ⟨l ⟨QuotientGroup.eq.1 ((h t).2 t m rfl), k⟩, k⟩)
theorem exists_one_add_pow_eq_cubic_remainder {R : Type} [Ring R] (x : R) (m : ℕ) : ∃ r, (1 + x) ^ m = 1 + m • x + m.choose 2 • x ^ 2 + x ^ 3 * r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, e⟩ := ih
    exact ⟨m.choose 2 • 1 + r * (1 + x), by rw [pow_succ, e, show (m + 1).choose 2 = m + m.choose 2 by rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right], add_smul, add_smul, one_smul]; noncomm_ring⟩
variable [IsTopologicalGroup E] [CompactSpace E]
omit hp in
theorem exists_index_inter_le_open_of_directed {ι : Type} [Nonempty ι] {K : ι → Set E} (c : ∀ i, IsClosed (K i)) (d : Directed (· ⊇ ·) K) {N T O : Subgroup E} (t : IsOpen (T : Set E)) (o : IsOpen (O : Set E)) (l : N ⊓ T ≤ O)
    (h : ∀ g, (∀ i, g ∈ K i) → g ∈ N) : ∃ i, ∀ g ∈ T, g ∈ K i → g ∈ O ⊓ T :=
  (CompatibilityTheory.exists_subset_nhds_of_compactSpace d c (U := O ∪ Tᶜ) fun g m => (o.union (T.isClosed_of_isOpen t).isOpen_compl).mem_nhds ((em (g ∈ T)).elim (fun q => .inl (l ⟨h g (Set.mem_iInter.1 m), q⟩)) .inr)).imp
    fun _ s _ m q => ⟨(s q).resolve_right (not_not.2 m), m⟩
theorem boundedRank_ker_padicInt_generalLinearGroup (p2 : p ≠ 2) {k : ℕ} {π : E →* GL (Fin k) ℤ_[p]} (c : Continuous π) : smG p π.ker (Bool × Matrix (Fin k) (Fin k) (ZMod p)) := fun T O t o l => by
  classical
  let K : ℕ → Set E := fun n => {g | ∃ C, (π g).1 = 1 + (p : ℤ_[p]) ^ n • C}
  let Q : ℕ → E → Matrix (Fin k) (Fin k) (ZMod p) → Prop := fun n g A => ∃ C, (π g).1 = 1 + (p : ℤ_[p]) ^ n • C ∧ C.map PadicInt.toZMod = A
  have kk : ∀ n g, g ∈ K n ↔ ∀ i j, ‖((π g).1 - 1) i j‖ ≤ (p : ℝ) ^ (-n : ℤ) := fun n g => by
    simp only [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact ⟨fun ⟨C, e⟩ i j => ⟨C i j, by simp [e]⟩, fun h => by choose C h using h; exact ⟨.of C, eq_add_of_sub_eq' (Matrix.ext h)⟩⟩
  obtain ⟨n, hn⟩ := exists_index_inter_le_open_of_directed (K := K) (fun n => by
    rw [show K n = ⋂ i, ⋂ j, {g | ‖((π g).1 - 1) i j‖ ≤ (p : ℝ) ^ (-n : ℤ)} from Set.ext fun g => by simp only [kk, Set.mem_iInter]; rfl]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (((Units.continuous_val.comp c).sub continuous_const).matrix_elem i j).norm continuous_const)
    (Antitone.directed_ge (antitone_nat_of_succ_le fun n g ⟨C, e⟩ => ⟨(p : ℤ_[p]) • C, by rw [e, pow_succ, mul_smul]⟩)) t o l fun g h => Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => norm_le_zero_iff.1
      (le_of_forall_pos_le_add fun ε e => (PadicInt.exists_pow_neg_lt p e).elim fun n q => (((kk n g).1 (h n) i j).trans q.le).trans_eq (zero_add _).symm)))
  have q1 : ∀ n g g' A, Q n g A → Q n g' A → g'⁻¹ * g ∈ K (n + 1) := by
    rintro n g g' A ⟨C, e, a⟩ ⟨C', e', a'⟩
    have : ∀ i j, (p : ℤ_[p]) ∣ (C - C') i j := fun i j => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
      exact congrFun₂ (a.trans a'.symm) i j
    choose D h using this
    refine ⟨(π g'⁻¹).1 * .of D, ?_⟩
    rw [map_mul, Units.val_mul, show (π g).1 = (π g').1 + (p : ℤ_[p]) ^ (n + 1) • .of D by
      rw [e, e', pow_succ, mul_smul, add_assoc, ← smul_add, show C = C' + (p : ℤ_[p]) • .of D from eq_add_of_sub_eq' (Matrix.ext h)], mul_add, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_smul_comm]
  have q2 : ∀ n g A, Q (n + 1) g A → Q (n + 2) (g ^ p) A := by
    rintro n g A ⟨C, e, rfl⟩
    obtain ⟨r, h⟩ := exists_one_add_pow_eq_cubic_remainder ((p : ℤ_[p]) ^ (n + 1) • C) p
    obtain ⟨d, hd⟩ := hp.out.dvd_choose_self two_ne_zero (hp.out.two_le.lt_of_ne' p2)
    refine ⟨C + (p : ℤ_[p]) • (((d : ℤ_[p]) * p ^ n) • C ^ 2 + (p : ℤ_[p]) ^ (2 * n) • (C ^ 3 * r)), ?_, Matrix.ext fun i j => by simp⟩
    rw [map_pow, Units.val_pow_eq_pow_val, e, h, hd, smul_pow, smul_pow, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    match_scalars <;> ring
  obtain ⟨x, h⟩ := exists_choice_mem_subgroup_rel T fun (i : Bool × _) g => if i.1 then Q 0 g i.2 else ∃ n, Q (n + 1) g i.2 ∧ ∀ n', ∀ g' ∈ T, Q (n' + 1) g' i.2 → n ≤ n'
  refine ⟨x, fun i => (h i).1, fun M a b d g m => ?_⟩
  have st : ∀ n, ∀ g ∈ T, g ∈ K n → ∃ u ∈ M ⊓ T, u⁻¹ * g ∈ K (n + 1) := fun n g m ⟨C, e⟩ => by
    rcases n with _ | n
    · exact ⟨_, ⟨b _, (h _).1⟩, q1 _ _ _ _ ⟨C, e, rfl⟩ ((h (true, _)).2 g m ⟨C, e, rfl⟩)⟩
    have ex : ∃ n, ∃ g ∈ T, Q (n + 1) g (C.map PadicInt.toZMod) := ⟨n, g, m, C, e, rfl⟩
    obtain ⟨g', m', e'⟩ := Nat.find_spec ex
    obtain ⟨n', u, v⟩ := (h (false, _)).2 g' m' ⟨_, e', fun n' g m q => Nat.find_min' ex ⟨g, m, q⟩⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (v n g m ⟨C, e, rfl⟩)
    refine ⟨x (false, C.map PadicInt.toZMod) ^ p ^ j, pow_mem (Subgroup.mem_inf.2 ⟨b _, (h _).1⟩) _, q1 _ _ _ _ ⟨C, e, rfl⟩ ?_⟩
    change Q _ (x (false, C.map PadicInt.toZMod)) (C.map PadicInt.toZMod) at u
    generalize x (false, C.map PadicInt.toZMod) = y at u ⊢
    generalize C.map PadicInt.toZMod = A at u ⊢
    clear * - u q2
    induction j with
    | zero => simpa using u
    | succ j ih => rw [pow_succ, pow_mul]; exact q2 _ _ _ ih
  have : ∀ n, ∃ u ∈ M ⊓ T, u⁻¹ * g ∈ K n := fun n => by
    induction n with
    | zero => exact ⟨1, one_mem _, (π g).1 - 1, by simp⟩
    | succ n ih =>
      obtain ⟨u, s, v⟩ := ih
      obtain ⟨w, s', v'⟩ := st n _ (mul_mem (inv_mem s.2) m) v
      exact ⟨u * w, mul_mem s s', by simpa [mul_assoc] using v'⟩
  obtain ⟨u, s, v⟩ := this n
  simpa using mul_mem s.1 (a (hn _ (mul_mem (inv_mem s.2) m) v))
end ProPGrothendieck.CurvesOverTowers
