import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CompositionFactors
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.MonoidCharacters
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity.TraceLinearMaps
open LocalSystemEquidistribution GenericPurity PushforwardCyclotomicCharacter
variable {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A]
theorem sm (X Y : LadicGaloisSystem l A) : ∃ S : LadicGaloisSystem l A, (∀ g, M X g = 1 → M Y g = 1 → M S g = 1) ∧ ∀ g, rt S g = rt X g + rt Y g := by
  let e := (finSumFinEquiv (m := X.d) (n := Y.d)).symm
  refine ⟨mk ⟨⟨fun g => (fromBlocks (M X g) 0 0 (M Y g)).submatrix e e, by simp⟩, fun a b => by simp [submatrix_mul_equiv, fromBlocks_multiply]⟩ fun i j => ?_, fun g a b => ?_, fun g => ?_⟩
  · change (fun g => fromBlocks (M X g) 0 0 (M Y g) (e i) (e j)) ∈ _
    rcases e i with i | i <;> rcases e j with j | j
    exacts [gm X i j, zero_mem _, zero_mem _, gm Y i j]
  · change (fromBlocks (M X g) 0 0 (M Y g)).submatrix e e = 1; simp [a, b]
  · refine ps_inj (zero_notMem_system_eigenvalues _ _) (by simp [zero_notMem_system_eigenvalues]) 0 fun n _ => ?_
    rw [ps_add, powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow]
    exact (e.sum_comp fun i => fromBlocks (M X (g ^ n)) 0 0 (M Y (g ^ n)) i i).trans (by simp [trace])
theorem smL (L : List (LadicGaloisSystem l A)) : ∃ S : LadicGaloisSystem l A, (∀ g, (∀ T ∈ L, M T g = 1) → M S g = 1) ∧ ∀ g, rt S g = (L.map (rt · g)).sum := by
  induction L with
  | nil => exact ⟨mk (d := 0) 1 fun i => i.elim0, fun _ _ => rfl, fun g => Multiset.card_eq_zero.1 (card_system_eigenvalues _ g)⟩
  | cons X L ih =>
    obtain ⟨Y, a, b⟩ := ih
    obtain ⟨S, c, d⟩ := sm X Y
    exact ⟨S, fun g h => c g (h X (by simp)) (a g fun T hT => h T (by simp [hT])), fun g => by simp [d, b]⟩
theorem cp (X : LadicGaloisSystem l A) (g) : (X.ρ g).val.charpoly = ((rt X g).map fun x => Polynomial.X - Polynomial.C x).prod :=
  (IsAlgClosed.splits (M X g).charpoly).eq_prod_roots_of_monic (charpoly_monic _)
theorem trace_eq_sum_eigenvalues₂ (X : LadicGaloisSystem l A) (g) : (M X g).trace = (rt X g).sum := by rw [← ps_one, powerSum_eigenvalues_eq_trace_pow, pow_one]
theorem trL (L : List (LadicGaloisSystem l A)) (g) : (L.map (rt · g)).sum.sum = ∑ i : Fin L.length, (M (L.get i) g).trace := by
  induction L with
  | nil => simp
  | cons X L ih => rw [List.map_cons, List.sum_cons, Multiset.sum_add, ih, ← trace_eq_sum_eigenvalues₂]; exact (Fin.sum_univ_succ fun i : Fin (L.length + 1) => (M ((X :: L).get i) g).trace).symm
theorem _root_.PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.lin_holds : Lin := by
  intro l _ A _ _
  refine ⟨fun R R' => ⟨tensorSystem R (dual R'), finProdFinEquiv.symm, fun g => rfl⟩, fun R => ?_, fun H N R h hi => ?_⟩
  · obtain ⟨L, a, b⟩ := cons R
    refine ⟨L, fun T hT => ⟨(a T hT).1, fun g hg => M_one.2 ((a T hT).2 g (M_one.1 hg)), ?_⟩, fun g => ?_, fun T ⟨s, _, R', h⟩ => ?_⟩
    · obtain ⟨S, -, c⟩ := smL (L.erase T)
      exact ⟨S, fun g => by rw [cp, cp, cp, b, c, ((List.perm_cons_erase hT).map _).sum_eq]; simp⟩
    · rw [cp, b]; clear a b
      induction L with
      | nil => simp
      | cons X L ih => simp [ih, cp X]
    · obtain ⟨L', a', b'⟩ := cons R'
      have e : ∀ g, rt R g = ((T :: L').map (rt · g)).sum := fun g => by
        rw [List.map_cons, List.sum_cons, ← b', rt, ← M_eq, h, Polynomial.roots_mul (h g ▸ (charpoly_monic _).ne_zero)]; rfl
      have a'' : ∀ X ∈ T :: L', X.Simple := List.forall_mem_cons.2 ⟨s, fun X hX => (a' X hX).1⟩
      let X : Fin (T :: L').length ⊕ Fin L.length → LadicGaloisSystem l A := Sum.elim (T :: L').get L.get
      have hs : ∀ j, (X j).Simple := by rintro (j | j); exacts [a'' _ (List.get_mem _ j), (a _ (List.get_mem _ j)).1]
      have := MonoidCharacterIndependence.ind (fun j => (X j).d) (fun j => M (X j)) (fun j => (hs j).1) (fun j => (hs j).2) (Sum.elim 1 (-1)) 1 (.inl ⟨0, by simp⟩) (by rw [map_one]; exact isUnit_one) fun w => by
        have := congrArg Multiset.sum ((e w).symm.trans (b w))
        rw [trL, trL] at this
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply, one_mul, mul_one, neg_mul, Finset.sum_neg_distrib]
        exact add_neg_eq_zero.2 this
      by_contra! hc
      rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, nsmul_one, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      · exact this (Finset.mem_univ _) fun _ => rfl
      rintro (j | j) hj
      · rfl
      obtain ⟨g, hg⟩ := hc _ (List.get_mem L j)
      refine (hg ?_).elim
      rw [cp, cp, ps_inj (zero_notMem_system_eigenvalues T g) (zero_notMem_system_eigenvalues (L.get j) g) 0 fun n _ => by rw [powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow]; exact ((Finset.mem_filter.1 hj).2 _).symm]
  · refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have := MonoidCharacterIndependence.ind (fun j => (R j).d) (fun j => (M (R j)).comp H.subtype) (fun j => (h j).1) (fun j => by rw [← (h j).2, Set.image_eq_range]; rfl) c 1 i (by simp)
      fun w => by simpa [M_eq] using congrFun hc w
    rwa [Finset.sum_eq_single_of_mem i (by simp) fun j hj hn => by exact (hn (hi (funext (Finset.mem_filter.1 hj).2))).elim] at this
end PadicSections.G.FunctionFieldLanglands.GenericPurity.TraceLinearMaps
