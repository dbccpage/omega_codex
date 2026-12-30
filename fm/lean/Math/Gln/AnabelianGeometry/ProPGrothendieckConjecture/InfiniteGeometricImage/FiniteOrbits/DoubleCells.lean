import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.FrattiniQuotient

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology Multiplicative ProPGrothendieck.SO.M ProPGrothendieck.SO.SurfaceGraphMultiplier AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {u : MulAut Y.Q} {v : ℤ_[p]ˣ} {x y : Y.Q} {μ : Set Y.Q → ℚ_[p]} {S : Set Y.Q}
theorem sk_m {g} : g ∈ DoubleCosetsMeeting x y S ↔ ∃ c ∈ Cyc x, ∃ s ∈ S, ∃ d ∈ Cyc y, c * s * d = g := ⟨by rintro ⟨_, ⟨c, a, s, b, rfl⟩, d, e, rfl⟩; exact ⟨c, a, s, b, d, e, rfl⟩, fun ⟨c, a, s, b, d, e, h⟩ => ⟨_, ⟨c, a, s, b, rfl⟩, d, e, h⟩⟩
theorem sk_le : S ⊆ DoubleCosetsMeeting x y S := fun s m => sk_m.2 ⟨1, one_mem _, s, m, 1, one_mem _, by simp⟩
theorem mul_mul_mem_doubleCosetsMeeting {c d g} (a : c ∈ Cyc x) (b : d ∈ Cyc y) (m : g ∈ DoubleCosetsMeeting x y S) : c * g * d ∈ DoubleCosetsMeeting x y S := by
  obtain ⟨c', a', s, n, d', b', rfl⟩ := sk_m.1 m
  exact sk_m.2 ⟨_, mul_mem a a', s, n, _, mul_mem b' b, by group⟩
theorem sk_eq (h : ∀ c ∈ Cyc x, ∀ d ∈ Cyc y, ∀ s ∈ S, c * s * d ∈ S) : DoubleCosetsMeeting x y S = S := subset_antisymm (fun _ m => let ⟨c, a, s, b, d, e, o⟩ := sk_m.1 m; o ▸ h c a d e s b) sk_le
theorem doubleCosetsMeeting_idem : DoubleCosetsMeeting x y (DoubleCosetsMeeting x y S) = DoubleCosetsMeeting x y S := sk_eq fun _ a _ b _ => mul_mul_mem_doubleCosetsMeeting a b
theorem sk_df {T} (h : DoubleCosetsMeeting x y S = S) : DoubleCosetsMeeting x y (S \ DoubleCosetsMeeting x y T) = S \ DoubleCosetsMeeting x y T := sk_eq fun c a d b s m => ⟨h ▸ mul_mul_mem_doubleCosetsMeeting a b (sk_le m.1), fun o => m.2 (by simpa [mul_assoc] using mul_mul_mem_doubleCosetsMeeting (inv_mem a) (inv_mem b) o)⟩
theorem sk_cl (h : IsClopen S) : IsClopen (DoubleCosetsMeeting x y S) := have c := fun z : Y.Q => (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers z)).isCompact
  ⟨(((c x).mul h.1.isCompact).mul (c y)).isClosed, h.2.mul_left.mul_right⟩
theorem sk_co {W : Subgroup Y.Q} (o : IsOpen (W : Set Y.Q)) (g : Y.Q) : IsClopen ((W : Set Y.Q) * {g}) := ⟨((W.isClosed_of_isOpen o).isCompact.mul isCompact_singleton).isClosed, o.mul_right⟩
theorem sk_mc {W : Subgroup Y.Q} {g z : Y.Q} : z ∈ (W : Set Y.Q) * {g} ↔ z * g⁻¹ ∈ W := by simp
theorem sk_e (x : Y.Q) : ∃ ε : Multiplicative ℤ_[p] →* Y.Q, Continuous ε ∧ ε (ofAdd 1) = x ∧ ε.range = Cyc x ∧ ∀ (φ : Y.Q →* Y.Q) w, Continuous φ → AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x w (φ x) → ∀ z, φ (ε (ofAdd z)) = ε (ofAdd (w * z)) := by
  obtain ⟨ε, c, e, r, -⟩ := (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 x
  refine ⟨ε, c, e, r, fun φ w d ⟨δ, d1, d2, d3⟩ => as_all (isClosed_eq (d.comp c) (c.comp (continuous_const_mul w))) (by simp) fun z o => ?_⟩
  simp [ofAdd_add, mul_add, o, e, ← d3, as_all (P := fun z => ε (ofAdd z) = δ (ofAdd z)) (isClosed_eq c d1) (by simp) (fun z o => by simp [ofAdd_add, o, e, d2]) w]
theorem padicPower_pow_apply (c : Continuous u) (h : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x v (u x)) (n : ℕ) : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x (v ^ n : ℤ_[p]ˣ) ((u ^ n) x) := n.rec (by simpa using padicPower_one_self h) fun n o => by
  simpa [pow_succ'] using padicPower_trans h (padicPower_map u.toMonoidHom c o)
theorem sk_sq (h : IsPowerScaling u v x y) (n : ℕ) : IsPowerScaling (u ^ n) (v ^ n) x y := ⟨by rw [← pow_mul, mul_comm, pow_mul]; exact C.hasMultiplier_pow h.1 n, padicPower_pow_apply h.1.1 h.2.1 n, padicPower_pow_apply h.1.1 h.2.2 n⟩
theorem image_cyc_eq_of_padicPower (c : Continuous u) (h : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x v (u x)) : u '' Cyc x = Cyc x := by
  obtain ⟨ε, -, -, r, k⟩ := sk_e x
  replace k := k u.toMonoidHom _ c h
  exact r ▸ Set.ext fun g => ⟨by rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨_, (k z).symm⟩, by rintro ⟨z, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (k (↑v⁻¹ * toAdd z)).trans (by simp)⟩⟩
theorem sk_im (h : IsPowerScaling u v x y) : u '' DoubleCosetsMeeting x y S = DoubleCosetsMeeting x y (u '' S) := by rw [DoubleCosetsMeeting, Set.image_mul, Set.image_mul, image_cyc_eq_of_padicPower h.1.1 h.2.1, image_cyc_eq_of_padicPower h.1.1 h.2.2]; rfl
theorem stabilizes_of_isOpen_of_mapsTo {W : Subgroup Y.Q} (o : IsOpen (W : Set Y.Q)) (h : ∀ g ∈ W, u g ∈ W) : C.IsOpenInvariant u W := by
  have := W.quotient_finite_of_isOpen o
  have := Subgroup.relIndex_mul_index (show W ≤ W.comap u.toMonoidHom from h)
  rw [Subgroup.index_comap_of_surjective _ u.surjective, mul_eq_right₀ W.index_ne_zero_of_finite, Subgroup.relIndex_eq_one] at this
  exact ⟨o, fun g => ⟨@this g, h g⟩⟩
theorem image_rightCoset_eq {W : Subgroup Y.Q} (k : C.IsOpenInvariant u W) (g : Y.Q) : u '' ((W : Set Y.Q) * {g}) = W * {u g} := Set.ext (u.surjective.forall.2 fun z => by
  rw [u.injective.mem_set_image, sk_mc, sk_mc, ← map_inv, ← map_mul, k.2])
theorem measure_biUnion_clopen_eq_sum {ν : Set Y.Q → ℚ_[p]} (h : ∀ S T, IsClopen S → IsClopen T → Disjoint S T → ν (S ∪ T) = ν S + ν T) {J : Type} (s : Finset J) {A : J → Set Y.Q} (c : ∀ i, IsClopen (A i)) (d : (s : Set J).PairwiseDisjoint A) : ν (⋃ i ∈ s, A i) = ∑ i ∈ s, ν (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h ∅ ∅ isClopen_empty isClopen_empty (by simp)
  | insert i s n ih => rw [Finset.set_biUnion_insert, Finset.sum_insert n, h _ _ (c i) (isClopen_biUnion_finset fun i _ => c i) (Set.disjoint_iUnion₂_right.2 fun j m => d (by simp) (by simp [m]) fun e => n (e ▸ m)), ih (d.subset (by simp))]
theorem sk_n (h : IsIntersectionMeasure I x y μ) {W : Subgroup Y.Q} (o : IsOpen (W : Set Y.Q)) {g} {N : ℕ} (n : N ≠ 0) (a : x ^ N ∈ W) (b : g * y ^ N * g⁻¹ ∈ W) (k : x ∈ Subgroup.normalizer (W : Set Y.Q))
    (i : ∀ i j i' j' : Fin N, x ^ i.1 * g * y ^ j.1 * (x ^ i'.1 * g * y ^ j'.1)⁻¹ ∈ W → (i, j) = (i', j')) : μ (DoubleCosetsMeeting x y (W * {g})) = I W (x ^ N) (g * y ^ N * g⁻¹) := by
  have cy : ∀ (z : Y.Q) (H : Subgroup Y.Q), IsOpen (H : Set Y.Q) → z ^ N ∈ H → ∀ c ∈ Cyc z, ∃ i : Fin N, c * (z ^ i.1)⁻¹ ∈ H := fun z H o m c r => Set.mem_iUnion.1 (closure_minimal (t := ⋃ i : Fin N, {c | c * (z ^ i.1)⁻¹ ∈ H}) (by
    rintro _ ⟨t, rfl⟩
    refine Set.mem_iUnion.2 ⟨⟨(t % N).toNat, by have := Int.emod_lt_of_pos t (b := N) (by omega); omega⟩, show _ * _ ∈ (H : Set Y.Q) from Set.mem_of_eq_of_mem ?_ (zpow_mem m (t / N))⟩
    rw [mul_inv_eq_iff_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg (Int.emod_nonneg t (by omega)), Int.mul_ediv_add_emod])
    (isClosed_iUnion_of_finite fun i => (H.isClosed_of_isOpen o).preimage (continuous_mul_const _)) r)
  have e : ∀ i j : ℕ, μ (W * {x ^ i * g * y ^ j}) = μ (W * {g}) := fun i j => j.rec (i.rec (by simp) fun i o' => by
      rw [← o', ← (h.2.2 _ (sk_co o (x ^ i * g * y ^ 0))).1]
      exact congrArg μ (Set.ext fun z => by simpa [pow_succ', mul_assoc] using (k (x⁻¹ * z * (x ^ i * g)⁻¹)).symm)) fun j o' => by
    rw [← o', ← (h.2.2 _ (sk_co o (x ^ i * g * y ^ j))).2.1, mul_assoc (W : Set Y.Q), Set.singleton_mul_singleton, pow_succ, mul_assoc _ _ y]
  rw [← h.2.1 W g N o a b, show DoubleCosetsMeeting x y (W * {g}) = ⋃ z ∈ (Finset.univ : Finset (Fin N × Fin N)), (W : Set Y.Q) * {x ^ z.1.1 * g * y ^ z.2.1} from Set.ext fun z => ?_,
    measure_biUnion_clopen_eq_sum h.1 _ (fun _ => sk_co o _) fun z _ z' _ m => Set.disjoint_left.2 fun t r s => m (i _ _ _ _ (by simpa [mul_assoc] using mul_mem (inv_mem (sk_mc.1 r)) (sk_mc.1 s)))]
  · simp only [e]; simp [sq, mul_comm]
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, sk_mc, sk_m]
  refine ⟨?_, fun ⟨⟨i, j⟩, m⟩ => ⟨_, pow_mem (self_mem_cyc₆ x) i.1, (x ^ i.1)⁻¹ * z * (y ^ j.1)⁻¹, (pow_mem k i.1 _).2 (by simpa [mul_assoc] using m), _, pow_mem (self_mem_cyc₆ y) j.1, by group⟩⟩
  rintro ⟨c, r, s, m, d, t, rfl⟩
  obtain ⟨i, r⟩ := cy x W o a c r
  obtain ⟨j, t⟩ := cy y (W.comap (MulAut.conj g).toMonoidHom) (o.preimage (show Continuous fun z => g * z * g⁻¹ by fun_prop)) b d t
  exact ⟨(i, j), by simpa [mul_assoc] using mul_mem r ((pow_mem k i.1 _).1 (mul_mem m t))⟩
theorem sk_cs {V : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup V) (h : ∀ w ∈ V, ∀ s ∈ S, w * s ∈ S) : ∃ T : Finset Y.Q, ↑T ⊆ S ∧ (S.Nonempty → T.Nonempty) ∧ ∀ ν : Set Y.Q → ℚ_[p], (∀ S T, IsClopen S → IsClopen T → Disjoint S T → ν (S ∪ T) = ν S + ν T) → ν S = ∑ t ∈ T, ν (V * {t}) := by
  have := V.quotient_finite_of_isOpen cr.1
  have n := C.normal_of_Cr cr
  have f := (Set.finite_range (Quotient.out : Y.Q ⧸ V → _)).inter_of_left S
  have k : ∀ s ∈ S, ∃ t ∈ f.toFinset, s * t⁻¹ ∈ V := fun s m => have := n.mem_comm (QuotientGroup.eq.1 (QuotientGroup.out_eq' (s : Y.Q ⧸ V))); ⟨_, f.mem_toFinset.2 ⟨⟨_, rfl⟩, by simpa using h _ (inv_mem this) s m⟩, this⟩
  refine ⟨f.toFinset, fun t m => (f.mem_toFinset.1 m).2, fun ⟨s, m⟩ => (k s m).imp fun _ o => o.1, fun ν a => (congrArg ν (Set.ext fun z => ?_)).trans (measure_biUnion_clopen_eq_sum a _ (fun _ => sk_co cr.1 _) fun t m t' m' e => Set.disjoint_left.2 fun z r s => e ?_)⟩
  · simp only [Set.mem_iUnion, sk_mc, exists_prop]
    exact ⟨k z, fun ⟨t, m, o⟩ => by simpa using h _ o t (f.mem_toFinset.1 m).2⟩
  obtain ⟨⟨q, rfl⟩, -⟩ := f.mem_toFinset.1 m
  obtain ⟨⟨q', rfl⟩, -⟩ := f.mem_toFinset.1 m'
  exact congrArg _ (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 (n.mem_comm (by simpa using mul_mem (inv_mem (sk_mc.1 s)) (sk_mc.1 r)))))
theorem sk_v {V : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup V) {z} : z ∈ DoubleCosetsMeeting x y (V * S) ↔ ∃ w ∈ V, w * z ∈ DoubleCosetsMeeting x y S := ⟨fun m => by
  obtain ⟨c, a, _, ⟨w, b, s, e, rfl⟩, d, f, rfl⟩ := sk_m.1 m
  exact ⟨_, (C.normal_of_Cr cr).conj_mem _ (inv_mem b) c, sk_m.2 ⟨c, a, s, e, d, f, by group⟩⟩, fun ⟨w, b, m⟩ => by
  obtain ⟨c, a, s, e, d, f, o⟩ := sk_m.1 m
  exact sk_m.2 ⟨c, a, _, ⟨_, (C.normal_of_Cr cr).conj_mem' _ (inv_mem b) c, s, e, rfl⟩, d, f, by rw [← inv_mul_cancel_left w z, ← o]; group⟩⟩
theorem sk_sat {V O : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup O) (le : V ≤ O) : ∀ w ∈ V, ∀ s ∈ DoubleCosetsMeeting x y (O * S), w * s ∈ DoubleCosetsMeeting x y (O * S) := fun w a s m => let ⟨r, b, o⟩ := (sk_v cr).1 m; (sk_v cr).2 ⟨_, mul_mem b (inv_mem (le a)), by simpa using o⟩
end ProPGrothendieck.SO.FiniteOrbits₃
