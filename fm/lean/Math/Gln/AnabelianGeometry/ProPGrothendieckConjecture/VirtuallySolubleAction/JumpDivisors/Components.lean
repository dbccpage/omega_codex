import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.DerivedGroupFixedValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.BoundedFunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Translation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.IndependentForms

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Filter Topology Multiplicative MvPowerSeries TensorProduct Matrix
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
theorem span_range_characters_eq_top {A : Type} [CommGroup A] [Finite A] : Submodule.span ℂ_[p] (Set.range fun ζ : A →* ℂ_[p] => ⇑ζ) = ⊤ := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have e := (MonoidHom.toHomUnitsMulEquiv.trans (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ_[p]).some).toEquiv
  have := Fintype.ofFinite A
  have := Fintype.ofEquiv _ e.symm
  exact (linearIndependent_monoidHom A ℂ_[p]).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_congr e, Module.finrank_fintype_fun_eq_card])
theorem norm_sub_sum_boundedFunction_le {φ} (m : φ ∈ BoundedCharacterFunctions p V) : ∃ C : ℝ, ∀ (n : ℕ) (a : Fin n → ℂ_[p]) (ψ : Fin n → Pt p V) (ω : Pt p V) ε, Continuous ω → (∀ j, Continuous (ψ j)) → (∀ y, ‖ω y - ∑ j, a j * ψ j y‖ ≤ ε) → ‖φ ω - ∑ j, a j * φ (ψ j)‖ ≤ C * ε := by
  induction m using Submodule.span_induction with
  | mem φ m =>
    obtain ⟨b, h⟩ := m
    refine ⟨1, fun n a ψ ω ε c d e => le_of_tendsto' ((h ω c).sub (tendsto_finsetSum _ fun j _ => (h _ (d j)).const_mul (a j))).norm fun k => ?_⟩
    simp only [Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by simpa using (norm_nonneg _).trans (e 1)) fun y _ => ?_
    simp only [mul_left_comm (a _), ← Finset.mul_sum, ← mul_sub]
    exact norm_mul_le_of_le (IsUltrametricDist.norm_intCast_le_one _ _) (e y)
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ s t =>
    obtain ⟨C, s⟩ := s
    obtain ⟨D, t⟩ := t
    refine ⟨C + D, fun n a ψ ω ε c d e => ?_⟩
    simpa only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, add_sub_add_comm] using norm_add_le_of_le (s n a ψ ω ε c d e) (t n a ψ ω ε c d e)
  | smul r _ _ s =>
    obtain ⟨C, s⟩ := s
    refine ⟨‖algebraMap _ ℂ_[p] r‖ * C, fun n a ψ ω ε c d e => ?_⟩
    simpa only [Pi.smul_apply, Algebra.smul_def, mul_left_comm (a _), ← Finset.mul_sum, ← mul_sub, mul_assoc] using norm_mul_le_of_le le_rfl (s n a ψ ω ε c d e)
theorem pow_mem_ch {s : Pt p V} (m : s ∈ FiniteOrderCharacters₂ p V) (n : ℕ) : s ^ n ∈ FiniteOrderCharacters₂ p V := by
  convert IsLocallyConstant.comp m (· ^ n) using 0; exact iff_of_eq (congrArg IsLocallyConstant (funext fun _ => MonoidHom.pow_apply ..))
variable [IsTopologicalGroup V]
section
variable [CompactSpace V]
theorem exists_sum_finiteOrderCharacters_eq {D : Subgroup V} (o : IsOpen (D : Set V)) (c : commutator V ≤ D) (F : V ⧸ D → ℂ_[p]) : ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (ζ : Fin n → Pt p V), (∀ j, ζ j ∈ FiniteOrderCharacters₂ p V ∧ D ≤ (ζ j).ker) ∧ ∀ y : V, F y = ∑ j, a j * ζ j y := by
  have := Subgroup.Normal.of_commutator_le _ c
  have := D.quotient_finite_of_isOpen o
  let _ : CommGroup (V ⧸ D) := { QuotientGroup.Quotient.group D with mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 c).1.1 }
  obtain ⟨n, a, g, e⟩ := Submodule.mem_span_set'.1 ((span_range_characters_eq_top (p := p)).ge (Submodule.mem_top (x := F)))
  choose ζ z using fun j => (g j).2
  have k : ∀ j, D ≤ ((ζ j).comp (QuotientGroup.mk' D)).ker := fun j y m => (congrArg (ζ j) ((QuotientGroup.eq_one_iff y).2 m)).trans (map_one _)
  exact ⟨n, a, _, fun j => ⟨mem_finiteOrderCharacters_of_isOpen_le_ker o (k j), k j⟩, fun y => by simp [← e, ← z]⟩
omit [IsTopologicalGroup V] in
theorem norm_continuous_character_le_one {s : Pt p V} (c : Continuous s) (y) : ‖s y‖ ≤ 1 := by
  obtain ⟨m, -, b⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  have h : ‖s (y * m)‖ ≤ ‖s m‖ := b trivial
  have g : ‖s 1‖ ≤ ‖s m‖ := b trivial
  rw [map_mul, norm_mul] at h
  rw [map_one, norm_one] at g
  nlinarith
theorem eq_zero_of_finite_order_points {φ} (m : φ ∈ BoundedCharacterFunctions p V) {χ s : Pt p V} (c : Continuous χ) (d : Continuous s) (h : ∀ ζ ∈ FiniteOrderCharacters₂ p V, s.ker ≤ ζ.ker → φ (χ * ζ) = 0) : φ (χ * s) = 0 := by
  obtain ⟨C, b⟩ := norm_sub_sum_boundedFunction_le m
  refine norm_le_zero_iff.1 (ge_of_tendsto (f := fun ε : ℝ => C * ε) (x := 𝓝[>] 0) (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi (0 : ℝ)) tendsto_id).const_mul C) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_))
  have l : ∀ a b, ‖s (a * b) - s a‖ ≤ ‖s b - 1‖ := fun a b => by rw [map_mul, ← mul_sub_one, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_continuous_character_le_one d a)
  let D : Subgroup V := ⟨⟨⟨{y | ‖s y - 1‖ < ε}, fun {a b} u v => by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((l a b).trans_lt v) u)⟩, by simpa⟩, fun {a} u => by simpa [norm_sub_rev (1 : ℂ_[p])] using (l a⁻¹ a).trans_lt u⟩
  have k : s.ker ≤ D := fun y o => show ‖s y - 1‖ < ε by simpa [show s y = 1 from o]
  obtain ⟨n, a, ζ, z, f⟩ := exists_sum_finiteOrderCharacters_eq (p := p) (D := D) (isOpen_lt (d.sub continuous_const).norm continuous_const) (Subgroup.commutator_le.2 fun a _ b _ => k (y1_cm s a b)) fun q => s q.out
  have := b n a (χ * ζ ·) (χ * s) ε (c.mul d) (fun j => c.mul (z j).1.continuous) fun y => by
    obtain ⟨w, o⟩ := QuotientGroup.mk_out_eq_mul D y
    simp only [MonoidHom.mul_apply, mul_left_comm (a _), ← Finset.mul_sum, ← mul_sub, ← f, o]
    exact (norm_mul_le_of_le (norm_continuous_character_le_one c y) ((norm_sub_rev _ _).trans_le ((l y w).trans (le_of_lt w.2)))).trans_eq (one_mul _)
  simpa [fun j => h _ (z j).1 (k.trans (z j).2)] using this
end
variable {S : Set (Pt p V)}
theorem exists_prime_generic_point_of_pd (v : HasFreeFiniteRankHomology p V) (a : IsPrimeDivisorOfDisc S) : ∃ (f : Br p V) (Ψ : ContinuousCharacterPoint p V), Prime f ∧ IsGenericPointOf S Ψ.1 ∧ (∀ g, vl Ψ g = 0 ↔ f ∣ g) ∧ (∀ χ ∈ S, Continuous χ) ∧ ∀ Φ : ContinuousCharacterPoint p V, Φ.1 ∈ S ↔ vl Φ f = 0 := by
  obtain ⟨-, -, gp, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p V v
  obtain ⟨f, q, rfl⟩ := (pd _).1 a
  obtain ⟨Ψ, e⟩ := gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
  have e' : ∀ g, vl Ψ g = 0 ↔ f ∣ g := fun g => (SetLike.ext_iff.1 e g).trans Ideal.mem_span_singleton
  have m : ∀ Φ : ContinuousCharacterPoint p V, Φ.1 ∈ Subtype.val '' {Ψ | vl Ψ f = 0} ↔ vl Φ f = 0 := fun Φ => Subtype.val_injective.mem_set_image
  have m0 := (m Ψ).2 ((e' f).2 dvd_rfl)
  refine ⟨f, Ψ, q, ⟨m0, Ψ.2, fun R t => ?_⟩, e', by rintro _ ⟨Φ, -, rfl⟩; exact Φ.2, m⟩
  obtain ⟨g, ⟨Φ, u, n⟩, w⟩ := Ti_iff_exists_nonvanishing_function.1 t
  exact w Ψ m0 fun o => n (Ideal.mem_of_dvd (RingHom.ker (vl Φ)) ((e' g).1 o) ((m Φ).1 u))
variable (S) in
def stabiliserTranslationKernel : Set V := {y | ∀ r ∈ FiniteOrderCharacters₂ p V, (∀ χ ∈ S, χ * r ∈ S) → r y = 1}
theorem mul_mem_of_trivial_on_stabiliserTranslationKernel (v : HasFreeFiniteRankHomology p V) (a : IsPrimeDivisorOfDisc S) {s : Pt p V} (c : Continuous s) (h : ∀ y ∈ stabiliserTranslationKernel S, s y = 1) : ∀ χ ∈ S, χ * s ∈ S := by
  have := v.1
  obtain ⟨⟨φ, m, rfl⟩, -⟩ := a
  exact fun χ o => ⟨o.1.mul c, eq_zero_of_finite_order_points m o.1 c fun ζ z k => ((mem_submonoid_of_forall_eq_one ⟨⟨{r | r ∈ FiniteOrderCharacters₂ p V ∧ ∀ χ ∈ {ψ : Pt p V | Continuous ψ ∧ φ ψ = 0}, χ * r ∈ {ψ : Pt p V | Continuous ψ ∧ φ ψ = 0}},
    fun a b => ⟨a.1.mul b.1, fun χ c => mul_assoc χ _ _ ▸ b.2 _ (a.2 χ c)⟩⟩, .const 1, by simp⟩ (fun _ u => u.1) z fun y u => k (h y fun r a b => u r ⟨a, b⟩)).2 χ o).2⟩
theorem additive_eq_zero_on_stabiliserTranslationKernel (v : HasFreeFiniteRankHomology p V) (a : IsPrimeDivisorOfDisc S) {R : Pt p V → Prop} (t : HoldsOffThinSet R) {c : V → ℂ_[p]} (k : Continuous c) (ad : ∀ u v, c (u * v) = c u + c v)
    (h : ∀ s ∈ FiniteOrderCharacters₂ p V, (∀ y, c y = 0 → s y = 1) → ∀ χ, IsGenericPointOf S χ → ¬ R (χ * s)) : ∀ y ∈ stabiliserTranslationKernel S, c y = 0 := fun y b => by
  have := v.1
  obtain ⟨-, ⟨_, _⟩, -, -, -, tr⟩ := boundedRingNoetherianFactorial_holds p V v
  obtain ⟨f, Ψ, q, g, e, ct, m⟩ := exists_prime_generic_point_of_pd v a
  obtain ⟨φ, n, t⟩ := Th_iff_exists_ne_zero_function.1 t
  obtain ⟨F, f1, f2⟩ := UniqueFactorizationMonoid.exists_prime_factors φ n
  have : ∀ s ∈ FiniteOrderCharacters₂ p V, ∃ τ : Br p V →+* Br p V, ∀ (Φ Φ' : ContinuousCharacterPoint p V) g, Φ'.1 = Φ.1 * s → vl Φ (τ g) = vl Φ' g := fun s o =>
    ⟨(RingHom.pi fun Φ : ContinuousCharacterPoint p V => vl ⟨Φ.1 * s, Φ.2.mul o.continuous⟩).codRestrict (Br p V) fun g => by
      obtain ⟨w, w1, w2⟩ := exists_boundedFunction_eq_value g
      convert (mem_Bf_iff_comp_val_mem_Br _).1 (tr V id (· * s) s o continuous_id (fun _ _ => rfl) w w1) using 1
      exact funext fun Φ => (w2 _).symm, fun Φ Φ' g u => by rw [show Φ' = ⟨_, Φ.2.mul o.continuous⟩ from Subtype.ext u]; rfl⟩
  choose! τ hτ using this
  have c1 : ∀ n : ℕ, c (y ^ n) = n * c y := fun n => by
    induction n with
    | zero => simpa using ad 1 1
    | succ n i => rw [pow_succ, ad, i]; push_cast; ring
  by_contra o
  obtain ⟨s, s1, s2, s3⟩ := exists_mem_ch_ne_one_of_additive k ad (t := y ^ F.toFinset.card.factorial) (by rw [c1]; exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) o)
  let P (Φ : ContinuousCharacterPoint p V) (j : ℕ) : ContinuousCharacterPoint p V := ⟨Φ.1 * s ^ j, Φ.2.mul (pow_mem_ch s1 j).continuous⟩
  choose w w1 w2 using fun j => ((RingHom.ker_isPrime (vl (P Ψ j))).multiset_prod_mem_iff_exists_mem F).1 (Ideal.mem_of_dvd _ f2.symm.dvd (by_contra fun u =>
    h _ (pow_mem_ch s1 j) (fun y z => by simp [s3 y z]) _ g (t (P Ψ j) u)))
  obtain ⟨i, i1, j, j1, lt, u⟩ : ∃ i ∈ Finset.range (F.toFinset.card + 1), ∃ j ∈ Finset.range (F.toFinset.card + 1), i < j ∧ w i = w j := by
    obtain ⟨i, a, j, b, c, d⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (F.toFinset.card + 1)) (by simp) fun j _ => Multiset.mem_toFinset.2 (w1 j)
    exact c.lt_or_gt.elim (fun l => ⟨i, a, j, b, l, d⟩) fun l => ⟨j, b, i, a, l, d.symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  obtain ⟨N, z⟩ := exists_pow_succ_eq_one_of_mem_finiteOrderCharacters s1
  have iv : ∀ a b, a + b = (N + 1) * i → (τ (s ^ a)).comp (τ (s ^ b)) = .id _ := fun a b u => RingHom.ext fun g => boundedFunctionRing_ext fun Φ =>
    (hτ _ (pow_mem_ch s1 a) Φ (P Φ a) _ rfl).trans (hτ _ (pow_mem_ch s1 b) _ Φ _ (by simp only [P]; rw [mul_assoc, ← pow_add, u, pow_mul, z, one_pow, mul_one]))
  have dv := (q.associated_of_dvd ((MulEquiv.prime_iff (RingEquiv.ofRingHom _ _ (iv i (N * i) (by ring)) (iv (N * i) i (by ring)))).2 (f1 _ (w1 i))) ((e _).1 ((hτ _ (pow_mem_ch s1 i) Ψ _ _ rfl).trans (w2 i)))).symm.dvd
  have := b _ (pow_mem_ch s1 (d + 1)) fun χ l => (m (P ⟨χ, ct χ l⟩ (d + 1))).2 (Ideal.mem_of_dvd (RingHom.ker _) dv ((hτ _ (pow_mem_ch s1 i) _ (P ⟨χ, ct χ l⟩ (i + d + 1)) _ (by
    simp only [P]; rw [mul_assoc, ← pow_add, add_comm _ i, add_assoc])).trans ((hτ _ (pow_mem_ch s1 _) ⟨χ, ct χ l⟩ _ _ rfl).symm.trans
      (Ideal.mem_of_dvd (RingHom.ker _) ((e _).1 ((hτ _ (pow_mem_ch s1 _) Ψ (P Ψ _) _ rfl).trans (by rw [u]; exact w2 _))) ((m ⟨χ, ct χ l⟩).1 l)))))
  obtain ⟨r, l⟩ := Nat.dvd_factorial d.succ_pos (show d + 1 ≤ F.toFinset.card by simp at j1; omega)
  exact s2 (by rw [l, map_pow, pow_mul, ← MonoidHom.pow_apply, this, one_pow])
end ProPGrothendieck.VirtuallySolubleAction
