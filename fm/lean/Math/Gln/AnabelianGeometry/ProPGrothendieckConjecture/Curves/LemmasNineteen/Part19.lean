import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Subgroup Polynomial
open scoped Pointwise
section
variable {p : ℕ} {X : CharPTower p}
theorem place_smul_group_element (g : X.F) {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) : IsPlaceTrivialOnConstants X.k (g • W) :=
  ⟨fun e => w.1 (top_unique fun _ _ => ValuationSubring.smul_mem_pointwise_smul_iff.1 (e.ge trivial)),
    fun _ a => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.2 (w.2 _ (a.algHom (MulSemiringAction.toAlgHom X.k X.E g⁻¹)))⟩
theorem extendsImageOnConstants_smul (g : X.F) {W s} (a : X.IsParameterAtPlace W s) : X.IsParameterAtPlace (g • W) s :=
  ⟨place_smul_group_element g a.1, a.2.1, by rw [← a.2.1 g trivial, valuation_smul_lt_one_iff₂]; exact a.2.2.1, fun b l => by
    rw [← smul_inv_smul g b, valuation_smul_lt_one_iff₂] at l
    rw [← smul_inv_smul g b, ← a.2.1 g trivial, valuation_smul_le_smul_iff]; exact a.2.2.2 _ l⟩
theorem algebraMap_eq_zero_of_valuation_lt_one {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) {c : X.k} (l : W.valuation (algebraMap X.k X.E c) < 1) : algebraMap X.k X.E c = 0 :=
  (W.mem_nonunits_iff_or.1 l).resolve_right (· (w.2 _ (isAlgebraic_algebraMap c).inv))
def hasPolarPartAt (O : Set (ValuationSubring X.E)) (t φ : X.E) : Prop := ∀ W, IsPlaceTrivialOnConstants X.k W → (W ∈ O → φ - t ∈ W) ∧ (W ∉ O → φ ∈ W)
def placesOfSubgroup (V : Subgroup X.F) (W : ValuationSubring X.E) : Set (ValuationSubring X.E) := {W' | ∃ γ ∈ V, W' = γ • W}
variable {t φ : X.E} {W : ValuationSubring X.E}
theorem hasPolarPartAt_smul (g : X.F) {O O'} (f : X.IsFixedBySubgroup₆ ⊤ t) (a : hasPolarPartAt O t φ) (e : ∀ W, W ∈ O' ↔ g⁻¹ • W ∈ O) : hasPolarPartAt O' t (g • φ) := fun W w => by
  obtain ⟨W, rfl⟩ := MulAction.surjective g W
  have := a W (inv_smul_smul g W ▸ place_smul_group_element g⁻¹ w)
  rwa [e, inv_smul_smul, ← f g trivial, ← smul_sub, ValuationSubring.smul_mem_pointwise_smul_iff, ValuationSubring.smul_mem_pointwise_smul_iff]
theorem smul_mem_placesOfSubgroup_iff {V : Subgroup X.F} {g} (m : g ∈ V) (W') : g • W' ∈ placesOfSubgroup V W ↔ W' ∈ placesOfSubgroup V W :=
  ⟨fun ⟨x, a, e⟩ => ⟨g⁻¹ * x, mul_mem (inv_mem m) a, by rw [mul_smul, ← e, inv_smul_smul]⟩, fun ⟨x, a, e⟩ => ⟨g * x, mul_mem m a, by rw [mul_smul, e]⟩⟩
theorem exists_pole_cocycle_of_hasPolarPartAt (k : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c) {V} (f : X.IsFixedBySubgroup₆ ⊤ t) (a : hasPolarPartAt (placesOfSubgroup V W) t φ) : ∃ c, X.HasPolarPartOnOrbit V W t φ c := by
  have : ∀ g, ∃ c, g ∈ V → g • φ = φ + algebraMap X.k X.E c := fun g => by
    by_cases m : g ∈ V
    · have b := hasPolarPartAt_smul g f a fun W' => (smul_mem_placesOfSubgroup_iff (inv_mem m) W').symm
      obtain ⟨c, e⟩ := k (g • φ - φ) fun W' w => by
        by_cases o : W' ∈ placesOfSubgroup V W
        · simpa using sub_mem ((b W' w).1 o) ((a W' w).1 o)
        · exact sub_mem ((b W' w).2 o) ((a W' w).2 o)
      exact ⟨c, fun _ => by rw [← e, add_sub_cancel]⟩
    · exact ⟨0, fun o => (m o).elim⟩
  choose c h using this
  exact ⟨c, fun W' w => ⟨(a W' w).1, fun o => (a W' w).2 fun ⟨x, m, e⟩ => o x m e⟩, h⟩
theorem valuation_div_sub_pole_cocycle_lt_one {V μ s c γ} (d : X.FormsDualToClasses V μ) (a : X.IsParameterAtPlace W s) (n : s ≠ 0) (m : γ ∈ V) (o : X.HasPolarPartOnOrbit V W s⁻¹ φ c) : W.valuation (μ γ / X.d s - algebraMap _ _ (c γ)) < 1 := by
  obtain ⟨f, u, v⟩ := d.2 W s a γ m
  have := (W.valuation_le_one_iff _).2 (u 1)
  rw [PowerSeries.trunc_one_left, Polynomial.aeval_C, ← v 0 φ c (by simpa using o), pow_one, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)] at this
  exact this.trans_lt a.2.2.1
theorem hasPolarPartAt_sum_out_smul {U : Subgroup X.F} [U.Normal] {A B D : Subgroup (X.F ⧸ U)} [Fintype D] (fr : ∀ γ : X.F, γ • W = W → γ = 1) (f : X.IsFixedBySubgroup₆ ⊤ t) (j : Disjoint D A) (e : (B : Set (X.F ⧸ U)) = (D : Set (X.F ⧸ U)) * (A : Set (X.F ⧸ U)))
    (a : hasPolarPartAt (placesOfSubgroup (A.comap (QuotientGroup.mk' U)) W) t φ) : hasPolarPartAt (placesOfSubgroup (B.comap (QuotientGroup.mk' U)) W) t (∑ d : D, d.1.out • φ) := fun W' w => by
  classical
  have b := fun d : D => hasPolarPartAt_smul d.1.out f a (O' := {W' | _}) (fun _ => .rfl) W' w
  have k : ∀ (d : D) (x : X.F), d.1.out⁻¹ • x • W ∈ placesOfSubgroup (A.comap (QuotientGroup.mk' U)) W ↔ d.1⁻¹ * x ∈ A := fun d x =>
    ⟨fun ⟨y, m, q⟩ => by
      rw [inv_mul_eq_one.1 (fr (y⁻¹ * (d.1.out⁻¹ * x)) (by rw [mul_smul, mul_smul, q, inv_smul_smul]))] at m
      simpa using m, fun m => ⟨d.1.out⁻¹ * x, by simpa using m, (mul_smul _ _ _).symm⟩⟩
  refine ⟨?_, fun o => sum_mem fun d _ => (b d).2 fun ⟨y, m, q⟩ => o ⟨d.1.out * y, e.ge ⟨d, d.2, y, m, by simp⟩, by rw [mul_smul, ← q, smul_inv_smul]⟩⟩
  rintro ⟨x, m, rfl⟩
  obtain ⟨d, u, y, v, q⟩ := e.le m
  replace q : d * y = x := q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨d, u⟩), add_sub_right_comm]
  refine add_mem ((b _).1 ((k _ x).2 (by simpa [← q] using v))) (sum_mem fun d' n => (b d').2 fun o => Finset.ne_of_mem_erase n (Subtype.ext (inv_mul_eq_one.1 ?_)))
  exact disjoint_def.1 j (mul_mem (inv_mem d'.2) u) (by simpa [← q, mul_assoc] using mul_mem ((k d' x).1 o) (inv_mem v))
theorem fixed_and_smul_mem_forms (h : X.IsUnramifiedOrdinary) {U : Subgroup X.F} [U.Normal] {m} (a : m ∈ X.M U) : X.IsFixedBySubgroup₆ U m ∧ ∀ g : X.F, g • m ∈ X.M U := by
  obtain ⟨⟨f, b, rfl⟩, c⟩ := a
  have d := h.2.2.2.2.2.1
  refine ⟨fun u o => by rw [smul_div₀', ← d, b u o], fun g => ⟨⟨g • f, fun u o => ?_, by rw [smul_div₀', d]⟩, fun W s a => ?_⟩⟩
  · rw [← mul_smul, show u * g = g * (g⁻¹ * u * g) by group, mul_smul, b _ (Normal.conj_mem' ‹_› u o g)]
  · have := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.1 (c _ s (extendsImageOnConstants_smul g⁻¹ a))
    rwa [inv_inv, smul_div₀', ← d g s, a.2.1 g trivial] at this
theorem mul_mem_symmetricPower {U : Subgroup X.F} {i j a b} (u : a ∈ X.DegreeAddSubgroup U i) (v : b ∈ X.DegreeAddSubgroup U j) : a * b ∈ X.DegreeAddSubgroup U (i + j) := by
  refine (AddSubgroup.closure_le ((X.DegreeAddSubgroup U (i + j)).comap (AddMonoidHom.mulRight b))).2 ?_ u
  rintro _ ⟨m, x, rfl⟩
  refine (AddSubgroup.closure_le ((X.DegreeAddSubgroup U (i + j)).comap (AddMonoidHom.mulLeft (∏ i, m i)))).2 ?_ v
  rintro _ ⟨m', x', rfl⟩
  exact AddSubgroup.subset_closure ⟨Fin.append m m', Fin.addCases (by simpa using x) (by simpa using x'), by simp [Fin.prod_univ_add]⟩
theorem fixed_smul_mem_div_pow_mem_of_symmetricPower {U : Subgroup X.F} {i a} (u : a ∈ X.DegreeAddSubgroup U i) : ∀ j, a ^ j ∈ X.DegreeAddSubgroup U (i * j)
  | 0 => AddSubgroup.subset_closure ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | j + 1 => pow_succ a j ▸ mul_mem_symmetricPower (fixed_smul_mem_div_pow_mem_of_symmetricPower u j) u
theorem symmetricPower_fixed_smul_mem_div_pow_mem (h : X.IsUnramifiedOrdinary) {U : Subgroup X.F} [U.Normal] {i a} (u : a ∈ X.DegreeAddSubgroup U i) : X.IsFixedBySubgroup₆ U a ∧ (∀ g : X.F, g • a ∈ X.DegreeAddSubgroup U i) ∧ ∀ W s, X.IsParameterAtPlace W s → a / X.d s ^ i ∈ W := by
  induction u using AddSubgroup.closure_induction with
  | mem _ r =>
    obtain ⟨m, x, rfl⟩ := r
    refine ⟨fun g o => by simp only [Finset.smul_prod', fun i => (fixed_and_smul_mem_forms h (x i)).1 g o], fun g => AddSubgroup.subset_closure ⟨_, fun i => (fixed_and_smul_mem_forms h (x i)).2 g, Finset.smul_prod'⟩, fun W s a => ?_⟩
    simpa using prod_mem (t := Finset.univ) fun i _ => (x i).2 W s a
  | zero => exact ⟨fun g _ => smul_zero g, fun g => by simp, fun _ _ _ => by simp⟩
  | add a b _ _ u v => exact ⟨fun g o => by rw [smul_add, u.1 g o, v.1 g o], fun g => smul_add g a b ▸ add_mem (u.2.1 g) (v.2.1 g), fun W s o => add_div a b _ ▸ add_mem (u.2.2 W s o) (v.2.2 W s o)⟩
  | neg a _ u => exact ⟨fun g o => by rw [smul_neg, u.1 g o], fun g => smul_neg g a ▸ neg_mem (u.2.1 g), fun W s o => neg_div _ a ▸ neg_mem (u.2.2 W s o)⟩
end
theorem p7_key (p1 : P1) (p2 : P2) {p : ℕ} (hp : p.Prime) {X : CharPTower p} (h : X.IsUnramifiedOrdinary) (U : OpenNormalSubgroup X.F)
    (gr : ∀ H : Subgroup (X.F ⧸ U.toSubgroup), H ≠ ⊥ → ∃ C ≤ H, ∃ D, C ≠ ⊥ ∧ D ≠ ⊥ ∧ Disjoint D C ∧ C ≤ normalizer D) {W s} (a : X.IsParameterAtPlace W s) {g : X.F}
    (y : ∀ m ∈ X.M U.toSubgroup, W.valuation (g • (m / X.d s) - m / X.d s) < 1) : g ∈ U := by
  classical
  have := Fact.mk hp
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  have nU := U.isNormal'
  obtain ⟨-, k, ex⟩ := p1 p X U.toOpenSubgroup hp h
  obtain ⟨⟨μ, d⟩, -, r⟩ := p2 p X U.toOpenSubgroup hp h
  have s0 : s ≠ 0 := fun o => let ⟨_, _, e⟩ := r W s a; by simp [o] at e
  have f : X.IsFixedBySubgroup₆ ⊤ s⁻¹ := fun x m => by rw [smul_inv'', a.2.1 x m]
  obtain ⟨φ, b⟩ := ex (fun W' => if W' ∈ placesOfSubgroup U.toSubgroup W then s⁻¹ else 0) {W} fun W' => ⟨fun x _ => by split_ifs; exacts [f x trivial, smul_zero x],
    fun x m => by simp only [smul_mem_placesOfSubgroup_iff (V := U.toSubgroup) m], by
      split_ifs with o
      · exact let ⟨x, m, e⟩ := o; .inr ⟨x⁻¹, inv_mem m, by simp [e]⟩
      · exact .inl (zero_mem _)⟩
  replace b : hasPolarPartAt (placesOfSubgroup U.toSubgroup W) s⁻¹ φ := fun W' w => ⟨fun o => by simpa [o] using b W' w, fun o => by simpa [o] using b W' w⟩
  obtain ⟨c, o⟩ := exists_pole_cocycle_of_hasPolarPartAt k f b
  obtain ⟨c', o'⟩ := exists_pole_cocycle_of_hasPolarPartAt (V := U.toSubgroup) (W := g⁻¹ • W) k f (hasPolarPartAt_smul g⁻¹ f b fun W' =>
    ⟨fun ⟨x, m, e⟩ => ⟨_, nU.conj_mem x m g, by simp [e, mul_smul]⟩, fun ⟨x, m, e⟩ => ⟨_, nU.conj_mem' x m g, by simp [← e, mul_smul]⟩⟩)
  have cj : ∀ {z} (x : X.F), X.IsFixedBySubgroup₆ U.toSubgroup z → X.IsFixedBySubgroup₆ U.toSubgroup (x • z) := fun x q u m => by
    rw [← mul_smul, show u * x = x * (x⁻¹ * u * x) by group, mul_smul, q _ (nU.conj_mem' u m x)]
  let H : Subgroup X.F :=
    { carrier := {x | X.IsFixedBySubgroup₆ U.toSubgroup (x • φ - φ)}
      one_mem' := fun u _ => by simp
      mul_mem' := fun {x z} q q' u m => by rw [show (x * z) • φ - φ = x • (z • φ - φ) + (x • φ - φ) by simp [mul_smul, smul_sub], smul_add, cj x q' u m, q u m]
      inv_mem' := fun {x} q u m => by rw [show x⁻¹ • φ - φ = -(x⁻¹ • (x • φ - φ)) by simp [smul_sub], smul_neg, cj _ q u m] }
  have l : U.toSubgroup ≤ H := fun x m u _ => by rw [o.2 x m, add_sub_cancel_left, smul_algebraMap]
  have gH : g⁻¹ ∈ H := fun u m => by
    have e1 := valuation_div_sub_pole_cocycle_lt_one d a s0 m o
    have e2 := (valuation_smul_lt_one_iff₂ g _ _).2 (valuation_div_sub_pole_cocycle_lt_one d (extendsImageOnConstants_smul g⁻¹ a) s0 m o')
    rw [smul_inv_smul, smul_sub, smul_algebraMap] at e2
    have := algebraMap_eq_zero_of_valuation_lt_one a.1 (c := c' u - c u) (by
      convert W.valuation.map_sub_lt (W.valuation.map_add_lt e1 (y _ (d.1.le ⟨u, m, rfl⟩))) e2 using 2
      rw [map_sub]; ring)
    rw [smul_sub, o.2 u m, o'.2 u m]
    rw [map_sub] at this
    linear_combination this
  by_contra n
  obtain ⟨C, le, D, c0, d0, j, nm⟩ := gr (H.map (QuotientGroup.mk' _)) fun e => n (inv_mem_iff.1 ((QuotientGroup.eq_one_iff _).1 (e.le ⟨_, gH, rfl⟩)))
  obtain ⟨e, he⟩ := h.2.1 U.toOpenSubgroup
  have : Finite (X.F ⧸ U.toSubgroup) := Nat.finite_of_card_ne_zero (he ▸ pow_ne_zero e hp.ne_zero :)
  let _ := fun C : Subgroup (X.F ⧸ U.toSubgroup) => Fintype.ofFinite C
  have z : ∀ C : Subgroup (X.F ⧸ U.toSubgroup), C ≠ ⊥ → ∀ x : X.E, ∑ _i : C, x = 0 := fun C q x => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, (CharP.cast_eq_zero_iff _ p _).2
      ((((IsPGroup.of_card he).to_subgroup C).card_eq_or_dvd).resolve_left (mt card_eq_one.1 q)), zero_mul]
  have fr := fun γ => h.2.2.2.2.2.2.2.1 W γ a.1
  have b1 := hasPolarPartAt_sum_out_smul (A := ⊥) (B := C) (D := C) fr f disjoint_bot_right (by simp) (by rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk'])
  have f1 : X.IsFixedBySubgroup₆ U.toSubgroup (∑ q : C, q.1.out • φ) := fun u m => by
    rw [← sub_zero (∑ q : C, _), ← z C c0 φ, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => (comap_map_eq_self (f := QuotientGroup.mk' U.toSubgroup) (H := H) (by rwa [QuotientGroup.ker_mk'])).le (mem_comap.2 (by rw [QuotientGroup.mk'_apply, QuotientGroup.out_eq']; exact le q.2)) u m
  generalize ∑ q : C, q.1.out • φ = ψ at b1 f1
  obtain ⟨c1, -, o1⟩ := exists_pole_cocycle_of_hasPolarPartAt k f b1
  have e2 := coe_mul_of_right_le_normalizer_left D C nm
  have b2 := hasPolarPartAt_sum_out_smul fr f j e2 b1
  let V : OpenSubgroup X.F := ⟨(D ⊔ C).comap (QuotientGroup.mk' _), Subgroup.isOpen_mono (H₁ := U.toSubgroup) (by simpa using ker_le_comap (QuotientGroup.mk' U.toSubgroup) _) U.isOpen'⟩
  obtain ⟨⟨ν, d'⟩, -, r'⟩ := p2 p X V hp h
  obtain ⟨m, q, v⟩ := r' W s a
  obtain ⟨x, q', rfl⟩ := d'.1.ge q
  refine v.not_lt (by
    simpa using valuation_div_sub_pole_cocycle_lt_one (c := 0) d' a s0 q' ⟨fun W' w => ⟨(b2 W' w).1, fun o => (b2 W' w).2 fun ⟨x, m, e⟩ => o x m e⟩, fun x m => by
      obtain ⟨u, m1, w, m2, t⟩ := e2.le m
      replace t : u * w = x := t
      have : ∀ q : D, x • q.1.out • ψ = (u * (w * q * w⁻¹)).out • ψ + algebraMap _ _ (c1 w.out) := fun q => by
        rw [← smul_algebraMap (u * (w * q * w⁻¹)).out, ← smul_add, ← o1 _ (by simpa using m2), ← mul_smul, ← mul_smul, ← out_mk_smul_of_fixed f1, ← out_mk_smul_of_fixed f1 (_ * w.out)]
        simp [← t, mul_assoc]
      rw [Finset.smul_sum, Finset.sum_congr rfl fun q _ => this q, Finset.sum_add_distrib, z D d0, Pi.zero_apply, map_zero]
      exact congrArg (· + 0) (Equiv.sum_comp ((D.normalizerMonoidHom ⟨w, nm m2⟩).toEquiv.trans (.mulLeft ⟨u, m1⟩)) fun q : D => q.1.out • ψ)⟩)
theorem p7_of (p1 : P1) (p2 : P2) : P7 := by
  intro p X V hp h
  have := Fact.mk hp
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  obtain ⟨U, l, gr⟩ := exists_level_disjoint_normalized_subgroups hp V fun N => (h.2.2.2.2.2.2.2.2 N).imp fun _ o => ⟨o.1, o.2.1⟩
  have nU := U.isNormal'
  refine ⟨U, l, fun n n0 w m f => ?_⟩
  obtain rfl | w0 := eq_or_ne w 0
  · exact ⟨0, 0, zero_mem _, by simp⟩
  obtain ⟨e, he⟩ := h.2.1 U.toOpenSubgroup
  have : Finite (X.F ⧸ U.toSubgroup) := Nat.finite_of_card_ne_zero (he ▸ pow_ne_zero e hp.ne_zero :)
  let _ := Fintype.ofFinite (X.F ⧸ U.toSubgroup)
  have up : ∀ {b i} j, b * w ^ i ∈ X.DegreeAddSubgroup U.toSubgroup (n * i) → b * w ^ (i + j) ∈ X.DegreeAddSubgroup U.toSubgroup (n * (i + j)) := fun j o => by
    rw [pow_add, mul_add, ← mul_assoc]; exact mul_mem_symmetricPower o (fixed_smul_mem_div_pow_mem_of_symmetricPower m j)
  let S : Subring X.E :=
    { carrier := {b | ∃ j, b * w ^ j ∈ X.DegreeAddSubgroup U.toSubgroup (n * j)}
      one_mem' := ⟨0, by rw [one_mul]; exact fixed_smul_mem_div_pow_mem_of_symmetricPower m 0⟩
      zero_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by rw [pow_add, mul_add, mul_mul_mul_comm]; exact mul_mem_symmetricPower a b⟩
      add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by rw [add_mul]; exact add_mem (up j a) (add_comm j i ▸ up i b)⟩
      neg_mem' := fun ⟨i, a⟩ => ⟨i, by rw [neg_mul]; exact neg_mem a⟩ }
  have k : ∀ (g : X.F) b j, g • (b * w ^ j) = g • b * w ^ j := fun g b j => by rw [smul_mul', smul_pow', f g trivial]
  obtain ⟨b, ⟨j, o⟩, t⟩ | ⟨W', g, ng, y⟩ := trace_eq_one_or_exists_fixes_point (U := U.toSubgroup) S (fun g b ⟨j, o⟩ => ⟨j, k g b j ▸ (symmetricPower_fixed_smul_mem_div_pow_mem h o).2.1 g⟩)
    fun b ⟨j, o⟩ u a => mul_right_cancel₀ (pow_ne_zero j w0) (k u b j ▸ (symmetricPower_fixed_smul_mem_div_pow_mem h o).1 u a)
  · obtain ⟨i, q⟩ := Nat.exists_eq_add_of_le (Nat.lt_pow_self hp.one_lt (n := j)).le
    exact ⟨j, b * w ^ p ^ j, q ▸ up i o, by simp only [finsum_eq_sum_of_fintype, k, ← Finset.sum_mul, t, one_mul]⟩
  obtain ⟨pa, ct, -⟩ := p1 p X V hp h
  obtain ⟨W, v, y⟩ : ∃ W, IsPlaceTrivialOnConstants X.k W ∧ ∀ b ∈ S, W.valuation (g • b - b) < 1 := by
    by_cases o : W' = ⊤
    · by_contra q
      obtain ⟨c, e⟩ := ct X.x fun W v => (q ⟨W, v, fun b a => by simp [(W'.mem_nonunits_iff_or.1 (y b a)).resolve_right (· (o.ge trivial))]⟩).elim
      exact one_ne_zero (h.2.2.2.2.1.symm.trans (e ▸ X.d.map_algebraMap c))
    · refine ⟨W', ⟨o, fun x a => ?_⟩, y⟩
      obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
      obtain ⟨i, i0, q⟩ := h.1 c
      refine (W'.valuation_le_one_iff _).1 (not_lt.1 fun r => ?_)
      have := pow_lt_pow_right₀ r (Nat.one_lt_pow i0 hp.one_lt)
      rw [pow_one, ← map_pow, ← map_pow, q] at this
      exact this.false
  obtain ⟨s, a⟩ := (pa W v).1
  obtain ⟨z, zm, u⟩ := (p2 p X U.toOpenSubgroup hp h).2.2 W s a
  have d0 : X.d s ≠ 0 := fun o => by simp [o] at u
  have fd : ∀ (x : X.F) m, x • (m / X.d s) = x • m / X.d s := fun x m => by rw [smul_div₀', ← h.2.2.2.2.2.1, a.2.1 x trivial]
  have sy : ∀ m ∈ X.M U.toSubgroup, m ∈ X.DegreeAddSubgroup U.toSubgroup 1 := fun m o => AddSubgroup.subset_closure ⟨fun _ => m, fun _ => o, by simp⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero n0)
  refine (ng (p7_key p1 p2 hp h U gr a fun x o => valuation_smul_sub_lt_one_of_twisted (p := p) (n := n) (e := e) (M := (· / X.d s) '' X.M U.toSubgroup) (fun i => ⟨_, (fixed_and_smul_mem_forms h zm).2 _, (fd _ _).symm⟩) (fun _ ⟨x, o, e⟩ => e ▸ o.2 W s a) u
    (by rw [fd, (fixed_and_smul_mem_forms h zm).1 _ (by rw [← he]; exact pow_index_mem _ g)]) ?_ _ ⟨x, o, rfl⟩)).elim
  rintro _ ⟨x, o, rfl⟩
  have := mul_lt_one_of_lt_of_le (y (z ^ n * x / w) ⟨1, by simpa [w0] using mul_mem_symmetricPower (fixed_smul_mem_div_pow_mem_of_symmetricPower (sy z zm) n) (sy x o)⟩) ((W.valuation_le_one_iff _).2 ((symmetricPower_fixed_smul_mem_div_pow_mem h m).2.2 W s a))
  rw [← map_mul, smul_div₀', f g trivial, smul_mul', smul_pow', ← sub_div, div_mul_div_cancel₀ w0, pow_succ, sub_div, mul_div_mul_comm, mul_div_mul_comm, ← div_pow, ← div_pow] at this
  rwa [fd, fd]
end ProPGrothendieck.CurveTowers.S
