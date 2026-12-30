import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.SharedUnits
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.Pencil
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.InfiniteSecondLeg
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.GraphMeasure
import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.Main
import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.DivisorDegrees
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main

noncomputable section

namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Graph.Base FormsAsCovers.Powers FormsAsCovers.Powers.Bands Filter NumberField MeasureTheory
open GaussianFoundations.Ideles (Place)

theorem eventually_nonneg {V P : Type*} [AddCommGroup V] [Module ℝ V] {l : Filter P} [CountableInterFilter l] {s A : Set V} (count : s.Countable)
    (sub : A ⊆ Submodule.span ℝ s) (w : P → V →ₗ[ℝ] ℝ) (h : ∀ v ∈ A, ∀ᶠ p in l, 0 ≤ w p v) : ∀ᶠ p in l, ∀ v ∈ A, 0 ≤ w p v := by
  have := count.to_subtype
  filter_upwards [eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun g : Fin k → s =>
    eventually_separable (l := l) (p := fun p (f : Fin k → ℝ) => 0 ≤ w p (∑ i, f i • (g i).1)) (S := {f | ∑ i, f i • (g i).1 ∈ A}) (.of_separableSpace _)
      (.of_forall fun p => isClosed_le continuous_const (by simp only [map_sum, map_smul]; fun_prop)) fun _ m => h _ m] with p k v m
  obtain ⟨_, f, g, rfl⟩ := Submodule.mem_span_set'.1 (sub m)
  exact k _ g f m

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  (n : ℕ) [HasField n] {P : Type} {D E : Triple L' Z}

def balance (D : Triple L' Z) : Triple L' Z := D - (0, D.deg₁ • spot R (n := n) none, D.deg₂ • spot R (n := n) none)

theorem balance_add (d : D ∈ triples R) (e : E ∈ triples R) : balance R n (D + E) = balance R n D + balance R n E := by
  simp only [balance, (hasDegrees_of_mem d).deg₁_add (hasDegrees_of_mem e), (hasDegrees_of_mem d).deg₂_add (hasDegrees_of_mem e), add_smul, sub_add_sub_comm,
    Prod.mk_add_mk, add_zero]

theorem balance_smul (t : ℝ) (D) : balance R n (t • D) = t • balance R n D := by simp [balance, smul_sub, mul_smul]

def named (𝔼 : Submodule ℝ (Triple L' Z)) : Submodule ℝ (Triple L' Z) where
  carrier := {D | D ∈ triples R ∧ balance R n D ∈ 𝔼}
  zero_mem' := ⟨zero_mem _, by simp [balance, Triple.deg₁, Triple.deg₂, Prod.mk_zero_zero]⟩
  add_mem' a b := ⟨add_mem a.1 b.1, balance_add R n a.1 b.1 ▸ add_mem a.2 b.2⟩
  smul_mem' t D a := ⟨Submodule.smul_mem _ t a.1, balance_smul R n t D ▸ 𝔼.smul_mem t a.2⟩

abbrev trueEquationBands (𝔼 : Submodule ℝ (Triple L' Z)) : Submodule ℝ (Z → ℝ) := (named R n 𝔼).comap (.inl ..)

variable {n} (o : Triple L' Z →ₗ[ℝ] P → ℝ) (c : P → Chain n)

theorem exists_orderAt (p) : ∃ w : Triple L' Z →ₗ[ℝ] ℝ, ∀ D ∈ triples R, w D = o (balance R n D) p + D.deg₁ * (c p).z + D.deg₂ * (c p).mirror.z :=
  (LinearMap.exists_extend (⟨⟨fun D => o (balance R n D.1) p + D.1.deg₁ * (c p).z + D.1.deg₂ * (c p).mirror.z, fun ⟨D, d⟩ ⟨E, e⟩ => by
    simp only [Submodule.coe_add, balance_add R n d e, (hasDegrees_of_mem d).deg₁_add (hasDegrees_of_mem e), (hasDegrees_of_mem d).deg₂_add (hasDegrees_of_mem e),
      map_add, Pi.add_apply]; ring⟩, fun t D => by simp [balance_smul]; ring⟩ : triples R →ₗ[ℝ] ℝ)).imp fun _ e D m => DFunLike.congr_fun e ⟨D, m⟩

def orderAt (p : P) : Triple L' Z →ₗ[ℝ] ℝ := (exists_orderAt R o c p).choose

variable {R o c}

theorem orderAt_eq (d : D ∈ triples R) (p) : orderAt R o c p D = o (balance R n D) p + D.deg₁ * (c p).z + D.deg₂ * (c p).mirror.z :=
  (exists_orderAt R o c p).choose_spec D d

theorem orderAt_finite (d : D ∈ triples R) {p} (f : IsFinite (c p)) : o (balance R n D) p = orderAt R o c p D := by simp [orderAt_eq d, f.1, f.2]

theorem theta_mem_triples {θ} (h : IsTheta R.curve.square θ) : (θ, 0, 0) ∈ triples R := Effective.mem ⟨h, .zero, .zero⟩

theorem first_mem {J} (h : Stable R J) : (0, J, 0) ∈ triples R := Effective.mem ⟨.zero, h, .zero⟩

theorem second_mem {J} (h : Stable R J) : (0, 0, J) ∈ triples R := Effective.mem ⟨.zero, .zero, h⟩

theorem exists_effective {s : Set (Triple L' Z)} (count : s.Countable) :
    ∃ E : ℕ → _, (∀ i, Effective R (E i)) ∧ ∀ D ∈ s, D ∈ triples R → D ∈ Submodule.span ℝ (Set.range E) := by
  obtain ⟨T, sub⟩ := Set.countable_iff_exists_subset_range.1 count
  have ex (i) : ∃ A B, Effective R A ∧ Effective R B ∧ (T i ∈ triples R → A - B = T i) :=
    (em (T i ∈ triples R)).elim (fun m => by simpa only [m, true_imp_iff] using mem_triples.1 m) fun m => ⟨0, 0, .zero, .zero, (m · |>.elim)⟩
  choose A B x y e using ex
  obtain ⟨f, onto⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
  refine ⟨Sum.elim A B ∘ f, fun i => (Sum.forall (p := (Effective R <| Sum.elim A B ·))).2 ⟨x, y⟩ (f i), fun D k m => ?_⟩
  obtain ⟨i, rfl⟩ := sub k
  rw [onto.range_comp, ← e i m]; exact sub_mem (Submodule.subset_span ⟨.inl i, rfl⟩) (Submodule.subset_span ⟨.inr i, rfl⟩)

section
variable [IsGauss (Fld n)] (le : legField L n ≤ N.field) (l : Filter P) (𝔼 : Submodule ℝ (Triple L' Z))

variable (R o c) in
structure Anchored : Prop where
  fixed (p) : (c p).IsFixed
  obeys (𝔭) : (pencil R le 𝔭).Obeys l 𝔼 o
  legs (𝔭) : ∀ᶠ p in l, o (0, (pencil R le 𝔭).div, 0) p = fdeg n * (c p).zFin 𝔭 - (c p).z ∧
    o (0, 0, (pencil R le 𝔭).div) p = fdeg n * (c p).fieldMirror.zFin 𝔭 - (c p).mirror.z
  countable : ∃ s : Set _, s.Countable ∧ 𝔼 ≤ .span ℝ s

theorem exists_numbers : ∃ a : Place (Fld n) → (Fld n)ˣ, (∀ 𝔭, ∫ v, (pencil R le 𝔭).div v = 0 ∧ ∫ v, divOf R (a 𝔭) v = 0) ∧
    ∀ {P : Type} {l : Filter P} {𝔼 o} {c : P → Chain n}, (∀ p, (c p).IsFixed) → (∀ 𝔭, (pencil R le 𝔭).Obeys l 𝔼 o) → (∃ s : Set _, s.Countable ∧ 𝔼 ≤ .span ℝ s) →
      (∀ 𝔭, (0, divOf R (a 𝔭), 0) ∈ 𝔼 ∧ (0, 0, divOf R (a 𝔭)) ∈ 𝔼 ∧
        ∀ᶠ p in l, o (0, divOf R (a 𝔭), 0) p = (c p).fieldAnomaly (a 𝔭) ∧ o (0, 0, divOf R (a 𝔭)) p = (c p).fieldMirror.fieldAnomaly (a 𝔭)) → Anchored R o c le l 𝔼 := by
  choose _ _ a t t0 div anomaly using exists_number R le
  have deg (𝔭) : ∫ v, (pencil R le 𝔭).div v = 0 :=
    (integral_sub' (pencil R le 𝔭).3.integrable (pencil R le 𝔭).4.integrable).trans (by rw [Pencil.deg_zero, Pencil.deg_pole, sub_self])
  refine ⟨a, fun 𝔭 => ⟨deg 𝔭, (integral_congr_ae (div 𝔭)).trans ((integral_const_mul _ (pencil R le 𝔭).div).trans (mul_eq_zero_of_right _ (deg 𝔭)))⟩,
    fun {P l 𝔼 o c} fixed obeys count h => ⟨fixed, obeys, fun 𝔭 => ?_, count⟩⟩
  have congr {T T'} (m : T ∈ 𝔼) (m' : T' ∈ 𝔼) (a : T.1 = T'.1) (b : T.2.1 =ᵐ[volume] T'.2.1) (c : T.2.2 =ᵐ[volume] T'.2.2) : o T' ≤ᶠ[l] o T :=
    ((obeys 𝔭).nonneg (X := 0) (Y := 0) (sub_mem m m') (zero_mem _) (zero_mem _) (by simp [a]) (b.mono fun _ e => by simp [e]) (c.mono fun _ e => by simp [e])).mono
      fun q l => by simpa [Prod.mk_zero_zero] using l
  have d := Link.field_degree_pos (n := n); have := t0 𝔭
  have same {T T'} (m : T ∈ 𝔼) (m' : T' ∈ 𝔼) (a b c) := have m' := 𝔼.smul_mem (t 𝔭 / fdeg n) m'
    (congr m m' a b c).antisymm (congr m' m a.symm b.symm c.symm)
  filter_upwards [(h 𝔭).2.2, same (h 𝔭).1 (obeys 𝔭).3 (by simp) (div 𝔭) (by simp), same (h 𝔭).2.1 (obeys 𝔭).4 (by simp) (by simp) (div 𝔭)] with q e y₁ y₂
  rw [e.1, anomaly _ _ (fixed q), map_smul, Pi.smul_apply, smul_eq_mul] at y₁
  rw [e.2, anomaly _ _ (fixed q).isFixed_fieldMirror, map_smul, Pi.smul_apply, smul_eq_mul, Chain.fieldMirror_z] at y₂
  field_simp at y₁ y₂
  constructor <;> linarith

variable {le l 𝔼} (h : Anchored R o c le l 𝔼)
include h

theorem Anchored.poles (𝔭) : ∀ᶠ p in l, min (o (0, (pencil R le 𝔭).div, 0) p) 0 = -(c p).z ∧ min (o (0, 0, (pencil R le 𝔭).div) p) 0 = -(c p).mirror.z := by
  have key (c : Chain n) : min (fdeg n * c.zFin 𝔭 - c.z) 0 = -c.z := c.z_nonneg.eq_or_lt.elim
    (fun z => by simpa [← z] using mul_nonneg field_degree_pos.le (c.zFin_nonneg 𝔭)) fun z => by simp [c.zFin_of_z_pos z, z.le]
  exact (h.legs 𝔭).mono fun p e => ⟨e.1 ▸ key _, by simpa [e.2] using key (c p).fieldMirror⟩

theorem Anchored.finite (𝔭) : ∀ᶠ p in l, IsFinite (c p) → (pencil R le 𝔭).IsFinite o p :=
  (h.poles 𝔭).mono fun p e f => by simpa [f.1, f.2, Pencil.IsFinite] using e

variable [CountableInterFilter l]

theorem Anchored.nonneg : ∀ᶠ p in l, ∀ D ∈ named R n 𝔼, 0 ≤ D.1 → 0 ≤ᵐ[volume] D.2.1 → 0 ≤ᵐ[volume] D.2.2 → 0 ≤ orderAt R o c p D := by
  obtain ⟨s, count, sub⟩ := h.countable
  obtain ⟨𝔭⟩ : Nonempty (Place (Fld n)) := inferInstance
  refine (eventually_nonneg (A := {D | D ∈ named R n 𝔼 ∧ 0 ≤ D.1 ∧ 0 ≤ᵐ[volume] D.2.1 ∧ 0 ≤ᵐ[volume] D.2.2})
    ((count.insert (0, spot R (n := n) none, 0)).insert (0, 0, spot R (n := n) none)) (fun D m => ?_) (orderAt R o c) fun D ⟨m, a, b, d⟩ => ?_).mono
      fun p k D m a b d => k D ⟨m, a, b, d⟩
  · exact Submodule.mem_span_insert.2 ⟨D.deg₂, _, Submodule.mem_span_insert.2 ⟨D.deg₁, _, sub m.1.2, rfl⟩, by ext <;> simp [balance]⟩
  filter_upwards [(h.obeys 𝔭).ord_nonneg ⟨m.1, m.2⟩ a b d, h.poles 𝔭] with p (k : _ ≤ o (balance R n D) p) e
  rw [e.1, e.2] at k; rw [orderAt_eq m.1]; linarith

theorem Anchored.far {Ω} (t : IsTheta R.curve.square Ω) (m : ∀ j : ℤ, Z.shift (Z.real j) Ω ∈ trueEquationBands R n 𝔼) : ∀ᶠ p in l, (c p).z = 0 → ∀ ε > 0,
    (∃ j : ℤ, orderAt R o c p (Z.shift (Z.real j) Ω, 0, 0) ≤ ε) ∧ ∃ j : ℤ, orderAt R o c p (Z.shift (Z.real j) Ω, 0, 0) ≤ ε * Real.exp j := by
  replace m (j : ℤ) : (Z.shift (Z.real j) Ω, 0, 0) ∈ named R n 𝔼 := m j
  let 𝓨 (𝔭) : Pencil R := let 𝓧 := pencil R le 𝔭; ⟨𝓧.2, 𝓧.1, 𝓧.4, 𝓧.3, 𝓧.6, 𝓧.5, 𝓧.7.mono fun _ => .symm⟩
  have first (𝔭) : ((0, (𝓨 𝔭).div, 0) : Triple L' Z) = -(0, (pencil R le 𝔭).div, 0) := by simp [𝓨]
  have second (𝔭) : ((0, 0, (𝓨 𝔭).div) : Triple L' Z) = -(0, 0, (pencil R le 𝔭).div) := by simp [𝓨]
  have cut (𝔭 D) : (𝓨 𝔭).cut D = balance R n D - D.deg₁ • (0, (pencil R le 𝔭).div, 0) - D.deg₂ • (0, 0, (pencil R le 𝔭).div) := by
    ext <;> simp [Pencil.cut, balance, 𝓨, pencil] <;> ring
  have obeys (𝔭) : (𝓨 𝔭).Obeys l 𝔼 o := have k := h.obeys 𝔭; ⟨k.1, k.2, first 𝔭 ▸ neg_mem k.3, second 𝔭 ▸ neg_mem k.4⟩
  filter_upwards [eventually_countable_forall.2 fun 𝔭 => (h.legs 𝔭).and <| (h.finite 𝔭).and <| ((h.obeys 𝔭).far t fun j => ⟨(m j).1, (m j).2⟩).and <|
    (obeys 𝔭).far t fun j => ⟨(m j).1, cut .. ▸ sub_mem (sub_mem (m j).2 (𝔼.smul_mem _ (h.obeys 𝔭).3)) (𝔼.smul_mem _ (h.obeys 𝔭).4)⟩] with p k z
  obtain ⟨𝔭, ne⟩ := exists_ne (c p).prime
  obtain ⟨⟨a, b⟩, fin, x, y⟩ := k 𝔭
  obtain z' | z' := (c p).mirror.z_nonneg.eq_or_lt'
  · simp only [← orderAt_finite (m _).1 ⟨z, z'⟩]; exact x (fin ⟨z, z'⟩)
  rw [(c p).zFin_of_ne ne, z, mul_zero, sub_zero] at a
  rw [(c p).fieldMirror.zFin_of_z_pos (by simpa), mul_zero, zero_sub] at b
  simpa only [Pencil.ord, cut, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, a, b, orderAt_eq (m _).1, z, smul_eq_mul, mul_zero, sub_zero, add_zero, mul_neg,
    sub_neg_eq_add] using y (by simp only [Pencil.IsFinite, first, second, map_neg, Pi.neg_apply, a, b]; simpa using z'.le)

end

open FormsAsCovers.Period.Over

local notation "𝔽" => CoverField.of N

variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] (le : legField L (base n) ≤ N.field)

variable (R) in
structure Measured (l : Filter P) (x : P → Pair n × (ℕ → ℝ)) (D : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z) (o : Triple L' Z →ₗ[ℝ] P → ℝ) : Prop
    extends Anchored R o (fun p => (x p).1.det) le l D.range where
  eq : ∀ᶠ p in l, ∀ χ, o (D χ) p = extra (x p).2 χ
  bounded : ∀ᶠ p in l, IsFinite (x p).1.det → ∀ i, 0 ≤ (x p).2 i
  spreads : ∀ᶠ p in l, (x p).1.det.z = 0 → ∃ τ, Spreads (fixing le) (trueEquationBands R (base n) D.range) (graph (x p).1.det) τ ∧
    ∀ θ ∈ trueEquationBands R (base n) D.range, τ θ = orderAt R o (fun p => (x p).1.det) p (θ, 0, 0)

theorem main (rich : (consts R.curve).Rich) (lie : Z.Lie) (𝓖 : Setting L n) (𝓗 : Setting L (base n)) (𝓜 : (𝔽).Moderate) (𝓣 : (𝔽).Two) {s : Set (Triple L' Z)}
    (count : s.Countable) : ∃ D u, AreEquations R D u ∧ (∀ E ∈ s, E ∈ triples R → E ∈ named R (base n) D.range) ∧ ∀ᶠ p in R.ext.copies, ∃ U cauchy,
      IsSteady ((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy) (.inr ..) ∧ ∀ J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy) (.inr ..),
        HaveSameLegs (F := 𝔽) J.left J.third → ∀ ⦃P : Type⦄ [Meets (2 * frank n - 1) P] ⦃x : P → _⦄ ⦃S⦄, Realises x J.numbers S → ∃ o, Measured R le (almost P) x D o := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  have := count.to_subtype
  obtain ⟨Y, M, lie₀, -, field⟩ := exists_legCover L (base n)
  obtain ⟨L₀, _, _, _, R₀, isRich_base₂⟩ := Bands.exists_realisation_rich M
  obtain ⟨Θ, fast, pos, theta, theta₀, F, G, pair, prof⟩ := exists_profile le R lie field.ge R₀ lie₀
  obtain ⟨Ω, wide, big⟩ := exists_slow (Bands.exists_spectrum R).choose_spec
  choose φ has val using exists_ripple pair prof
  have ℓ0 : 0 < base n * Real.log 2 := by have := NeZero.pos (base n); positivity
  generalize base n * Real.log 2 = ℓ at has val ℓ0
  obtain ⟨a, deg, anchor⟩ := exists_numbers (R := R) le
  have number (a : (Fld (base n))ˣ) : ((0, divOf R a, 0) : Triple L' Z) ∈ triples R ∧ ((0, 0, divOf R a) : Triple L' Z) ∈ triples R := by
    obtain ⟨x, y⟩ := stable_number R le (isRound a.1)
    exact ⟨by simpa [divOf] using sub_mem (first_mem x) (first_mem y), by simpa [divOf] using sub_mem (second_mem x) (second_mem y)⟩
  obtain ⟨E, eff, mem⟩ := exists_effective (R := R) <| count.union <| (Set.countable_range fun i : ℚ × ℤ => (lift (fixing le) (Θ <| · - (i.1 + i.2 * ℓ)), 0, 0)).union <|
    (Set.countable_range fun i : ℚ × ℤ => (lift (fixing le) (ripple ℓ Θ (i.1 + i.2 * ℓ)), 0, 0)).union <| (Set.countable_range fun j : ℤ => (Z.shift (Z.real j) Ω, 0, 0)).union <|
      Set.countable_range fun i : Place (Fld n) × Fin 4 =>
        ![(0, divOf R (a i.1), 0), (0, 0, divOf R (a i.1)), (0, (pencil R le i.1).div, 0), (0, 0, (pencil R le i.1).div)] i.2
  obtain ⟨D, single, range⟩ : ∃ D : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z, (∀ i, D (.single i 1) = balance R (base n) (E i)) ∧
      D.range = .span ℝ (Set.range fun i => balance R (base n) (E i)) := ⟨_, by simp, Finsupp.range_linearCombination ℝ⟩
  have span : .span ℝ (Set.range E) ≤ named R (base n) D.range := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨(eff i).mem, _, single i⟩)
  replace mem := fun T k m => span (mem T k m)
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range] at mem
  obtain ⟨given, moves, ripples, slides, primes⟩ := mem
  simp only [Prod.forall] at moves ripples primes
  obtain ⟨𝔭₀⟩ : Nonempty (Place (Fld n)) := inferInstance
  obtain ⟨u, eqs, units⟩ := exists_equations rich D fun χ => (range.le.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun i =>
    (pencil R le 𝔭₀).admissible_cut (eff i).mem : _ ≤ admissible R) ⟨χ, rfl⟩
  have inRange {T} (m : T ∈ named R (base n) D.range) (a : T.deg₁ = 0) (b : T.deg₂ = 0) : T ∈ D.range := by simpa [balance, a, b, Prod.mk_zero_zero] using m.2
  have vertical {J : L'.Place → ℝ} (z : ∫ v, J v = 0) : ((0, J, 0) ∈ named R (base n) D.range → (0, J, 0) ∈ D.range) ∧
      ((0, 0, J) ∈ named R (base n) D.range → (0, 0, J) ∈ D.range) := by constructor <;> exact (inRange · (by simp [Triple.deg₁, z]) (by simp [Triple.deg₂, z]))
  have pencils (𝔭) := And.intro ((vertical (deg 𝔭).1).1 (primes 𝔭 2 (by simpa using sub_mem (first_mem (pencil R le 𝔭).3) (first_mem (pencil R le 𝔭).4))))
    ((vertical (deg 𝔭).1).2 (primes 𝔭 3 (by simpa using sub_mem (second_mem (pencil R le 𝔭).3) (second_mem (pencil R le 𝔭).4))))
  choose χ₁ e₁ using fun 𝔭 => LinearMap.mem_range.1 ((vertical (deg 𝔭).2).1 (primes 𝔭 0 (number _).1))
  choose χ₂ e₂ using fun 𝔭 => LinearMap.mem_range.1 ((vertical (deg 𝔭).2).2 (primes 𝔭 1 (number _).2))
  choose χ e using fun r k => LinearMap.mem_range.1 <| show (lift (fixing le) (ripple ℓ Θ ((r : ℚ) + (k : ℤ) * ℓ)), 0, 0) ∈ D.range by
    obtain ⟨θ, θ', m, e⟩ := (isHalf le).ripple_mem theta ℓ (r + k * ℓ)
    have x := theta_mem_triples m.1; have y := theta_mem_triples m.2.1
    have k := ripples r k
    rw [← e, show ((θ - θ', 0, 0) : Triple L' Z) = (θ, 0, 0) - (θ', 0, 0) by simp] at k ⊢
    exact inRange (k (sub_mem x y)) (by rw [(hasDegrees_of_mem x).deg₁_sub (hasDegrees_of_mem y)]; simp [Triple.deg₁, m.2.2.1])
      (by rw [(hasDegrees_of_mem x).deg₂_sub (hasDegrees_of_mem y)]; simp [Triple.deg₂, m.2.2.2])
  obtain ⟨σ, sect⟩ : ∃ σ : Triple L' Z →ₗ[ℝ] ℕ →₀ ℝ, ∀ T ∈ D.range, D (σ T) = T := by
    obtain ⟨g, e⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
    obtain ⟨σ, rfl⟩ := g.exists_extend
    exact ⟨σ, fun T m => congr(($e ⟨T, m⟩).1)⟩
  refine ⟨D, u, eqs, given, ?_⟩
  have kernel (i : ℕ) := (shares_number (χ := Finsupp.single i 1 - σ (D (.single i 1))) eqs rich le 𝓗 1).1 (by simp [sect, divOf, Prod.mk_zero_zero])
  filter_upwards [units, eqs.orders rich 𝓜 𝓣, eventually_countable_forall.2 fun 𝔭 => ((shares_number eqs rich le 𝓗 _).1 (e₁ 𝔭)).and ((shares_number eqs rich le 𝓗 _).2 (e₂ 𝔭)),
    eventually_countable_forall.2 fun r => eventually_countable_forall.2 fun k => eventually_shares_of_hasProfile eqs rich le 𝓗 isRich_base₂ lie lie₀ field ((isHalf le).ripple_mem theta ..)
      ((isHalf field.ge).ripple_mem theta₀ ..) (has _) (e r k),
    eventually_countable_forall.2 kernel] with p ⟨⟨U, cauchy⟩, steady⟩ orders numbers bands kernel
  refine ⟨U, cauchy, fun i => (steady i).imp fun s => .imp_right fun w t l h m => by
    simpa using ((𝓣.isUnits_sq.agrees_one h m).symm.mul (U.agrees_rep (.single i t) h m).symm).within (by simpa using w t l h m), fun J tie P _ x S r => ?_⟩
  obtain ⟨o, def_o⟩ : ∃ o : Triple L' Z →ₗ[ℝ] P → ℝ, ∀ T q, o T q = extra (x q).2 (σ T) := ⟨.pi fun q => Finsupp.linearCombination ℝ (x q).2 ∘ₗ σ, fun _ _ => rfl⟩
  replace orders := orders U cauchy J r o fun T m => ⟨_, sect T m, def_o T⟩
  have eq : ∀ᶠ q in almost P, ∀ χ, o (D χ) q = extra (x q).2 χ := (eventually_countable_forall.2 fun i => (kernel i).ae_eq J tie r).mono fun q k =>
    DFunLike.congr_fun (show .proj q ∘ₗ o ∘ₗ D = Finsupp.linearCombination ℝ (x q).2 from Finsupp.lhom_ext' fun i => LinearMap.ext_ring <|
      (def_o ..).trans (sub_eq_zero.1 ((map_sub ..).symm.trans ((k i).trans ((val_anomalyExponent ..).trans
        (by simp [(x q).1.det_fixed.fieldAnomaly_eq]))))).symm)
  have anchored := anchor (fun q => (x q).1.det_fixed) (fun 𝔭 => ⟨orders, rich, (pencils 𝔭).1, (pencils 𝔭).2⟩) ⟨_, Set.countable_range _, range.le⟩ fun 𝔭 =>
    ⟨⟨_, e₁ 𝔭⟩, ⟨_, e₂ 𝔭⟩, by
      filter_upwards [eq, (numbers 𝔭).1.ae_eq J tie r, (numbers 𝔭).2.ae_eq J tie r] with q eq x₁ x₂
      rw [← e₁, ← e₂, eq, eq, x₁, x₂]; exact ⟨val_anomalyExponent .., val_fmirror_anomalyExponent ..⟩⟩
  have slide (j : ℤ) : Z.shift (Z.real j) Ω ∈ trueEquationBands R (base n) D.range := slides j <| theta_mem_triples <| by
    simpa [slide_eq_shift, smul_smul, ← Real.exp_add] using (wide.slide j).smul (Real.exp_pos (-(-j / 2))).le
  refine ⟨o, anchored, eq, (eq.and anchored.nonneg).mono fun q ⟨eq, k⟩ fin i => ?_, ?_⟩
  · have := k _ (span (Submodule.subset_span ⟨i, rfl⟩)) (eff i).1.nonneg (eff i).2.nonneg (eff i).3.nonneg
    rw [← orderAt_finite (c := fun q => (x q).1.det) (eff i).mem fin, ← single, eq] at this; simpa [extra] using this
  filter_upwards [eq, anchored.nonneg, anchored.far wide slide, eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun k => (bands i k).ae_eq J tie r]
    with q eq nonneg far link z
  refine exists_functional (orderAt R o (fun p => (x p).1.det) q ∘ₗ .inl ..) (fun θ m p => nonneg _ m p .rfl .rfl) fast pos ℓ0
    (fun r k => moves r k (theta_mem_triples ((isHalf le).isTheta_move theta _))) big slide (far z) (graph_nonneg _) (fun _ => summable_exp (x q).1.det_fixed) fun r k => ?_
  have adm : Admissible R (D (χ r k)) := (range.le.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun i =>
    (pencil R le 𝔭₀).admissible_cut (eff i).mem : _ ≤ admissible R) ⟨_, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.inl_apply, ← Prod.mk_zero_zero, ← e r k, orderAt_eq adm.1]
  simp only [balance, adm.2, adm.3, zero_smul, Prod.mk_zero_zero, sub_zero, zero_mul, add_zero, eq, link]
  exact val _ _ (x q).1.det_fixed z

end FormsAsCovers.Cover.Link
