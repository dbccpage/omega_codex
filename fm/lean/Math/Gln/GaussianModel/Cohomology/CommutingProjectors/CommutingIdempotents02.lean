import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.LabelProducts
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
noncomputable section
namespace GaussianCohomology.Spin
open Set Function Filter Topology MeasureTheory GaussianFoundations.Laurent
variable {R : Type} [OpField R] {ι T : Type*} [MeasurableSpace T]

private theorem pi_gen : (MeasurableSpace.pi : MeasurableSpace (ι → T)) =
    .generateFrom (generatePiSystem {A | ∃ i B, MeasurableSet B ∧ eval i ⁻¹' B = A}) := by
  rw [generateFrom_generatePiSystem_eq, MeasurableSpace.pi_eq_generateFrom_projections]

private theorem pi_meas {A} (h : A ∈ generatePiSystem {A : Set (ι → T) | ∃ i B, MeasurableSet B ∧ eval i ⁻¹' B = A}) : MeasurableSet A :=
  pi_gen.ge _ (.basic _ h)

theorem ext_pi {P Q : Label R (ι → T)} (h : ∀ i, P.map (· i) = Q.map (· i)) : P = Q := by
  refine Label.ext_of_generators pi_gen (isPiSystem_generatePiSystem _) fun A a => ?_
  induction a with
  | base a => obtain ⟨i, B, b, rfl⟩ := a; simpa [b] using congr($(h i) B)
  | inter a b _ p q => rw [← P.mul (pi_meas a) (pi_meas b), ← Q.mul (pi_meas a) (pi_meas b), p, q]

theorem in_pi {P : Label R (ι → T)} {S : Subring R} (cl : IsClosed (S : Set R)) (h : ∀ i, (P.map (· i)).In S) : P.In S := by
  refine P.in_of_generators (S := S.toAddSubgroup) pi_gen (isPiSystem_generatePiSystem _) cl S.one_mem fun A a => ?_
  induction a with
  | base a => obtain ⟨i, B, b, rfl⟩ := a; simpa [b] using h i B
  | inter a b _ p q => rw [← P.mul (pi_meas a) (pi_meas b)]; exact S.mul_mem p q

private theorem exists_bits (u : ι → Label R Bool) (c : ∀ i j, (u i).Commute (u j)) : ∃ P : Label R (ι → Bool), ∀ i, P.map (· i) = u i := by
  classical
  have ex (s : Finset ι) : ∃ Q : Label R (ι → Bool), ∀ i ∈ s, Q.map (· i) = u i := by
    obtain ⟨P, p⟩ := Label.exists_pi (fun i : s => u i) fun _ _ => c _ _
    exact ⟨P.map (fun x i => if h : i ∈ s then x ⟨i, h⟩ else true) .of_discrete, fun i h => by simpa [h] using p ⟨i, h⟩⟩
  choose Q q using ex
  have ev (s : Finset ι) (S : Set (s → Bool)) : Tendsto (fun t => Q t (cylinder s S)) atTop (𝓝 (Q s (cylinder s S))) := by
    refine tendsto_atTop_of_eventually_const (i₀ := s) fun t l => ?_
    have : (Q t).map s.restrict = (Q s).map s.restrict := ext_pi fun i => by simp [q t i (l i.2), q s i i.2]
    simpa [MeasurableSet.of_discrete, cylinder] using congr($this S)
  let e (V) := limUnder atTop fun t => Q t V
  have lim {V} (v : V ∈ measurableCylinders fun _ : ι => Bool) : Tendsto (fun t => Q t V) atTop (𝓝 (e V)) := by
    obtain ⟨s, S, -, rfl⟩ := (mem_measurableCylinders _).1 v
    exact tendsto_nhds_limUnder ⟨_, ev s S⟩
  have a : Label.IsAdditive (measurableCylinders _) e := ⟨isSetAlgebra_measurableCylinders,
    fun a b => tendsto_nhds_unique (((lim a).mul (lim b)).congr fun _ => Label.mul _ (.of_mem_measurableCylinders a) (.of_mem_measurableCylinders b))
      (lim (inter_mem_measurableCylinders a b)),
    fun a => tendsto_nhds_unique ((lim (compl_mem_measurableCylinders a)).congr fun _ => Label.compl _ (.of_mem_measurableCylinders a)) ((lim a).const_sub 1)⟩
  obtain ⟨P, p⟩ := a.exists_of_compact generateFrom_measurableCylinders.symm fun V v ε p => ⟨V, v, by
    obtain ⟨s, S, -, rfl⟩ := (mem_measurableCylinders _).1 v
    exact ((isClosed_discrete S).preimage (Finset.continuous_restrict _)).isCompact, subset_rfl, by simpa using p.le⟩
  refine ⟨P, fun i => Label.ext fun B b => ?_⟩
  rw [← q {i} i (by simp), Label.map_apply _ b, Label.map_apply _ b]
  exact (p _ (cylinder_mem_measurableCylinders {i} {x : _ → Bool | x ⟨i, Finset.mem_singleton_self i⟩ ∈ B} .of_discrete)).trans (ev _ _).limUnder_eq

theorem exists_joint [StandardBorelSpace T] [Nonempty T] (u : ι → Label R T) (c : ∀ i j, (u i).Commute (u j)) :
    ∃ P : Label R (ι → T), ∀ i, P.map (· i) = u i := by
  obtain ⟨f, m, inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated T
  obtain ⟨g, k, e⟩ := (m.measurableEmbedding inj).exists_measurable_extend measurable_id fun _ => ‹_›
  obtain ⟨Q, q⟩ := exists_bits (fun p : ι × ℕ => (u p.1).map (f · p.2)) fun _ _ => (c _ _).map_left.map_right
  refine ⟨Q.map fun x i => g fun n => x (i, n), fun i => ?_⟩
  have : Q.map (fun x n => x (i, n)) = (u i).map f := ext_pi fun n => by simpa using q (i, n)
  simpa [show ∀ t, g (f t) = t from congrFun e] using congr(Label.map $this g k)

theorem exists_events (e : ι → R) (i : ∀ i, e i * e i = e i) (c : ∀ i j, Commute (e i) (e j)) :
    ∃ P : Label R (ι → Bool), ∀ i, P {x | x i} = e i := by
  classical
  have ex (j) : ∃ u : Label R Bool, ∀ V ∈ univ, u V = (if true ∈ V then e j else 0) + if false ∈ V then 1 - e j else 0 := by
    refine Label.IsAdditive.exists_of_compact ⟨⟨trivial, by simp, by simp⟩, fun {A B} _ _ => ?_, fun {A} _ => ?_⟩
      (le_antisymm (fun _ _ => .basic _ trivial) le_top) fun V _ ε p => ⟨V, trivial, V.toFinite.isCompact, subset_rfl, by simpa using p.le⟩
    · by_cases true ∈ A <;> by_cases true ∈ B <;> by_cases false ∈ A <;> by_cases false ∈ B <;> simp [*, mul_sub, sub_mul]
    · by_cases true ∈ A <;> by_cases false ∈ A <;> simp [*]
  choose u h using ex
  obtain ⟨P, p⟩ := exists_bits u fun i j A B => by
    rw [h _ _ trivial, h _ _ trivial]; split_ifs <;> simp [commute_iff_eq, mul_sub, sub_mul, (c i j).eq]; abel
  refine ⟨P, fun i => ?_⟩
  have := congr($(p i) {true})
  rw [Label.map_apply _ .of_discrete, h _ _ trivial] at this
  exact this.trans (by simp)

end GaussianCohomology.Spin
