import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Matrix Function MeasureTheory Topology
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique.FinP

variable {G : Cpt} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

theorem intg {V : Type} [NormedAddCommGroup V] {f : G → V} (c : Continuous f) : Integrable f μ :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem exists_unit {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (A : Submodule ℂ C(G, ℂ))
    (hA : Dense (A : Set C(G, ℂ))) (φ : C(G, V)) : ∃ f ∈ A, ∫ y, f y • φ y ∂μ = φ 1 := by
  have := FiniteDimensional.complete ℂ V
  let T : C(G, ℂ) →ₗ[ℂ] V :=
    { toFun := fun f => ∫ y, f y • φ y ∂μ
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_smul]
        exact integral_add (intg μ (by fun_prop)) (intg μ (by fun_prop))
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_assoc, integral_smul, RingHom.id_apply] }
  have cT : Continuous T := (T.mkContinuous ‖φ‖ fun f => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y • φ y) (C := ‖φ‖ * ‖f‖) (.of_forall fun y => by
      rw [norm_smul, mul_comm]; gcongr; exacts [φ.norm_coe_le_norm y, f.norm_coe_le_norm y])
    simpa [T] using this).continuous
  by_contra n
  obtain ⟨l, l1, l0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := A.map T) (x := φ 1) (fun ⟨f, a, e⟩ => n ⟨f, a, e⟩) inferInstance
  have cl : Continuous l := l.continuous_of_finiteDimensional
  have z : (fun f => l (T f)) = fun _ => 0 := Continuous.ext_on hA (cl.comp cT) continuous_const fun f a => by
    have : l (T f) ∈ (A.map T).map l := ⟨_, ⟨f, a, rfl⟩, rfl⟩
    rwa [l0] at this
  have e := congrFun z ⟨fun y => star (l (φ y)), by fun_prop⟩
  have e2 : l (∫ y, star (l (φ y)) • φ y ∂μ) = ∫ y, l (star (l (φ y)) • φ y) ∂μ :=
    ((LinearMap.toContinuousLinearMap l).integral_comp_comm (intg μ (by fun_prop))).symm
  have e3 : ∫ y, l (star (l (φ y)) • φ y) ∂μ = ((∫ y, ‖l (φ y)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext y
    rw [map_smul, smul_eq_mul, Complex.star_def, Complex.conj_mul']; simp
  have p : 0 < ∫ y, ‖l (φ y)‖ ^ 2 ∂μ := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop)
    (HasCompactSupport.of_compactSpace _) (fun _ => by positivity) (by simpa using l1)
  have : l (∫ y, star (l (φ y)) • φ y ∂μ) = 0 := e
  rw [e2, e3] at this
  exact p.ne' (by exact_mod_cast this)

variable {n : ℕ} (π : Rep G n)
def ent (i j : Fin n) : C(G, ℂ) := ⟨fun g => (π g).1 i j, (continuous_mats π).matrix_elem i j⟩
def gens : Set C(G, ℂ) := Set.range (uncurry (ent π))
def poly : Subalgebra ℂ C(G, ℂ) := Algebra.adjoin ℂ (gens π ∪ star (gens π))

omit [MeasurableSpace G] [BorelSpace G] in
theorem poly_fg : (poly π).FG := Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.finite_range _).star, rfl⟩

omit [MeasurableSpace G] [BorelSpace G] in
theorem poly_dense (i : Injective π) : Dense (poly π : Set C(G, ℂ)) := by
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ (gens π)) fun x y ne => by
    have : ∃ a b, (π x).1 a b ≠ (π y).1 a b := by
      by_contra! h
      exact ne (i (Subtype.ext (Matrix.ext h)))
    obtain ⟨a, b, h⟩ := this
    exact ⟨_, ⟨ent π a b, StarAlgebra.subset_adjoin ℂ _ ⟨(a, b), rfl⟩, rfl⟩, h⟩
  intro f
  have : f ∈ (StarAlgebra.adjoin ℂ (gens π)).topologicalClosure := this ▸ trivial
  exact this

def Q (f : C(G, ℂ)) : Prop := ∀ k : C(G, ℂ), ∃ a ∈ poly π, ∀ x, a x = ∫ z, f (x * z) * k z ∂μ

theorem Q_gen (e : Fin n → Fin n → C(G, ℂ)) (m : ∀ i j, e i j ∈ poly π) (h : ∀ i j x z, e i j (x * z) = ∑ l, e i l x * e l j z) (i j) (f) (q : Q μ π f) :
    Q μ π (e i j * f) := fun k => by
  choose a ha ea using q
  refine ⟨∑ l, e i l * a (e l j * k), sum_mem fun l _ => mul_mem (m _ _) (ha _), fun x => ?_⟩
  simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, ea, h, ← integral_const_mul, Finset.sum_mul]
  rw [integral_finsetSum _ fun l _ => intg μ (by fun_prop)]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1; funext z; ring

theorem Q_poly {g : C(G, ℂ)} (h : g ∈ poly π) : Q μ π g := by
  suffices ∀ f, Q μ π f → Q μ π (g * f) by
    simpa using this 1 fun k => ⟨algebraMap ℂ _ (∫ z, k z ∂μ), Subalgebra.algebraMap_mem _ _, fun x => by simp⟩
  have e : ∀ i j x z, ent π i j (x * z) = ∑ l, ent π i l x * ent π l j z := fun i j x z => by
    show (π (x * z)).1 i j = _
    rw [val_mul, mul_apply]; rfl
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, hx⟩
    · exact Q_gen μ π (ent π) (fun i j => Algebra.subset_adjoin (.inl ⟨(i, j), rfl⟩)) e i j
    · obtain rfl : x = star (ent π i j) := by rw [← star_star x, ← hx]; rfl
      exact Q_gen μ π (fun i j => star (ent π i j)) (fun i j => Algebra.subset_adjoin (.inr ⟨(i, j), (star_star _).symm⟩))
        (fun i j x z => by simp [e]) i j
  | algebraMap c =>
    intro f q k
    obtain ⟨a, m, ea⟩ := q k
    exact ⟨c • a, Subalgebra.smul_mem _ m c, fun x => by simp [ea, ← integral_const_mul, mul_assoc]⟩
  | add x y _ _ hx hy =>
    intro f q k
    obtain ⟨a, m, ea⟩ := hx f q k
    obtain ⟨b, m', eb⟩ := hy f q k
    refine ⟨a + b, add_mem m m', fun t => ?_⟩
    rw [ContinuousMap.add_apply, ea, eb, ← integral_add (intg μ (by fun_prop)) (intg μ (by fun_prop))]
    simp [add_mul]
  | mul x y _ _ hx hy => intro f q; rw [mul_assoc]; exact hx _ (hy f q)

open scoped Matrix.Norms.Elementwise in
include μ in
theorem unitaryCharacter_mem_polynomial_entries (i : Injective π) {f : G → ℂ} (h : IsUnitaryRepCharacter f) : ∃ a ∈ poly π, ⇑a = f := by
  have c := h.continuous
  obtain ⟨d, ρ, rfl⟩ := h
  have cr : Continuous fun y : G => (ρ y⁻¹).1 := (continuous_mats ρ).comp continuous_inv
  obtain ⟨u, m, e⟩ := exists_unit μ (V := Mat d) (Subalgebra.toSubmodule (poly π)) (poly_dense π i) ⟨_, cr⟩
  obtain ⟨a, m, ea⟩ := Q_poly μ π m ⟨fun z => tr ρ z⁻¹, by fun_prop⟩
  refine ⟨a, m, funext fun x => ?_⟩
  let l : Mat d →ₗ[ℂ] ℂ := (traceLinearMap _ ℂ ℂ).comp (LinearMap.mulRight ℂ (ρ x).1)
  have := (LinearMap.toContinuousLinearMap l).integral_comp_comm (intg μ (f := fun y => u y • (ρ y⁻¹).1) (u.continuous.smul cr))
  have e' : ∫ y, u y • (ρ y⁻¹).1 ∂μ = (ρ 1⁻¹).1 := e
  rw [e', inv_one, val_one, ← integral_mul_left_eq_self _ x] at this
  rw [ea]
  convert this using 2 with z
  · funext z
    show u (x * z) * tr ρ z⁻¹ = l _
    rw [map_smul, smul_eq_mul]; congr 1
    show _ = (_ * _ : Mat d).trace
    rw [← val_mul]; simp [tr]
  · show _ = (1 * _ : Mat d).trace
    rw [one_mul]; rfl

end GeneralLinearForms.Unique.FinP

namespace GeneralLinearForms.Unique
open FinP

theorem s_fin (h1 : St_char) : St_fin := by
  intro G _
  classical
  borelize G.G
  obtain ⟨μ, _, _⟩ := GaussianFoundations.Galois.exists_haar G
  obtain ⟨n, π, i⟩ := exists_faithful G
  let p := ContinuousMap.compRightAlgHom ℂ ℂ (ContinuousMap.fst : C(G × G, G))
  let q := ContinuousMap.compRightAlgHom ℂ ℂ (ContinuousMap.snd : C(G × G, G))
  let B := (poly π).map p ⊔ (poly π).map q
  have : IsNoetherianRing B := isNoetherianRing_of_fg (((poly_fg π).map p).sup ((poly_fg π).map q))
  let J : Finset (G → ℂ) → Ideal B := fun s =>
    { carrier := {b | ∀ g h, (∀ f ∈ s, f g = f h) → b.1 (g, h) = 0}
      add_mem' := fun {a b} ha hb g h e => by simp [ha g h e, hb g h e]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun a b hb g h e => by simp [hb g h e] }
  obtain ⟨_, ⟨s, hs, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian B B) (J '' {s | ∀ f ∈ s, IsUnitaryRepCharacter f}) ⟨_, ∅, by simp, rfl⟩
  refine ⟨s, hs, fun g h e => (h1 G).2.2.1 g h fun f c => ?_⟩
  obtain ⟨a, m, rfl⟩ := unitaryCharacter_mem_polynomial_entries μ π i c
  have le : J s ≤ J (insert (⇑a) s) := fun b hb g h e => hb g h fun f m => e f (Finset.mem_insert_of_mem m)
  have eq : J s = J (insert (⇑a) s) := le.eq_of_not_lt (mx _ ⟨_, fun f m => (Finset.mem_insert.1 m).elim (· ▸ c) (hs f), rfl⟩)
  have : (⟨p a - q a, sub_mem (le_sup_left (α := Subalgebra _ _) ⟨a, m, rfl⟩) (le_sup_right (α := Subalgebra _ _) ⟨a, m, rfl⟩)⟩ : B) ∈ J s :=
    eq ▸ fun g h e => sub_eq_zero.2 (e _ (Finset.mem_insert_self _ _))
  exact sub_eq_zero.1 (this g h e)

end GeneralLinearForms.Unique
