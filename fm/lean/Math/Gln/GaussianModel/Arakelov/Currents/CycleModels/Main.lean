import Gln.GaussianModel.Arakelov.Currents.CycleModels.Naturality
import Gln.GaussianModel.Arakelov.Currents.CycleModels.PositiveMeasure
import Gln.GaussianModel.Arakelov.Currents.CycleModels.FubiniForCurrents
import Gln.GaussianModel.Arakelov.CycleClasses.GraphAction
import Gln.GaussianModel.Arakelov.Hodge.ProductsOfClasses
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Kunneth
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.InducedMaps
import Gln.GaussianModel.Varieties.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
open GaussianVarieties GaussianVarieties.Weil GaussianVarieties.Setting GaussianVarieties.Ground in
theorem Arakelov.Current.ω_eq_zero [Ground] (X : Factor) (z : X.d = 0) : Weil.ω germs X = 0 := toH_injective germs (W := obj X) <| .trans
  ((mul_one _).symm.trans (((acts.flow X).deg_eq_bot (show 2 * (X.d : ℝ) < (0 : ℕ) + 2 by simp [z])).le ((acts.flow X).ω_mem (acts.theorem1.graded X).one_mem))) (map_zero _).symm

namespace Arakelov.Current.Infinite
open CategoryTheory MonoidalCategory GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound Hodge ComplexConjugate Analysis
open GaussianVarieties (Germs.LimCl.one Germs.LimCl.zero Qbar Germs Blocks Problem Λ Factor)
variable {F R E : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [QuaternionForms.VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] (𝔓 : Infinite τ γ E)
  [Theta.Multipliers R] [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasSections] {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors]

instance : Fact (∀ i, W.S.moving i) := ⟨Obj.Moving.out⟩

instance {X : Factor} : Fact (∀ i, (obj X).S.moving i) := ⟨fun _ => rfl⟩

variable {𝔓} in
theorem has_rules {x c} (h : (x, c) ∈ 𝔓.has (S := W.S) W.var) : IsCurrent c ∧ ∀ a ∈ basic W.S, c a.bar = conj (c a) := by
  suffices ∀ t ∈ volumes W.S, IsCurrent t.2 ∧ ∀ a ∈ basic W.S, t.2 a.bar = conj (t.2 a) from this _ h
  intro t m
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨_, _, h, rfl⟩ := m; exact ⟨isCurrent h, fun _ => current_bar h⟩
  | zero => exact ⟨⟨by simp, (bounded W.S).zero_mem⟩, by simp⟩
  | add _ _ _ _ p q => exact ⟨⟨by simp +contextual [p.1.1, q.1.1], (bounded W.S).add_mem p.1.2 q.1.2⟩, by simp +contextual [p.2, q.2]⟩
  | smul r _ _ p => exact ⟨⟨by simp +contextual [p.1.1], (bounded W.S).smul_of_tower_mem r p.1.2⟩, by simp +contextual [p.2]⟩

theorem has_block (f : Arrow V W) {π x c c'} (b : IsBlock f.hom π) (e : π.Bijective) (h : (Λ.pull f.hom.map x, c) ∈ 𝔓.has (S := V.S) V.var) (k : (x, c') ∈ 𝔓.has (S := W.S) W.var)
    (onto : ∀ (W : Obj) [W.HasMovingFactors] x, ∃ c, (x, c) ∈ 𝔓.has (S := W.S) W.var) {a} (m : a ∈ closed W.S) (z : a ∈ charge W.S 0) : c (f.pull a) = c' a := by
  obtain ⟨σ, map⟩ := b.isMap e
  obtain ⟨p', q', p, q, t', t, -⟩ := exists_computes (a := f.pull a) σ.part.isMap σ.part.analytic (f.isMap.pull_closed m) (f.isMap.pull_charge z)
  have back : σ.part.isMap.pull (f.pull a) = a := (f.isMap.induced.comp σ.part.isMap.induced).unique (q := id) (ψ := .id ..) ⟨fun _ => id, fun s => ⟨_, s, fun _ _ => rfl, rfl, rfl⟩⟩
    (fun φ _ y l => congrArg φ (funext ((show σ.var.Surjective from fun ⟨i, j⟩ => by
      obtain ⟨i, rfl⟩ := σ.equiv.surjective i; exact ⟨⟨i, j.cast (by rw [σ.factor])⟩, rfl⟩).forall.2 fun s => by
      obtain ⟨p, -, r, v⟩ := f.lifts (σ.var s)
      have := (σ.part.isMap.maps y l).1.2 _ ((ideal_eq_map _).ge (Ideal.mem_map_of_mem _ (V.e.reduce_eq_zero.1 (show V.e.reduce (p - .X s) = 0 by
        rw [map_sub, r, sub_eq_zero]; exact map.1 s))))
      simpa [v, sub_eq_zero, MvPolynomial.eval_map] using! this))) (closed_basic m)
  rw [has_computes h t, has_computes k (back ▸ t')]
  obtain ⟨n, r, B, cycle, rfl⟩ := exists_cycles (S := W.S) W.var x
  simp only [map_sum, map_smul, Finset.sum_apply, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨c, h⟩, c', k⟩ := And.intro (onto V (γ.cl _ ((B j).reindex σ))) (onto W (γ.cl _ (B j)))
  have := 𝔓.natural (a := f.pull a) σ (cycle j).1 (cycle j).2 k h (f.isMap.pull_closed m) (f.isMap.pull_charge z)
  rw [has_computes h t, has_computes k t', (cycle j).2.cl_reindex map] at this
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; linear_combination r j * this.symm

theorem exists_box (V W : Obj) [V.HasMovingFactors] [W.HasMovingFactors] : ∃ B : Λ V.var γ → Λ W.var γ → _,
    (∀ x y, ∃ c c', (x, c) ∈ 𝔓.has (S := V.S) V.var ∧ (y, c') ∈ 𝔓.has (S := W.S) W.var ∧ (Λ.box x y, B x y) ∈ 𝔓.has (S := V.S.prod W.S) (V.var.prod W.var) ∧
      ∀ a ∈ basic V.S, ∀ b ∈ basic W.S, a ∈ charge V.S 0 → b ∈ charge W.S 0 → B x y (Hodge.box a b) = c a * c' b) ∧
    ∀ m, ∀ a ∈ (basic V.S).toSubmodule ⊓ charge V.S m, ∀ a' ∈ (basic V.S).toSubmodule ⊓ charge V.S m,
      ∀ b ∈ (basic W.S).toSubmodule ⊓ charge W.S (-m), ∀ b' ∈ (basic W.S).toSubmodule ⊓ charge W.S (-m),
        ∀ x x' y y', B x y (Hodge.box a b) * B x' y' (Hodge.box a' b') = (-1) ^ m * (B x y' (Hodge.box a b') * B x' y (Hodge.box a' b)) := by
  have empty (W : Obj) [W.HasMovingFactors] (e : IsEmpty W.S.locus.sphere) (x) : (x, 0) ∈ 𝔓.has (S := W.S) W.var := by
    have : IsEmpty W.Pt := ⟨fun v => (Locus.exists_sphere (Y := W.S.locus) (v := fun s => algebraMap Qbar ℂ (v.eval (W.e.reduce (.X s))))
      (mem_locus.2 ⟨fun i => by simpa using! not_forall.1 (not_exists.1 (have := RingHom.ker_isPrime v.eval; W.e.irr_le_iff.not.1 v.relevant) i), fun i f m =>
        (MvPolynomial.comp_aeval_apply (W.e.system i).val ((Algebra.ofId Qbar ℂ).comp v.eval |>.restrictScalars ℤ) f).symm.trans (by rw [W.e.aeval_system i f m, map_zero])⟩)).elim isEmptyElim⟩
    have one : (1 : Λ W.var γ) = 0 := Germs.LimCl.one.unique Germs.LimCl.zero fun _ => (GaussianCohomology.ClassSpace.isAdditive_ord R).null
      (Variety.Mod.IsCoherentSupportedIn.null ⟨(Variety.Mod.onUniv _).1, fun z _ => (z.exists_coords_ne z.ideal.one_notMem).elim fun v => isEmptyElim v⟩)
    obtain rfl : x = 0 := eq_zero_of_zero_eq_one one.symm x
    exact zero_mem _
  have onto (W : Obj) [W.HasMovingFactors] (x) : ∃ c, (x, c) ∈ 𝔓.has (S := W.S) W.var := (isEmpty_or_nonempty _).elim (⟨0, empty W · x⟩)
    fun _ => ((𝔓.exists_square (S := W.S) (T := W.S) W.var W.var).choose_spec.1 x x).imp fun _ ⟨_, h, _⟩ => h
  obtain e | ⟨⟨v⟩⟩ := isEmpty_or_nonempty (V ⊗ W).S.locus.sphere
  · refine ⟨0, fun x y => (onto V x).imp fun c h => (onto W y).imp fun c' k => ⟨h, k, empty (V ⊗ W) e _, fun a _ b _ _ _ => ?_⟩, by simp⟩
    obtain _ | ⟨⟨u⟩⟩ := isEmpty_or_nonempty V.S.locus.sphere; simp [Subsingleton.elim a 0]
    obtain _ | ⟨⟨w⟩⟩ := isEmpty_or_nonempty W.S.locus.sphere; simp [Subsingleton.elim b 0]
    exact e.elim ⟨fun | ⟨.inl i, j⟩ => u.1 ⟨i, j⟩ | ⟨.inr i, j⟩ => w.1 ⟨i, j⟩, Part.mem_sphere.2 (Sum.rec (Part.mem_sphere.1 u.2) (Part.mem_sphere.1 w.2))⟩
  have : Nonempty V.S.locus.sphere := ⟨_, (Part.fst V.S W.S).map.maps v⟩
  have : Nonempty W.S.locus.sphere := ⟨_, (Part.snd V.S W.S).map.maps v⟩
  exact 𝔓.exists_square ..

theorem has_fubini {X : Factor} {x c} (zero : X.d = 0 → GaussianVarieties.Weil.ω γ X = 0) (h : (x, c) ∈ 𝔓.has (S := (obj X).S) (obj X).var) : c (fubini ()) = Λ.chi (x * GaussianVarieties.Weil.ω γ X) := by
  obtain ⟨p, e, one⟩ : ∃ p : Polynomial ℝ, (∀ t, Λ.chi (Λ.line (obj X).var γ (fun _ => t) * x) = p.eval t) ∧ p.coeff 1 = Λ.chi (x * GaussianVarieties.Weil.ω γ X) := by
    refine ⟨∑ k ∈ .range ((obj X).S.dim + 1), .monomial k ((k.factorial : ℝ)⁻¹ * Λ.chi (GaussianVarieties.Weil.ω γ X ^ k * x)), fun t => ?_, ?_⟩
    · simp only [Λ.line, Fintype.sum_unique (ι := Unit), _root_.smul_pow, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Polynomial.eval_finsetSum, Polynomial.eval_monomial, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm.trans (mul_right_comm ..)
    · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with z; simp [mul_comm]
      rw [zero (by simpa [Blocks.dim] using z)]; simp
  obtain ⟨n, l, deg⟩ := ((Filter.eventually_gt_atTop (Module.finrank ℂ (Ext (AmbientAffineSpace (obj X).S)))).and (Filter.eventually_ge_atTop p.natDegree)).exists
  have n0 : n ≠ 0 := l.ne_bot
  have m (j : Fin (n + 1)) : |(j / n : ℚ)| ≤ 1 := (abs_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ (mod_cast j.is_le) n.cast_nonneg)
  rw [has_eq h _ (Complex.ofRealCLM.toLinearMap ∘ₗ ∑ j : Fin (n + 1), (n * Locus.rate n j) • LinearMap.proj (Sum.inr ⟨_, m j⟩ : Index (obj X).S)) fun h => ?_, ← one]
  · have eq := congr((n * ($(Lagrange.eq_interpolate (s := .range (n + 1)) (f := p.comp (.X * .C (n : ℝ)⁻¹)) Nat.cast_injective.injOn <|
      Polynomial.degree_le_natDegree.trans_lt (by rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul_C (by simpa)]; norm_cast; simpa))).derivative.eval 0 : ℝ))
    refine congrArg Complex.ofReal (.trans ?_ (eq.symm.trans (by simp [Polynomial.derivative_comp, n0, ← Polynomial.coeff_zero_eq_eval_zero p.derivative, Polynomial.coeff_derivative])))
    simp only [Lagrange.interpolate_apply, map_sum, Polynomial.eval_finsetSum, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, LinearMap.proj_apply, reading_inr_eq_chi, e]; simp [div_eq_mul_inv, Locus.rate]; ring
  have sum := congr((n : ℂ) * current h (res $(sum_rate l ((n : ℝ)⁻¹ • fun x : AmbientAffineSpace (obj X).S => Real.log (∑ j, ‖x ⟨(), j⟩‖ ^ 2) / 2))))
  refine .trans (by rw [theta_smul]; simp [n0]; rfl) (sum.symm.trans ?_)
  simp only [LinearMap.comp_apply, map_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := current_res_exp_theta_pot h (D := ((j / n : ℚ) • 1, 0)) (.const 0) (Locus.degree_mem_ball fun _ => by simpa using m j)
  rw [pot, Fintype.sum_unique (ι := Unit)] at this
  rw [← Complex.coe_smul, map_smul, map_smul, smul_smul, ← div_eq_mul_inv]
  simp at this; simp [this, read, Locus.rate]; ring

open Classical in
def on (W : Obj) : Submodule ℝ (Λ W.var γ × Module.Dual ℂ (Hodge.Form W.S)) := if _ : W.HasMovingFactors then 𝔓.has W.var else ⊥

theorem on_eq (W : Obj) [h : W.HasMovingFactors] : 𝔓.on W = 𝔓.has W.var := dite_eq_left h

def modelCurrents (zero : ∀ X : Factor, X.d = 0 → GaussianVarieties.Weil.ω γ X = 0 := by exact ω_eq_zero) : Currents γ :=
  have onto (W : Obj) [W.HasMovingFactors] (x) : ∃ c, (x, c) ∈ 𝔓.has (S := W.S) W.var := ((𝔓.exists_box W W).choose_spec.1 x x).imp fun _ ⟨_, h, _⟩ => h
  { has := 𝔓.on
    current h := (has_rules ((𝔓.on_eq _).le h)).1
    neutral h _ n a _ z := has_eq ((𝔓.on_eq _).le h) a 0 (current_charge · n z)
    real h := (has_rules ((𝔓.on_eq _).le h)).2
    onto W _ := 𝔓.on_eq W ▸ onto W
    one {W _ x _} h := (has_eq ((𝔓.on_eq _).le h) 1 (Complex.ofRealCLM ∘ₗ .proj (.inr ⟨0, by simp⟩)) fun h => by simp [current_one, read]).trans (by
      obtain ⟨p, e, z⟩ := exists_hilbert (S := W.S) W.var x; simp [reading_inr_eq_chi, ← e, z])
    degree h := 𝔓.has_fubini (zero _) ((𝔓.on_eq _).le h)
    natural f _ _ _ _ b e h k _ _ m t := 𝔓.has_block f b e ((𝔓.on_eq _).le h) ((𝔓.on_eq _).le k) onto m (by simpa using type_le_charge t)
    fubini V W _ _ x y := let ⟨c, c', h⟩ := (𝔓.exists_box V W).choose_spec.1 x y; by simp only [on_eq]; exact ⟨c, c', _, h⟩
    swap V W _ _ := (𝔓.exists_box V W).imp fun _ => .imp_left fun h x y => let ⟨_, _, h⟩ := h x y; (𝔓.on_eq (V ⊗ W)).ge h.2.2.1
    positive d n s p := by rw [on_eq]; exact 𝔓.positive d n s p }

end Arakelov.Current.Infinite
