import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.KFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.PolynomialIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
section
open Set Filter Topology Function MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility LocalHarmonicAnalysis.GlobalFlathSymplectic WhittakerFunctionals
open ContinuousLinearMap (adjoint)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def VectorsWithPrescribedKTypes (π : Cusp K (Fin n)) (T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)) : Set (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) :=
  {φ | φ ∈ π.1 ∧ ∀ a, (fun κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => φ (a * κ.1)) ∈ T}
theorem lagrange_exists_interpolation_formula_VT (π : Cusp K (Fin n)) (T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)) [FiniteDimensional ℂ T] :
    ∃ (m : ℕ) (ψ : Fin m → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (b : Fin m → AutomorphicRepresentationsGL.GA K (Fin n)) (c : Fin m → AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n →₀ ℂ),
      (∀ j, ψ j ∈ VectorsWithPrescribedKTypes π T) ∧ ∀ φ ∈ VectorsWithPrescribedKTypes π T, ∀ a (k : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n),
        φ (a * k.1) = ∑ j, ((c j).sum fun x z => z * φ (a * x.1)) * ψ j (b j * k.1) := by
  let g : VectorsWithPrescribedKTypes π T × AutomorphicRepresentationsGL.GA K (Fin n) → AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ := fun p κ => p.1.1 (p.2 * κ.1)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    Submodule.finiteDimensional_of_le (S₂ := T) (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact p.1.2.2 p.2))
  obtain ⟨m, t, c, h⟩ := E4.exists_lagrange_dual_expansion g
  refine ⟨m, fun j => (t j).1.1, fun j => (t j).2, c, fun j => (t j).1.2, fun φ hφ a k => ?_⟩
  have := congrFun (h (g (⟨φ, hφ⟩, a)) (Submodule.subset_span ⟨_, rfl⟩)) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g] at this
  exact this
end UnitaryWhittaker.CuspidalAdmissibility

namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility LocalHarmonicAnalysis.GlobalFlathSymplectic WhittakerFunctionals
open ContinuousLinearMap (adjoint)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rightTranslate_eq_sum_smul (π : Cusp K (Fin n)) (T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)) {m : ℕ} {ψ : Fin m → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
    {b : Fin m → AutomorphicRepresentationsGL.GA K (Fin n)} {c : Fin m → AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n →₀ ℂ}
    (h : ∀ φ ∈ VectorsWithPrescribedKTypes π T, ∀ a (k : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n), φ (a * k.1) = ∑ j, ((c j).sum fun x z => z * φ (a * x.1)) * ψ j (b j * k.1))
    (D : Dat π) {φ} (hφ : φ ∈ VectorsWithPrescribedKTypes π T) (k : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) :
    D.E.ρ k.1 (D.i ⟨φ, hφ.1⟩) =
      ∑ j, ψ j (b j * k.1) • ∑ x ∈ (c j).support, c j x • D.E.ρ x.1 (D.i ⟨φ, hφ.1⟩) := by
  have e : (⟨rt k.1 φ, π.rinv k.1 _ hφ.1⟩ : π.1) =
      ∑ j, ψ j (b j * k.1) • ∑ x ∈ (c j).support, c j x • (⟨rt x.1 φ, π.rinv x.1 _ hφ.1⟩ : π.1) := by
    refine Subtype.ext (funext fun a => ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt]
    rw [h φ hφ a k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.sum, mul_comm]
  calc D.E.ρ k.1 (D.i ⟨φ, hφ.1⟩) = D.i ⟨rt k.1 φ, π.rinv k.1 _ hφ.1⟩ := (D.i_K k.2 ⟨φ, hφ.1⟩).symm
    _ = _ := congrArg D.i e
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [map_smul]
      exact congrArg _ (D.i_K x.2 ⟨φ, hφ.1⟩)
theorem cuspidal_representation_admissible (π : Cusp K (Fin n)) (T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)) [FiniteDimensional ℂ T] :
    ∃ W : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ), FiniteDimensional ℂ W ∧ ∀ φ ∈ VectorsWithPrescribedKTypes π T, φ ∈ W := by
  classical
  obtain ⟨D⟩ := dat π
  have tp : Tp K n := ⟨locallyProfinite_GL_finiteAdeles, Kf_open⟩
  obtain ⟨m, ψ, b, c, hψ, h⟩ := lagrange_exists_interpolation_formula_VT π T
  have key := fun φ (hφ : φ ∈ VectorsWithPrescribedKTypes π T) k => rightTranslate_eq_sum_smul π T h D hφ k
  have kf : ∀ φ (hφ : φ ∈ VectorsWithPrescribedKTypes π T), IsKFiniteVector₂ (LocalHarmonicAnalysis.ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (D.i ⟨φ, hφ.1⟩) := fun φ hφ => by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun j : Fin m =>
      ∑ x ∈ (c j).support, c j x • D.E.ρ x.1 (D.i ⟨φ, hφ.1⟩))
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun j : Fin m =>
      ∑ x ∈ (c j).support, c j x • D.E.ρ x.1 (D.i ⟨φ, hφ.1⟩))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    show D.E.ρ k _ ∈ _
    rw [show D.E.ρ k (D.i ⟨φ, hφ.1⟩) = _ from key φ hφ ⟨k, hk⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have k2 : ∀ g ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n), MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) _ g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun g hg => mem_KA'.2 ⟨one_mem _, hg⟩
  have k1 : ∀ g ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n, MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n :=
    fun g hg => mem_KA'.2 ⟨hg, one_mem _⟩
  have sm : ∀ j, ∀ᶠ g in 𝓝 (1 : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)),
      D.E.ρ (MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) _ g) (D.i ⟨ψ j, (hψ j).1⟩) = D.i ⟨ψ j, (hψ j).1⟩ := fun j =>
    D.sm (flI tp) (tp.2.mem_nhds (one_mem _)) k2 (kf _ (hψ j))
  obtain ⟨J, Jo, -, hJ⟩ := tp.1 _ (inter_mem (eventually_all.2 sm) (tp.2.mem_nhds (one_mem _)))
  have inv : ∀ j, ∀ g ∈ J, ∀ y, ψ j (y * MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) _ g) = ψ j y := fun j g hg y => by
    have hg' := hJ hg
    have e1 : D.i ⟨rt (MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) _ g) (ψ j), π.rinv _ _ (hψ j).1⟩ = D.i ⟨ψ j, (hψ j).1⟩ :=
      (D.i_K (k2 g hg'.2) ⟨ψ j, (hψ j).1⟩).trans (hg'.1 j)
    exact congrFun (congrArg Subtype.val (D.inj e1)) y
  have fixJ : ∀ φ (hφ : φ ∈ VectorsWithPrescribedKTypes π T), ∀ g ∈ J,
      D.E.ρ (MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) _ g) (D.i ⟨φ, hφ.1⟩) = D.i ⟨φ, hφ.1⟩ := fun φ hφ g hg => by
    refine (key φ hφ ⟨_, k2 g (hJ hg).2⟩).trans ?_
    refine Eq.trans ?_ ((key φ hφ 1).symm.trans (by simp))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ψ j (b j * MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) _ g) = ψ j (b j * (1 : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n).1) from
      (inv j g hg (b j)).trans (by simp)]
  obtain ⟨E, ip, -, P⟩ := D.pk (flI tp)
  obtain ⟨m', e, -, -, -, hb⟩ := P.basis J Jo
  let T' : Submodule ℂ (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n → ℂ) := Submodule.span ℂ (Set.range fun j (k : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n) =>
    ψ j (b j * MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) k.1))
  haveI : FiniteDimensional ℂ T' := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨W, Wf, hW⟩ := exists_finiteDimensional_of_coefficient_mem (archimedeanMatrixGroup K n) E T'
  let Wb : Submodule ℂ D.E.E := ⨆ a, W.map (e a).1.toLinearMap
  have mem : ∀ φ (hφ : φ ∈ VectorsWithPrescribedKTypes π T), D.i ⟨φ, hφ.1⟩ ∈ Wb := fun φ hφ => by
    rw [← hb _ (fixJ φ hφ)]
    refine sum_mem fun a _ => Submodule.mem_iSup_of_mem a ⟨_, hW _ fun y => ?_, rfl⟩
    have : (fun k : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n => E.co (adjoint (e a).1 (D.i ⟨φ, hφ.1⟩)) y k) = ∑ j,
        inner ℂ ((e a).1 y) (∑ x ∈ (c j).support, c j x • D.E.ρ x.1 (D.i ⟨φ, hφ.1⟩)) •
          fun k : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n => ψ j (b j * MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) k.1) := funext fun k => by
      simp only [URep.co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← LocalHarmonicAnalysis.adj_tw (e a).1 (E.ρ k.1) (D.E.ρ (MonoidHom.inl _ _ k.1)) ((e a).2.1 k.1),
        ContinuousLinearMap.adjoint_inner_right,
        show D.E.ρ (MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) k.1) (D.i ⟨φ, hφ.1⟩) = _ from key φ hφ ⟨_, k1 _ k.2⟩,
        inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
    rw [this]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨(Wb.comap D.i).map π.1.subtype, ?_, fun φ hφ => ⟨⟨φ, hφ.1⟩, mem φ hφ, rfl⟩⟩
  have : FiniteDimensional ℂ (Wb.comap D.i) := Module.Finite.of_injective
    ((D.i ∘ₗ (Wb.comap D.i).subtype).codRestrict Wb fun x => x.2)
    fun a b e => Subtype.ext (D.inj (congrArg Subtype.val e))
  infer_instance
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer AutomorphicRepresentationsGL
section gen
variable {X : Type}
theorem near_inj (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] : ∃ (P : Finset X) (δ : ℝ) (m : ℕ) (g : Fin m → V),
    0 < δ ∧ ∀ A : V →ₗ[ℂ] V, (∀ j, ∀ x ∈ P, ‖(A (g j)).1 x - (g j).1 x‖ ≤ δ) → Injective A := by
  classical
  have e : Submodule.span ℂ (Set.range fun F : V => F.1) = V := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun F hF => Submodule.subset_span ⟨⟨F, hF⟩, rfl⟩
    rintro _ ⟨F, rfl⟩; exact F.2
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun F : V => F.1)) := by rw [e]; infer_instance
  obtain ⟨m, t, c, h⟩ := E4.exists_lagrange_dual_expansion (fun F : V => F.1)
  let L : Fin m → (X → ℂ) → ℂ := fun j f => (c j).sum fun x a => a * f x
  have Lsub : ∀ j f f', L j (f - f') = L j f - L j f' := fun j f f' => by
    simp only [L, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have Lsum : ∀ i (s : Finset (Fin m)) (a : Fin m → ℂ) (f : Fin m → X → ℂ), L i (∑ j ∈ s, a j • f j) = ∑ j ∈ s, a j * L i (f j) := fun i s a f => by
    simp only [L, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  have rep : ∀ F : V, F = ∑ j, L j F.1 • t j := fun F => Subtype.ext (by
    rw [Submodule.coe_sum]; exact (h F.1 (by rw [e]; exact F.2)).trans (Finset.sum_congr rfl fun j _ => rfl))
  let Cc : ℝ := ∑ i, ∑ x ∈ (c i).support, ‖c i x‖
  have Cc0 : 0 ≤ Cc := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => norm_nonneg _
  refine ⟨Finset.univ.biUnion fun i => (c i).support, 1 / (2 * (m * Cc + 1)), m, t, by positivity,
    fun A hA => (injective_iff_map_eq_zero A).2 fun F hF => ?_⟩
  have bnd : ∀ i j, ‖L i ((t j).1 - (A (t j)).1)‖ ≤ Cc * (1 / (2 * (m * Cc + 1))) := fun i j => by
    simp only [L, Finsupp.sum, Pi.sub_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ (c i).support, ‖c i x * ((t j).1 x - (A (t j)).1 x)‖
        ≤ ∑ x ∈ (c i).support, ‖c i x‖ * (1 / (2 * (m * Cc + 1))) := Finset.sum_le_sum fun x hx => by
          rw [norm_mul, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hA j x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)) (norm_nonneg _)
      _ = (∑ x ∈ (c i).support, ‖c i x‖) * (1 / (2 * (m * Cc + 1))) := by rw [Finset.sum_mul]
      _ ≤ Cc * (1 / (2 * (m * Cc + 1))) := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ x ∈ (c i).support, ‖c i x‖) (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (by positivity)
  have key : ∀ i, L i F.1 = ∑ j, L j F.1 * L i ((t j).1 - (A (t j)).1) := fun i => by
    set a : Fin m → ℂ := fun j => L j F.1 with ha
    have hF' : F = ∑ j, a j • t j := rep F
    have e2 : A F = ∑ j, a j • A (t j) := by rw [hF', map_sum]; simp only [map_smul]
    have e3 : F.1 - (A F).1 = ∑ j, a j • ((t j).1 - (A (t j)).1) := by
      rw [e2]
      conv_lhs => rw [hF']
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_sub, Finset.sum_sub_distrib]
    calc L i F.1 = L i (F.1 - (A F).1) := by rw [hF]; simp
      _ = _ := by rw [e3, Lsum]
  let S : ℝ := ∑ j, ‖L j F.1‖
  have hS : S ≤ S / 2 := by
    have : ∀ i, ‖L i F.1‖ ≤ S * (Cc * (1 / (2 * (m * Cc + 1)))) := fun i => by
      rw [key i]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bnd i j) (norm_nonneg _)
    calc S ≤ ∑ _i : Fin m, S * (Cc * (1 / (2 * (m * Cc + 1)))) := Finset.sum_le_sum fun i _ => this i
      _ = S * (m * Cc / (2 * (m * Cc + 1))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ ≤ S * (1 / 2) := mul_le_mul_of_nonneg_left (by
          rw [div_le_iff₀ (by positivity)]; nlinarith) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = S / 2 := by ring
  have S0 : S = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have : ∀ j, L j F.1 = 0 := fun j => norm_eq_zero.1 (le_antisymm
    (S0 ▸ Finset.single_le_sum (f := fun j => ‖L j F.1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _))
  rw [rep F]; simp [this]
theorem T_int' {Y : Type} (T : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ T] [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → X → ℂ} (h1 : ∀ u, g u ∈ T) (h2 : ∀ k, Integrable (fun u => g u k) ν) :
    (fun k => ∫ u, g u k ∂ν) ∈ T := by
  have e : Submodule.span ℂ (Set.range fun F : T => F.1) = T := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun F hF => Submodule.subset_span ⟨⟨F, hF⟩, rfl⟩
    rintro _ ⟨F, rfl⟩; exact F.2
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun F : T => F.1)) := by rw [e]; infer_instance
  obtain ⟨k, τ, c, b⟩ := E4.exists_lagrange_dual_expansion (fun F : T => F.1)
  have : (fun k => ∫ u, g u k ∂ν) = ∑ j, (∫ u, ∑ x ∈ (c j).support, c j x * g u x ∂ν) • (τ j).1 := funext fun k => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← integral_mul_const]
    rw [← integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun x _ => (h2 x).const_mul _).mul_const _]
    refine integral_congr_ae (.of_forall fun u => (congrFun (b _ (by rw [e]; exact h1 u)) k).trans ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (τ j).2
end gen
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cont_π (π : Cusp K (Fin n)) {φ} (hφ : φ ∈ π.1) : Continuous φ := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, h⟩ := π.2
  have c1 : Continuous (res1 φ) := (h.1.1 ⟨φ, hφ, rfl⟩).1
  have : φ = fun g => Complex.exp (s * tG g) * res1 φ (pj g) := funext fun g => hs.eq hφ g
  rw [this]
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_logNormDet))).mul
    (c1.comp continuous_normOneProj)
theorem mem_G1_of_mem_KA {k : AutomorphicRepresentationsGL.GA K (Fin n)} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) : k ∈ AutomorphicRepresentationsGL.G1 K (Fin n) := AutomorphicRepresentationsGL.Loc.KA_le_G1 heckeAbs hk
def CuspFormsOfCompactType (π : Cusp K (Fin n)) (T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)) : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) where
  carrier := VectorsWithPrescribedKTypes π T
  zero_mem' := ⟨zero_mem _, fun a => T.zero_mem⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun a => add_mem (ha.2 a) (hb.2 a)⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, fun a => Submodule.smul_mem _ c (h.2 a)⟩
abbrev CompactTimesSupport (α0 : AutomorphicRepresentationsGL.G1 K (Fin n) → ℝ) := AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n × tsupport α0
def νs (μ1 : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) (α0 : AutomorphicRepresentationsGL.G1 K (Fin n) → ℝ) : Measure (CompactTimesSupport α0) :=
  (normalizedHaar (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) univ).prod (μ1.comap Subtype.val)
def ps {α0 : AutomorphicRepresentationsGL.G1 K (Fin n) → ℝ} (z : CompactTimesSupport α0) : AutomorphicRepresentationsGL.GA K (Fin n) := z.1.1⁻¹ * z.2.1.1 * z.1.1
def ConjugationAveragedSmoothing (μ1 : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) (α0 : AutomorphicRepresentationsGL.G1 K (Fin n) → ℝ) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)
    (h : AutomorphicRepresentationsGL.GA K (Fin n)) : ℂ := ∫ z, (α0 z.2.1 : ℂ) * F (h * ps z) ∂νs μ1 α0
section
variable {μ1 : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} [μ1.IsHaarMeasure] {α0 : AutomorphicRepresentationsGL.G1 K (Fin n) → ℝ}
theorem ps_cont : Continuous (ps (α0 := α0)) := by
  unfold ps; fun_prop
instance : CompactSpace (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄
theorem comap_fin (hs : HasCompactSupport α0) : IsFiniteMeasure (μ1.comap (Subtype.val : tsupport α0 → _)) := ⟨by
  rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => (isClosed_tsupport α0).measurableSet.subtype_image hs)
    _ MeasurableSet.univ, image_univ, Subtype.range_coe]
  exact hs.measure_lt_top⟩
theorem νs_fin (hs : HasCompactSupport α0) : IsFiniteMeasure (νs μ1 α0) := by
  have := comap_fin (μ1 := μ1) hs
  unfold νs; infer_instance
theorem integrable_Rs_integrand (hs : HasCompactSupport α0) (hc : Continuous α0) {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hF : Continuous F) (h) :
    Integrable (fun z : CompactTimesSupport α0 => (α0 z.2.1 : ℂ) * F (h * ps z)) (νs μ1 α0) := by
  have : CompactSpace (tsupport α0) := isCompact_iff_compactSpace.1 hs
  have fin := νs_fin (μ1 := μ1) hs
  have : IsFiniteMeasureOnCompacts (νs μ1 α0) := ⟨fun _ _ => measure_lt_top _ _⟩
  refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
  exact (Complex.continuous_ofReal.comp (hc.comp (continuous_subtype_val.comp continuous_snd))).mul
    (hF.comp (continuous_const.mul ps_cont))
theorem conjugationAveragedSmoothing_mem (D : Dat π) (hs : HasCompactSupport α0) (hc : Continuous α0) {F} (hF : F ∈ π.1) :
    ConjugationAveragedSmoothing μ1 α0 F ∈ π.1 := by
  have : CompactSpace (tsupport α0) := isCompact_iff_compactSpace.1 hs
  have := νs_fin (μ1 := μ1) hs
  obtain ⟨ψ, e, -⟩ := D.conv (CompactTimesSupport α0) (νs μ1 α0) ps ps_cont (fun z => (α0 z.2.1 : ℂ))
    (Complex.continuous_ofReal.comp (hc.comp (continuous_subtype_val.comp continuous_snd))) ⟨F, hF⟩
  have : ConjugationAveragedSmoothing μ1 α0 F = ψ.1 := by rw [e]; rfl
  rw [this]; exact ψ.2
theorem Rs_map_add (hs : HasCompactSupport α0) (hc : Continuous α0) {F F'} (hF : Continuous F) (hF' : Continuous F') :
    ConjugationAveragedSmoothing μ1 α0 (F + F') = ConjugationAveragedSmoothing μ1 α0 F + ConjugationAveragedSmoothing μ1 α0 F' := funext fun h => by
  simp only [ConjugationAveragedSmoothing, Pi.add_apply, mul_add]
  exact integral_add (integrable_Rs_integrand hs hc hF h) (integrable_Rs_integrand hs hc hF' h)
theorem Rs_map_smul (c : ℂ) (F) : ConjugationAveragedSmoothing μ1 α0 (c • F) = c • ConjugationAveragedSmoothing μ1 α0 F := funext fun h => by
  simp only [ConjugationAveragedSmoothing, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => by ring)
set_option synthInstance.maxHeartbeats 200000 in
theorem Rs_mul_compact_eq_integral (hs : HasCompactSupport α0) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (k : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) :
    ConjugationAveragedSmoothing μ1 α0 F (a * k.1) = ∫ z, (α0 z.2.1 : ℂ) * F (a * ps z * k.1) ∂νs μ1 α0 := by
  have : CompactSpace (tsupport α0) := isCompact_iff_compactSpace.1 hs
  let e : CompactTimesSupport α0 ≃ᵐ CompactTimesSupport α0 := MeasurableEquiv.prodCongr (MeasurableEquiv.mulRight k) (MeasurableEquiv.refl _)
  have hmp : MeasurePreserving e (νs μ1 α0) (νs μ1 α0) := by
    have hf := comap_fin (μ1 := μ1) hs
    have : SigmaFinite (μ1.comap (Subtype.val : tsupport α0 → _)) := @IsFiniteMeasure.toSigmaFinite _ _ _ hf
    have h1 : MeasurePreserving (· * k) (normalizedHaar (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) univ) (normalizedHaar (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) univ) :=
      ⟨measurable_mul_const k, right_K (K := ⊤) _ isCompact_univ (Subgroup.mem_top k)⟩
    exact h1.prod (MeasurePreserving.id _)
  rw [ConjugationAveragedSmoothing, ← hmp.integral_comp' (g := fun z => (α0 z.2.1 : ℂ) * F (a * k.1 * ps z))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show (α0 z.2.1 : ℂ) * F (a * k.1 * ((z.1 * k)⁻¹.1 * z.2.1.1 * (z.1 * k).1)) = _
  congr 2
  simp only [ps, Subgroup.coe_mul, _root_.mul_inv_rev, Subgroup.coe_inv]
  group
end
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {μ1 : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} [μ1.IsHaarMeasure] {α0 : AutomorphicRepresentationsGL.G1 K (Fin n) → ℝ}
theorem int_cont (hs : HasCompactSupport α0) {E' : Type} [NormedAddCommGroup E'] {G : CompactTimesSupport α0 → E'} (hG : Continuous G) : Integrable G (νs μ1 α0) := by
  have : CompactSpace (tsupport α0) := isCompact_iff_compactSpace.1 hs
  have fin := νs_fin (μ1 := μ1) hs
  have : IsFiniteMeasureOnCompacts (νs μ1 α0) := ⟨fun _ _ => measure_lt_top _ _⟩
  exact hG.integrable_of_hasCompactSupport (.of_compactSpace _)
theorem Rs_restrict_compact_mem_of_mem_VT (hs : HasCompactSupport α0) (hc : Continuous α0) {π : Cusp K (Fin n)}
    {T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)} [FiniteDimensional ℂ T] {F} (hF : F ∈ VectorsWithPrescribedKTypes π T) (a : AutomorphicRepresentationsGL.GA K (Fin n)) :
    (fun κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => ConjugationAveragedSmoothing μ1 α0 F (a * κ.1)) ∈ T := by
  have cF := cont_π π hF.1
  have : (fun κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => ConjugationAveragedSmoothing μ1 α0 F (a * κ.1)) =
      fun κ => ∫ z, (fun z (κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) => (α0 z.2.1 : ℂ) * F (a * ps z * κ.1)) z κ ∂νs μ1 α0 :=
    funext fun κ => Rs_mul_compact_eq_integral hs F a κ
  rw [this]
  refine T_int' T (fun z => ?_) fun κ => int_cont hs ?_
  · exact Submodule.smul_mem _ (α0 z.2.1 : ℂ) (hF.2 (a * ps z))
  · exact (Complex.continuous_ofReal.comp (hc.comp (continuous_subtype_val.comp continuous_snd))).mul
      (cF.comp ((continuous_const.mul ps_cont).mul continuous_const))
theorem inner_eq (G : AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ) :
    ∫ y : tsupport α0, (α0 y.1 : ℂ) * G y.1 ∂(μ1.comap Subtype.val) = ∫ y, (α0 y : ℂ) * G y ∂μ1 := by
  rw [integral_subtype_comap (isClosed_tsupport α0).measurableSet (fun y => (α0 y : ℂ) * G y)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]
set_option synthInstance.maxHeartbeats 400000 in
theorem mass (hs : HasCompactSupport α0) (h1 : ∫ x, α0 x ∂μ1 = 1) : ∫ z, (α0 z.2.1 : ℂ) ∂νs μ1 α0 = 1 := by
  have hf := comap_fin (μ1 := μ1) hs
  have : SigmaFinite (μ1.comap (Subtype.val : tsupport α0 → _)) := @IsFiniteMeasure.toSigmaFinite _ _ _ hf
  rw [νs, integral_fun_snd (fun y : tsupport α0 => (α0 y.1 : ℂ))]
  have e := inner_eq (μ1 := μ1) (α0 := α0) (fun _ => 1)
  simp only [mul_one] at e
  rw [e, integral_complex_ofReal, h1]
  simp [Measure.real]
theorem norm_Rs_sub_self_le (hs : HasCompactSupport α0) (hc : Continuous α0) (h0 : ∀ x, 0 ≤ α0 x) (h1 : ∫ x, α0 x ∂μ1 = 1)
    {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hF : Continuous F) (x : AutomorphicRepresentationsGL.GA K (Fin n)) {δ : ℝ}
    (hU : ∀ y, α0 y ≠ 0 → ∀ κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, ‖F (x * (κ.1⁻¹ * y.1 * κ.1)) - F x‖ ≤ δ) :
    ‖ConjugationAveragedSmoothing μ1 α0 F x - F x‖ ≤ δ := by
  have fin := νs_fin (μ1 := μ1) hs
  have ca : Continuous fun z : CompactTimesSupport α0 => (α0 z.2.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hc.comp (continuous_subtype_val.comp continuous_snd))
  have e : ConjugationAveragedSmoothing μ1 α0 F x - F x = ∫ z, (α0 z.2.1 : ℂ) * (F (x * ps z) - F x) ∂νs μ1 α0 := by
    have e2 : F x = ∫ z, (α0 z.2.1 : ℂ) * F x ∂νs μ1 α0 := by rw [integral_mul_const, mass hs h1, one_mul]
    conv_lhs => rw [e2]
    exact (integral_sub (integrable_Rs_integrand hs hc hF x) (int_cont hs (ca.mul continuous_const))).symm.trans
      (integral_congr_ae (.of_forall fun z => by simp only [Pi.mul_apply]; ring))
  rw [e]
  have m2 : ∫ z, α0 z.2.1 * δ ∂νs μ1 α0 = δ := by
    rw [integral_mul_const]
    have := mass (μ1 := μ1) hs h1
    rw [integral_complex_ofReal] at this
    rw [Complex.ofReal_eq_one.1 this, one_mul]
  refine (norm_integral_le_of_norm_le (int_cont hs ((hc.comp (continuous_subtype_val.comp continuous_snd)).mul
    continuous_const)) (.of_forall fun z => ?_)).trans m2.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 _)]
  by_cases hz : α0 z.2.1 = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (hU _ hz z.1) (h0 _)
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section
variable {μ1 : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} [μ1.IsHaarMeasure] {α0 : AutomorphicRepresentationsGL.G1 K (Fin n) → ℝ}
theorem integrable_compactSupport_mul_continuous (hs : HasCompactSupport α0) (hc : Continuous α0) {G : AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ} (hG : Continuous G) :
    Integrable (fun y => (α0 y : ℂ) * G y) μ1 :=
  ((Complex.continuous_ofReal.comp hc).mul hG).integrable_of_hasCompactSupport
    ((hs.comp_left Complex.ofReal_zero).mul_right)
set_option synthInstance.maxHeartbeats 400000 in
theorem Rs_bounded_of_mem_VT (hs : HasCompactSupport α0) (hc : Continuous α0) {π : Cusp K (Fin n)} (descentField1 : Cen π.1 0)
    {T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)} [FiniteDimensional ℂ T]
    (hsm : ∀ φ ∈ π.1, ∃ C, ∀ g : AutomorphicRepresentationsGL.G1 K (Fin n), ‖∫ y, (α0 y : ℂ) * φ (g.1 * y.1) ∂μ1‖ ≤ C)
    {F} (hF : F ∈ VectorsWithPrescribedKTypes π T) : ∃ B, ∀ h, ‖ConjugationAveragedSmoothing μ1 α0 F h‖ ≤ B := by
  classical
  obtain ⟨m, ψ, b, c, hψ, hl⟩ := lagrange_exists_interpolation_formula_VT π T
  let v : Fin m → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ := fun j => ∑ x ∈ (c j).support, c j x • rt x.1 F
  have hv : ∀ j, v j ∈ π.1 := fun j => sum_mem fun x _ => Submodule.smul_mem _ _ (π.rinv _ _ hF.1)
  have ev : ∀ j g, v j g = (c j).sum fun x z => z * F (g * x.1) := fun j g => by
    simp [v, Finsupp.sum, rt]
  choose C hC using fun j => hsm _ (hv j)
  have hC' : ∀ j (g : AutomorphicRepresentationsGL.GA K (Fin n)), ‖∫ y, (α0 y : ℂ) * v j (g * y.1) ∂μ1‖ ≤ C j := fun j g => by
    have : ∀ y : AutomorphicRepresentationsGL.G1 K (Fin n), v j (g * y.1) = v j ((pj g).1 * y.1) := fun y => by
      rw [descentField1.eq (hv j) (g * y.1), descentField1.eq (hv j) ((pj g).1 * y.1)]
      simp [normOneProj_mul, normOneProj_coe]
    simp_rw [this]; exact hC j (pj g)
  have hB : ∀ j, ∃ B, ∀ κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, ‖ψ j (b j * κ.1)‖ ≤ B := fun j => by
    have cj : Continuous fun κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => ψ j (b j * κ.1) :=
      (cont_π π (hψ j).1).comp (continuous_const.mul continuous_subtype_val)
    obtain ⟨B, hB⟩ := (isCompact_range cj).isBounded.exists_norm_le
    exact ⟨B, fun κ => hB _ ⟨κ, rfl⟩⟩
  choose Bj hBj using hB
  refine ⟨∑ j, Bj j * C j, fun h => ?_⟩
  have hf := comap_fin (μ1 := μ1) hs
  have : SigmaFinite (μ1.comap (Subtype.val : tsupport α0 → _)) := @IsFiniteMeasure.toSigmaFinite _ _ _ hf
  have cF := cont_π π hF.1
  have hp : IsProbabilityMeasure (normalizedHaar (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) univ) := inferInstance
  suffices key : ∀ κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, ‖∫ y : tsupport α0, (α0 y.1 : ℂ) * F (h * ps ((κ, y) : CompactTimesSupport α0))
      ∂(μ1.comap Subtype.val)‖ ≤ ∑ j, Bj j * C j by
    rw [ConjugationAveragedSmoothing, νs, integral_prod _ (integrable_Rs_integrand hs hc cF h)]
    refine (norm_integral_le_of_norm_le_const (C := ∑ j, Bj j * C j) (.of_forall key)).trans ?_
    simp
  intro κ
  have e1 : ∀ y : AutomorphicRepresentationsGL.G1 K (Fin n), F (h * (κ.1⁻¹ * y.1 * κ.1)) = ∑ j, ψ j (b j * κ.1) * v j (h * κ.1⁻¹ * y.1) :=
    fun y => by
      rw [show h * (κ.1⁻¹ * y.1 * κ.1) = (h * κ.1⁻¹ * y.1) * κ.1 by group, hl F hF _ κ]
      exact Finset.sum_congr rfl fun j _ => by rw [ev, mul_comm]
  have e2 := inner_eq (μ1 := μ1) (α0 := α0) (fun y => F (h * (κ.1⁻¹ * y.1 * κ.1)))
  show ‖∫ y : tsupport α0, (α0 y.1 : ℂ) * F (h * (κ.1⁻¹ * y.1.1 * κ.1)) ∂(μ1.comap Subtype.val)‖ ≤ _
  rw [e2]
  simp_rw [e1, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => ?_]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have : ∫ y, (α0 y : ℂ) * (ψ j (b j * κ.1) * v j (h * κ.1⁻¹ * y.1)) ∂μ1 =
        ψ j (b j * κ.1) * ∫ y, (α0 y : ℂ) * v j (h * κ.1⁻¹ * y.1) ∂μ1 := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y => by ring)
    rw [this, norm_mul]
    exact mul_le_mul (hBj j κ) (hC' j _) (norm_nonneg _) ((norm_nonneg _).trans (hBj j κ))
  · have := integrable_compactSupport_mul_continuous (μ1 := μ1) hs hc (G := fun y => ψ j (b j * κ.1) * v j (h * κ.1⁻¹ * y.1))
      (continuous_const.mul ((cont_π π (hv j)).comp (continuous_const.mul continuous_subtype_val)))
    exact this
end
theorem kFinite_cuspForm_bounded (π : Cusp K (Fin n)) (descentField1 : Cen π.1 0) (T : Submodule ℂ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ)) [FiniteDimensional ℂ T]
    {φ} (hφ : φ ∈ VectorsWithPrescribedKTypes π T) : ∃ B, ∀ g, ‖φ g‖ ≤ B := by
  classical
  obtain ⟨W, hW, hVW⟩ := cuspidal_representation_admissible π T
  have : FiniteDimensional ℂ (CuspFormsOfCompactType π T) := Submodule.finiteDimensional_of_le (S₂ := W) fun x hx => hVW x hx
  obtain ⟨P, δ, m, g, δ0, hinj⟩ := near_inj (CuspFormsOfCompactType π T)
  obtain ⟨D⟩ := dat π
  obtain ⟨-, μ1, D1, hμ, hD, hcr⟩ := π.2
  have := hμ
  have sm := ((LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n) μ1 D1 hμ hD).2
  have hU : ∀ᶠ y in 𝓝 (1 : AutomorphicRepresentationsGL.G1 K (Fin n)), ∀ j, ∀ x ∈ P, ∀ κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n,
      ‖(g j).1 (x * (κ.1⁻¹ * y.1 * κ.1)) - (g j).1 x‖ ≤ δ := by
    refine eventually_all.2 fun j => (eventually_all_finset P).2 fun x _ => ?_
    have cg := cont_π π (g j).2.1
    have := (isCompact_univ : IsCompact (univ : Set (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n))).eventually_forall_of_forall_eventually
      (x₀ := (1 : AutomorphicRepresentationsGL.G1 K (Fin n)))
      (P := fun y κ => ‖(g j).1 (x * (κ.1⁻¹ * y.1 * κ.1)) - (g j).1 x‖ ≤ δ) fun κ _ => by
        have c2 : Continuous fun p : AutomorphicRepresentationsGL.G1 K (Fin n) × AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => (g j).1 (x * (p.2.1⁻¹ * p.1.1 * p.2.1)) :=
          cg.comp (by fun_prop)
        have t : Tendsto (fun p : AutomorphicRepresentationsGL.G1 K (Fin n) × AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => (g j).1 (x * (p.2.1⁻¹ * p.1.1 * p.2.1)))
            (𝓝 (1, κ)) (𝓝 ((g j).1 x)) := by
          have := c2.tendsto (1, κ); simpa using this
        refine (t.eventually (Metric.closedBall_mem_nhds ((g j).1 x) δ0)).mono fun p hp => ?_
        simpa [dist_eq_norm] using hp
    exact this.mono fun y hy κ => hy κ (mem_univ _)
  obtain ⟨α0, hc, hs, hsupp, h0, h1, hbd⟩ := sm _ hU
  have hsm : ∀ φ ∈ π.1, ∃ C, ∀ g : AutomorphicRepresentationsGL.G1 K (Fin n), ‖∫ y, (α0 y : ℂ) * φ (g.1 * y.1) ∂μ1‖ ≤ C :=
    fun φ hφ => hbd (res1 φ) (hcr.1.1 ⟨φ, hφ, rfl⟩)
  let A : CuspFormsOfCompactType π T →ₗ[ℂ] CuspFormsOfCompactType π T :=
    { toFun := fun F => ⟨ConjugationAveragedSmoothing μ1 α0 F.1, conjugationAveragedSmoothing_mem D hs hc F.2.1, fun a => Rs_restrict_compact_mem_of_mem_VT hs hc F.2 a⟩
      map_add' := fun F F' => Subtype.ext (Rs_map_add hs hc (cont_π π F.2.1) (cont_π π F'.2.1))
      map_smul' := fun c F => Subtype.ext (Rs_map_smul c F.1) }
  have inj : Injective A := hinj A fun j x hx =>
    norm_Rs_sub_self_le hs hc h0 h1 (cont_π π (g j).2.1) x fun y hy κ => hsupp hy j x hx κ
  obtain ⟨ψ, hψ⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨φ, hφ⟩
  obtain ⟨B, hB⟩ := Rs_bounded_of_mem_VT hs hc descentField1 hsm ψ.2
  refine ⟨B, fun x => ?_⟩
  have : φ = ConjugationAveragedSmoothing μ1 α0 ψ.1 := (congrArg Subtype.val hψ).symm
  rw [this]; exact hB x
end UnitaryWhittaker.CuspidalAdmissibility
end
end
