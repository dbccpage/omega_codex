import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarMatrix

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q} {n : MulAut Q}
variable (p O x) in
structure dp_H : Prop where
  U : dp_U p O x
  ch : SubgroupLayerCondition O
  W : ∀ u, (fun ψ : CharacterSpace₂ p O => ψ.1 u) ∈ AnalyticFunctionAlgebra₂ p O
  R : ∀ j u, u ∈ O → (fun ψ : CharacterSpace₂ p O => ec O x ψ.1 (Pi.single j 1) u) ∈ AnalyticFunctionAlgebra₂ p O
  T : ∀ u ∈ O, (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → l u = 0) → ∀ ψ : CharacterSpace₂ p O, ψ.1 u = 1
  d : ∃ ψ : CharacterSpace₂ p O, ψ.1 (x 0) ≠ 1
  dm : IsDomain (AnalyticFunctionAlgebra₂ p O)
variable (H : dp_H p O x)
include H
theorem character_comp_of_isTrivialOnHoms (t : IsTrivialOnHoms p O n) (ψ : CharacterSpace₂ p O) : ψ.1 ∘ n = ψ.1 := by
  ext u
  by_cases m : u ∈ O
  · have k := (H.ch n t.1 u).2 m
    have := H.T _ (mul_mem (inv_mem m) k) (fun l z => by rw [(z.2.2.2 _ (inv_mem m) _ k).2, (dp_inv z m).2, t.2 l z u m]; simp) ψ
    rw [(ψ.2.1.2.2.2 _ (inv_mem m) _ k).1] at this
    have e := (dp_inv ψ.2.1 m).1
    change ψ.1 (n u) = _
    linear_combination ψ.1 u * this - ψ.1 (n u) * e
  · exact (ψ.2.2 _ (mt (H.ch n t.1 u).1 m)).trans (ψ.2.2 _ m).symm
theorem dp_den {φ : CharacterSpace₂ p O → ℂ_[p]} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) (z : ∀ ψ : CharacterSpace₂ p O, ψ.1 (x 0) ≠ 1 → φ ψ = 0) : φ = 0 := by
  have := H.dm
  obtain ⟨ξ, k⟩ := H.d
  have : (⟨_, sub_mem (H.W (x 0)) (one_mem _)⟩ : AnalyticFunctionAlgebra₂ p O) * ⟨φ, m⟩ = 0 := Subtype.ext (funext fun ψ => by
    by_cases e : ψ.1 (x 0) = 1
    · simp [e]
    · simp [z ψ e])
  exact congrArg Subtype.val ((mul_eq_zero.1 this).resolve_left fun e => k (sub_eq_zero.1 (congrFun (congrArg Subtype.val e) ξ)))
theorem cocycle_value_mem_analyticFunctionAlgebra (w) {u : Q} (m : u ∈ O) : (fun ψ : CharacterSpace₂ p O => ec O x ψ.1 w u) ∈ AnalyticFunctionAlgebra₂ p O := by
  convert sum_mem fun k (_ : k ∈ Finset.univ) => (AnalyticFunctionAlgebra₂ p O).smul_mem (H.R k u m) (w k) using 1
  ext ψ
  rw [dp_exp H.U (H.U.2 _ w ψ.2.1).1 m]
  simp [dp_val H.U ψ.2.1]
theorem dp_wall (r1 : 1 ≤ r) (t : IsTrivialOnHoms p O n) (h : ∀ ψ : CharacterSpace₂ p O, ψ.1 (x 0) ≠ 1 → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c)) : ActsByScalars p O n := by
  intro ψ
  have nx := fun i => (H.ch n t.1 _).2 (H.U.1 i)
  by_cases e : ∀ i, ψ.1 (x i) = 1
  · have o : ∀ u ∈ O, ψ.1 u = 1 := fun u m => sub_eq_zero.1 (dp_ext H.U (dp_bd ψ.2.1) ψ.2.1 (fun i => by simp [e]) m)
    refine ⟨1, fun c z => ⟨0, fun u m => ?_⟩⟩
    simpa [sub_eq_zero] using t.2 c ⟨continuousOn_const, z.2.1, rfl, fun a k b l => ⟨by simp, by simpa [o a k] using (z.2.2.2 a k b l).2⟩⟩ u m
  obtain ⟨i, e⟩ := not_forall.1 e
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨k, ki⟩ := exists_ne i
  let D : Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun j => (fun ψ => ψ.1 (x j)) - 1
  let E : (Fin (r + 1) → ℂ_[p]) → Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun w j ψ => ec O x ψ.1 w (n (x j))
  let ν := D i * E (Pi.single k 1) k - D k * E (Pi.single k 1) i
  have dm : ∀ j, D j ∈ AnalyticFunctionAlgebra₂ p O := fun j => sub_mem (H.W _) (one_mem _)
  have em : ∀ w j, E w j ∈ AnalyticFunctionAlgebra₂ p O := fun w j => cocycle_value_mem_analyticFunctionAlgebra H w (nx j)
  have nm : ν ∈ AnalyticFunctionAlgebra₂ p O := sub_mem (mul_mem (dm _) (em _ _)) (mul_mem (dm _) (em _ _))
  have K : ∀ w j, D i * (D i * E w j - w j • ν) - D j * (D i * E w i - w i • ν) = 0 := fun w j => by
    refine dp_den H (sub_mem (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _))) (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _)))) fun ξ o => ?_
    obtain ⟨a, f⟩ := h ξ o
    have g : ∀ w, ∃ b, ∀ j, E w j ξ = a * w j + b * D j ξ := fun w => (f _ (H.U.2 _ w ξ.2.1).1).imp fun b l j => by
      have := l _ (H.U.1 j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dp_val H.U ξ.2.1] at this
      exact eq_add_of_sub_eq' this
    obtain ⟨b, g1⟩ := g w
    obtain ⟨b', g2⟩ := g (Pi.single k 1)
    simp only [ν, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g1, g2, Pi.single_eq_same, Pi.single_eq_of_ne ki.symm]
    ring
  have n' : D i ψ ≠ 0 := sub_ne_zero.2 e
  refine ⟨ν ψ / D i ψ, fun c z => coboundary_of_proportional_on_basis H.U (by convert dp_lin 1 (ν ψ / D i ψ) (character_comp_of_isTrivialOnHoms H t ψ ▸ dp_comp H.ch t.1 z) z using 1; ext; simp) i e fun j => ?_⟩
  have l : ∀ j, c (n (x j)) = E (c ∘ x) j ψ := fun j => (H.U.2 _ _ ψ.2.1).2.2 c z rfl (nx j)
  have := congrFun (K (c ∘ x) j) ψ
  change D i ψ * _ = D j ψ * _
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, l, Pi.zero_apply] at this ⊢
  field_simp
  linear_combination this
theorem dp_mat (t : IsTrivialOnHoms p O n) : ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), ∀ ψ, a.map (·.1 ψ) = mx O x n ψ.1 := by
  have m : ∀ i, n.symm (x i) ∈ O := fun i => (H.ch n t.1 _).1 (by simpa using H.U.1 i)
  refine ⟨.of fun j k => ⟨_, sub_mem (mul_mem (sub_mem (H.W (x 0)) (one_mem _)) (H.R k.succ _ (m j.succ))) (mul_mem (sub_mem (H.W (x j.succ)) (one_mem _)) (H.R k.succ _ (m 0)))⟩, fun ψ => ?_⟩
  ext j k
  rw [actionMatrix_apply, character_comp_of_isTrivialOnHoms H t]
  rfl
end
end ProPGrothendieck.HyperbolicCurves
