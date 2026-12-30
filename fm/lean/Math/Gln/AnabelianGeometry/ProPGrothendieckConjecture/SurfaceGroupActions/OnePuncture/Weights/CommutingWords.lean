import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.BracketClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.TraceRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Injectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter Polynomial C
open ProPGrothendieck.SurfaceGroupOuterActions.B (exists_projection_matrix_onto_submodule matrix_ext_of_mulVec_eq tendsto_smul_conj_sub_commutator matrixBaseChangeAlgHom)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] {Θ : Fam p X.E}
theorem functionalCalculus_commutes (nt : IsNaturalTensorDerivation X.χ 1 Θ) (rg : IsRigidFamily₃ Θ) (σ : X.E →* Matrix n n ℚ_[p]) (c : Continuous σ) (k : X.κ.ker ≤ σ.ker) : ∃ (S D' : Matrix n n ℂ_[p]), S * D' = Θ n σ * S ∧
    (∀ x, (∀ q, σ (X.j q) *ᵥ x = x) → S *ᵥ (algebraMap _ _ ∘ x) = algebraMap _ _ ∘ x) ∧ ∀ h E, (∀ z, h (z + 1) = h z) → IsFunctionalCalculus h (Θ n σ) E → ∀ u ∈ X.G, E * (bc (σ u) * S) = bc (σ u) * (E * S) := by
  let J : Submodule ℚ_[p] (n → ℚ_[p]) := ⨅ q, LinearMap.ker (toLin' (σ (X.j q) - 1))
  have mJ : ∀ x, x ∈ J ↔ ∀ q, σ (X.j q) *ᵥ x = x := fun x => by simp [J, sub_eq_zero]
  obtain ⟨S, s1, s2⟩ := exists_projection_matrix_onto_submodule J
  have SS : S * S = S := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, s2 _ (s1 x)]
  have sS : ∀ e, S * (σ e * S) = σ e * S := fun e => matrix_ext_of_mulVec_eq fun x => by
    simp only [← mulVec_mulVec]
    refine s2 _ ((mJ _).2 fun q => ?_)
    obtain ⟨r, a⟩ := X.inn.1.conj_mem' _ ⟨q, rfl⟩ e
    rw [mulVec_mulVec, ← map_mul, show X.j q * e = e * X.j r by rw [a]; group, map_mul, ← mulVec_mulVec, (mJ _).1 (s1 x)]
  let τ : X.E →* Matrix n n ℚ_[p] := ⟨⟨fun e => σ e * S + (1 - S), by simp⟩, fun a b => by simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, sS, SS]⟩
  have e1 : ∀ e, τ e = σ e * S + (1 - S) := fun _ => rfl
  have c1 : Continuous τ := (c.mul_const S).add_const _
  have a1 : ∀ e, S * τ e = σ e * S := fun e => by simp [e1, mul_add, mul_sub, sS, SS]
  have n1 := (nt.2 n n τ σ c1 c).1 S (.of_forall a1)
  refine ⟨_, _, n1, fun x h => funext fun i => by rw [← RingHom.map_mulVec, s2 _ ((mJ _).2 h)]; rfl, fun h E o f u g => ?_⟩
  obtain ⟨t, -, w⟩ := exists_polynomial_isFunctionalCalculus h (Θ n τ).charpoly_monic.ne_zero
  have n3 := (commute_bc_aeval rg (ρ := τ) ⟨c1, fun e m => by simp [e1, show σ e = 1 from k m], .of_forall fun q => by
    rw [e1, show σ (X.j q) * S = S from matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, (mJ _).1 (s1 x)], add_sub_cancel]⟩ t (fun T θ c s => matrix_ext_of_generalizedEigenvectors T fun z v g => by
      have u := w _ T (c ▸ aeval_self_charpoly T)
      rw [← mulVec_mulVec, u _ _ (g.shift s), ← mulVec_mulVec, u _ _ g, mulVec_smul, o]) g).eq
  have b1 : bc S * bc (τ u) = bc (σ u) * bc S := by rw [← Matrix.map_mul, a1, Matrix.map_mul]
  have b2 := (w _ _ (aeval_self_charpoly _)).nat f n1
  rw [← b1, ← b2, ← mul_assoc, ← mul_assoc, ← b1, ← b2, mul_assoc, mul_assoc, n3]
omit [DecidableEq n] in
theorem curryMatrixEquiv_kronecker_mulVec {A : Type} [Field A] (P Q : Matrix n n A) (v) : curryMatrixEquiv ((P ⊗ₖ Qᵀ) *ᵥ v) = P * curryMatrixEquiv v * Q := Matrix.ext fun i m => by
  show ∑ a, P i a.1 * Q a.2 m * v a = ∑ b, (∑ a, P i a * v (a, b)) * Q b m
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem commute_kbB_commutator_projection (nt : IsNaturalTensorDerivation X.χ 1 Θ) (rg : IsRigidFamily₃ Θ) (ρ : X.E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (k : X.κ.ker ≤ ρ.ker) (l : X.E → Matrix n n ℚ_[p])
    (h : ∀ e ∈ X.G, ∀ q, ρ (X.j q) * l e * ρ (X.j q)⁻¹ = l e) {s : ℕ → ℚ_[p]} (a : ∀ e, Tendsto (fun k => s k • (ρ (e ^ p ^ k)⁻¹ - 1)) atTop (nhds (l e)))
    (b : ∀ e, Tendsto (fun k => ρ (e ^ p ^ k)) atTop (nhds 1)) {P} (hP : IsFunctionalCalculus intIndicator (Θ n ρ) P) (u) (g : u ∈ X.G) (v) (g' : v ∈ X.G) : Commute (matrixBaseChangeAlgHom (l u * l v - l v * l u)) P := by
  let r : X.E →* Matrix n n ℚ_[p] := ⟨⟨fun e => (ρ e⁻¹)ᵀ, by simp⟩, fun a b => by simp⟩
  have c1 : Continuous r := (c.comp continuous_inv).matrix_transpose
  have e1 : ∀ e, matrixRepTensor ρ r e = ρ e ⊗ₖ (ρ e⁻¹)ᵀ := fun _ => rfl
  have e2 : ∀ e, bc (matrixRepTensor ρ r e) = matrixBaseChangeAlgHom (ρ e) ⊗ₖ (matrixBaseChangeAlgHom (ρ e⁻¹))ᵀ := fun e => by ext a b; simp [e1, matrixBaseChangeAlgHom]
  obtain ⟨S, D', s1, s2, s3⟩ := functionalCalculus_commutes nt rg (matrixRepTensor ρ r) (continuous_matrixRepTensor c c1) fun e m => show ρ e ⊗ₖ (ρ e⁻¹)ᵀ = 1 by simp [show ρ e = 1 from k m, show ρ e⁻¹ = 1 from k (inv_mem m)]
  choose t _ w using fun μ => exists_polynomial_isFunctionalCalculus (fun z => intIndicator (z - μ)) (Θ _ (matrixRepTensor ρ r)).charpoly_monic.ne_zero
  have hE := fun μ => w μ _ _ (aeval_self_charpoly _)
  have cb : Continuous (matrixBaseChangeAlgHom (p := p) (n := n)) := continuous_id.matrix_map (continuous_algebraMap _ _)
  have sx : ∀ e ∈ X.G, S *ᵥ curryMatrixEquiv.symm (matrixBaseChangeAlgHom (l e)) = curryMatrixEquiv.symm (matrixBaseChangeAlgHom (l e)) := fun e m => s2 (curryMatrixEquiv.symm (l e)) fun q => curryMatrixEquiv.injective (by
    rw [e1, curryMatrixEquiv_kronecker_mulVec, LinearEquiv.apply_symm_apply, h e m])
  have hx : ∀ e ∈ X.G, ∀ μ v, aeval (Θ _ (matrixRepTensor ρ r)) (t μ) *ᵥ vectorCommutatorBilin (curryMatrixEquiv.symm (matrixBaseChangeAlgHom (l e))) (S *ᵥ v) = vectorCommutatorBilin (curryMatrixEquiv.symm (matrixBaseChangeAlgHom (l e))) (aeval (Θ _ (matrixRepTensor ρ r)) (t μ) *ᵥ S *ᵥ v) := fun e m μ v => by
    have t' := tendsto_smul_conj_sub_commutator (s := fun k => algebraMap _ ℂ_[p] (s k)) (a := fun k => matrixBaseChangeAlgHom (ρ (e ^ p ^ k)⁻¹)) (((cb.tendsto _).comp (a e)).congr fun k => by
      simp only [Function.comp, map_smul, map_sub, map_one, algebraMap_smul]) (map_one (matrixBaseChangeAlgHom (p := p) (n := n)) ▸ (cb.tendsto _).comp (b e)) fun k => by
        simp only [Function.comp, ← map_mul, inv_mul_cancel, map_one]
    have t2 : ∀ y, Tendsto (fun k => algebraMap _ ℂ_[p] (s k) • (bc (matrixRepTensor ρ r (e ^ p ^ k)⁻¹) *ᵥ y - y)) atTop (nhds (vectorCommutatorBilin (curryMatrixEquiv.symm (matrixBaseChangeAlgHom (l e))) y)) := fun y =>
      ((curryMatrixEquiv.symm.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (t' (curryMatrixEquiv y))).congr fun k => curryMatrixEquiv.injective (by rw [map_smul, map_sub, e2, curryMatrixEquiv_kronecker_mulVec, inv_inv]; rfl)
    refine tendsto_nhds_unique (((toLin' _).continuous_of_finiteDimensional.tendsto _).comp (t2 _)) ((t2 _).congr fun k => ?_)
    simp only [Function.comp, toLin'_apply, mulVec_smul, mulVec_sub, mulVec_mulVec]
    rw [s3 _ _ (fun z => by simpa [add_comm z, add_sub_assoc] using intIndicator_intCast_add 1 (z - μ)) (hE μ) _ (inv_mem (pow_mem m _))]
  have := commute_vectorCommutator_intIndicator (t := curryMatrixEquiv.symm (Θ n ρ)) (fun y => curryMatrixEquiv.injective (by
    rw [kronecker_tensorDerivation_matrixRepTensor nt c c1, tensorDerivation_dual nt c c1 (.of_forall fun e => by simp [r, ← map_mul]), ← transpose_neg, add_mulVec, map_add, curryMatrixEquiv_kronecker_mulVec, ← transpose_one, curryMatrixEquiv_kronecker_mulVec, curryMatrixEquiv_commutator]
    simp [sub_eq_add_neg])) hE s1 (sx u g) (sx v g') (hx u g) (hx v g' 0) hP
  simpa [curryMatrixEquiv_commutator] using this
theorem commute_word_of_commute_commutators (l : X.E → Matrix n n ℚ_[p]) (N : Matrix n n ℂ_[p]) (li : ∀ w, HasGeometricLetter₂ w → kbW l w ∈ Submodule.span ℚ_[p] (l '' X.G))
    (h : ∀ u ∈ X.G, ∀ v ∈ X.G, Commute (matrixBaseChangeAlgHom (l u * l v - l v * l u)) N) (w) (i : HasTwoGeometricLetters w) : Commute (matrixBaseChangeAlgHom (kbW l w)) N := by
  let br : Matrix n n ℚ_[p] →ₗ[ℚ_[p]] Matrix n n ℚ_[p] →ₗ[ℚ_[p]] Matrix n n ℚ_[p] := LinearMap.mul _ _ - (LinearMap.mul _ _).flip
  have eb : ∀ a b, br a b = a * b - b * a := fun _ _ => rfl
  clear_value br
  set G := Submodule.span ℚ_[p] (l '' X.G) with hG
  have s1 : ∀ y, G ≤ G.comap (br (kbW l y)) := fun y => Submodule.span_le.2 (by rintro _ ⟨u, g, rfl⟩; exact Submodule.mem_comap.2 (eb _ _ ▸ li (.mul (.of u) y) (.inl g)))
  have s2 : ∀ y, .map₂ br G G ≤ (Submodule.map₂ br G G).comap (br (kbW l y)) := fun y => Submodule.map₂_le.2 fun a s b t =>
    Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (by simp only [eb]; noncomm_ring) (Submodule.add_mem _ (Submodule.apply_mem_map₂ br (Submodule.mem_comap.1 (s1 y s)) t)
      (Submodule.apply_mem_map₂ br s (Submodule.mem_comap.1 (s1 y t)))))
  have s3 : kbW l w ∈ Submodule.map₂ br G G := by
    induction w with
    | ih1 e => exact i.elim
    | ih2 u v a b =>
      show _ * _ - _ * _ ∈ _
      rcases i with ⟨s, t⟩ | s | s
      exacts [eb _ _ ▸ Submodule.apply_mem_map₂ br (li v t) (li u s), eb _ _ ▸ Submodule.mem_comap.1 (s2 v (a s)), by rw [← neg_sub, ← eb]; exact Submodule.neg_mem _ (s2 u (b s))]
  rw [hG, Submodule.map₂_span_span] at s3
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℚ_[p] N ∘ₗ matrixBaseChangeAlgHom.toLinearMap) (LinearMap.mulLeft ℚ_[p] N ∘ₗ matrixBaseChangeAlgHom.toLinearMap))).2 ?_ s3
  rintro _ ⟨_, ⟨u, s, rfl⟩, _, ⟨v, t, rfl⟩, rfl⟩
  exact show Commute (matrixBaseChangeAlgHom (br _ _)) N from eb _ _ ▸ h u s v t
end ProPGrothendieck.SurfaceGroupOuterActions.K
