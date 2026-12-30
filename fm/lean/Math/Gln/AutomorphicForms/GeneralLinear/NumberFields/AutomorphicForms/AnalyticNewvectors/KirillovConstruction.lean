import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.KirillovInductiveStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace KirillovConstruction
open BumpFunctionInduction GeneralLinearForms.Main.Top
variable {l : ℕ}

theorem lastDiag_zero_mul_of_mirabolic {g : GL (Fin (m + 1)) (EE k)} (h : IsUnipotentFromRow m g) : dl 0 * (g.val - 1) = g.val - 1 := Matrix.ext fun a b => by
  simp only [dl, diagonal_mul]
  split_ifs with c
  · rw [zero_mul, Matrix.sub_apply, h a b (by simp [c]) (c ▸ b.le_last), one_apply, sub_self]
  · exact one_mul _
theorem superdiagSum_archEmbedding (u : GL (Fin n) (EE k)) : sup 0 (jE u : G k n) = infiniteInclusion (sup 0 u) := by
  simp only [sup, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with c
  · have : a ≠ b := fun e => by rw [e] at c; omega
    simp [jE, emb, this]
  · exact (map_zero _).symm
theorem isCharacter_psi_arch : Chi fun t : EE k => psi (infiniteInclusion t) := by simpa using chi adelic_analysis_basis_statement adelic_analysis_additive_character (one_ne_zero (α := k))

variable [AdeleTopologyProperties k]
theorem lam (g : G k n) (hg : glInfiniteComponent g = 1) : ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, ‖Λ‖ ≤ 1 ∧ (∀ φ, Λ φ = co 1 0 φ g) ∧ (∀ y φ, Λ (pE k n y φ) = co 1 0 φ (jE y * g)) ∧
    ∀ u φ, IsInvariantRationalUnipotentFromRow n (φ : AdelicBoundedContinuous k n) → Uni u → Λ (pE k n u φ) = psi (infiniteInclusion (sup 0 u)) * Λ φ := by
  obtain ⟨T, T1, hT⟩ := (s_Rw_St_co1 k n 1).clm 0
  have a : ∀ φ, ((BoundedContinuousFunction.evalCLM ℂ g).comp T) φ = co 1 0 φ g := fun φ => congrFun (hT φ) g
  have b : ∀ y φ, ((BoundedContinuousFunction.evalCLM ℂ g).comp T) (pE k n y φ) = co 1 0 φ (jE y * g) := fun y φ =>
    (a _).trans ((coefficient_rightTranslate (s_Rw_St_co1 k n 1) 0 _ φ g).trans (by rw [comm (adelicAnalysis_aux_three_holds k n) hg]))
  refine ⟨_, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ((T φ).norm_coe_le_norm g).trans (T.le_of_opNorm_le T1 φ), a, b, fun u φ i hu => ?_⟩
  rw [b, a, (s_Rw_St_co2 k n 1 φ i 0).2.1 _ _ (((mt _ n).z0 _).2.2.1.1 (unipotent_archimedean_inclusion hu)), map_one, one_mul, superdiagSum_archEmbedding]

omit [AdeleTopologyProperties k] in
def HasKirillovRepresentative (χ : EE k → ℂ) (m l : ℕ) (a : GL (Fin l) (EE k) → ℂ) : Prop := ∀ h : l < m + 1, ∃ ρ C, ∀ V (φ : AdelicBoundedContinuous k (m + 1)), Spc V → φ ∈ V → IsSmoothVector₃ φ →
  ∃ φ' ∈ V, IsSmoothVector₃ φ' ∧ Bd ρ C φ φ' ∧ ∀ Λ : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ, (∀ u, ∀ w ∈ V, Uni u → Λ (pE k _ u w) = χ (sup 0 u) * Λ w) →
    ∀ g, Λ (pE k _ (up h.le g) φ') = a g * Λ φ

theorem kirillov_induction_step (H : St_lie k) (N : SobolevNormRules k) {χ : EE k → ℂ} (hχ : Chi χ) {ε : ℝ} (β : ContDiffBump (lastRow₄ 1 : Fin (l + 1) → EE k))
    (hd : Rad (k := k) l ε β.rOut) {a : GL (Fin l) (EE k) → ℂ} (ha : HasKirillovRepresentative χ m l a) : HasKirillovRepresentative χ m (l + 1) (stp χ β a) := by
  intro h
  obtain ⟨ρ, C, ha⟩ := ha (by omega)
  obtain ⟨θ, hθ⟩ := hχ.tr
  have M := mt (EE k) (m + 1)
  let e : Fin (l + 1) → EE k := lastRow₄ 1
  let L : (Fin (l + 1) → EE k) →ₗ[ℝ] ArchimedeanMatrix₂ k (m + 1) :=
    { toFun := fun d => inc (EE k) (m + 1) (l + 1) * vecMulVec e d * (inc (EE k) (m + 1) (l + 1))ᵀ
      map_add' := fun u u' => by rw [vecMulVec_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r u => by rw [vecMulVec_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have Js : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = sg x → (up h.le s).val = 1 + L (x - e) := fun {x s} a => by
    show 1 + inc (EE k) (m + 1) (l + 1) * (s.val - 1) * (inc (EE k) (m + 1) (l + 1))ᵀ = _
    rw [a, sg, add_sub_cancel_left]; rfl
  have iv : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = sg x → 1 + dl 0 * (Ring.inverse (1 + L (x - e)) - 1) = ((up h.le s)⁻¹).val := fun {x s} a => by
    rw [← Js a, Ring.inverse_unit, lastDiag_zero_mul_of_mirabolic ((M.qs m).2.2 _ fun a b c => (M.qz _ h.le _).2 ⟨1, s, (M.zs _).1, (one_mul _).symm⟩ a b (by omega)), add_sub_cancel]
  have Lc : ∀ r : ℕ, ContDiff ℝ r fun x => 1 + L (x - e) := fun r => contDiff_const.add (((lin L).1 r).comp (contDiff_id.sub contDiff_const))
  have := FiniteDimensional.complete ℝ (ArchimedeanMatrix₂ k (m + 1))
  have τc : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = sg x → ∀ r : ℕ, ContDiffAt ℝ r (fun x => Ring.inverse (1 + L (x - e))) x :=
    fun {x s} a r => ContDiffAt.comp (g := Ring.inverse) x (Js a ▸ contDiffAt_ringInverse ℝ (up h.le s)) (Lc r).contDiffAt
  have Bp : SmoothVectorOrbitMap.Bump (fun x => (β x : ℂ)) fun x => 1 + dl 0 * (Ring.inverse (1 + L (x - e)) - 1) :=
    ⟨ofRealCLM.contDiff.comp β.contDiff, β.hasCompactSupport.comp_left ofReal_zero, fun x a => by
      have hs := val_Sx_eq_sg_of_isUnit (bump_unit β hd (tsupport_comp_subset ofReal_zero _ a))
      exact ⟨⟨_, (iv hs).symm⟩, fun r => contDiffAt_const.add (contDiffAt_const.mul ((τc hs r).sub contDiffAt_const))⟩⟩
  let L2 : (Fin (l + 1) → EE k) →ₗ[ℝ] ArchimedeanMatrix₂ k (m + 1) :=
    { toFun := fun u => blk (i := l + 1) fun p => if p.1.2.val = l + 1 then θ * u ⟨p.1.1, p.2.1⟩ else 0
      map_add' := fun u u' => Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp [mul_add]
      map_smul' := fun r u => Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp }
  obtain ⟨Lc2, K, K0, hK⟩ := lin L2
  have o0 := norm_nonneg (1 : ArchimedeanMatrix₂ k (m + 1))
  obtain ⟨ρ', C', hb⟩ := ki' H N (K := 1 + 2 * ‖(1 : ArchimedeanMatrix₂ k (m + 1))‖ + 2 * K) (c := fun u => RankinSelbergDefinitions.col (l + 1) fun i => θ * u i)
    (LinearMap.mk₂ ℝ (fun u x : Fin (l + 1) → EE k => Algebra.trace ℝ (EE k) (u ⬝ᵥ x)) (fun _ _ _ => by rw [add_dotProduct, map_add])
      (fun _ _ _ => by rw [smul_dotProduct, map_smul]) (fun _ _ _ => by rw [dotProduct_add, map_add])
      fun _ _ _ => by rw [dotProduct_smul, map_smul])
    (.ofSeparatingLeft fun u e => funext fun i => eq_zero_of_trace_mul_eq_zero₄ fun y => by simpa using e (Pi.single i y))
    (Units.continuous_iff.2 ⟨continuous_const.add (Lc2 0).continuous, continuous_const.sub (Lc2 0).continuous⟩) (by linarith) (fun u => by
      show 1 + ‖1 + L2 u‖ + ‖1 - L2 u‖ ≤ _
      nlinarith [norm_add_le 1 (L2 u), norm_sub_le 1 (L2 u), hK u, norm_nonneg u]) (fun u => mirabolic_of_unipotent _ (ColumnsBlocksConjugation.columnUnipotent_col _ _).1) Bp
    fun x => by rw [add_sub_cancel_left, ← mul_assoc, lastDiag_mul_zero]
  refine ⟨ρ ∘ ρ', fun r => C' r * C (ρ' r), fun V φ hV hφ s => ?_⟩
  obtain ⟨w, w0, w1, w3, w2⟩ := ha V φ hV hφ s
  obtain ⟨w', b0, b1, b2, b3⟩ := hb V w hV w0 w1
  refine ⟨w', b0, b1, fun r t A ht a => by simpa only [mul_assoc] using b2 r t _ ht (w3 _ t A ht a), fun Λ hΛ g => ?_⟩
  have mem : ∀ y, ∀ v ∈ V, pE k _ y v ∈ V := fun y v hv => (hV.2 v hv).2 y
  have key := b3 (Λ.comp (pE k _ (up h.le g))) (lastRow₄ g) fun u v hv => by
    obtain ⟨c1, c2⟩ := M.cj (l + 1) h.le g fun i => θ * u i
    show Λ (pE k _ _ (pE k _ _ v)) = 𝐞 (Algebra.trace ℝ (EE k) (u ⬝ᵥ lastRow₄ g)) • Λ (pE k _ _ v)
    rw [← mul_apply_eq_comp, ← map_mul, c1, map_mul, mul_apply_eq_comp, hΛ _ _ (mem _ _ hv) (ColumnsBlocksConjugation.columnUnipotent_col _ _).1,
      sup_col h, c2, Circle.smul_def, smul_eq_mul, ← hθ]
    congr 2
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  replace key : Λ (pE k _ (up h.le g) w') = (β (lastRow₄ g) : ℂ) * Λ (pE k _ (up h.le g)
    (SmoothVectorOrbitMap.orb (pE k _) w (1 + dl 0 * (Ring.inverse (1 + L (lastRow₄ g - e)) - 1)))) := key
  rw [key]
  by_cases hb : β (lastRow₄ g) = 0
  · simp [stp, hb]
  have hx := bump_unit β hd (subset_tsupport _ hb)
  obtain ⟨-, y, t, eg⟩ := nf g hx
  generalize lastRow₄ g = x at eg hx
  subst eg
  rw [stepFunction_col_mul_up_mul_Sx _ _ _ _ _ hx, iv (val_Sx_eq_sg_of_isUnit hx), SmoothVectorOrbitMap.orb_unit, ← mul_apply_eq_comp, ← map_mul, ← map_inv, ← map_mul, mul_inv_cancel_right,
    map_mul, ((M.reductionTheoryField1.2 l _ l.le_succ h.le).2 l.lt_succ_self y), ((M.reductionTheoryField1.2 l _ l.le_succ h.le).1 t), map_mul,
    mul_apply_eq_comp, hΛ _ _ (mem _ _ w0) (ColumnsBlocksConjugation.columnUnipotent_col _ _).1, sup_col (by omega), w2 Λ hΛ]
  ring

theorem all' (H : St_lie k) (N : SobolevNormRules k) {χ : EE k → ℂ} (hχ : Chi χ) (m l : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ a, Good χ l ε a ∧ HasKirillovRepresentative χ m l a := by
  induction l with
  | zero =>
    have e : ∀ g g' : GL (Fin 0) (EE k), g = g' := fun _ _ => Units.ext (Matrix.ext fun a => a.elim0)
    refine fun ε e0 => ⟨fun _ => 1, ⟨continuous_const, rfl, fun u h _ => by simp [sup, hχ.zero], fun h _ =>
      ⟨1, 1, 1, fun a => a.elim0, by simpa using e0.le, e _ _, zero_le_one, by simp⟩⟩, fun h => ⟨id, 1, fun V φ _ hφ s =>
        ⟨φ, hφ, s, fun r t A _ a => by simpa using a, fun Λ _ g => by rw [e g 1, map_one, map_one]; simp⟩⟩⟩
  | succ l ih =>
    intro ε e0
    obtain ⟨δ, d0, hd⟩ := rad (k := k) l e0
    obtain ⟨a, a1, a2⟩ := ih δ d0
    let β : ContDiffBump (lastRow₄ 1 : Fin (l + 1) → EE k) := ⟨δ / 2, δ, by positivity, by linarith⟩
    exact ⟨stp χ β a, good_step hχ β hd a1, kirillov_induction_step H N hχ β hd a2⟩
end KirillovConstruction

theorem s_bump (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_lie k → SobolevNormRules k → St_bump k := fun H N m j h ε e0 => by
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, a5⟩ := KirillovConstruction.all' H N KirillovConstruction.isCharacter_psi_arch m j ε e0
  obtain ⟨ρ, C, a5⟩ := a5 (Nat.lt_succ_of_le h)
  refine ⟨a, ρ, C, ⟨a1, a2, a3, a4⟩, fun V φ hV hφ s => (a5 V φ hV hφ s).imp fun φ' b => ⟨b.1, b.2.1, fun x g hg => ?_, b.2.2.1⟩⟩
  obtain ⟨Λ, -, l1, l2, l3⟩ := KirillovConstruction.lam g hg
  rw [← l2, ← l1]
  exact b.2.2.2 Λ (fun u w hw hu => l3 u w (hV.2 w hw).1 hu) x

end GeneralLinearForms.Growth
