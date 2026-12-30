import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Env

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} {B : LatticeWithFormBasis G m} {Y : Gal G B.H0} {r : Fin (m + 1) → ℝ}
  {ν : PS m G.CC → ℝ} (V : rr_Env B Y r ν)
open AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries

def polynomialToCompletion : MvPolynomial (Fin (m + 1)) G.CC →+* V.E := V.j.comp V.pR
def bracketInCompletion (a : Fin B.h → ℤ_[p]) : V.E := V.j ⟨br B.β a, V.AlmostInvariantOrderField1 ∅ (br_mem_Gp B _ a)⟩
def fixedRationalFunctionField (H : Subgroup Y.Γ) : Subfield V.E :=
  Subfield.closure (((polynomialToCompletion V).comp (MvPolynomial.map (characterKernelFixedField Y H).subtype)).range : Set V.E)
def fixedRationalFunctionClosure (H : Subgroup Y.Γ) : Subfield V.E := (fixedRationalFunctionField V H).topologicalClosure

theorem norm_polynomialToCompletion (f : MvPolynomial (Fin (m + 1)) G.CC) : ‖polynomialToCompletion V f‖ = polyGaussNorm₂ r f := by
  rw [polynomialToCompletion, RingHom.comp_apply, V.norm_j, V.almostInvariantOrderField2, V.gs]

theorem psi_polynomialToCompletion (σ : Y.Γ) (f : MvPolynomial (Fin (m + 1)) G.CC) :
    V.ψ σ (polynomialToCompletion V f) = polynomialToCompletion V (galoisTwistPolynomial Y B.wt σ f) :=
  V.ψ_j σ _ _ (by rw [V.almostInvariantOrderField2, V.almostInvariantOrderField2, almostInvariantOrder_lemma1])

theorem norm_embedding_le_of_Le (f : V.R) {K : ℝ} (h : HasGaussNormLe r (f : PS m G.CC) K) : ‖V.j f‖ ≤ K := by
  have := V.le 0 _ _ h
  rwa [bracket_zero_eq_one (beta_0 B), one_mul, ← V.norm_j] at this

theorem evC_le (c : G.CC) : ‖polynomialToCompletion V (MvPolynomial.C c)‖ ≤ ‖c‖ :=
  norm_embedding_le_of_Le V _ (by rw [V.almostInvariantOrderField2, MvPolynomial.coe_C]; exact gaussLe_C c)

theorem evC_norm (c : G.CC) : ‖polynomialToCompletion V (MvPolynomial.C c)‖ = ‖c‖ := by
  refine le_antisymm (evC_le V c) ?_
  by_cases hc : c = 0
  · simp [hc]
  have h1 := evC_le V c⁻¹
  have h2 : polynomialToCompletion V (MvPolynomial.C c⁻¹) = (polynomialToCompletion V (MvPolynomial.C c))⁻¹ :=
    map_inv₀ ((polynomialToCompletion V).comp MvPolynomial.C) c
  have h3 : polynomialToCompletion V (MvPolynomial.C c) ≠ 0 := (map_ne_zero ((polynomialToCompletion V).comp MvPolynomial.C)).2 hc
  rw [h2, norm_inv, norm_inv] at h1
  exact (inv_le_inv₀ (norm_pos_iff.2 h3) (norm_pos_iff.2 hc)).1 h1

theorem psi_polynomialToCompletion_C (σ : Y.Γ) (c : G.CC) : V.ψ σ (polynomialToCompletion V (MvPolynomial.C c)) = polynomialToCompletion V (MvPolynomial.C (σ • c)) := by
  rw [psi_polynomialToCompletion]; simp [galoisTwistPolynomial]

theorem psi_polynomialToCompletion_X (σ : Y.Γ) (i : Fin (m + 1)) : V.ψ σ (polynomialToCompletion V (MvPolynomial.X i)) =
    polynomialToCompletion V (MvPolynomial.C (Y.ch σ (B.wt i))) * polynomialToCompletion V (MvPolynomial.X i) := by
  rw [psi_polynomialToCompletion]; simp [galoisTwistPolynomial]

theorem psi_bE_eq_bE_ac (σ : Y.Γ) (a : Fin B.h → ℤ_[p]) : V.ψ σ (bracketInCompletion V a) = bracketInCompletion V (B.ac Y σ a) :=
  V.ψ_j σ _ _ (act_br_eq_br_ac B Y σ a).symm

theorem bE_add₂ (a b : Fin B.h → ℤ_[p]) : bracketInCompletion V (a + b) = bracketInCompletion V a * bracketInCompletion V b := by
  rw [bracketInCompletion, bracketInCompletion, bracketInCompletion, ← map_mul]
  exact congrArg V.j (Subtype.ext (bracket_mul_bracket (beta_map_add B) a b).symm)

theorem bE_zero : bracketInCompletion V 0 = 1 := by
  rw [bracketInCompletion, ← map_one V.j]
  exact congrArg V.j (Subtype.ext (bracket_zero_eq_one (beta_0 B)))

theorem norm_bE_eq_one (a : Fin B.h → ℤ_[p]) : ‖bracketInCompletion V a‖ = 1 := by rw [bracketInCompletion, V.norm_j]; exact V.nbr a

theorem K0_P (H : Subgroup Y.Γ) (f : MvPolynomial (Fin (m + 1)) (characterKernelFixedField Y H)) :
    polynomialToCompletion V (MvPolynomial.map (characterKernelFixedField Y H).subtype f) ∈ fixedRationalFunctionField V H := Subfield.subset_closure ⟨f, rfl⟩

theorem C_mem_fixedRationalFunctionField (H : Subgroup Y.Γ) {c : G.CC} (hc : c ∈ characterKernelFixedField Y H) : polynomialToCompletion V (MvPolynomial.C c) ∈ fixedRationalFunctionField V H := by
  simpa using K0_P V H (MvPolynomial.C ⟨c, hc⟩)

theorem X_mem_fixedRationalFunctionField (H : Subgroup Y.Γ) (i : Fin (m + 1)) : polynomialToCompletion V (MvPolynomial.X i) ∈ fixedRationalFunctionField V H := by
  simpa using K0_P V H (MvPolynomial.X i)

theorem K0_K (H : Subgroup Y.Γ) : fixedRationalFunctionField V H ≤ fixedRationalFunctionClosure V H := (fixedRationalFunctionField V H).le_topologicalClosure

theorem isClosed_fixedRationalFunctionClosure (H : Subgroup Y.Γ) : IsClosed (fixedRationalFunctionClosure V H : Set V.E) := (fixedRationalFunctionField V H).isClosed_topologicalClosure

theorem fixedRationalFunctionClosure_le (H : Subgroup Y.Γ) (L : Subfield V.E) (hL : IsClosed (L : Set V.E))
    (hC : ∀ c ∈ characterKernelFixedField Y H, polynomialToCompletion V (MvPolynomial.C c) ∈ L) (hX : ∀ i, polynomialToCompletion V (MvPolynomial.X i) ∈ L) :
    fixedRationalFunctionClosure V H ≤ L := by
  refine (fixedRationalFunctionField V H).topologicalClosure_minimal (Subfield.closure_le.2 ?_) hL
  rintro _ ⟨f, rfl⟩
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hC a a.2
  | add f g hf hg => rw [map_add]; exact L.add_mem hf hg
  | mul_X f i hf => rw [map_mul]; exact L.mul_mem hf (by simpa using hX i)

theorem K_psi (H : Subgroup Y.Γ) {σ : Y.Γ} (hσ : σ ∈ H) : ∀ z ∈ fixedRationalFunctionClosure V H, V.ψ σ z ∈ fixedRationalFunctionClosure V H := by
  refine fixedRationalFunctionClosure_le V H ((fixedRationalFunctionClosure V H).comap (V.ψ σ)) ((isClosed_fixedRationalFunctionClosure V H).preimage
    (AddMonoidHomClass.isometry_of_norm (V.ψ σ) (V.iso σ)).continuous) (fun c hc => ?_) fun i => ?_
  · rw [Subfield.mem_comap, psi_polynomialToCompletion_C]
    exact K0_K V H (C_mem_fixedRationalFunctionField V H (smul_mem_characterKernelFixedField Y H hσ hc))
  · rw [Subfield.mem_comap, psi_polynomialToCompletion_X]
    exact K0_K V H (mul_mem (C_mem_fixedRationalFunctionField V H (ch_mem_F Y H σ _)) (X_mem_fixedRationalFunctionField V H i))

theorem bE_mem_K_of_lt_expConvergenceRadius (hr : ∀ i, 0 ≤ r i) (H : Subgroup Y.Γ) {a : Fin B.h → ℤ_[p]}
    (ha : ∀ i, r i * ‖B.β i a‖ < expConvergenceRadius p) : bracketInCompletion V a ∈ fixedRationalFunctionClosure V H := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨P, hP⟩ := almostInvariantOrder_lemma6 hr (characterKernelFixedField Y H) (gaussLe_expSeries_one (W71.Fn.fn_padic G.io G.io_norm) hr ha).1 (fun I => by
    rw [coeff_expSeries]
    exact Subfield.prod_mem _ fun i _ => div_mem (pow_mem (beta_F B Y H i a) _) (natCast_mem _ _))
    (half_pos hε)
  refine ⟨_, K0_P V H P, ?_⟩
  rw [dist_eq_norm, bracketInCompletion, polynomialToCompletion, RingHom.comp_apply, ← map_sub]
  exact (norm_embedding_le_of_Le V _ (by rw [AddSubgroupClass.coe_sub, V.almostInvariantOrderField2]; exact hP)).trans_lt (half_lt_self hε)

theorem C_mem_tendstoIdentitySubfield (c : G.CC) : polynomialToCompletion V (MvPolynomial.C c) ∈ tendstoIdentitySubfield (openSubgroupFilter Y.Γ) V.ψ := by
  change Tendsto (fun σ => V.ψ σ _) _ _
  simp only [psi_polynomialToCompletion_C]
  exact ((AddMonoidHomClass.isometry_of_norm ((polynomialToCompletion V).comp MvPolynomial.C)
    (evC_norm V)).continuous.tendsto c).comp (almostInvariantOrder_lemma5 Y c)

theorem rationalFunctionClosure_le_tendstoIdentitySubfield (H : Subgroup Y.Γ) : fixedRationalFunctionClosure V H ≤ tendstoIdentitySubfield (openSubgroupFilter Y.Γ) V.ψ := by
  refine fixedRationalFunctionClosure_le V H _ (good_closed _ _ V.iso) (fun c _ => C_mem_tendstoIdentitySubfield V c) fun i => ?_
  change Tendsto (fun σ => V.ψ σ _) _ _
  simp only [psi_polynomialToCompletion_X]
  have := (((AddMonoidHomClass.isometry_of_norm ((polynomialToCompletion V).comp MvPolynomial.C)
    (evC_norm V)).continuous.tendsto 1).comp (almostInvariantOrder_lemma4 Y (B.wt i))).mul_const (polynomialToCompletion V (MvPolynomial.X i))
  simpa using this

theorem bE_mem_good (hr : ∀ i, 0 ≤ r i) (a : Fin B.h → ℤ_[p]) : bracketInCompletion V a ∈ tendstoIdentitySubfield (openSubgroupFilter Y.Γ) V.ψ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hom : 0 < expConvergenceRadius p := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos
  have hQ : 0 < min (ε / 2) (1 / 2) := by positivity
  have h1 : ∀ᶠ σ in openSubgroupFilter Y.Γ, ∀ i, r i * ‖B.β i (B.ac Y σ a - a)‖ < min (ε / 2) (1 / 2) * expConvergenceRadius p := by
    refine eventually_all.2 fun i => ?_
    have h2 := ((((almostInvariantOrder_lemma4 Y (B.wt i)).mul (almostInvariantOrder_lemma5 Y (B.β i a))).sub_const (B.β i a)).norm).const_mul (r i)
    rw [one_mul, sub_self, norm_zero, mul_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (mul_pos hQ hom))] with σ hσ
    rwa [thickLeaf_beta_sub (beta_map_add B), beta_ac]
  filter_upwards [h1] with σ hσ
  have h3 := V.le a _ _ (Le_ex_sub_one (W71.Fn.fn_padic G.io G.io_norm) hr hQ.le
    ((min_le_right _ _).trans_lt (by norm_num)) fun i => (hσ i).le)
  rw [psi_bE_eq_bE_ac, dist_eq_norm, bracketInCompletion, bracketInCompletion, ← map_sub, V.norm_j]
  refine lt_of_eq_of_lt (congrArg ν ?_) (h3.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
  change br B.β (B.ac Y σ a) - br B.β a = br B.β a * (br B.β (B.ac Y σ a - a) - 1)
  rw [mul_sub, bracket_mul_bracket (beta_map_add B), mul_one, add_sub_cancel]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
