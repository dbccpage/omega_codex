import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.FractionClosure
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.QuotientStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open Finset AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

lemma form_single_one₄ {h : ℕ} (c : Fin h → ℂ_[p]) (l : Fin h) : form c (Pi.single l 1) = c l := by
  rw [form, sum_eq_single l (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp

lemma gaussField_theta_linearIndependent (c : Fin g → ℂ_[p]) (hc : ∑ k, G.θ k * G.io (c k) = 0) (k0 : Fin g) : c k0 = 0 := by
  classical
  let c' : Fin g → G.C' := fun k => ⟨G.io (c k), (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩⟩
  have h1 := G.gauss (∑ k, MvPolynomial.monomial (Finsupp.single k 1) (c' k))
  have h2 : MvPolynomial.eval₂ G.C'.subtype G.θ (∑ k, MvPolynomial.monomial (Finsupp.single k 1) (c' k)) = 0 := by
    rw [MvPolynomial.eval₂_sum, ← hc]
    exact sum_congr rfl fun k _ => by simp [MvPolynomial.eval₂_monomial, c', mul_comm]
  have h3 : MvPolynomial.coeff (Finsupp.single k0 1)
      (∑ k, MvPolynomial.monomial (Finsupp.single k 1) (c' k)) = c' k0 := by
    rw [CompatibilityTheory.MvPolynomial.coeff_sum, sum_eq_single k0 (fun k _ hk => by
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
      exact fun e => hk (Finsupp.single_left_injective one_ne_zero e)) (by simp)]
    simp
  rw [h2, norm_zero, AbsoluteGrothendieck.GaussFields.HyodoTheorem.mvPolynomialGaussNorm, eq_comm, NNReal.coe_eq_zero] at h1
  by_contra hne
  have h4 : c' k0 ≠ 0 := fun e => hne (G.io.injective (by simpa [c'] using congrArg Subtype.val e))
  have := le_sup (f := fun n => ‖((MvPolynomial.coeff n
    (∑ k, MvPolynomial.monomial (Finsupp.single k 1) (c' k)) : G.C') : G.CC)‖₊)
    (CompatibilityTheory.MvPolynomial.mem_support_iff.2 (h3.symm ▸ h4))
  rw [h1, h3] at this
  exact h4 (by simpa using this)

lemma linear_basisExponent : Lin G.io B.β := by
  refine ⟨G.io_norm, fun i => ?_⟩
  refine Fin.cases ⟨fun e => B.c_ne ?_, fun a => ?_⟩ (fun i => ⟨fun e => ?_, fun a => ?_⟩) i
  · ext k l
    have : ∑ k, G.θ k * G.io (form (B.c k) (Pi.single l 1)) = 0 := congrFun e (Pi.single l 1)
    simp only [form_single_one₄] at this
    exact gaussField_theta_linearIndependent (fun k => B.c k l) this k
  · change ∑ k, G.θ k * G.io (form (B.c k) a) =
      ∑ l, G.io (GaussFieldAbelConverse.zc p (a l)) * ∑ k, G.θ k * G.io (form (B.c k) (Pi.single l 1))
    simp only [form_single_one₄, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [form, map_sum, mul_sum]
    exact sum_congr rfl fun l _ => by rw [map_mul]; ring
  · refine B.ind.ne_zero (Sum.inr i) ?_
    ext l
    have : G.io (form (B.b i) (Pi.single l 1)) = 0 := congrFun e (Pi.single l 1)
    rw [form_single_one₄] at this
    exact G.io.injective (this.trans G.io.map_zero.symm)
  · change G.io (form (B.b i) a) = ∑ l, G.io (GaussFieldAbelConverse.zc p (a l)) * G.io (form (B.b i) (Pi.single l 1))
    simp only [form_single_one₄]
    rw [form, map_sum]
    exact sum_congr rfl fun l _ => map_mul _ _ _

lemma exists_one_le_norm_sub_finset {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0) (S : Finset ℂ_[p]) :
    ∃ x : ℂ_[p], ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖ := by
  obtain ⟨T, hT, hx⟩ := Y.units (S.card + 1)
  by_contra hn
  have : ∀ x, ∃ s, x ∈ T → s ∈ S ∧ ‖x - s‖ < 1 := fun x => by
    by_cases h : x ∈ T
    · by_contra h2
      refine hn ⟨x, (hx x h).1.le, fun s hs _ => not_lt.1 fun h3 => h2 ⟨s, fun _ => ⟨hs, h3⟩⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using this
  obtain ⟨x, hx1, y, hy1, hxy, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := T) (t := S) (f := f)
    (by omega) fun x h => (hf x h).1
  have h1 := (hx x hx1).2.2 y hy1 hxy
  have h2 := IsUltrametricDist.norm_add_le_max (x - f x) (-(y - f y))
  rw [norm_neg, show x - f x + -(y - f y) = x - y by rw [e]; ring, h1] at h2
  exact absurd (max_lt (hf x hx1).2 (hf y hy1).2) (not_lt.2 h2)

variable {B} {r : Fin (m + 1) → ℝ} {ν : PS m G.CC → ℝ} (M : isometricFieldEmbedding B.β r ν)

lemma constants_FF_mem_K (hLg : ThetaApproxByQuotient p) {k0 : Fin g} (h0 : B.c k0 ≠ 0) (hG : Gen B.β r) (hN : IsMultiplicativeSpectralNorm B.β r ν) (k : ℕ) :
    ∀ x ∈ (G.FF : Set G.CC), M.c x ∈ groupRingFractionClosure M (quotientCoefficientGenerators p B k0) k := by
  have hc : Continuous M.c := AddMonoidHomClass.continuous_of_bound M.c 1 fun x => by rw [M.norm_c, one_mul]
  rw [G.FF_eq]
  refine closure_minimal (t := ((groupRingFractionClosure M (quotientCoefficientGenerators p B k0) k).comap M.c : Set G.CC)) ?_
    ((Subfield.isClosed_topologicalClosure _).preimage hc)
  refine SetLike.coe_subset_coe.2 (Subfield.closure_le.2 ?_)
  rintro _ (hx | ⟨j, rfl⟩)
  · obtain ⟨a, rfl⟩ := (G.memIffMemRangeEmbedding _).1 hx
    exact mem_groupRingFractionClosure_of_mem_image M ⟨⟨C (G.io a), M.hC _⟩, Subring.subset_closure (Or.inl ⟨_, Or.inl ⟨a, rfl⟩, rfl⟩), rfl⟩
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨v, hv, w, hw, hv0, e⟩ := hLg g m G B k0 h0 r ν hG hN k j (ε / 2) (by positivity)
    let V : M.Rg := ⟨v, M.gp _ _ hv⟩
    let W : M.Rg := ⟨w, M.gp _ _ hw⟩
    have hV : ‖M.j V‖ = ν v := M.hj V
    have hV0 : M.j V ≠ 0 := norm_pos_iff.1 (hV ▸ hv0)
    refine ⟨M.j W / M.j V, Subfield.div_mem _ (Subfield.subset_closure ⟨W, hw, rfl⟩)
      (Subfield.subset_closure ⟨V, hv, rfl⟩), ?_⟩
    have e1 : M.c (G.θ j) - M.j W / M.j V = M.j (⟨C (G.θ j), M.hC _⟩ * V - W) / M.j V := by
      rw [map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hV0]; rfl
    rw [dist_eq_norm, e1, norm_div, M.hj, hV, div_lt_iff₀ hv0]
    exact lt_of_le_of_lt e (mul_lt_mul_of_pos_right (by linarith) hv0)

lemma norm_sum_C_mul_le {ι : Type} (s : Finset ι) (x : ι → G.CC) (f : ι → PS m G.CC) (hf : ∀ i, f i ∈ M.Rg) :
    ν (∑ i ∈ s, C (x i) * f i) ≤ ∑ i ∈ s, ‖x i‖ * ν (f i) := by
  have := M.hj (∑ i ∈ s, ⟨C (x i), M.hC _⟩ * ⟨f i, hf i⟩)
  rw [AddSubmonoidClass.coe_finsetSum, map_sum] at this
  refine this.symm.le.trans ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
  rw [map_mul, norm_mul, M.hj, M.hj, M.nC]

variable (Y : Gal G B.H0)

lemma fix_beta {σ : Y.Γ} (hσ : Y.res σ = 1) (i : Fin (m + 1)) (a : Fin B.h → ℤ_[p]) : σ • B.β i a = B.β i a := by
  have hio : ∀ x, σ • G.io x = G.io x := fun x => by rw [Y.galoisEmbeddingEquivariant, hσ]; exact congrArg _ (one_smul (padicAbsGaloisGroup p) x)
  refine Fin.cases ?_ (fun i => hio _) i
  change σ • ∑ k, G.θ k * G.io (form (B.c k) a) = ∑ k, G.θ k * G.io (form (B.c k) a)
  rw [smul_sum]
  exact sum_congr rfl fun k _ => by rw [smul_mul', Y.θ_fix, hio]

def galoisCoeffAction (σ : Y.Γ) : PS m G.CC →+* PS m G.CC :=
  seriesTwistRingHom (MulSemiringAction.toRingEquiv Y.Γ G.CC σ : G.CC →+* G.CC) fun _ => 1

lemma galoisCoeffAction_C (σ : Y.Γ) (c : G.CC) : galoisCoeffAction Y σ (C c) = C (σ • c) := seriesTwist_C _ _ _

lemma galoisCoeffAction_eq_self {σ : Y.Γ} (hσ : Y.res σ = 1) {A' : Set (Fin B.h → ℤ_[p])} {f : PS m G.CC}
    (hf : f ∈ GroupRingImage₂ B.β (G.FF : Set G.CC) A') : galoisCoeffAction Y σ f = f := by
  have : GroupRingImage₂ B.β (G.FF : Set G.CC) A' ≤ (galoisCoeffAction Y σ).eqLocus (RingHom.id _) := by
    rw [GroupRingImage₂, Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨a, -, rfl⟩)
    · exact (galoisCoeffAction_C Y σ c).trans (congrArg _ ((Y.ker_fix σ).1 hσ c hc))
    · refine (twist_expSeries _ _ _).trans (congrArg ex (funext fun i => ?_))
      rw [one_mul]
      exact fix_beta Y hσ i a
  exact this hf

include M in
lemma norm_component_le_by_trace (hI : IsNormProperties p) (hG : Gen B.β r) (hN : IsMultiplicativeSpectralNorm B.β r ν) {N L : ℕ} {o o' : Fin N → G.CC}
    {σ : Fin L → Y.Γ} (hσ : ∀ k, Y.res (σ k) = 1) (ho : ∀ i j, ∑ k, σ k • (o i * o' j) = if i = j then 1 else 0)
    {A' : Set (Fin B.h → ℤ_[p])} (f : Fin N → PS m G.CC) (hf : ∀ i, f i ∈ GroupRingImage₂ B.β (G.FF : Set G.CC) A') (j : Fin N) :
    ν (f j) ≤ L * ‖o' j‖ * ν (∑ i, C (o i) * f i) := by
  obtain ⟨-, -, -, -, htw, -⟩ := hI G.CC G.io m B.h B.β r ν (linear_basisExponent B) hG hN
  have hF : ∑ i, C (o i) * f i ∈ M.Rg := M.Rg.sum_mem fun i _ => M.Rg.mul_mem (M.hC _) (M.gp _ _ (hf i))
  have hs : ∀ k, galoisCoeffAction Y (σ k) (∑ i, C (o i) * f i) ∈ CharacterSumFunctions B.β Set.univ r ∧
      ν (galoisCoeffAction Y (σ k) (∑ i, C (o i) * f i)) = ν (∑ i, C (o i) * f i) := fun k =>
    htw (MulSemiringAction.toRingEquiv Y.Γ G.CC (σ k)) (fun _ => 1) (Equiv.refl _) (Y.isom _) (fun _ => norm_one)
      (fun i a => by rw [one_mul]; exact (fix_beta Y (hσ k) i a).symm) _ ((M.mem _).1 hF)
  have e : f j = ∑ k, C (σ k • o' j) * galoisCoeffAction Y (σ k) (∑ i, C (o i) * f i) := by
    simp only [map_sum, map_mul, galoisCoeffAction_C, fun k i => galoisCoeffAction_eq_self Y (hσ k) (hf i), mul_sum]
    rw [sum_comm]
    have : ∀ i, ∑ k, C (σ k • o' j) * (C (σ k • o i) * f i) = C (if i = j then (1 : G.CC) else 0) * f i := fun i => by
      rw [← ho, map_sum, sum_mul]
      exact sum_congr rfl fun k _ => by rw [smul_mul', map_mul]; ring
    simp only [this]
    rw [sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  conv_lhs => rw [e]
  refine (norm_sum_C_mul_le M _ _ _ fun k => (M.mem _).2 (hs k).1).trans (le_of_eq ?_)
  simp only [fun k => (hs k).2, Y.isom, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

lemma exists_eq_sum_C_mul_groupRing (H : Subgroup Y.Γ) {N : ℕ} {o : Fin N → G.CC}
    (ho : ∀ x : G.CC, (∀ τ ∈ H, Y.res τ = 1 → τ • x = x) → ∃ c : Fin N → G.CC, (∀ i, c i ∈ G.FF) ∧ x = ∑ i, c i * o i)
    {k : ℕ} {u : PS m G.CC} (hu : u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k)) :
    ∃ f : Fin N → PS m G.CC, (∀ i, f i ∈ GroupRingImage₂ B.β (G.FF : Set G.CC) (pA p B.h k)) ∧ u = ∑ i, C (o i) * f i := by
  obtain ⟨s, x, hs, hx, rfl⟩ := nf_ps (linear_basisExponent B) hu
  have : ∀ a, ∀ τ ∈ H, Y.res τ = 1 → τ • x a = x a := fun a τ h1 h2 => by
    have : Subring.closure (Y.RestrictionKernelFixedSet H) ≤ (MulSemiringAction.toRingHom Y.Γ G.CC τ).eqLocus (RingHom.id _) :=
      Subring.closure_le.2 fun y hy => hy τ h1 h2
    exact this (hx a)
  choose c hc e using fun a => ho (x a) (this a)
  refine ⟨fun i => ∑ a ∈ s, C (c a i) * br B.β a, fun i => Subring.sum_mem _ fun a ha => Subring.mul_mem _
    (Subring.subset_closure (Or.inl ⟨_, hc a i, rfl⟩)) (Subring.subset_closure (Or.inr ⟨a, hs a ha, rfl⟩)), ?_⟩
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [e a, map_sum, sum_mul]
  exact sum_congr rfl fun i _ => by rw [map_mul]; ring

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
