import Gln.ArtinConjecture.GaloisFields.LFunctions.FlatExpansion.IntegrandFormula
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnnestingProof
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly ArtinGaloisProofs.LoneResidue
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {n r : ℕ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}

theorem one_le_kindRank (hAx : W.Ax c) {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) : 1 ≤ kindRank κ := by
  rcases κ with π | ⟨π, π', z⟩
  · exact (hAx.a4.rank π).1
  · simp only [kindRank]; have := (hAx.a4.rank π).1; omega

theorem core (hP : PointR) (hN : Nest) (X : Ctx W c i e₁ M a₀ med lg) (e₂ : ℝ) (s : Finset (Fin r)) :
    ReplacedLegsSummand W c i e₂ M a₀ med lg s = Mid W c i e₂ M a₀ med lg s := by
  have hι := X.sm.ι0
  obtain ⟨Kw, hKw⟩ := X.wtB
  obtain ⟨Kp, hKp⟩ := X.pfB
  obtain ⟨KPR, hKPR⟩ := exists_norm_PR_le X (s := s)
  have hbar : ∀ p : B.P, nm (bar p) = nm p := fun p => ((X.api.1 B.toPlaces X.ax.pl).1 p).2.1
  set F : List (Grp B) → ℂ := fun gs => if rkG gs ≤ c.R then
    integrand W i a₀ ((s.sort).map lg) (List.ofFn med ++ ((sᶜ).sort).map lg) gs else 0 with hFdef
  have hFv : ∀ (ms : Fin (s.card + 1) → ℕ) (κ : Fin (∑ j, ms j) → Kind B) (θ : s → ℝ) (t : Fin (∑ j, ms j) → ℝ),
      F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a)) =
        if ∑ a, kindRank (κ a) ≤ c.R then PointwiseExpansionRightSide W c i a₀ med lg s (canon s ms) θ (fun a => pt W i M (κ a) (t a)) else 0 := by
    intro ms κ θ t
    have hr : rkG (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a)) = ∑ a, kindRank (κ a) := rkG_groupsOfFlatConfig _ _ _
    simp only [hFdef]
    rw [hr]
    split_ifs with h
    · exact hP B c W X.ax i a₀ med lg hbar X.fin s ms θ _
    · rfl
  have hkk : Integrable (fun t : ℝ => kk (((4 * W.ι i : ℝ) : ℂ) + t * I)) := ArtinGaloisProofs.WeightFamilyTotal.integrable_kk_line (by positivity)
  have hwb : ∃ K, ∀ κ, IsAdmissibleKind W c i M κ → ∀ t ∈ rng W c i κ, ‖wt W c i (pt W i M κ t)‖ ≤ K := by
    refine ⟨∑ κ ∈ X.admissibleKindsFinite.toFinset, |Kw / rho W κ|, fun κ hκ t ht => (hKw _ ⟨hκ, t, ht, rfl⟩).trans ?_⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun κ => |Kw / rho W κ|) (fun _ _ => abs_nonneg _)
      (X.admissibleKindsFinite.mem_toFinset.2 hκ))
  have hpb : ∃ K, ∀ κ κ', IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ' → ∀ t ∈ rng W c i κ, ∀ t' ∈ rng W c i κ',
      ‖pfG W 0 (pt W i M κ t) (pt W i M κ' t')‖ ≤ K :=
    ⟨Kp, fun κ κ' h h' t ht t' ht' => hKp 0 (Or.inl rfl) _ ⟨h, t, ht, rfl⟩ _ ⟨h', t', ht', rfl⟩⟩
  have hwm : ∀ κ, IsAdmissibleKind W c i M κ → Measurable fun t => wt W c i (pt W i M κ t) := fun κ h =>
    wt_meas X.ax X.sm X.api.2.2.2.2.2.1 h continuous_id
  have hpm : ∀ κ κ', IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ' →
      Measurable fun q : ℝ × ℝ => pfG W 0 (pt W i M κ q.1) (pt W i M κ' q.2) := fun κ κ' h h' =>
    measurable_generalPairFactor X.ax X.sm h h' continuous_const continuous_fst continuous_snd fun _ => by simp
  have hF0 : ∀ gs, c.R < rkG gs → F gs = 0 := fun gs h => by simp [hFdef, not_le.2 h]
  have hFm : ∀ (ms : Fin (s.card + 1) → ℕ) (κ : Fin (∑ j, ms j) → Kind B), (∀ a, IsAdmissibleKind W c i M (κ a)) →
      Measurable fun q : (s → ℝ) × (Fin (∑ j, ms j) → ℝ) =>
        F (groupsOfFlatConfig ms (gv W i s q.1) fun a => pt W i M (κ a) (q.2 a)) := by
    intro ms κ hκ
    simp only [hFv]
    split_ifs
    · exact measurable_PR X (canon s ms) κ hκ
    · exact measurable_const
  have hFb : ∃ K, ∀ (ms : Fin (s.card + 1) → ℕ) (κ : Fin (∑ j, ms j) → Kind B) (θ : s → ℝ) (t : Fin (∑ j, ms j) → ℝ),
      (∀ a, IsAdmissibleKind W c i M (κ a) ∧ t a ∈ rng W c i (κ a)) →
        ‖F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a))‖ ≤ K := by
    refine ⟨max KPR 0, fun ms κ θ t h => ?_⟩
    rw [hFv]
    split_ifs with hr
    · have hm : ∑ j, ms j ≤ c.R := by
        refine le_trans ?_ hr
        calc ∑ j, ms j = ∑ _a : Fin (∑ j, ms j), 1 := by simp
          _ ≤ ∑ a, kindRank (κ a) := Finset.sum_le_sum fun a _ => one_le_kindRank X.ax (h a).1
      exact (hKPR _ hm _ (vg_canon ms) κ θ t h).trans (le_max_left _ _)
    · simp
  refine (hN B c W X.ax i M e₂ X.T1 hkk X.admissibleKindsFinite hwb hpb hwm hpm s F hF0 hFm hFb).trans ?_
  unfold Mid ExpansionCollapseAssembly.U
  refine Finset.sum_congr rfl fun ms _ => ?_
  congr 2
  congr 1
  funext θ
  congr 1
  refine finsum_congr fun κ => finsum_congr fun hκ => ?_
  congr 1
  funext t
  rw [hFv, if_pos hκ.2, Psi_eq]

end ArtinGaloisProofs.UnnestingProof
