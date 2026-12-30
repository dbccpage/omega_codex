import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.IntegrandBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {legs : List (B.P → ℂ)} {a₀ : B.P → ℂ} {L M₀ : ℝ}

theorem one_len (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 :=
  Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩

theorem reg_continuousOn (hm : MeanValueSeriesProperties.Mean) (hB : B.toPlaces.HasBoundedNormMultiplicity) (h3 : W.A3 c) {Y : Type} [TopologicalSpace Y] (V : Set Y) :
    Reg W c i V fun f => ContinuousOn f V := by
  have h := (hm B c W hB h3).2 i 1 le_rfl 1 (one_len i)
  exact ⟨fun z => continuousOn_const, fun f g hf hg => hf.add hg, fun f g hf hg => hf.mul hg,
    fun φ S hφ f g k hf hg hk hS => hφ.continuousOn.comp (hf.prodMk (hg.prodMk hk)) hS,
    fun a M hp hb => h.2.2.2.1 Y V a M hp hb⟩

theorem reg_hol (hm : MeanValueSeriesProperties.Mean) (hB : B.toPlaces.HasBoundedNormMultiplicity) (h3 : W.A3 c) {U : Set ℂ} (hU : IsOpen U) :
    Reg W c i U fun f => DifferentiableOn ℂ f U := by
  have h := (hm B c W hB h3).2 i 1 le_rfl 1 (one_len i)
  exact ⟨fun z => differentiableOn_const z, fun f g hf hg => hf.add hg, fun f g hf hg => hf.mul hg,
    fun φ S hφ f g k hf hg hk hS => hφ.comp (hf.prodMk (hg.prodMk hk)) hS,
    fun a M hp hb => h.2.2.2.2 U a M hU hp hb⟩

def bH (c : Consts) (L : ℝ) (k : ℕ) : ℝ := L ^ (c.R * c.R + c.R + 1) * (((c.R : ℝ) + 1) * L) ^ k

theorem termBound_nonneg (hL : 1 ≤ L) (k : ℕ) : 0 ≤ bH c L k := by unfold bH; positivity

variable (X : Ctx W c i legs a₀ L M₀)
include X

theorem pred_rankTruncatedIntegrand_and_norm_le {Y : Type} {V : Set Y} {P : (Y → ℂ) → Prop} (hR : Reg W c i V P) {la lo : List (B.P → ℂ)}
    (hla : ∀ a ∈ la, a ∈ legs) (hlo : ∀ a ∈ lo, a ∈ legs) {L' : List (ParametricGroupFunctions B Y)} (hG : IsAdmissibleGroupList W c i P V L') :
    (P fun y => RankTruncatedIntegrand W c i a₀ la lo (L'.map (evalParametricGroup y))) ∧
      ∀ y ∈ V, ‖RankTruncatedIntegrand W c i a₀ la lo (L'.map (evalParametricGroup y))‖ ≤ bH c L (la.length + lo.length) := by
  simp only [RankTruncatedIntegrand, rkG_map_evg]
  by_cases hr : ((entries L').map fun e => B.rank e.2.1).sum ≤ c.R
  · simp only [if_pos hr]
    exact pred_integrand_and_norm_le X hR hla hlo hG hr
  · simp only [if_neg hr, norm_zero]
    exact ⟨hR.const 0, fun _ _ => termBound_nonneg X.L1 _⟩

variable (hm : MeanValueSeriesProperties.Mean) (hB : B.toPlaces.HasBoundedNormMultiplicity) (h3 : W.A3 c) {la lo : List (B.P → ℂ)}
  (hla : ∀ a ∈ la, a ∈ legs) (hlo : ∀ a ∈ lo, a ∈ legs)
include hm hB h3 hla hlo

theorem HI_HC (n : ℕ) : RegularOnAdmissibleGroupLists W c i (RankTruncatedIntegrand W c i a₀ la lo) n (bH c L (la.length + lo.length)) :=
  fun _ _ _ V _ _ hG => pred_rankTruncatedIntegrand_and_norm_le X (reg_continuousOn hm hB h3 V) hla hlo hG

theorem hh_rankTruncatedIntegrand (n : ℕ) : IsHolomorphicInGroups W c i (RankTruncatedIntegrand W c i a₀ la lo) n :=
  fun _ _ hU _ hG => (pred_rankTruncatedIntegrand_and_norm_le X (reg_hol hm hB h3 hU) hla hlo hG).1

theorem term_diff {O O' : (List (Ptc B) → ℂ) → ℂ} {w : ℝ → ℂ} {M M' N ε : ℝ} (hO : IsOp W c i O M)
    (hO' : IsOp W c i O' M') (hw : Integrable w) (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M ≤ N)
    (hN' : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M' ≤ N) (hA : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) ≤ N)
    (hN0 : 0 ≤ N) (hε : 0 ≤ ε) (hK : PreservesConfigurationForm W c i O O' ε) (k : ℕ) :
    ‖O (fun cf => it W i O w k fun gs => RankTruncatedIntegrand W c i a₀ la lo ((0, cf) :: gs)) -
      O' (fun cf => it W i O' w k fun gs => RankTruncatedIntegrand W c i a₀ la lo ((0, cf) :: gs))‖ ≤
      ε * (N ^ k * bH c L (la.length + lo.length)) +
        M' * (k * (ε * (N ^ k * bH c L (la.length + lo.length)))) := by
  have hι := X.ι0
  set b := bH c L (la.length + lo.length)
  have hb : 0 ≤ b := termBound_nonneg X.L1 _
  have hC := HI_HC X hm hB h3 hla hlo (1 + k)
  have hH := hh_rankTruncatedIntegrand X hm hB h3 hla hlo (1 + k)
  have hp := fun pre α cf cf' gs h => HI_perm X la lo pre α cf cf' gs h
  have hF : ∀ {O : (List (Ptc B) → ℂ) → ℂ} {M : ℝ}, IsOp W c i O M → ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖w θ‖) * M ≤ N →
      IsNarrowContinuousBoundedFamily W c i (Set.univ : Set Unit) (fun _ cf => it W i O w k fun gs => RankTruncatedIntegrand W c i a₀ la lo ((0, cf) :: gs)) (N ^ k * b) := by
    intro O M hO hN Y _ _ V p L hp' hm' hL
    have := continuousOn_it_and_norm_le hO hw hN hN0 k hb (iteratedDifferenceContinuity_of_admissible hι hC k (V := V) (pre := [((fun _ => 0), L)]) rfl
      (cons_cg (pre := []) hι (fun z => continuousOn_const) ⟨by simp, List.Pairwise.nil⟩ continuousOn_const
        (fun _ _ => by simp) (by simp) fun a ha =>
          ⟨(hL.1 a ha).1, (hL.1 a ha).2.1, fun y hy => ⟨((hL.1 a ha).2.2 y hy).1,
            ((hL.1 a ha).2.2 y hy).2.trans (by linarith)⟩⟩))
    simpa [evalParametricGroup] using this
  refine op_diff hO hO' hw hN hN0 hK hb (by positivity)
    (head_of hι hC hH hp (pre := []) ⟨by simp, List.Pairwise.nil⟩ (α := 0) (by simp) (by simp) (by simp))
    ⟨_, hF hO hN⟩ ⟨_, hF hO' hN'⟩ fun cf hc => norm_it_sub_it_le hO hO' hw hN hN' hA hN0 hε hK k hb ?_ ?_
  · exact adm_of hι hC hH hp k (pre := [(0, cf)]) ⟨by simpa using hc, List.pairwise_singleton _ _⟩ rfl
  · have := iteratedDifferenceContinuity_of_admissible hι hC k (V := (Set.univ : Set Unit)) (pre := [cg Unit (0, cf)]) rfl
      (cons_cg (pre := []) hι (fun z => continuousOn_const) ⟨by simp, List.Pairwise.nil⟩ continuousOn_const
        (fun _ _ => by simp [cg]) (by simp) fun a ha => by
          obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 ha
          exact ⟨(hc.1 ξ hξ).1, continuousOn_const, fun _ _ => ⟨(hc.1 ξ hξ).2.1, (hc.1 ξ hξ).2.2.trans (by linarith)⟩⟩)
    simpa [evalGroup_cg] using this

end ArtinGaloisProofs.GroupExpansionBounds
