import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong aJ LevelPartOfTranslateSpan)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint (localMeasureActionLinear localMeasureActionLinear_apply aJ_cv_eq_aJ_aJ aJ_single_eq_mul)

namespace GlobalOldforms
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (cv act_convolution₄ aL)
open GeneralLinearForms.Proofs₂.LocalCommonLevel (On_of_mem_support_cv act_s1)
open GeneralLinearForms.EigenvectorFromZeros (IsSmallerCompactInvariant ep)

section
variable {H ι κ : Type} [Group H] [Fintype ι] [Fintype κ] {A B C : Set (H → ℂ)}
def Bij (ν : ι → H →₀ ℂ) (A B : Set (H → ℂ)) : Prop := Set.BijOn (fun φ : ι → H → ℂ => ∑ i, act (ν i) (φ i)) {φ | ∀ i, φ i ∈ A} B

theorem Bij.comp {ν : ι → H →₀ ℂ} {μ : κ → H →₀ ℂ} (h : Bij ν A B) (h' : Bij μ B C) : Bij (fun p : κ × ι => cv (μ p.1) (ν p.2)) A C := by
  have h1 : Set.BijOn (fun (φ : κ × ι → H → ℂ) γ => ∑ i, act (ν i) (φ (γ, i))) {φ | ∀ p, φ p ∈ A} {φ | ∀ γ, φ γ ∈ B} := by
    refine ⟨fun φ hφ γ => h.1 fun i => hφ _, fun φ hφ ψ hψ e => funext fun p => ?_, fun Φ hΦ => ?_⟩
    · exact congrFun (h.2.1 (x₁ := fun i => φ (p.1, i)) (fun i => hφ _) (fun i => hψ _) (congrFun e p.1)) p.2
    · choose φ hφ e using fun γ => h.2.2 (hΦ γ)
      exact ⟨fun p => φ p.1 p.2, fun p => hφ p.1 p.2, funext e⟩
  refine (Set.BijOn.comp h' h1).congr fun φ _ => ?_
  simp only [Function.comp, Fintype.sum_prod_type, act_convolution₄]
  exact Finset.sum_congr rfl fun γ _ => map_sum (aL (μ γ)) _ _

theorem Bij.index {ν : ι → H →₀ ℂ} (h : Bij ν A B) (e : κ ≃ ι) : Bij (fun i => ν (e i)) A B := by
  refine (Set.BijOn.comp h ((e.arrowCongr (Equiv.refl (H → ℂ))).bijOn (s := {φ | ∀ i, φ i ∈ A}) fun φ => e.symm.forall_congr_right (q := fun i => φ i ∈ A))).congr fun φ _ => ?_
  exact (Fintype.sum_equiv e _ _ fun i => by simp).symm
end

def Tr (v : Pl k) (T : (G k (m + 1) → ℂ) → G k (m + 1) → ℂ) : Prop := ∃ μ : G k (m + 1) →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) ∧ ∀ φ, IsSmallerCompactInvariant v φ → IsSmallerCompactInvariant v (T φ) ∧ T φ = act μ φ

theorem on1 {n : ℕ} (S : Finset (Pl k)) : ∀ y ∈ (Finsupp.single (1 : G k n) (1 : ℂ)).support, IsTrivialOffPlaces S y := fun y hy => by
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
  exact ⟨map_one _, fun _ _ => map_one _⟩

theorem Tr.id : Tr (m := m) v id := ⟨_, on1 _, fun φ h => ⟨h, by simp [act_s1]⟩⟩

theorem Tr.comp {T T'} (h : Tr (m := m) v T) (h' : Tr v T') : Tr v (T ∘ T') := by
  obtain ⟨μ, o, h⟩ := h
  obtain ⟨μ', o', h'⟩ := h'
  exact ⟨_, On_of_mem_support_cv o o', fun φ k => ⟨(h _ (h' φ k).1).1, by rw [act_convolution₄, ← (h' φ k).2]; exact (h _ (h' φ k).1).2⟩⟩

theorem Tr.raise (L : Loc F v) (γ) : Tr v (L.raise γ) := by
  have e : ∀ i ≤ m, Tr (m := m) v (ep v L.ϖ i) := fun i hi => by
    obtain ⟨s, _, -, -, h⟩ := s_EigenvectorFromZeros_St_epR k m v L.ϖ i L.unif hi
    refine ⟨(∑ x ∈ s, Finsupp.single (up m.le_succ x) ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹).mapDomain (finitePlaceEmbedding v), fun y hy => ?_, fun φ hφ => ⟨(h φ hφ).1, funext fun g => ?_⟩⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
      exact LocalLevelTopDegree.on_j (adelicAnalysis_aux_three_holds k _) z
    · show _ = localMeasureActionLinear v φ _ g
      rw [ep, ((h φ hφ).2.2 g).1, map_sum, Finset.mul_sum]
      simp only [localMeasureActionLinear_apply, aJ_single_eq_mul, Finset.sum_apply, WhittakerTwoPlaces.adelicBlockEmbed_localEmbed_eq (adelicAnalysis_aux_three_holds k _) (adelicAnalysis_aux_three_holds k _)]
  have p : ∀ i ≤ m, ∀ j, Tr (m := m) v (ep v L.ϖ i)^[j] := fun i hi j => by
    induction j with
    | zero => exact .id
    | succ j ih => exact ih.comp (e i hi)
  unfold Loc.raise
  induction List.finRange m with
  | nil => exact .id
  | cons i l ih => exact (p _ i.2 _).comp ih

theorem fix_R {w : Pl k} (h : w ≠ v) {l} {φ : G k (m + 1) → ℂ} (hφ : Fix w l φ) (x) : Fix w l (R v x φ) := fun ϖ hϖ κ h1 h2 g => by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  have : (finitePlaceEmbedding w κ * finitePlaceEmbedding v x : G k (m + 1)) = finitePlaceEmbedding v x * finitePlaceEmbedding w κ := C.ext _ _ (by simp [(C.jF _ _).1]) fun u => by
    rcases eq_or_ne u v with rfl | n
    · simp [(C.jF w _).2.2 u h.symm]
    · simp [(C.jF v _).2.2 u n]
  simp only [R]
  rw [mul_assoc, this, ← mul_assoc, hφ ϖ hϖ κ h1 h2]

end GlobalOldforms
open GlobalOldforms in
theorem globalOldformsTheorem₂ (hb : St_base) (ho : OldformDimensionCount) : GlobalOldformsTheorem := by
  intro k _ _ _ m F L 𝔠 h𝔠 j
  have B := fun v => hb k m F v (L v)
  show ∃ ν : Fin (count m j) → G k (m + 1) →₀ ℂ, (∀ i, ∀ y ∈ (ν i).support, IsTrivialOffPlaces j.support y) ∧ ∀ U, (∀ v, F.Stable v U) → Bij ν {φ | φ ∈ U ∧ Level 𝔠 φ} {φ | φ ∈ U ∧ Level (𝔠 + j) φ}
  induction j using Finsupp.induction with
  | zero =>
    refine ⟨fun _ => .single 1 1, fun _ => on1 _, fun U _ => ?_⟩
    rw [add_zero]
    exact ((Equiv.funUnique (Fin 1) _).bijOn fun φ => (Fin.forall_fin_one (p := fun i => φ i ∈ _)).symm).congr fun φ _ => (Fin.sum_univ_one _ |>.trans (by simp [LocalCommonLevel.act_s1])).symm
  | single_add v x j hv hx ih =>
    obtain ⟨ν, o, ih⟩ := ih
    choose μ o' hμ using fun γ : Mon m x => Tr.raise (L v) γ
    have dj : Disjoint (Finsupp.single v x).support j.support := by simpa [Finsupp.support_single_ne_zero _ hx] using hv
    have e : Fin (count m (.single v x + j)) ≃ Mon m x × Fin (count m j) := Fintype.equivOfCardEq <| by
      rw [Fintype.card_prod, Fintype.card_coe, ho.1, Fintype.card_fin, Fintype.card_fin]
      simp [count, Finsupp.prod_add_index_of_disjoint dj]
    have mono : ∀ {S T : Finset (Pl k)} {y : G k (m + 1)}, S ⊆ T → IsTrivialOffPlaces S y → IsTrivialOffPlaces T y := fun h o => ⟨o.1, fun w hw => o.2 w fun a => hw (h a)⟩
    refine ⟨_, fun i => ?_, fun U hU => ((ih U hU).comp (μ := μ) ?_).index e⟩
    · rw [Finsupp.support_add_eq dj, Finsupp.support_single_ne_zero _ hx]
      exact LocalCommonLevel.On_of_mem_support_cv (fun y hy => mono Finset.subset_union_left (o' _ y hy)) fun y hy => mono Finset.subset_union_right (o _ y hy)
    choose W hW using fun w => (B w).fix_sub ((𝔠 + j) w)
    have mem : ∀ φ, φ ∈ U ⊓ ⨅ w ≠ v, W w ↔ φ ∈ U ∧ ∀ w ≠ v, Fix w ((𝔠 + j) w) φ := fun φ => by simp only [Submodule.mem_inf, Submodule.mem_iInf, hW]
    have a : (L v).a.toNat = (𝔠 + j) v := by simp [← h𝔠, Finsupp.notMem_support_iff.1 hv]
    have := (ho.2 k m F v (L v) x (U ⊓ ⨅ w ≠ v, W w) fun φ h => ⟨(hU v φ h.1).1, fun y => (mem _).2 ⟨(hU v φ h.1).2 y, fun w n => fix_R n (((mem _).1 h).2 w n) y⟩⟩).1
    replace := this.congr (f₂ := fun φ => ∑ γ, act (μ γ) (φ γ)) fun φ h => Finset.sum_congr rfl fun γ _ => (hμ γ _ ((B v).fix_lev _ _ (h γ).2.2).2.1).2
    simp only [mem, Loc.New, a] at this
    unfold Bij
    convert this using 3 with φ φ
    · refine forall_congr' fun γ => ⟨fun h => ⟨⟨h.1, fun w _ => h.2 w⟩, (hU v _ h.1).1, h.2 v⟩, fun h => ⟨h.1.1, fun w => ?_⟩⟩
      rcases eq_or_ne w v with rfl | n
      exacts [h.2.2, h.1.2 w n]
    · rw [and_assoc, add_left_comm, add_comm (Finsupp.single v x)]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun w n => by simpa [n] using h w, by simpa using h v⟩, fun h w => ?_⟩
      rcases eq_or_ne w v with rfl | n
      exacts [by simpa using h.2, by simpa [n] using h.1 w n]

end GeneralLinearForms.Newforms
