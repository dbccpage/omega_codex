import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace SphereChartCover
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
def PlacesOverChart {Ω : Type} (a₀ a : Ω) (V : Set ℂ) : Set (Pl K) :=
  {t | (∃ c ∈ V, t.z = (c : OnePoint ℂ)) ∨ (a = a₀ ∧ t.z = OnePoint.infty)}
def Charts {ι : Type} (d : ℕ) (U : ι → Set (Pl K)) (z : ι → ι → Pl K → ZMod d) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (a₀ : Ω) (V V' : Ω → Set ℂ) (ρ ρ₁ : ℝ) (e : Ω → ι → Pl K → ZMod d),
  0 < ρ ∧ V a₀ = {c | ρ < ‖c‖} ∧ V' a₀ = {c | ρ / 2 < ‖c‖} ∧ (∀ a, IsOpen (V a)) ∧ (∀ a, IsOpen (V' a)) ∧
  (∀ a, closure (V a) ⊆ V' a) ∧ (∀ a, a ≠ a₀ → V' a ⊆ ball 0 ρ₁) ∧ (∀ c, ∃ a, c ∈ V a) ∧
  (∀ a i, LcOn (PlacesOverChart a₀ a (V' a) ∩ U i) (e a i)) ∧
  (∀ a i j t, t ∈ PlacesOverChart a₀ a (V' a) → t ∈ U i → t ∈ U j → z i j t = e a i t - e a j t)
theorem exists_rho {B : Set (OnePoint ℂ)} (hB : IsOpen B) (h : OnePoint.infty ∈ B) :
    ∃ ρ₀ : ℝ, ∀ c : ℂ, ρ₀ < ‖c‖ → (c : OnePoint ℂ) ∈ B := by
  have := ((OnePoint.isOpen_iff_of_mem h).1 hB).2
  obtain ⟨ρ₀, hρ⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).1 this.isBounded
  refine ⟨ρ₀, fun c hc => ?_⟩
  by_contra hn
  have := hρ (show c ∈ ((↑) ⁻¹' B : Set ℂ)ᶜ from hn)
  rw [mem_closedBall, dist_zero_right] at this; linarith
theorem exists_r {B : Set (OnePoint ℂ)} (hB : IsOpen B) {w : ℂ} (h : (w : OnePoint ℂ) ∈ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, dist c w < 3 * r → (c : OnePoint ℂ) ∈ B := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (OnePoint.continuous_coe.isOpen_preimage B hB) w h
  exact ⟨ε / 3, by positivity, fun c hc => hb (by rw [mem_ball]; linarith)⟩
theorem charts (hT : CocycleTrivialNearFibres) (hC : CHaus (Pl K)) (hfin : ∀ y : OnePoint ℂ, ((fun t : Pl K => t.z) ⁻¹' {y}).Finite)
    {ι : Type} [Finite ι] {d : ℕ} (U : ι → Set (Pl K)) (z : ι → ι → Pl K → ZMod d) (hz : IsCoc U z) :
    Charts d U z := by
  classical
  have hq := hT (Pl K) (OnePoint ℂ) (fun t => t.z) PlaceValueArithmetic₂.continuous_z hfin ι (ZMod d) U z hz
  choose B hBo hyB e hel hez using hq
  obtain ⟨ρ₀, hρ₀⟩ := exists_rho (hBo OnePoint.infty) (hyB _)
  set ρ : ℝ := 2 * |ρ₀| + 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  choose! r hr0 hrB using fun w : ℂ => exists_r (hBo (w : OnePoint ℂ)) (hyB _)
  obtain ⟨Wf, hWf, hcov⟩ := (isCompact_closedBall (0 : ℂ) ρ).elim_nhds_subcover (fun w => ball w (r w))
    fun w _ => ball_mem_nhds w (hr0 w)
  have sub : ∀ a : Option Wf, PlacesOverChart none a (a.elim {c | ρ / 2 < ‖c‖} fun w => ball w.1 (2 * r w.1)) ⊆
      (fun t : Pl K => t.z) ⁻¹' B (a.elim OnePoint.infty fun w => (w.1 : OnePoint ℂ)) := by
    rintro (_ | w) t (⟨c, hc, htc⟩ | ⟨h1, h2⟩)
    · simp only [mem_preimage, htc]; refine hρ₀ c ?_
      simp only [Option.elim, mem_setOf_eq] at hc; linarith [le_abs_self ρ₀]
    · simp only [mem_preimage, h2]; exact hyB _
    · simp only [mem_preimage, htc]; refine hrB w.1 c ?_
      simp only [Option.elim, mem_ball] at hc; linarith [hr0 w.1]
    · exact absurd h1 (Option.some_ne_none _)
  refine ⟨Option Wf, inferInstance, none, fun a => a.elim {c | ρ < ‖c‖} fun w => ball w.1 (r w.1),
    fun a => a.elim {c | ρ / 2 < ‖c‖} fun w => ball w.1 (2 * r w.1), ρ, ρ + ∑ w ∈ Wf, 2 * r w + 1,
    fun a => a.elim (e OnePoint.infty) fun w => e (w.1 : OnePoint ℂ), hρ0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | w)
    · exact isOpen_lt continuous_const continuous_norm
    · exact isOpen_ball
  · rintro (_ | w)
    · exact isOpen_lt continuous_const continuous_norm
    · exact isOpen_ball
  · rintro (_ | w)
    · refine (closure_lt_subset_le continuous_const continuous_norm).trans fun c hc => ?_
      simp only [Option.elim, mem_setOf_eq] at hc ⊢; linarith [hρ0]
    · refine (closure_ball_subset_closedBall).trans (closedBall_subset_ball (by linarith [hr0 w.1]))
  · rintro (_ | w) h
    · exact absurd rfl h
    · intro c hc
      simp only [Option.elim, mem_ball, dist_zero_right] at hc ⊢
      have h1 := hWf w.1 w.2; rw [mem_closedBall, dist_zero_right] at h1
      have h2 : 2 * r w.1 ≤ ∑ w ∈ Wf, 2 * r w :=
        Finset.single_le_sum (f := fun w => 2 * r w) (fun w _ => by linarith [hr0 w]) w.2
      have h3 := norm_le_norm_add_norm_sub' c w.1
      rw [← dist_eq_norm] at h3; linarith
  · intro c
    by_cases h : ρ < ‖c‖
    · exact ⟨none, h⟩
    · have := hcov (show c ∈ closedBall (0 : ℂ) ρ by rw [mem_closedBall, dist_zero_right]; linarith)
      simp only [mem_iUnion] at this
      obtain ⟨w, hw, hc⟩ := this
      exact ⟨some ⟨w, hw⟩, hc⟩
  · intro a i; rcases a with _ | w
    · exact PlaceValueArithmetic₂.lcOn_mono (hel _ i) (inter_subset_inter_left _ (sub none))
    · exact PlaceValueArithmetic₂.lcOn_mono (hel _ i) (inter_subset_inter_left _ (sub (some w)))
  · intro a i j t ht hi hj; rcases a with _ | w
    · exact hez _ i j t (sub none ht) hi hj
    · exact hez _ i j t (sub (some w) ht) hi hj
end SphereChartCover
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace SphereChartLemmas
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
theorem isOpen_chartPreimage {Ω : Type} {a₀ a : Ω} {V' : Ω → Set ℂ} {ρ : ℝ} (hρ : V' a₀ = {c | ρ / 2 < ‖c‖})
    (hV : IsOpen (V' a)) : IsOpen (SphereChartCover.PlacesOverChart a₀ a (V' a) : Set (Pl K)) := by
  classical
  have : (SphereChartCover.PlacesOverChart a₀ a (V' a) : Set (Pl K)) = (fun t : Pl K => t.z) ⁻¹'
      ((((↑) : ℂ → OnePoint ℂ) '' V' a) ∪ (if a = a₀ then {OnePoint.infty} else ∅)) := by
    ext t; simp only [SphereChartCover.PlacesOverChart, mem_setOf_eq, mem_preimage, mem_union, mem_image]
    by_cases h : a = a₀ <;> simp [h, eq_comm]
  rw [this]; refine (isOpen_iff_forall_mem_open.2 ?_).preimage PlaceValueArithmetic₂.continuous_z
  intro y hy
  by_cases h : a = a₀
  · subst h
    refine ⟨_, subset_refl _, ?_, hy⟩
    rw [OnePoint.isOpen_iff_of_mem (by simp)]
    have e1 : ((↑) ⁻¹' ((((↑) : ℂ → OnePoint ℂ) '' V' a) ∪ {OnePoint.infty}) : Set ℂ)ᶜ = closedBall 0 (ρ / 2) := by
      ext c; simp [hρ, not_lt]
    simp only [if_true]; rw [e1]; exact ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
  · simp only [if_neg h, union_empty] at hy ⊢
    exact ⟨_, subset_refl _, OnePoint.isOpenMap_coe _ hV, hy⟩
theorem vanish {Δ : ℂ → ℂ} {c : ℂ} (hΔ : AnalyticAt ℂ Δ c) (h : ∀ᶠ c' in 𝓝[≠] c, Δ c' = 0) : Δ c = 0 := by
  have h1 : Tendsto Δ (𝓝[≠] c) (𝓝 (Δ c)) := hΔ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto Δ (𝓝[≠] c) (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun _ h => h.symm)
  exact tendsto_nhds_unique h1 h2
theorem avoid {F : Set ℂ} (hF : F.Finite) (c : ℂ) : ∀ᶠ c' in 𝓝[≠] c, c' ∉ F := by
  have h1 : (F \ {c})ᶜ ∈ 𝓝 c := (hF.diff).isClosed.compl_mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with c' h2 h3
  intro h4; exact h2 ⟨h4, h3⟩
theorem mat_rep {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (j : Fin N) :
    ∑ i, ((A * B) i j - C i j) * v i = ∑ l, B l j * ∑ i, A i l * v i - ∑ i, C i j * v i := by
  simp only [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
theorem vec_rep {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x v : Fin N → ℂ) :
    ∑ i, (A.mulVec x) i * v i = ∑ j, x j * ∑ i, A i j * v i := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
theorem closure_compact {V' : Set ℂ} {V : Set ℂ} {ρ₁ : ℝ} (h1 : closure V ⊆ V') (h2 : V' ⊆ ball 0 ρ₁) :
    IsCompact (closure V) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure ((isBounded_ball).subset (h1.trans h2))
end SphereChartLemmas
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace RiemannExistenceSections
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
def Sec (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) {Ω : Type} (a₀ : Ω) (V : Ω → Set ℂ)
    (Φ : Ω → Ω → Pl K → ℂ) : Prop :=
  ∃ (f : Ω → ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ) (R : Finset ℂ),
    (∀ a i, MeromorphicOn (fun c => f a c i) (V a)) ∧ (∀ a i, AnalyticOn ℂ (fun c => f a c i) (V a \ R)) ∧
    (∀ a b (t : Pl K) (c : ℂ), c ∈ V a → c ∈ V b → c ∉ R → t.z = (c : OnePoint ℂ) →
      ∑ i, f a c i * t.cv (bs i) = Φ a b t * ∑ i, f b c i * t.cv (bs i)) ∧
    (∃ (k : ℕ) (C ρ' : ℝ), ∀ c : ℂ, ρ' ≤ ‖c‖ → ‖f a₀ c‖ ≤ C * ‖c‖ ^ k) ∧
    ∃ a c, c ∈ V a ∧ (∀ i, AnalyticAt ℂ (fun c => f a c i) c) ∧ f a c ≠ 0
theorem sec (hRE : MeromorphicCocycleSection) (hCov : StCov K) (hCL : StCoefL K) (hLin : BasisIndependentOnFibres) (hNA : MeromorphicFiniteSingularities) (hC : CHaus (Pl K))
    {d : ℕ} (hd : 0 < d) {ι : Type} {U : ι → Set (Pl K)} {z : ι → ι → Pl K → ZMod d} (hz : IsCoc U z)
    {Ω : Type} [Finite Ω] (a₀ : Ω) (V V' : Ω → Set ℂ) (ρ ρ₁ : ℝ) (e : Ω → ι → Pl K → ZMod d)
    (hρ : 0 < ρ) (hV0 : V a₀ = {c | ρ < ‖c‖}) (hV'0 : V' a₀ = {c | ρ / 2 < ‖c‖}) (hVo : ∀ a, IsOpen (V a))
    (hV'o : ∀ a, IsOpen (V' a)) (hcl : ∀ a, closure (V a) ⊆ V' a) (hbd : ∀ a, a ≠ a₀ → V' a ⊆ ball 0 ρ₁)
    (hcov : ∀ c, ∃ a, c ∈ V a) (hel : ∀ a i, LcOn (SphereChartCover.PlacesOverChart a₀ a (V' a) ∩ U i) (e a i))
    (hez : ∀ a i j t, t ∈ SphereChartCover.PlacesOverChart a₀ a (V' a) → t ∈ U i → t ∈ U j → z i j t = e a i t - e a j t)
    (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) :
    Sec bs a₀ V (RootOfUnityTransitionFunction.Phi U hz.2.1 e) := by
  classical
  set Φ := RootOfUnityTransitionFunction.Phi U hz.2.1 e with hΦ
  have hVV : ∀ a, V a ⊆ V' a := fun a => subset_closure.trans (hcl a)
  have hOo : ∀ a, IsOpen (SphereChartCover.PlacesOverChart a₀ a (V' a) : Set (Pl K)) := fun a => SphereChartLemmas.isOpen_chartPreimage hV'0 (hV'o a)
  have hΦlc : ∀ p q, LcOn (SphereChartCover.PlacesOverChart a₀ p (V' p) ∩ SphereChartCover.PlacesOverChart a₀ q (V' q)) (Φ p q) :=
    RootOfUnityTransitionFunction.phi_lc hz.2.1 hez hOo hz.1 hel
  obtain ⟨Rbr, -, hel'⟩ := id hCov
  choose Rb hRb using fun j => (hel' (bs j)).2
  have hm : ∀ p q (j : Fin (Module.finrank (RatFunc ℂ) K)), ∃ m : Fin (Module.finrank (RatFunc ℂ) K) → ℂ → ℂ,
      (∀ i, MeromorphicOn (m i) (V' p ∩ V' q)) ∧ ∃ R' : Finset ℂ, ∀ (t : Pl K) (c : ℂ), c ∈ V' p ∩ V' q → c ∉ R' →
        t.z = (c : OnePoint ℂ) → Φ p q t * t.cv (bs j) = ∑ i, m i c * t.cv (bs i) := by
    intro p q j
    refine hCL bs (V' p ∩ V' q) (Rb j) (fun t => Φ p q t * t.cv (bs j)) ((hV'o p).inter (hV'o q)) ?_ ?_
    · show HolOn K _ (Φ p q * fun t => t.cv (bs j))
      refine LocalHolomorphyCoordinate.hol_mul (LocalHolomorphyCoordinate.hol_lc ?_) (LocalHolomorphyCoordinate.hol_mono (hRb j).1 fun c hc => hc.2)
      exact PlaceValueArithmetic₂.lcOn_mono (hΦlc p q) fun t ⟨c, hc, htc⟩ => ⟨Or.inl ⟨c, hc.1.1, htc⟩, Or.inl ⟨c, hc.1.2, htc⟩⟩
    · obtain ⟨Q, hQ, hQb⟩ := (hRb j).2.1
      refine ⟨Q, hQ, fun C hC hCW => ?_⟩
      obtain ⟨M, hM⟩ := hQb C hC (subset_univ _)
      exact ⟨M, fun t c hc htc => by
        rw [mul_left_comm, norm_mul, RootOfUnityTransitionFunction.phi_norm _ hd, one_mul]; exact hM t c hc htc⟩
  choose m hmm Rm hRm using hm
  let g : Ω → Ω → ℂ → Matrix (Fin (Module.finrank (RatFunc ℂ) K)) (Fin (Module.finrank (RatFunc ℂ) K)) ℂ :=
    fun p q c => Matrix.of fun i j => if p = q then (if i = j then 1 else 0) else m p q j i c
  have rep : ∀ p q (t : Pl K) (c : ℂ) j, c ∈ V' p → c ∈ V' q → (∀ j', c ∉ Rm p q j') → t.z = (c : OnePoint ℂ) →
      Φ p q t * t.cv (bs j) = ∑ i, g p q c i j * t.cv (bs i) := by
    intro p q t c j hp hq hR htc
    by_cases hpq : p = q
    · subst hpq; simp [g, hΦ, RootOfUnityTransitionFunction.phi_self]
    · simp only [g, Matrix.of_apply, if_neg hpq]; exact hRm p q j t c ⟨hp, hq⟩ (hR j) htc
  have hNAf : ∀ p q i j, p ≠ q → {c ∈ closure (V p ∩ V q) | ¬ AnalyticAt ℂ (m p q j i) c}.Finite := by
    intro p q i j hpq
    refine hNA (m p q j i) (V' p ∩ V' q) _ ((hV'o p).inter (hV'o q)) ?_ ?_ (hmm p q j i)
    · by_cases hp : p = a₀
      · have hq : q ≠ a₀ := fun h => hpq (hp.trans h.symm)
        exact (SphereChartLemmas.closure_compact (hcl q) (hbd q hq)).of_isClosed_subset isClosed_closure
          (closure_mono inter_subset_right)
      · exact (SphereChartLemmas.closure_compact (hcl p) (hbd p hp)).of_isClosed_subset isClosed_closure
          (closure_mono inter_subset_left)
    · exact (closure_inter_subset_inter_closure _ _).trans (inter_subset_inter (hcl p) (hcl q))
  obtain ⟨Rl, hRl⟩ := hLin K hC hCov hCL bs
  set Rs : Set ℂ := ↑Rl ∪ (⋃ p, ⋃ q, ⋃ j, (↑(Rm p q j) : Set ℂ)) ∪ ⋃ p, ⋃ q, ⋃ i, ⋃ j,
    {c | p ≠ q ∧ c ∈ closure (V p ∩ V q) ∧ ¬ AnalyticAt ℂ (m p q j i) c} with hRsd
  have hRs : Rs.Finite := by
    refine ((Rl.finite_toSet).union (finite_iUnion fun p => finite_iUnion fun q => finite_iUnion fun j =>
      (Rm p q j).finite_toSet)).union (finite_iUnion fun p => finite_iUnion fun q => finite_iUnion fun i =>
      finite_iUnion fun j => ?_)
    by_cases hpq : p = q
    · simp [hpq]
    · exact (hNAf p q i j hpq).subset fun c ⟨_, h1, h2⟩ => ⟨h1, h2⟩
  have notRm : ∀ c, c ∉ Rs → ∀ p q j, c ∉ Rm p q j := fun c hc p q j h =>
    hc (Or.inl (Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨j, h⟩⟩⟩)))
  have han : ∀ p q i j c, c ∈ V p → c ∈ V q → c ∉ Rs → AnalyticAt ℂ (fun c => g p q c i j) c := by
    intro p q i j c hp hq hc
    by_cases hpq : p = q
    · simp only [g, Matrix.of_apply, if_pos hpq]; exact analyticAt_const
    · simp only [g, Matrix.of_apply, if_neg hpq]
      by_contra hna
      exact hc (Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j,
        ⟨hpq, subset_closure ⟨hp, hq⟩, hna⟩⟩⟩⟩⟩))
  set R := hRs.toFinset with hR
  have hcoc : ∀ p q s c, c ∈ (V p ∩ V q ∩ V s) \ (R : Set ℂ) → g p q c * g q s c = g p s c := by
    rintro p q s c ⟨⟨⟨hp, hq⟩, hs⟩, hcR⟩
    have hc : c ∉ Rs := by simpa [hR] using hcR
    ext i j
    have key : ∀ᶠ c' in 𝓝[≠] c, (∑ l, g p q c' i l * g q s c' l j) - g p s c' i j = 0 := by
      obtain ⟨Vn, hVn, E, hE⟩ := hRl c (fun h => hc (Or.inl (Or.inl h)))
      have hW : V' p ∩ V' q ∩ V' s ∈ 𝓝 c :=
        (((hV'o p).inter (hV'o q)).inter (hV'o s)).mem_nhds ⟨⟨hVV p hp, hVV q hq⟩, hVV s hs⟩
      filter_upwards [nhdsWithin_le_nhds hVn, nhdsWithin_le_nhds hW, SphereChartLemmas.avoid E.finite_toSet c,
        SphereChartLemmas.avoid hRs c] with c' h1 h2 h3 h4
      have := hE c' h1 h3 (fun i => (g p q c' * g q s c') i j - g p s c' i j) ?_
      · have := congrFun this i; simpa [Matrix.mul_apply] using this
      · intro t htc
        have r1 := fun l => rep p q t c' l h2.1.1 h2.1.2 (notRm c' h4 p q) htc
        have r2 := rep q s t c' j h2.1.2 h2.2 (notRm c' h4 q s) htc
        have r3 := rep p s t c' j h2.1.1 h2.2 (notRm c' h4 p s) htc
        rw [SphereChartLemmas.mat_rep]
        simp only [← r1, ← r3]
        have e2 : ∑ l, g q s c' l j * (Φ p q t * t.cv (bs l)) = Φ p q t * ∑ l, g q s c' l j * t.cv (bs l) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [e2, ← r2, ← mul_assoc, RootOfUnityTransitionFunction.phi_mul _ hd, sub_self]
    have hΔ : AnalyticAt ℂ (fun c' => (∑ l, g p q c' i l * g q s c' l j) - g p s c' i j) c :=
      (Finset.analyticAt_fun_sum _ fun l _ => (han p q i l c hp hq hc).fun_mul (han q s l j c hq hs hc)).fun_sub
        (han p s i j c hp hs hc)
    have := SphereChartLemmas.vanish hΔ key
    rw [Matrix.mul_apply]; exact sub_eq_zero.1 this
  have hN : 0 < Module.finrank (RatFunc ℂ) K := Module.finrank_pos
  obtain ⟨f, R', hfm, hfa, hfg, hgrow, a, c, ⟨hca, hcR'⟩, hfc⟩ := hRE (Module.finrank (RatFunc ℂ) K) Ω V a₀ ρ R g hN
    hVo hV0 hcov (fun p q i j => by
      by_cases hpq : p = q
      · simp only [g, Matrix.of_apply, if_pos hpq]; exact fun x _ => analyticAt_const.meromorphicAt
      · simp only [g, Matrix.of_apply, if_neg hpq]
        exact (hmm p q j i).mono_set (inter_subset_inter (hVV p) (hVV q)))
    (fun p q i j c ⟨⟨hp, hq⟩, hcR⟩ => (han p q i j c hp hq (by simpa [hR] using hcR)).analyticWithinAt)
    hcoc (fun p c _ => by ext i j; simp [g, Matrix.one_apply])
  refine ⟨f, R' ∪ R, hfm, fun p i => (hfa p i).mono (sdiff_subset_sdiff_right (by simp)), ?_, hgrow,
    a, c, hca, fun i => ?_, hfc⟩
  · intro p q t c hp hq hcR htc
    have hcR' : c ∉ R' := fun h => hcR (by simp [h])
    have hcRs : c ∉ Rs := fun h => hcR (by simp [hR, h])
    rw [hfg p q c ⟨⟨hp, hq⟩, hcR'⟩, SphereChartLemmas.vec_rep, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← rep p q t c j (hVV p hp) (hVV q hq) (notRm c hcRs p q) htc]; ring
  · have hop : IsOpen (V a \ (R' : Set ℂ)) := (hVo a).sdiff R'.finite_toSet.isClosed
    exact (hfa a i).analyticAt (hop.mem_nhds ⟨hca, hcR'⟩)
end RiemannExistenceSections
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory
noncomputable section
set_option linter.style.haveILetI false
namespace UniformisedCohomology

theorem NegativeDegreeAndPointVanishing.neg {Λ : Type} [CommRing Λ] {X : SmallScheme₂} (F : Sh Λ X) (k : ℤ) (hk : k < 0) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) k) :=
  ⟨fun x y => by rw [DerivedArrowOver.eq_zero_of_le x 0 0 (by omega), DerivedArrowOver.eq_zero_of_le y 0 0 (by omega)]⟩

theorem NegativeDegreeAndPointVanishing.pt {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ) (k : ℤ) (hk : k ≠ 0) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ (Sp ℂ)).obj ((cst Λ (Sp ℂ)).obj M)) k) := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact NegativeDegreeAndPointVanishing.neg _ k h
  · exact (isLE_iff_hypercohomology _ 0).1 inferInstance k h

theorem placeSpaceAcyclic_of (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n] (hC : PlacesCompactHausdorff) (hH0 : ConstantCoeffHZero Λ) (hc : StConnL)
    (hcd : PlaceSpaceCohDimLETwo Λ) (h1 : PlaceSpaceHOneVanishing Λ n) (h2 : PlaceSpaceHTwoVanishing Λ n) : PlaceSpaceAcyclic Λ n := by
  intro L _ _ hL M m k hk
  haveI := hC L
  by_cases hm : m = 0
  · subst hm
    obtain rfl : k = 0 := by omega
    haveI := hc L hL
    exact hH0 (Pl L) M
  · have hkm : k = m := by omega
    subst hkm
    haveI := NegativeDegreeAndPointVanishing.pt M k hm
    haveI : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions (Pl L))).obj ((cst Λ (SpecContinuousFunctions (Pl L))).obj M)) k) := by
      rcases lt_or_gt_of_ne hm with h | h
      · exact NegativeDegreeAndPointVanishing.neg _ k h
      · by_cases h1' : k = 1
        · subst h1'; exact h1 L hL M
        · by_cases h2' : k = 2
          · subst h2'; exact h2 L hL M
          · exact hcd L hL _ k (by omega)
    exact ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace ChartFunctionGrowth
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
  (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) {Ω : Type} (V : Ω → Set ℂ)
  (f : Ω → ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ) (S₁ : Finset ℂ) (hcov : ∀ c, ∃ a, c ∈ V a) (d : ℕ)
def ChartCombination (a : Ω) (t : Pl K) : ℂ := ∑ i, f a (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)
def ch (c : ℂ) : Ω := (hcov c).choose
theorem mem_chosen_chart (c : ℂ) : c ∈ V (ch V hcov c) := (hcov c).choose_spec
open Classical in
def ChartCombinationPower (t : Pl K) : ℂ :=
  if t.z ≠ OnePoint.infty ∧ LocalHolomorphyCoordinate.zv t ∉ S₁ then ChartCombination bs f (ch V hcov (LocalHolomorphyCoordinate.zv t)) t ^ d else 0
variable {bs V f S₁ hcov d}
theorem chartCombination_eq_sum {a : Ω} {t : Pl K} {c : ℂ} (htc : t.z = (c : OnePoint ℂ)) :
    ChartCombination bs f a t = ∑ i, f a c i * t.cv (bs i) := by simp only [ChartCombination, LocalHolomorphyCoordinate.zv_eq_of_z_eq htc]
theorem gluedPower_eq_chartCombination_pow {Φ : Ω → Ω → Pl K → ℂ} (hΦ : ∀ a b t, Φ a b t ^ d = 1)
    (hrel : ∀ a b (t : Pl K) (c : ℂ), c ∈ V a → c ∈ V b → c ∉ S₁ → t.z = (c : OnePoint ℂ) →
      ∑ i, f a c i * t.cv (bs i) = Φ a b t * ∑ i, f b c i * t.cv (bs i))
    {a : Ω} {t : Pl K} {c : ℂ} (hc : c ∉ S₁) (htc : t.z = (c : OnePoint ℂ)) (hca : c ∈ V a) :
    ChartCombinationPower bs V f S₁ hcov d t = ChartCombination bs f a t ^ d := by
  have h1 : t.z ≠ OnePoint.infty ∧ LocalHolomorphyCoordinate.zv t ∉ S₁ := ⟨by rw [htc]; exact OnePoint.coe_ne_infty c, by rwa [LocalHolomorphyCoordinate.zv_eq_of_z_eq htc]⟩
  simp only [ChartCombinationPower, if_pos h1, LocalHolomorphyCoordinate.zv_eq_of_z_eq htc, chartCombination_eq_sum htc]
  rw [hrel _ a t c (mem_chosen_chart V hcov c) hca hc htc, mul_pow, hΦ, one_mul]
theorem gluedPower_eq_zero_of_mem {t : Pl K} {c : ℂ} (hc : c ∈ S₁) (htc : t.z = (c : OnePoint ℂ)) : ChartCombinationPower bs V f S₁ hcov d t = 0 := by
  have h1 : ¬ (t.z ≠ OnePoint.infty ∧ LocalHolomorphyCoordinate.zv t ∉ S₁) := fun h => h.2 (by rwa [LocalHolomorphyCoordinate.zv_eq_of_z_eq htc])
  simp only [ChartCombinationPower, if_neg h1]
theorem holOn_chartCombination {a : Ω} {W : Set ℂ} (hf : ∀ i, DifferentiableOn ℂ (fun c => f a c i) W)
    (hb : ∀ i, HolOn K W fun t => t.cv (bs i)) : HolOn K W (ChartCombination bs f a) :=
  LocalHolomorphyCoordinate.hol_sum Finset.univ (fun i => (fun t => f a (LocalHolomorphyCoordinate.zv t) i) * fun t => t.cv (bs i))
    fun i _ => LocalHolomorphyCoordinate.hol_mul (LocalHolomorphyCoordinate.hol_z (hf i)) (hb i)
theorem holOn_gluedPower {Φ : Ω → Ω → Pl K → ℂ} (hΦ : ∀ a b t, Φ a b t ^ d = 1)
    (hrel : ∀ a b (t : Pl K) (c : ℂ), c ∈ V a → c ∈ V b → c ∉ S₁ → t.z = (c : OnePoint ℂ) →
      ∑ i, f a c i * t.cv (bs i) = Φ a b t * ∑ i, f b c i * t.cv (bs i)) (hVo : ∀ a, IsOpen (V a))
    (hf : ∀ a i, DifferentiableOn ℂ (fun c => f a c i) (V a \ S₁))
    (hb : ∀ i, HolOn K (↑S₁)ᶜ fun t => t.cv (bs i)) : HolOn K (↑S₁)ᶜ (ChartCombinationPower bs V f S₁ hcov d) := by
  refine LocalHolomorphyCoordinate.hol_local fun c₁ hc₁ => ⟨V (ch V hcov c₁) \ S₁, (hVo _).sdiff S₁.finite_toSet.isClosed,
    ⟨mem_chosen_chart V hcov c₁, hc₁⟩, ?_⟩
  have h1 : HolOn K (V (ch V hcov c₁) \ S₁) fun t => ChartCombination bs f (ch V hcov c₁) t ^ d :=
    LocalHolomorphyCoordinate.hol_pow (holOn_chartCombination (hf _) fun i => LocalHolomorphyCoordinate.hol_mono (hb i) fun c hc => hc.2) d
  refine LocalHolomorphyCoordinate.hol_mono (LocalHolomorphyCoordinate.hol_congr h1 fun t c hc htc => gluedPower_eq_chartCombination_pow hΦ hrel hc.2 htc hc.1) fun c hc => ⟨hc.2, hc.2⟩
theorem gluedPower_polynomial_growth {Φ : Ω → Ω → Pl K → ℂ} (hΦ : ∀ a b t, Φ a b t ^ d = 1)
    (hrel : ∀ a b (t : Pl K) (c : ℂ), c ∈ V a → c ∈ V b → c ∉ S₁ → t.z = (c : OnePoint ℂ) →
      ∑ i, f a c i * t.cv (bs i) = Φ a b t * ∑ i, f b c i * t.cv (bs i))
    {a₀ : Ω} {ρ : ℝ} (hV0 : V a₀ = {c | ρ < ‖c‖})
    (hfg : ∃ (k : ℕ) (C ρ' : ℝ), ∀ c : ℂ, ρ' ≤ ‖c‖ → ‖f a₀ c‖ ≤ C * ‖c‖ ^ k)
    (hbg : ∀ i, ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) →
      ‖t.cv (bs i)‖ ≤ C * ‖c‖ ^ k) :
    ∃ (k : ℕ) (C ρ' : ℝ), ∀ (t : Pl K) (c : ℂ), ρ' ≤ ‖c‖ → t.z = (c : OnePoint ℂ) →
      ‖ChartCombinationPower bs V f S₁ hcov d t‖ ≤ C * ‖c‖ ^ k := by
  obtain ⟨kf, Cf, ρf, hf⟩ := hfg
  obtain ⟨kb, Cb, ρb, hρb, hCb, hb⟩ := LocalPowerBounds.growth_common (fun i t => t.cv (bs i)) hbg
  have hS0 : 0 ≤ ∑ s ∈ S₁, ‖s‖ := Finset.sum_nonneg fun s _ => norm_nonneg s
  refine ⟨(kf + kb) * d, (Module.finrank (RatFunc ℂ) K * (|Cf| * Cb)) ^ d, |ρ| + |ρf| + ρb + ∑ s ∈ S₁, ‖s‖ + 1, fun t c hc htc => ?_⟩
  have hS : c ∉ S₁ := fun h => by
    have := Finset.single_le_sum (f := fun s => ‖s‖) (fun s _ => norm_nonneg s) h
    linarith [abs_nonneg ρ, abs_nonneg ρf]
  have hca : c ∈ V a₀ := by
    rw [hV0]; show ρ < ‖c‖; linarith [le_abs_self ρ, abs_nonneg ρf]
  rw [gluedPower_eq_chartCombination_pow hΦ hrel hS htc hca, chartCombination_eq_sum htc, norm_pow]
  have hfc : ∀ i, ‖f a₀ c i‖ ≤ |Cf| * ‖c‖ ^ kf := fun i => (norm_le_pi_norm _ i).trans
    ((hf c (by linarith [le_abs_self ρf, abs_nonneg ρ])).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have hbc : ∀ i, ‖t.cv (bs i)‖ ≤ Cb * ‖c‖ ^ kb := fun i => hb i t c (by linarith [abs_nonneg ρ, abs_nonneg ρf]) htc
  have h1 : ‖∑ i, f a₀ c i * t.cv (bs i)‖ ≤ Module.finrank (RatFunc ℂ) K * (|Cf| * Cb) * ‖c‖ ^ (kf + kb) := by
    calc _ ≤ ∑ i, ‖f a₀ c i * t.cv (bs i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (Module.finrank (RatFunc ℂ) K), (|Cf| * ‖c‖ ^ kf) * (Cb * ‖c‖ ^ kb) := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]; exact mul_le_mul (hfc i) (hbc i) (norm_nonneg _) (by positivity)
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  calc ‖∑ i, f a₀ c i * t.cv (bs i)‖ ^ d ≤ (Module.finrank (RatFunc ℂ) K * (|Cf| * Cb) * ‖c‖ ^ (kf + kb)) ^ d :=
        pow_le_pow_left₀ (norm_nonneg _) h1 d
    _ = _ := by rw [mul_pow, ← pow_mul]
end ChartFunctionGrowth
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace PlaceValueApproximation
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
theorem continuousAt_complexValue (a : K) {t₀ : Pl K} (h : t₀.val a ≠ OnePoint.infty) : ContinuousAt (fun t : Pl K => t.cv a) t₀ := by
  have hg : ContinuousAt (fun x : OnePoint ℂ => x.elim 0 id) ((t₀.cv a : ℂ) : OnePoint ℂ) := by
    rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq]; exact tendsto_map'_iff.2 tendsto_id
  exact ContinuousAt.comp (f := fun t : Pl K => t.val a) (g := fun x : OnePoint ℂ => x.elim 0 id)
    (by rw [PlaceValueArithmetic₂.val_of_ne h]; exact hg) (PlaceValueArithmetic₂.continuous_val a).continuousAt
theorem ev_fin {t₀ : Pl K} {c₀ : ℂ} (h : t₀.z = (c₀ : OnePoint ℂ)) {P : ℂ → Prop} (hP : ∀ᶠ c in 𝓝 c₀, P c) :
    ∀ᶠ t in 𝓝 t₀, ∀ c : ℂ, t.z = (c : OnePoint ℂ) → P c := by
  have h1 : ((↑) : ℂ → OnePoint ℂ) '' {c | P c} ∈ 𝓝 (t₀.z) := by
    rw [h]; exact OnePoint.isOpenEmbedding_coe.image_mem_nhds.2 hP
  filter_upwards [PlaceValueArithmetic₂.continuous_z.continuousAt.preimage_mem_nhds h1] with t ht c htc
  obtain ⟨c', hc', he⟩ := ht
  have he' : (c' : OnePoint ℂ) = c := he.trans htc
  rwa [← OnePoint.coe_injective he']
theorem ev_inf {t₀ : Pl K} (h : t₀.z = OnePoint.infty) {P : ℂ → Prop} (ρ' : ℝ) (hP : ∀ c : ℂ, ρ' ≤ ‖c‖ → P c) :
    ∀ᶠ t in 𝓝 t₀, ∀ c : ℂ, t.z = (c : OnePoint ℂ) → P c := by
  have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 |ρ'|) :=
    ((isCompact_closedBall 0 _).image OnePoint.continuous_coe).isClosed
  have h1 : (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 |ρ'|)ᶜ ∈ 𝓝 (t₀.z) := by
    rw [h]; exact hcl.compl_mem_nhds fun ⟨c, _, hc⟩ => OnePoint.coe_ne_infty c hc
  filter_upwards [PlaceValueArithmetic₂.continuous_z.continuousAt.preimage_mem_nhds h1] with t ht c htc
  refine hP c ?_
  by_contra hn; push Not at hn
  exact ht ⟨c, by rw [mem_closedBall, dist_zero_right]; exact hn.le.trans (le_abs_self _), htc.symm⟩
variable [FiniteDimensional (RatFunc ℂ) K]
def appr (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) (c₀ : ℂ)
    (P : Fin (Module.finrank (RatFunc ℂ) K) → Polynomial ℂ) (n : Fin (Module.finrank (RatFunc ℂ) K) → ℕ) : K :=
  ∑ i, Polynomial.aeval (zc K) (P i) * (zc K - algebraMap ℂ K c₀) ^ (-(n i : ℤ)) * bs i
theorem cv_appr_eq_sum (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) (c₀ : ℂ)
    (P : Fin (Module.finrank (RatFunc ℂ) K) → Polynomial ℂ) (n : Fin (Module.finrank (RatFunc ℂ) K) → ℕ)
    {t : Pl K} {c : ℂ} (htc : t.z = (c : OnePoint ℂ)) (hc : c ≠ c₀) (hb : ∀ i, t.val (bs i) ≠ OnePoint.infty) :
    t.cv (appr bs c₀ P n) = ∑ i, (P i).eval c * (c - c₀) ^ (-(n i : ℤ)) * t.cv (bs i) := by
  refine PlaceValueArithmetic₂.cv_eq_of_val_eq (PlaceValueArithmetic₂.val_sum t _ _ _ fun i _ => ?_)
  refine PlaceValueArithmetic₂.val_mul t (PlaceValueArithmetic₂.val_mul t (PlaceValueArithmetic₂.val_poly t htc _) (PlaceValueArithmetic₂.val_zpow t ?_ (sub_ne_zero.2 hc) _))
    (PlaceValueArithmetic₂.val_of_ne (hb i))
  exact PlaceValueArithmetic₂.val_sub t htc (PlaceValueArithmetic₂.val_alg t c₀)
theorem pow_le_mul_of_error_bound {n d eb eG : ℕ} (hd : 0 < d) {u C Bb κ δ g : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hC : 0 ≤ C)
    (hBb : 0 ≤ Bb) {α β : Fin n → ℝ} (hα : ∀ i, α i ≤ C * u ^ (eb + eG + 1)) (hα0 : ∀ i, 0 ≤ α i)
    (hβ : ∀ i, u ^ eb * β i ≤ Bb) (hβ0 : ∀ i, 0 ≤ β i) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ∑ i, α i * β i)
    (hg : κ * u ^ eG ≤ g) (hsmall : (n * C * Bb) ^ d * u ≤ δ * κ) (hδ : 0 ≤ δ) : x ^ d ≤ δ * g := by
  have hue : 0 < u ^ eb := pow_pos hu _
  have h1 : ∀ i, α i * β i ≤ C * Bb * u ^ (eG + 1) := fun i => by
    have : α i * β i * u ^ eb ≤ C * u ^ (eb + eG + 1) * Bb := by
      calc α i * β i * u ^ eb = α i * (u ^ eb * β i) := by ring
        _ ≤ C * u ^ (eb + eG + 1) * Bb := mul_le_mul (hα i) (hβ i) (mul_nonneg (pow_nonneg hu.le _) (hβ0 i))
          (mul_nonneg hC (pow_nonneg hu.le _))
    have e : C * u ^ (eb + eG + 1) * Bb = C * Bb * u ^ (eG + 1) * u ^ eb := by ring
    rw [e] at this; exact le_of_mul_le_mul_right this hue
  have h2 : x ≤ n * C * Bb * u ^ (eG + 1) := hx.trans ((Finset.sum_le_sum fun i _ => h1 i).trans
    (by simp [Finset.sum_const, Finset.card_univ]; ring_nf; rfl))
  calc x ^ d ≤ (n * C * Bb * u ^ (eG + 1)) ^ d := pow_le_pow_left₀ hx0 h2 d
    _ = (n * C * Bb) ^ d * u ^ ((eG + 1) * d) := by rw [mul_pow, ← pow_mul]
    _ ≤ (n * C * Bb) ^ d * u ^ (eG + 1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hu.le hu1 (Nat.le_mul_of_pos_right _ hd)) (by positivity)
    _ = ((n * C * Bb) ^ d * u) * u ^ eG := by ring
    _ ≤ δ * κ * u ^ eG := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ δ * g := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg hδ
end PlaceValueApproximation
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace KummerTruncationEstimate
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
  (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K)
theorem sum_coeff_mul_complexValue_sub {φ : ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ} {t : Pl K} {c : ℂ} (htc : t.z = (c : OnePoint ℂ))
    (q : Fin (Module.finrank (RatFunc ℂ) K) → ℂ) :
    (∑ i, φ (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)) - ∑ i, q i * t.cv (bs i) = ∑ i, (φ c i - q i) * t.cv (bs i) := by
  rw [LocalHolomorphyCoordinate.zv_eq_of_z_eq htc, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
theorem trunc_good {d : ℕ} (hd : 0 < d) {G : K} {S : Finset ℂ}
    (hGS : ∀ (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → t.val G ≠ OnePoint.infty ∧ t.cv G ≠ 0)
    (hbS : ∀ (t : Pl K) (c : ℂ) i, c ∉ S → t.z = (c : OnePoint ℂ) → t.val (bs i) ≠ OnePoint.infty)
    (φ : ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ) {t₀ : Pl K} {c₀ : ℂ} (htc₀ : t₀.z = (c₀ : OnePoint ℂ))
    (hc₀ : c₀ ∉ S) (hf : ∀ i, ContinuousAt (fun c => φ c i) c₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : K, ∀ᶠ t in 𝓝 t₀, ∀ c : ℂ, c ∉ S → t.z = (c : OnePoint ℂ) →
      ‖(∑ i, φ (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)) - t.cv A‖ ^ d ≤ δ * ‖t.cv G‖ := by
  refine ⟨∑ i, algebraMap ℂ K (φ c₀ i) * bs i, ?_⟩
  have hzv : ContinuousAt (LocalHolomorphyCoordinate.zv (K := K)) t₀ :=
    PlaceValueApproximation.continuousAt_complexValue (zc K) (by show t₀.z ≠ _; rw [htc₀]; exact OnePoint.coe_ne_infty c₀)
  have hzv0 : LocalHolomorphyCoordinate.zv t₀ = c₀ := LocalHolomorphyCoordinate.zv_eq_of_z_eq htc₀
  set ψ : Pl K → ℂ := fun t => ∑ i, (φ (LocalHolomorphyCoordinate.zv t) i - φ c₀ i) * t.cv (bs i)
  have hψ : ContinuousAt ψ t₀ := by
    refine tendsto_finsetSum _ fun i _ => ((((hf i).comp_of_eq hzv hzv0).sub continuousAt_const)).mul
      (PlaceValueApproximation.continuousAt_complexValue (bs i) (hbS t₀ c₀ i hc₀ htc₀))
  have hψ0 : ψ t₀ = 0 := by simp [ψ, hzv0]
  have hg0 : 0 < ‖t₀.cv G‖ := norm_pos_iff.2 (hGS t₀ c₀ hc₀ htc₀).2
  have h1 : ∀ᶠ t in 𝓝 t₀, ‖ψ t‖ ^ d < δ * (‖t₀.cv G‖ / 2) := by
    have : ContinuousAt (fun t => ‖ψ t‖ ^ d) t₀ := (hψ.norm).pow d
    refine this.eventually (gt_mem_nhds ?_)
    show ‖ψ t₀‖ ^ d < _
    rw [hψ0, norm_zero, zero_pow hd.ne']; positivity
  have h2 : ∀ᶠ t in 𝓝 t₀, ‖t₀.cv G‖ / 2 < ‖t.cv G‖ :=
    (PlaceValueApproximation.continuousAt_complexValue G (hGS t₀ c₀ hc₀ htc₀).1).norm.eventually (lt_mem_nhds (half_lt_self hg0))
  filter_upwards [h1, h2] with t ht1 ht2 c hc htc
  have hA : t.cv (∑ i, algebraMap ℂ K (φ c₀ i) * bs i) = ∑ i, φ c₀ i * t.cv (bs i) :=
    PlaceValueArithmetic₂.cv_eq_of_val_eq (PlaceValueArithmetic₂.val_sum t _ _ _ fun i _ =>
      PlaceValueArithmetic₂.val_mul t (PlaceValueArithmetic₂.val_alg t _) (PlaceValueArithmetic₂.val_of_ne (hbS t c i hc htc)))
  rw [hA, sum_coeff_mul_complexValue_sub bs htc]
  have : ψ t = ∑ i, (φ c i - φ c₀ i) * t.cv (bs i) := by simp only [ψ, LocalHolomorphyCoordinate.zv_eq_of_z_eq htc]
  rw [← this]
  exact ht1.le.trans (mul_le_mul_of_nonneg_left ht2.le hδ.le)
end KummerTruncationEstimate
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace KummerTruncationFinite
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
  (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K)
theorem alpha_bd {x y p : ℂ} {n m : ℕ} {C : ℝ} (hx : x ≠ 0) (h : ‖x ^ n * y - p‖ ≤ C * ‖x‖ ^ (n + m)) :
    ‖y - p * x ^ (-(n : ℤ))‖ ≤ C * ‖x‖ ^ m := by
  have e : y - p * x ^ (-(n : ℤ)) = (x ^ n * y - p) / x ^ n := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have hp : 0 < ‖x‖ ^ n := pow_pos (norm_pos_iff.2 hx) n
  rw [e, norm_div, norm_pow, div_le_iff₀ hp, mul_assoc, ← pow_add, add_comm m n]; exact h
theorem g_low {G : K} (hG0 : G ≠ 0) {t : Pl K} (hv : t.val G ≠ OnePoint.infty) (h0 : t.cv G ≠ 0) {q M : ℝ}
    (hq : 0 ≤ q) (h : q * ‖t.cv G⁻¹‖ ≤ M) : q ≤ (|M| + 1) * ‖t.cv G‖ := by
  have e : t.cv G⁻¹ = (t.cv G)⁻¹ := PlaceValueArithmetic₂.cv_eq_of_val_eq (PlaceValueArithmetic₂.val_inv' t (PlaceValueArithmetic₂.val_of_ne hv) h0)
  rw [e, norm_inv] at h
  have hg : 0 < ‖t.cv G‖ := norm_pos_iff.2 h0
  rw [← div_eq_mul_inv, div_le_iff₀ hg] at h
  nlinarith [le_abs_self M, norm_nonneg (t.cv G)]
theorem trunc_fin (hLF : LaurentTruncationFinite) {d : ℕ} (hd : 0 < d) {G : K} {S : Finset ℂ} (hG0 : G ≠ 0)
    (hGS : ∀ (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → t.val G ≠ OnePoint.infty ∧ t.cv G ≠ 0)
    (hbS : ∀ (t : Pl K) (c : ℂ) i, c ∉ S → t.z = (c : OnePoint ℂ) → t.val (bs i) ≠ OnePoint.infty)
    (hbm : ∀ i, ModOn K univ fun t => t.cv (bs i)) (hGm : ModOn K univ fun t => t.cv G⁻¹)
    (φ : ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ) {t₀ : Pl K} {c₀ : ℂ} (htc₀ : t₀.z = (c₀ : OnePoint ℂ))
    (hc₀ : c₀ ∈ S) (hf : ∀ i, MeromorphicAt (fun c => φ c i) c₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : K, ∀ᶠ t in 𝓝 t₀, ∀ c : ℂ, c ∉ S → t.z = (c : OnePoint ℂ) →
      ‖(∑ i, φ (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)) - t.cv A‖ ^ d ≤ δ * ‖t.cv G‖ := by
  obtain ⟨Qb, hQb, hQbb⟩ := LocalPowerBounds.modOn_common (fun i t => t.cv (bs i)) hbm
  obtain ⟨Mb, hMb⟩ := hQbb c₀
  obtain ⟨eb, κb, hκb, hlowb⟩ := LocalPowerBounds.poly_low hQb c₀
  obtain ⟨QG, hQG, hQGb⟩ := hGm
  obtain ⟨MG, hMG⟩ := hQGb (closedBall c₀ 1) (isCompact_closedBall _ _) (subset_univ _)
  obtain ⟨eG, κG, hκG, hlowG⟩ := LocalPowerBounds.poly_low hQG c₀
  choose n P C hL using fun i => hLF (fun c => φ c i) c₀ (hf i) (eb + eG + 1)
  set Cs := ∑ i, |C i|
  set Bb := |Mb| / κb
  set κ := κG / (|MG| + 1)
  have hκ : 0 < κ := by positivity
  refine ⟨PlaceValueApproximation.appr bs c₀ P n, ?_⟩
  have hsm : ∀ᶠ c in 𝓝 c₀, ((Module.finrank (RatFunc ℂ) K : ℝ) * Cs * Bb) ^ d * ‖c - c₀‖ < δ * κ := by
    have : ContinuousAt (fun c => ((Module.finrank (RatFunc ℂ) K : ℝ) * Cs * Bb) ^ d * ‖c - c₀‖) c₀ :=
      continuousAt_const.mul (continuous_id.sub continuous_const).norm.continuousAt
    refine this.eventually (gt_mem_nhds ?_); simp only [sub_self, norm_zero, mul_zero]; positivity
  have hev : ∀ᶠ c in 𝓝 c₀, c ≠ c₀ → (∀ i, ‖(c - c₀) ^ n i * φ c i - (P i).eval c‖ ≤ C i * ‖c - c₀‖ ^ (n i + (eb + eG + 1))) := by
    exact (eventually_nhdsWithin_iff.1 (eventually_all.2 hL)).mono fun c h hc => h hc
  filter_upwards [PlaceValueApproximation.ev_fin htc₀ (hev.and (hsm.and (Filter.Eventually.and
    (closedBall_mem_nhds c₀ one_pos : ∀ᶠ c in 𝓝 c₀, c ∈ closedBall c₀ 1) (hlowb.and hlowG))))]
    with t ht c hc htc
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht c htc
  have hcc : c ≠ c₀ := fun h => hc (h ▸ hc₀)
  have hx : c - c₀ ≠ 0 := sub_ne_zero.2 hcc
  have hu : 0 < ‖c - c₀‖ := norm_pos_iff.2 hx
  have hu1 : ‖c - c₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact h3
  have hb := fun i => hbS t c i hc htc
  rw [PlaceValueApproximation.cv_appr_eq_sum bs c₀ P n htc hcc hb]
  rw [show (∑ i, φ (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)) - ∑ i, (P i).eval c * (c - c₀) ^ (-(n i : ℤ)) * t.cv (bs i) =
    ∑ i, (φ c i - (P i).eval c * (c - c₀) ^ (-(n i : ℤ))) * t.cv (bs i) by
      rw [LocalHolomorphyCoordinate.zv_eq_of_z_eq htc, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
  refine PlaceValueApproximation.pow_le_mul_of_error_bound (α := fun i => ‖φ c i - (P i).eval c * (c - c₀) ^ (-(n i : ℤ))‖)
    (β := fun i => ‖t.cv (bs i)‖) (eb := eb) (eG := eG) (C := Cs) (Bb := Bb) (κ := κ) hd hu hu1
    (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity) (fun i => ?_) (fun i => norm_nonneg _)
    (fun i => ?_) (fun i => norm_nonneg _) (norm_nonneg _) ?_ ?_ h2.le hδ.le
  · refine (alpha_bd hx (h1 hcc i)).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity))
    exact Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  · have := hMb i t c h3 htc
    rw [norm_mul] at this
    rw [le_div_iff₀ hκb]
    calc ‖c - c₀‖ ^ eb * ‖t.cv (bs i)‖ * κb = (κb * ‖c - c₀‖ ^ eb) * ‖t.cv (bs i)‖ := by ring
      _ ≤ ‖Qb.eval c‖ * ‖t.cv (bs i)‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ ≤ |Mb| := this.trans (le_abs_self _)
  · exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  · have hMG' : ‖QG.eval c‖ * ‖t.cv G⁻¹‖ ≤ MG := by rw [← norm_mul]; exact hMG t c h3 htc
    have hg := g_low hG0 (hGS t c hc htc).1 (hGS t c hc htc).2 (norm_nonneg (QG.eval c)) hMG'
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc κG * ‖c - c₀‖ ^ eG ≤ ‖QG.eval c‖ := h5
      _ ≤ _ := by rw [mul_comm]; exact hg
end KummerTruncationFinite
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace KummerTruncationInfinity
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
  (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K)
theorem alpha_inf {c y p : ℂ} {n m : ℕ} {C : ℝ} (hc : c ≠ 0) (h : ‖c ^ n * y - p‖ * ‖c‖ ^ m ≤ C * ‖c‖ ^ n) :
    ‖y - p * (c - 0) ^ (-(n : ℤ))‖ ≤ C * ‖c‖⁻¹ ^ m := by
  rw [sub_zero]
  have e : y - p * c ^ (-(n : ℤ)) = (c ^ n * y - p) / c ^ n := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have hp : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [e, norm_div, norm_pow, div_le_iff₀ (pow_pos hp n)]
  calc ‖c ^ n * y - p‖ ≤ C * ‖c‖ ^ n / ‖c‖ ^ m := (le_div_iff₀ (pow_pos hp m)).2 h
    _ = C * ‖c‖⁻¹ ^ m * ‖c‖ ^ n := by rw [inv_pow]; field_simp
theorem trunc_inf (hLI : LaurentTruncationInfinity) {d : ℕ} (hd : 0 < d) {G : K} {S : Finset ℂ} (hG0 : G ≠ 0)
    (hGS : ∀ (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → t.val G ≠ OnePoint.infty ∧ t.cv G ≠ 0)
    (hbS : ∀ (t : Pl K) (c : ℂ) i, c ∉ S → t.z = (c : OnePoint ℂ) → t.val (bs i) ≠ OnePoint.infty)
    (hbg : ∀ i, ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) →
      ‖t.cv (bs i)‖ ≤ C * ‖c‖ ^ k)
    (hGg : ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) → ‖t.cv G⁻¹‖ ≤ C * ‖c‖ ^ k)
    (φ : ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ) (ρa : ℝ)
    (han : ∀ c : ℂ, ρa < ‖c‖ → ∀ i, AnalyticAt ℂ (fun c => φ c i) c)
    (hφg : ∃ (k : ℕ) (C ρ' : ℝ), ∀ c : ℂ, ρ' ≤ ‖c‖ → ‖φ c‖ ≤ C * ‖c‖ ^ k)
    {t₀ : Pl K} (htc₀ : t₀.z = OnePoint.infty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : K, ∀ᶠ t in 𝓝 t₀, ∀ c : ℂ, c ∉ S → t.z = (c : OnePoint ℂ) →
      ‖(∑ i, φ (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)) - t.cv A‖ ^ d ≤ δ * ‖t.cv G‖ := by
  obtain ⟨kb, Cb, ρb, hρb, hCb, hb⟩ := LocalPowerBounds.growth_common (fun i t => t.cv (bs i)) hbg
  obtain ⟨kG, CG, ρG, hG⟩ := hGg
  obtain ⟨kφ, Cφ, ρφ, hφ⟩ := hφg
  choose n P C ρL hL using fun i => hLI (fun c => φ c i) ρa (fun c hc => han c hc i)
    ⟨kφ, Cφ, ρφ, fun c hc => (norm_le_pi_norm (φ c) i).trans (hφ c hc)⟩ (kb + kG + 1)
  set Cs := ∑ i, |C i|
  set κ := 1 / (|CG| + 1)
  have hκ : 0 < κ := by positivity
  set X := ((Module.finrank (RatFunc ℂ) K : ℝ) * Cs * Cb) ^ d
  have hX : 0 ≤ X := by positivity
  set ρs := X / (δ * κ) + 1 with hρsd
  have hLs : 0 ≤ ∑ i, |ρL i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hρs : 0 ≤ ρs := by positivity
  refine ⟨PlaceValueApproximation.appr bs 0 P n, ?_⟩
  suffices key : ∀ c : ℂ, ρb + |ρG| + ∑ i, |ρL i| + ρs ≤ ‖c‖ → ∀ t : Pl K, c ∉ S → t.z = (c : OnePoint ℂ) →
      ‖(∑ i, φ (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)) - t.cv (PlaceValueApproximation.appr bs 0 P n)‖ ^ d ≤ δ * ‖t.cv G‖ by
    filter_upwards [PlaceValueApproximation.ev_inf htc₀ _ key] with t ht c hc htc using ht c htc t hc htc
  intro c hc' t hc htc
  have hc1 : 1 ≤ ‖c‖ := by linarith [abs_nonneg ρG]
  have hcp : 0 < ‖c‖ := by linarith
  have hc0 : c ≠ 0 := norm_pos_iff.1 hcp
  have hu : 0 < ‖c‖⁻¹ := inv_pos.2 hcp
  have hu1 : ‖c‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hfin := fun i => hbS t c i hc htc
  rw [PlaceValueApproximation.cv_appr_eq_sum bs 0 P n htc hc0 hfin]
  rw [show (∑ i, φ (LocalHolomorphyCoordinate.zv t) i * t.cv (bs i)) - ∑ i, (P i).eval c * (c - 0) ^ (-(n i : ℤ)) * t.cv (bs i) =
    ∑ i, (φ c i - (P i).eval c * (c - 0) ^ (-(n i : ℤ))) * t.cv (bs i) by
      rw [LocalHolomorphyCoordinate.zv_eq_of_z_eq htc, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
  refine PlaceValueApproximation.pow_le_mul_of_error_bound (α := fun i => ‖φ c i - (P i).eval c * (c - 0) ^ (-(n i : ℤ))‖)
    (β := fun i => ‖t.cv (bs i)‖) (eb := kb) (eG := kG) (C := Cs) (Bb := Cb) (κ := κ) hd hu hu1
    (Finset.sum_nonneg fun i _ => abs_nonneg _) hCb (fun i => ?_) (fun i => norm_nonneg _)
    (fun i => ?_) (fun i => norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_ hδ.le
  · have hLi : ρL i ≤ ‖c‖ := by
      have := Finset.single_le_sum (f := fun i => |ρL i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [le_abs_self (ρL i), abs_nonneg ρG]
    refine (alpha_inf hc0 (hL i c hLi)).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
      (by positivity))
    exact Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  · have h := hb i t c (by linarith [abs_nonneg ρG]) htc
    calc ‖c‖⁻¹ ^ kb * ‖t.cv (bs i)‖ ≤ ‖c‖⁻¹ ^ kb * (Cb * ‖c‖ ^ kb) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = Cb := by rw [inv_pow]; field_simp
  · exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  · have hGc := hG t c (by linarith [le_abs_self ρG]) htc
    have hq : ‖c‖⁻¹ ^ kG * ‖t.cv G⁻¹‖ ≤ CG := by
      calc ‖c‖⁻¹ ^ kG * ‖t.cv G⁻¹‖ ≤ ‖c‖⁻¹ ^ kG * (CG * ‖c‖ ^ kG) :=
            mul_le_mul_of_nonneg_left hGc (by positivity)
        _ = CG := by rw [inv_pow]; field_simp
    have hg := KummerTruncationFinite.g_low hG0 (hGS t c hc htc).1 (hGS t c hc htc).2 (by positivity) hq
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  · have hρp : 0 < ρs := by positivity
    have hρc : ρs ≤ ‖c‖ := by linarith [abs_nonneg ρG]
    have e : δ * κ * ρs = X + δ * κ := by rw [hρsd]; field_simp
    calc X * ‖c‖⁻¹ ≤ X * ρs⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hρp hρc) hX
      _ ≤ δ * κ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hρp]; nlinarith [mul_pos hδ hκ]
end KummerTruncationInfinity
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace ChartModerateGrowth
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
  {bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K} {Ω : Type} {V : Ω → Set ℂ}
  {f : Ω → ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ} {S₁ : Finset ℂ} {hcov : ∀ c, ∃ a, c ∈ V a} {d : ℕ}
theorem key_bd (hVo : ∀ a, IsOpen (V a)) (hfa : ∀ a i, AnalyticOn ℂ (fun c => f a c i) (V a \ S₁))
    (nn : ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℕ) (BB : ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℝ)
    (hnb : ∀ c₁ i, ∀ᶠ c in 𝓝 c₁, ‖(c - c₁) ^ nn c₁ i * f (ChartFunctionGrowth.ch V hcov c₁) c i‖ ≤ BB c₁ i)
    (Kn : ℕ) (hKn : ∀ c₁ ∈ S₁, ∀ i, nn c₁ i ≤ Kn) (c₁ : ℂ) :
    ∃ Bf : ℝ, 0 ≤ Bf ∧ ∀ᶠ c in 𝓝 c₁, ∀ i, ‖(∏ s ∈ S₁, (X - C s) ^ Kn).eval c * f (ChartFunctionGrowth.ch V hcov c₁) c i‖ ≤ Bf := by
  classical
  have hball : closedBall c₁ 1 ∈ 𝓝 c₁ := closedBall_mem_nhds c₁ one_pos
  by_cases hc₁ : c₁ ∈ S₁
  · obtain ⟨B₁, hB₀, hB₁⟩ := LocalPowerBounds.poly_bdd (∏ s ∈ S₁.erase c₁, (X - C s) ^ Kn) _ (isCompact_closedBall c₁ 1)
    refine ⟨B₁ * ∑ i, |BB c₁ i|, by positivity, ?_⟩
    filter_upwards [hball, eventually_all.2 (hnb c₁)] with c hc hb i
    rw [← Finset.mul_prod_erase _ _ hc₁, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_comm ((c - c₁) ^ Kn),
      mul_assoc, norm_mul]
    refine mul_le_mul (hB₁ c hc) ?_ (norm_nonneg _) hB₀
    have h1 : ‖c - c₁‖ ≤ 1 := by rw [← dist_eq_norm]; exact hc
    refine (LocalPowerBounds.pow_mono_near h1 (hKn c₁ hc₁ i) _).trans ((hb i).trans ((le_abs_self _).trans ?_))
    exact Finset.single_le_sum (f := fun i => |BB c₁ i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  · obtain ⟨B₁, hB₀, hB₁⟩ := LocalPowerBounds.poly_bdd (∏ s ∈ S₁, (X - C s) ^ Kn) _ (isCompact_closedBall c₁ 1)
    have hop : IsOpen (V (ChartFunctionGrowth.ch V hcov c₁) \ S₁) := (hVo _).sdiff S₁.finite_toSet.isClosed
    have han := fun i => (hfa (ChartFunctionGrowth.ch V hcov c₁) i).analyticAt (hop.mem_nhds ⟨ChartFunctionGrowth.mem_chosen_chart V hcov c₁, hc₁⟩)
    refine ⟨B₁ * ∑ i, (‖f (ChartFunctionGrowth.ch V hcov c₁) c₁ i‖ + 1), by positivity, ?_⟩
    have hev : ∀ i, ∀ᶠ c in 𝓝 c₁, ‖f (ChartFunctionGrowth.ch V hcov c₁) c i‖ < ‖f (ChartFunctionGrowth.ch V hcov c₁) c₁ i‖ + 1 := fun i =>
      (han i).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hball, eventually_all.2 hev] with c hc hb i
    rw [norm_mul]; refine mul_le_mul (hB₁ c hc) ((hb i).le.trans ?_) (norm_nonneg _) hB₀
    exact Finset.single_le_sum (f := fun i => ‖f (ChartFunctionGrowth.ch V hcov c₁) c₁ i‖ + 1) (fun j _ => by positivity)
      (Finset.mem_univ i)
theorem modOn_gluedPower {Φ : Ω → Ω → Pl K → ℂ} (hΦ : ∀ a b t, Φ a b t ^ d = 1)
    (hrel : ∀ a b (t : Pl K) (c : ℂ), c ∈ V a → c ∈ V b → c ∉ S₁ → t.z = (c : OnePoint ℂ) →
      ∑ i, f a c i * t.cv (bs i) = Φ a b t * ∑ i, f b c i * t.cv (bs i)) (hVo : ∀ a, IsOpen (V a))
    (hfm : ∀ a i, MeromorphicOn (fun c => f a c i) (V a)) (hfa : ∀ a i, AnalyticOn ℂ (fun c => f a c i) (V a \ S₁))
    (hbm : ∀ i, ModOn K univ fun t => t.cv (bs i)) : ModOn K univ (ChartFunctionGrowth.ChartCombinationPower bs V f S₁ hcov d) := by
  classical
  obtain ⟨Qb, hQb, hQbb⟩ := LocalPowerBounds.modOn_common (fun i t => t.cv (bs i)) hbm
  choose nn BB hnb using fun c₁ i => LocalPowerBounds.mero_bdd (hfm (ChartFunctionGrowth.ch V hcov c₁) i c₁ (ChartFunctionGrowth.mem_chosen_chart V hcov c₁))
  set Kn := S₁.sup fun c₁ => Finset.univ.sup fun i => nn c₁ i
  have hKn : ∀ c₁ ∈ S₁, ∀ i, nn c₁ i ≤ Kn := fun c₁ h i =>
    (Finset.le_sup (f := fun i => nn c₁ i) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun c₁ => Finset.univ.sup fun i => nn c₁ i) h)
  set P : Polynomial ℂ := ∏ s ∈ S₁, (X - C s) ^ Kn
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (X_sub_C_ne_zero s)
  refine LocalPowerBounds.modOn_local ((P * Qb) ^ d) (pow_ne_zero _ (mul_ne_zero hP hQb)) fun c₁ => ?_
  obtain ⟨Bf, hBf0, hBf⟩ := key_bd hVo hfa nn BB hnb Kn hKn c₁
  obtain ⟨Mb, hMb⟩ := hQbb c₁
  have hN := Filter.Eventually.and hBf (Filter.Eventually.and (closedBall_mem_nhds c₁ one_pos)
    ((hVo _).mem_nhds (ChartFunctionGrowth.mem_chosen_chart V hcov c₁)))
  refine ⟨_, hN, (Module.finrank (RatFunc ℂ) K * (Bf * |Mb|)) ^ d, fun t c hc htc => ?_⟩
  obtain ⟨hc1, hc2, hc3⟩ := hc
  by_cases hcS : c ∈ S₁
  · rw [ChartFunctionGrowth.gluedPower_eq_zero_of_mem hcS htc, mul_zero, norm_zero]; positivity
  rw [ChartFunctionGrowth.gluedPower_eq_chartCombination_pow hΦ hrel hcS htc hc3, ChartFunctionGrowth.chartCombination_eq_sum htc, eval_pow, ← mul_pow, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ d
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(P * Qb).eval c * (f (ChartFunctionGrowth.ch V hcov c₁) c i * t.cv (bs i))‖
      ≤ ∑ i : Fin (Module.finrank (RatFunc ℂ) K), Bf * |Mb| := Finset.sum_le_sum fun i _ => by
        rw [eval_mul, show P.eval c * Qb.eval c * (f (ChartFunctionGrowth.ch V hcov c₁) c i * t.cv (bs i)) =
          (P.eval c * f (ChartFunctionGrowth.ch V hcov c₁) c i) * (Qb.eval c * t.cv (bs i)) by ring, norm_mul]
        exact mul_le_mul (hc1 i) ((hMb i t c hc2 htc).trans (le_abs_self _)) (norm_nonneg _) hBf0
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]
end ChartModerateGrowth
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace PlaceValueLemmas
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
theorem mem_toFinset_image_coord {P : Set (Pl K)} (hP : P.Finite) {t : Pl K} {c : ℂ} (ht : t ∈ P) (htc : t.z = (c : OnePoint ℂ)) :
    c ∈ (hP.image LocalHolomorphyCoordinate.zv).toFinset := by
  rw [Set.Finite.mem_toFinset]; exact ⟨t, ht, LocalHolomorphyCoordinate.zv_eq_of_z_eq htc⟩
theorem complexValue_zero (t : Pl K) : t.cv (0 : K) = 0 := PlaceValueArithmetic₂.cv_eq_of_val_eq (PlaceValueArithmetic₂.val_zero t)
theorem exists_global_element_of_charts (hCov : StCov K) (hCG : StCoefG K) (hLin : BasisIndependentOnFibres) (hC : CHaus (Pl K)) (hCL : StCoefL K)
    {d : ℕ} (hd : 0 < d) (bs : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) {Ω : Type} (V : Ω → Set ℂ)
    (a₀ : Ω) (ρ : ℝ) (hV0 : V a₀ = {c | ρ < ‖c‖}) (hVo : ∀ a, IsOpen (V a)) (hcov : ∀ c, ∃ a, c ∈ V a)
    (Φ : Ω → Ω → Pl K → ℂ) (hΦ : ∀ a b t, Φ a b t ^ d = 1) (f : Ω → ℂ → Fin (Module.finrank (RatFunc ℂ) K) → ℂ)
    (R : Finset ℂ) (hfm : ∀ a i, MeromorphicOn (fun c => f a c i) (V a))
    (hfa : ∀ a i, AnalyticOn ℂ (fun c => f a c i) (V a \ R))
    (hrel : ∀ a b (t : Pl K) (c : ℂ), c ∈ V a → c ∈ V b → c ∉ R → t.z = (c : OnePoint ℂ) →
      ∑ i, f a c i * t.cv (bs i) = Φ a b t * ∑ i, f b c i * t.cv (bs i))
    (hfg : ∃ (k : ℕ) (C ρ' : ℝ), ∀ c : ℂ, ρ' ≤ ‖c‖ → ‖f a₀ c‖ ≤ C * ‖c‖ ^ k)
    (hnz : ∃ a c, c ∈ V a ∧ (∀ i, AnalyticAt ℂ (fun c => f a c i) c) ∧ f a c ≠ 0) :
    ∃ (G : K) (S : Finset ℂ), (↑R : Set ℂ) ⊆ ↑S ∧ G ≠ 0 ∧
      (∀ (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → t.val G ≠ OnePoint.infty ∧ t.cv G ≠ 0) ∧
      (∀ (t : Pl K) (c : ℂ) i, c ∉ S → t.z = (c : OnePoint ℂ) → t.val (bs i) ≠ OnePoint.infty) ∧
      (∀ a (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → c ∈ V a → ChartFunctionGrowth.ChartCombination bs f a t ^ d = t.cv G) := by
  classical
  obtain ⟨Rbr, -, hel'⟩ := id hCov
  choose Rb hRb using fun i => (hel' (bs i)).2
  set S₁ : Finset ℂ := R ∪ Finset.univ.biUnion Rb with hS₁
  have hRS : ∀ c, c ∉ S₁ → c ∉ R := fun c h h' => h (Finset.mem_union_left _ h')
  have hRbS : ∀ i c, c ∉ S₁ → c ∉ Rb i := fun i c h h' =>
    h (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩))
  have hrel' : ∀ a b (t : Pl K) (c : ℂ), c ∈ V a → c ∈ V b → c ∉ S₁ → t.z = (c : OnePoint ℂ) →
      ∑ i, f a c i * t.cv (bs i) = Φ a b t * ∑ i, f b c i * t.cv (bs i) :=
    fun a b t c ha hb hc htc => hrel a b t c ha hb (hRS c hc) htc
  have hfa' : ∀ a i, AnalyticOn ℂ (fun c => f a c i) (V a \ S₁) := fun a i =>
    (hfa a i).mono (sdiff_subset_sdiff_right (fun c hc => Finset.mem_union_left _ hc))
  have hhol := ChartFunctionGrowth.holOn_gluedPower (bs := bs) (hcov := hcov) hΦ hrel' hVo (fun a i => (hfa' a i).differentiableOn)
    (fun i => LocalHolomorphyCoordinate.hol_mono (hRb i).1 fun c hc => hRbS i c hc)
  have hmod := ChartModerateGrowth.modOn_gluedPower (hcov := hcov) hΦ hrel' hVo hfm hfa' (fun i => (hRb i).2.1)
  have hgr := ChartFunctionGrowth.gluedPower_polynomial_growth (hcov := hcov) hΦ hrel' hV0 hfg (fun i => (hRb i).2.2)
  obtain ⟨G, R'', hG⟩ := hCG S₁ _ hhol hmod hgr
  have hGF : ∀ a (t : Pl K) (c : ℂ), c ∉ S₁ → c ∉ R'' → t.z = (c : OnePoint ℂ) → c ∈ V a →
      ChartFunctionGrowth.ChartCombination bs f a t ^ d = t.cv G := fun a t c h1 h2 htc hca => by
    rw [← hG t c h2 htc, ChartFunctionGrowth.gluedPower_eq_chartCombination_pow hΦ hrel' h1 htc hca]
  have hG0 : G ≠ 0 := by
    obtain ⟨a, c₀, hc₀, han, hne⟩ := hnz
    obtain ⟨i₀, hi₀⟩ : ∃ i, f a c₀ i ≠ 0 := by
      by_contra h; push_neg at h; exact hne (funext h)
    obtain ⟨O₀, hO₀, hO₀o, hc₀O⟩ := _root_.eventually_nhds_iff.1 ((han i₀).continuousAt.eventually_ne hi₀)
    obtain ⟨Rl, hRl⟩ := hLin K hC hCov hCL bs
    have hW : O₀ ∩ V a ∈ 𝓝 c₀ := (hO₀o.inter (hVo a)).mem_nhds ⟨hc₀O, hc₀⟩
    obtain ⟨c₁, hc₁R, hc₁W⟩ := ((SphereChartLemmas.avoid Rl.finite_toSet c₀).and (nhdsWithin_le_nhds hW)).exists
    obtain ⟨Vn, hVn, E, hE⟩ := hRl c₁ hc₁R
    have hW1 : O₀ ∩ V a ∈ 𝓝 c₁ := (hO₀o.inter (hVo a)).mem_nhds hc₁W
    obtain ⟨c₂, hc₂F, hc₂V, hc₂W⟩ := ((SphereChartLemmas.avoid ((E ∪ S₁ ∪ R'' : Finset ℂ) : Set ℂ).toFinite c₁).and
      (Filter.Eventually.and (nhdsWithin_le_nhds hVn : ∀ᶠ c in 𝓝[≠] c₁, c ∈ Vn)
        (nhdsWithin_le_nhds hW1 : ∀ᶠ c in 𝓝[≠] c₁, c ∈ O₀ ∩ V a))).exists
    simp only [Finset.coe_union, mem_union, not_or, Finset.mem_coe] at hc₂F
    obtain ⟨⟨hc₂E, hc₂S⟩, hc₂R⟩ := hc₂F
    have : ¬ ∀ t : Pl K, t.z = (c₂ : OnePoint ℂ) → ∑ i, f a c₂ i * t.cv (bs i) = 0 := fun h =>
      hO₀ c₂ hc₂W.1 (congrFun (hE c₂ hc₂V hc₂E (f a c₂) h) i₀)
    push_neg at this
    obtain ⟨t, htc, ht⟩ := this
    intro hG0
    have := hGF a t c₂ hc₂S hc₂R htc hc₂W.2
    rw [hG0, complexValue_zero, ChartFunctionGrowth.chartCombination_eq_sum htc] at this
    exact ht ((pow_eq_zero_iff hd.ne').1 this)
  have hP1 := (hel' G).1
  have hP2 := (hel' G⁻¹).1
  have hPb := fun i => (hel' (bs i)).1
  refine ⟨G, S₁ ∪ R'' ∪ (hP1.image LocalHolomorphyCoordinate.zv).toFinset ∪ (hP2.image LocalHolomorphyCoordinate.zv).toFinset ∪
    Finset.univ.biUnion (fun i => ((hPb i).image LocalHolomorphyCoordinate.zv).toFinset), ?_, hG0, ?_, ?_, ?_⟩
  · intro c h; simp [hS₁, Finset.mem_coe.1 h]
  · intro t c hc htc
    simp only [Finset.mem_union, not_or] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    have hv : t.val G ≠ OnePoint.infty := fun hv => h3 (mem_toFinset_image_coord hP1 hv htc)
    refine ⟨hv, fun h0 => h4 (mem_toFinset_image_coord hP2 ?_ htc)⟩
    have h00 : t.val G = ((0 : ℂ) : OnePoint ℂ) := by rw [PlaceValueArithmetic₂.val_of_ne hv, h0]
    show t.val G⁻¹ = OnePoint.infty
    rw [PlaceValueArithmetic₂.val_inv t hG0, h00]; simp [sphereInv]
  · intro t c i hc htc hv
    simp only [Finset.mem_union, not_or] at hc
    exact hc.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, mem_toFinset_image_coord (hPb i) hv htc⟩)
  · intro a t c hc htc hca
    simp only [Finset.mem_union, not_or] at hc
    exact hGF a t c hc.1.1.1.1 hc.1.1.1.2 htc hca
end PlaceValueLemmas
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace PlacesOverChartSet
theorem chartPreimage_mono {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] {Ω : Type} {a₀ a : Ω} {W W' : Set ℂ}
    (h : W ⊆ W') : (SphereChartCover.PlacesOverChart a₀ a W : Set (Pl K)) ⊆ SphereChartCover.PlacesOverChart a₀ a W' := by
  rintro t (⟨c, hc, htc⟩ | h2)
  · exact Or.inl ⟨c, h hc, htc⟩
  · exact Or.inr h2
theorem mem_of_mem_chartPreimage {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] {Ω : Type} {a₀ a : Ω} {W : Set ℂ}
    {t : Pl K} {c : ℂ} (ht : t ∈ (SphereChartCover.PlacesOverChart a₀ a W : Set (Pl K))) (htc : t.z = (c : OnePoint ℂ)) : c ∈ W := by
  rcases ht with ⟨c', hc', htc'⟩ | ⟨_, h2⟩
  · rw [htc] at htc'; rwa [OnePoint.coe_injective htc']
  · rw [htc] at h2; exact absurd h2 (OnePoint.coe_ne_infty c)
end PlacesOverChartSet
theorem phCore (hTriv : CocycleTrivialNearFibres) (hNA : MeromorphicFiniteSingularities) (hLF : LaurentTruncationFinite) (hLI : LaurentTruncationInfinity) (hLin : BasisIndependentOnFibres) : RiemannExistenceKummerData := by
  intro K _ _ _ _ _ hRE hCov hCL hCG hOZ hC d hd ι _ U z hz
  obtain ⟨Ω, hΩ, a₀, V, V', ρ, ρ₁, e, hρ, hV0, hV'0, hVo, hV'o, hcl, hbd, hcov, hel, hez⟩ :=
    SphereChartCover.charts hTriv hC hOZ.2 U z hz
  set bs := Module.finBasis (RatFunc ℂ) K
  have hVV : ∀ a, V a ⊆ V' a := fun a => subset_closure.trans (hcl a)
  obtain ⟨f, R, hfm, hfa, hrel, hfg, hnz⟩ :=
    RiemannExistenceSections.sec hRE hCov hCL hLin hNA hC hd hz a₀ V V' ρ ρ₁ e hρ hV0 hV'0 hVo hV'o hcl hbd hcov hel hez bs
  have hΦ : ∀ a b t, RootOfUnityTransitionFunction.Phi U hz.2.1 e a b t ^ d = 1 := RootOfUnityTransitionFunction.phi_pow hz.2.1 hd
  obtain ⟨G, S, hRS, hG0, hGS, hbS, hFG⟩ :=
    PlaceValueLemmas.exists_global_element_of_charts hCov hCG hLin hC hCL hd bs V a₀ ρ hV0 hVo hcov _ hΦ f R hfm hfa hrel hfg hnz
  obtain ⟨-, -, hel'⟩ := id hCov
  have hV0' : V a₀ = {c | 2 * ρ / 2 < ‖c‖} := by rw [hV0]; ext c; simp
  refine ⟨Ω, hΩ, fun a => SphereChartCover.PlacesOverChart a₀ a (V a), e, fun a => ChartFunctionGrowth.ChartCombination bs f a, G, S,
    fun a => SphereChartLemmas.isOpen_chartPreimage hV0' (hVo a), fun t => ?_, fun a i => PlaceValueArithmetic₂.lcOn_mono (hel a i)
      (inter_subset_inter_left _ (PlacesOverChartSet.chartPreimage_mono (hVV a))),
    fun a i j t ha hi hj => hez a i j t (PlacesOverChartSet.chartPreimage_mono (hVV a) ha) hi hj, hG0, hGS,
    fun a t c hc htc ha => hFG a t c hc htc (PlacesOverChartSet.mem_of_mem_chartPreimage ha htc), fun a b i t c hc htc ha hb hi => ?_,
    fun a t₀ ha δ hδ => ?_⟩
  ·
    induction h : t.z using OnePoint.rec with
    | infty => exact ⟨a₀, Or.inr ⟨rfl, h⟩⟩
    | coe c => obtain ⟨a, hca⟩ := hcov c; exact ⟨a, Or.inl ⟨c, hca, h⟩⟩
  ·
    have hcR : c ∉ R := fun h' => hc (hRS h')
    show ChartFunctionGrowth.ChartCombination bs f a t = _ * ChartFunctionGrowth.ChartCombination bs f b t
    rw [ChartFunctionGrowth.chartCombination_eq_sum htc, ChartFunctionGrowth.chartCombination_eq_sum htc, hrel a b t c (PlacesOverChartSet.mem_of_mem_chartPreimage ha htc) (PlacesOverChartSet.mem_of_mem_chartPreimage hb htc) hcR htc,
      RootOfUnityTransitionFunction.phi_eq hz.2.1 hez (PlacesOverChartSet.chartPreimage_mono (hVV a) ha) (PlacesOverChartSet.chartPreimage_mono (hVV b) hb) hi]
  ·
    show ∃ A : K, ∀ᶠ t in 𝓝 t₀, ∀ c : ℂ, c ∉ S → t.z = (c : OnePoint ℂ) →
      ‖ChartFunctionGrowth.ChartCombination bs f a t - t.cv A‖ ^ d ≤ δ * ‖t.cv G‖
    choose Rb hRb using fun i => (hel' (bs i)).2
    obtain ⟨RG, -, hGm, hGg⟩ := (hel' G⁻¹).2
    induction h : t₀.z using OnePoint.rec with
    | infty =>
      have ha0 : a = a₀ := by
        rcases ha with ⟨c, _, hc⟩ | ⟨h1, _⟩
        · rw [h] at hc; exact absurd hc.symm (OnePoint.coe_ne_infty c)
        · exact h1
      subst ha0
      have hR0 : 0 ≤ ∑ r ∈ R, ‖r‖ := Finset.sum_nonneg fun r _ => norm_nonneg r
      refine KummerTruncationInfinity.trunc_inf bs hLI hd hG0 hGS hbS (fun i => (hRb i).2.2) hGg (f a) (ρ + ∑ r ∈ R, ‖r‖)
        (fun c hc i => ?_) hfg h hδ
      have hcV : c ∈ V a := by rw [hV0]; show ρ < ‖c‖; linarith
      have hcR : c ∉ R := fun h' => by
        have := Finset.single_le_sum (f := fun r => ‖r‖) (fun r _ => norm_nonneg r) h'
        linarith
      exact (hfa a i).analyticAt (((hVo a).sdiff R.finite_toSet.isClosed).mem_nhds ⟨hcV, hcR⟩)
    | coe c₀ =>
      have hc₀V : c₀ ∈ V a := PlacesOverChartSet.mem_of_mem_chartPreimage ha h
      by_cases hS : c₀ ∈ S
      · exact KummerTruncationFinite.trunc_fin bs hLF hd hG0 hGS hbS (fun i => (hRb i).2.1) hGm (f a) h hS
          (fun i => hfm a i c₀ hc₀V) hδ
      · have hcR : c₀ ∉ R := fun h' => hS (hRS h')
        exact KummerTruncationEstimate.trunc_good bs hd hGS hbS (f a) h hS (fun i => ((hfa a i).analyticAt
          (((hVo a).sdiff R.finite_toSet.isClosed).mem_nhds ⟨hc₀V, hcR⟩)).continuousAt) hδ
end UniformisedCohomology
end
end
