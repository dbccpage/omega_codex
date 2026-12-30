import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.SymmetricSquare
open NumberField Matrix Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory
theorem cyclicBaseChange_existence_descent_of_parts (a : CuspidalBaseChangeExists) (d : InvariantCuspidalDescent) (e : CyclicAutomorphicInductionExists) : CyclicBaseChangeExistenceDescent := fun k k' _ _ n s σ η C h =>
  ⟨a k k' n s σ η C h, d k k' n s σ η C h, e k k' n s σ η C h⟩
namespace MeromorphicIdentityTheorem
def far : Filter ℂ := comap Complex.re atTop
theorem far_iff {p : ℂ → Prop} : (∀ᶠ s in far, p s) ↔ ∃ x : ℝ, ∀ s : ℂ, x < s.re → p s := by
  rw [far, eventually_comap, eventually_atTop]
  exact ⟨fun ⟨x, h⟩ => ⟨x, fun s hs => h _ hs.le s rfl⟩, fun ⟨x, h⟩ => ⟨x + 1, fun b hb s e => h s (by linarith)⟩⟩
theorem far_gt (x : ℝ) : ∀ᶠ s in far, x < s.re := far_iff.2 ⟨x, fun _ h => h⟩
theorem idm {U : Set ℂ} (hU : Uᶜ.Finite) {A B : ℂ → ℂ} (a : MeromorphicOn A U) (b : MeromorphicOn B U)
    (h : ∀ᶠ s in far, A s = B s) {z} (hz : z ∈ U) : A =ᶠ[𝓝[≠] z] B := by
  obtain ⟨x, h⟩ := far_iff.1 h
  obtain ⟨y, y1, y2⟩ : ∃ y ∈ U, x < y.re := by
    by_contra! c
    refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((x + 1 + n : ℝ) : ℂ)) (s := Uᶜ)
      (fun n m e => by simpa using e) fun n hn => ?_) hU
    have := c _ hn
    simp only [Complex.ofReal_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have cn : IsPreconnected U := by
    simpa using (hU.countable.isConnected_compl_of_one_lt_rank (E := ℂ) (by simp)).isPreconnected
  rw [eventuallyEq_iff_sub, EventuallyEq]
  simp only [Pi.zero_apply]
  rw [← meromorphicOrderAt_eq_top_iff]
  by_contra c
  exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (fun z hz => (a z hz).sub (b z hz)) cn hz y1 c
    (meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin_of_mem_nhds (mem_of_superset
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds y2) fun z hz => sub_eq_zero.2 (h z hz))))
theorem eq_at {A B : ℂ → ℂ} {z} (a : ContinuousAt A z) (b : ContinuousAt B z) (h : A =ᶠ[𝓝[≠] z] B) : A z = B z :=
  tendsto_nhds_unique ((a.tendsto.mono_left nhdsWithin_le_nhds).congr' h) (b.tendsto.mono_left nhdsWithin_le_nhds)
theorem eventuallyEq_nhdsNE_of_meromorphicOn {U : Set ℂ} (hU : Uᶜ.Finite) {A B : ℂ → ℂ} (a : DifferentiableOn ℂ A U) (b : MeromorphicOn B Set.univ)
    (h : ∀ᶠ s in far, A s = B s) (z) : A =ᶠ[𝓝[≠] z] B := by
  have o : IsOpen U := by simpa using hU.isClosed.isOpen_compl
  have an := a.analyticOnNhd o
  have : ∀ᶠ y in 𝓝[≠] z, y ∈ U := by
    have := (hU.subset (Set.sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds (x := z) (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with y h1 h2
    by_contra c
    exact h1 ⟨c, h2⟩
  filter_upwards [this, (b z trivial).eventually_analyticAt] with y h1 h2
  exact eq_at (an y h1).continuousAt h2.continuousAt (idm hU an.meromorphicOn (fun z _ => b z trivial) h h1)
theorem far_ne (c : ℂ) {q : ℝ} (q2 : 2 ≤ q) : ∀ᶠ s in far, 1 - c * (q : ℂ) ^ (-s) ≠ 0 := by
  have : Tendsto (fun s : ℂ => ‖c * (q : ℂ) ^ (-s)‖) far (𝓝 (‖c‖ * 0)) := by
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < q), Complex.neg_re]
    exact ((tendsto_rpow_atBot_of_base_gt_one _ (by linarith)).comp
      (tendsto_neg_atTop_atBot.comp tendsto_comap)).const_mul _
  filter_upwards [this.eventually (gt_mem_nhds (by simp : ‖c‖ * 0 < 1))] with s hs e
  rw [← sub_eq_zero.1 e] at hs
  simp at hs
variable {K : TotallyRealSubfield} {n : ℕ}
theorem symAt_congr {S S' : Finset (SymmetricPowerDeduction.Pl K)} (h : ∀ v, Sum.inl v ∈ S ↔ Sum.inl v ∈ S') {α : TotallyRealFieldFinitePlace K → Fin n → ℂ} {s a}
    (H : SymAt S α s a) : SymAt S' α s a :=
  (Equiv.subtypeEquivRight fun v => not_congr (h v)).hasProd_iff.1 H
end MeromorphicIdentityTheorem
open MeromorphicIdentityTheorem
theorem symExtSquareNonvanishing_of_partial (H : PartialSymExtSquareNonvanishing) : SymExtSquareNonvanishing := fun K n π S α L x hn u hα m c => by
  have e : ∀ v, Sum.inl v ∈ S ↔ Sum.inl v ∈ S ∪ Finset.univ.image Sum.inr := by simp
  exact H K n π (S ∪ Finset.univ.image Sum.inr) α L x hn u (by simp) (fun v hv => hα v (mt (e v).1 hv)) m
    fun s hs => symAt_congr e (c s hs)
theorem symmetricSquareHolomorphy_of_someSet (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (B : T.LocalComponentsAdmissible) (H : SymSquareHolomorphySomeSet) (M : PartialSymSquareMeromorphic) : SymmetricSquareHolomorphy := by
  intro K r π ω u hr hc hω hu
  obtain ⟨S0, s1, s2, H⟩ := H K r π ω u hr hc hω hu
  filter_upwards [eventually_ge_atTop S0] with S hS α hα
  have : ∀ v, ∃ β, (Sum.inl v ∉ S0 → HeckeM (π.loc v) β) ∧ (Sum.inl v ∉ S → β = α v) := fun v => by
    by_cases h : Sum.inl v ∈ S
    · by_cases h0 : Sum.inl v ∈ S0
      · exact ⟨0, fun c => absurd h0 c, fun c => absurd h c⟩
      · obtain ⟨z, h1, -⟩ := Lt.hecke_ex W P (x := pt K v) (B _ _ π v).1.1 (s2 v h0)
        exact ⟨_, fun _ => h1, fun c => absurd h c⟩
    · exact ⟨_, fun _ => hα v h, fun _ => rfl⟩
  choose β b1 b2 using this
  obtain ⟨N, F, x, dF, hF⟩ := H β b1
  obtain ⟨L, y, mL, hL⟩ := M K r π S α hr hc (fun w => hS (s1 w)) hα
  let T : Finset (Out S0) := (S.preimage Sum.inl Sum.inl_injective.injOn).subtype _
  have hT : ∀ v : Out S0, v ∈ T ↔ Sum.inl v.1 ∈ S := by simp [T]
  let E : Out S0 → ℂ → ℂ := fun v s => SymplecticTransfer.iSym (β v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s))
  let G : ℂ → ℂ := fun s => ∏ w, (Complex.Gammaℝ (r * s - r + 1 + u w * Complex.I))⁻¹ ^ N w
  have dG : Differentiable ℂ G := .fun_finsetProd fun w _ =>
    (Complex.differentiable_Gammaℝ_inv.comp (by fun_prop)).fun_pow _
  have q2 : ∀ v : TotallyRealFieldFinitePlace K, 2 ≤ SymplecticTransfer.qv v := fun v => by have := two_le_qv₂ v; simp only [SymplecticTransfer.qv]; exact_mod_cast this
  have dE : ∀ v, Differentiable ℂ (E v) := fun v => by
    have : NeZero (SymplecticTransfer.qv v.1 : ℂ) := ⟨by have := q2 v.1; exact_mod_cast (by linarith)⟩
    simp only [E, SymplecticTransfer.iSym]
    fun_prop
  have E0 : ∀ᶠ s in far, ∀ v ∈ T, E v s ≠ 0 := (eventually_all_finset _).2 fun v _ => by
    simp only [E, SymplecticTransfer.iSym, Finset.prod_ne_zero_iff, eventually_all_finset]
    exact fun i _ j _ => far_ne _ (q2 _)
  have key : ∀ᶠ s in far, SymAt S α s (L s) ∧ F s * ∏ v ∈ T, E v s = L s * G s := by
    filter_upwards [E0, far_gt x, far_gt y] with s e0 h1 h2
    obtain ⟨a, a1, a2⟩ := hF s h1
    refine ⟨hL s h2, ?_⟩
    let e : {v : Out S0 // v ∉ T} ≃ Out S :=
      ⟨fun v => ⟨v.1.1, mt (hT _).2 v.2⟩, fun v => ⟨⟨v.1, fun c => v.2 (hS c)⟩, mt (hT _).1 v.2⟩, fun _ => rfl, fun _ => rfl⟩
    have c : HasProd ((fun v => (E v s)⁻¹) ∘ (Subtype.val : ↑(↑T : Set (Out S0))ᶜ → _)) (L s) := by
      refine (e.hasProd_iff.2 (hL s h2)).congr_fun fun v => ?_
      exact congrArg (fun b => (SymplecticTransfer.iSym b _)⁻¹) (b2 _ (mt (hT _).2 v.2))
    rw [a2, a1.unique ((T.hasProd _).mul_compl c), Finset.prod_inv_distrib]
    have := Finset.prod_ne_zero_iff.2 e0
    change (∏ v ∈ T, E v s)⁻¹ * L s * G s * _ = _
    field_simp
  have dF' : DifferentiableOn ℂ (fun s => F s * ∏ v ∈ T, E v s) {0, 1}ᶜ :=
    dF.mul (Differentiable.fun_finsetProd fun v _ => dE v).differentiableOn
  have mG : MeromorphicOn (fun s => L s * G s) Set.univ := fun z _ => (mL z trivial).mul (dG.analyticAt z).meromorphicAt
  obtain ⟨x', hx⟩ := far_iff.1 key
  exact ⟨N, _, x', fun z _ => (mG z trivial).congr (eventuallyEq_nhdsNE_of_meromorphicOn (by simp) dF' mG (key.mono fun _ h => h.2) z).symm, dF',
    fun s hs => ⟨_, hx s hs⟩⟩
end AutomorphicRepresentationsGL
