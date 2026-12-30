import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.ColumnMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem prod_tendsto {α β : Type} {K : α → ℂ_[p]} {CK : ℝ} (hCK : 0 ≤ CK)
    (hK : ∀ a, ‖K a‖ ≤ CK) {c : β → ℂ_[p]} (hc : Tendsto c cofinite (𝓝 0))
    {G : β → α → ℂ_[p]} {CG : ℝ} (hCG : 0 ≤ CG) (hG : ∀ b a, ‖G b a‖ ≤ CG)
    (hGc : ∀ b, Tendsto (G b) cofinite (𝓝 0)) :
    Tendsto (fun x : α × β => K x.1 * (c x.2 * G x.2 x.1)) cofinite (𝓝 0) := by
  obtain ⟨Cc, hCc0, hCc⟩ := c0_bdd (p := p) (v := c) hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hA : 0 < CK + 1 := by linarith
  have hB : 0 < CG + 1 := by linarith
  have hC : 0 < Cc + 1 := by linarith
  have hFb : {b | ¬ ‖c b‖ < ε / ((CK + 1) * (CG + 1))}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 hc _ (by positivity))
  have hFa : ∀ b, {a | ¬ ‖G b a‖ < ε / ((CK + 1) * (Cc + 1))}.Finite := fun b => by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (hGc b) _ (by positivity))
  rw [eventually_cofinite]
  refine (hFb.biUnion fun b _ => (hFa b).prod (Set.finite_singleton b)).subset ?_
  rintro ⟨a, b⟩ hab
  have hab' : ε ≤ ‖K a * (c b * G b a)‖ := by simpa using hab
  by_contra hcon
  have hn : ‖K a * (c b * G b a)‖ = ‖K a‖ * (‖c b‖ * ‖G b a‖) := by rw [norm_mul, norm_mul]
  by_cases hb : ‖c b‖ < ε / ((CK + 1) * (CG + 1))
  · have : ‖K a * (c b * G b a)‖ < ε := by
      rw [hn]
      calc ‖K a‖ * (‖c b‖ * ‖G b a‖) ≤ (CK + 1) * (‖c b‖ * (CG + 1)) := by
            gcongr
            · linarith [hK a]
            · linarith [hG b a]
        _ < (CK + 1) * (ε / ((CK + 1) * (CG + 1)) * (CG + 1)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hb hB) hA
        _ = ε := by field_simp
    linarith
  · by_cases ha : ‖G b a‖ < ε / ((CK + 1) * (Cc + 1))
    · have : ‖K a * (c b * G b a)‖ < ε := by
        rw [hn]
        calc ‖K a‖ * (‖c b‖ * ‖G b a‖) ≤ (CK + 1) * ((Cc + 1) * ‖G b a‖) := by
              gcongr
              · linarith [hK a]
              · linarith [hCc b]
          _ < (CK + 1) * ((Cc + 1) * (ε / ((CK + 1) * (Cc + 1)))) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ha hC) hA
          _ = ε := by field_simp
      linarith
    · exact hcon (Set.mem_biUnion (x := b) hb (Set.mk_mem_prod ha (Set.mem_singleton b)))

theorem tsum_comm_of_tendsto_cofinite_zero {α β : Type} (f : α → β → ℂ_[p])
    (h : Tendsto (fun x : α × β => f x.1 x.2) cofinite (𝓝 0)) :
    ∑' b, ∑' a, f a b = ∑' a, ∑' b, f a b :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (f := Function.uncurry f) h).tsum_comm

theorem tendsto_tsum_cofinite_zero {α β : Type} (F : α → β → ℂ_[p])
    (h : Tendsto (fun x : α × β => F x.1 x.2) cofinite (𝓝 0)) :
    Tendsto (fun a => ∑' b, F a b) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hS : {x : α × β | ¬ ‖F x.1 x.2‖ < ε / 2}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 h _ (half_pos hε))
  rw [eventually_cofinite]
  refine (hS.image Prod.fst).subset ?_
  intro a ha
  have ha' : ε ≤ ‖∑' b, F a b‖ := by simpa using ha
  by_contra hcon
  have hall : ∀ b, ‖F a b‖ ≤ ε / 2 := by
    intro b
    by_contra hb
    exact hcon ⟨(a, b), show ¬ ‖F a b‖ < ε / 2 from fun h => hb h.le, rfl⟩
  have := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le hall
  linarith [half_lt_self hε]

theorem baseGaloisGroup_smul_tsum {ι : Type} (σ : baseGaloisGroup p) {f : ι → ℂ_[p]} (hf : Summable f) :
    σ • ∑' k, f k = ∑' k, σ • f k := by
  have hc : Continuous (MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] σ) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by
      rw [one_mul]; exact (norm_baseGaloisGroup_smul p σ x).le)
  exact (hf.hasSum.map (MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] σ) hc).tsum_eq.symm

theorem smul_tendsto {ι : Type} (σ : baseGaloisGroup p) {c : ι → ℂ_[p]}
    (hc : Tendsto c cofinite (𝓝 0)) : Tendsto (fun j => σ • c j) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hc ⊢
  simpa only [norm_baseGaloisGroup_smul] using hc

theorem summable_mul_of_tendsto_zero_of_bounded {ι : Type} {c : ι → ℂ_[p]} (hc : Tendsto c cofinite (𝓝 0))
    {w : ι → ℂ_[p]} {C : ℝ} (hw : ∀ j, ‖w j‖ ≤ C) : Summable (fun j => c j * w j) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero] at hc ⊢
  have := hc.mul_const C
  rw [zero_mul] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) this
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _)

theorem rho_def {I : Type} (V : baseGaloisGroup p → I → I → ℂ_[p]) (σ : baseGaloisGroup p)
    (v : I → ℂ_[p]) (i : I) : semilinearMatrixAction p V σ v i = ∑' k, V σ i k * σ • v k := rfl

theorem semilinearMatrixAction_tsum_mul {I J : Type} {H : Subgroup (baseGaloisGroup p)} {V : baseGaloisGroup p → I → I → ℂ_[p]}
    (hV : isIntegralContinuousCocycle p H V) {σ : baseGaloisGroup p} (hσ : σ ∈ H) {g : J → I → ℂ_[p]}
    (hg1 : ∀ j i, ‖g j i‖ ≤ 1) (hgc : ∀ j, Tendsto (g j) cofinite (𝓝 0)) {c : J → ℂ_[p]}
    (hc : Tendsto c cofinite (𝓝 0)) :
    semilinearMatrixAction p V σ (fun i => ∑' j, c j * g j i) =
      fun i => ∑' j, σ • c j * semilinearMatrixAction p V σ (g j) i := by
  funext i
  rw [rho_def]
  have hsum : ∀ k, Summable (fun j => c j * g j k) := fun k =>
    summable_mul_of_tendsto_zero_of_bounded hc (fun j => hg1 j k)
  have h1 : ∀ k, V σ i k * σ • (∑' j, c j * g j k) =
      ∑' j, V σ i k * (σ • c j * σ • g j k) := by
    intro k
    rw [baseGaloisGroup_smul_tsum σ (hsum k), ← tsum_mul_left]
    refine tsum_congr (fun j => ?_)
    rw [baseGaloisGroup_smul_mul]
  rw [tsum_congr h1]
  have ht : Tendsto (fun x : I × J => V σ i x.1 * (σ • c x.2 * σ • g x.2 x.1)) cofinite (𝓝 0) :=
    prod_tendsto (K := fun k => V σ i k) (c := fun j => σ • c j)
      (G := fun j k => σ • g j k) zero_le_one (fun k => (hV.1 σ hσ).2 i k)
      (smul_tendsto σ hc) zero_le_one (fun j k => by rw [norm_baseGaloisGroup_smul]; exact hg1 j k)
      (fun j => smul_tendsto σ (hgc j))
  rw [← tsum_comm_of_tendsto_cofinite_zero (fun k j => V σ i k * (σ • c j * σ • g j k)) ht]
  refine tsum_congr (fun j => ?_)
  rw [rho_def, ← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  ring

theorem tsum_mul_tsum_mul_eq_tsum_tsum_mul {I J : Type} {g : J → I → ℂ_[p]} (hg1 : ∀ j i, ‖g j i‖ ≤ 1)
    {D : J → J → ℂ_[p]} (hD : isNullColMatrix D) {c : J → ℂ_[p]} (hc : Tendsto c cofinite (𝓝 0))
    (i : I) :
    ∑' j', c j' * ∑' j'', D j'' j' * g j'' i = ∑' j'', (∑' j', D j'' j' * c j') * g j'' i := by
  obtain ⟨CD, hCD0, hCD⟩ := isNullColMatrix_exists_bound hD
  have hsum : ∀ j', Summable (fun j'' => D j'' j' * g j'' i) := fun j' => by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    have h := isNullColMatrix_tendsto_column hD j'
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j'' => ?_) h
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg1 j'' i)
  have h1 : ∀ j', c j' * ∑' j'', D j'' j' * g j'' i = ∑' j'', g j'' i * (c j' * D j'' j') := by
    intro j'
    rw [← tsum_mul_left]
    exact tsum_congr (fun j'' => by ring)
  rw [tsum_congr h1]
  have ht : Tendsto (fun x : J × J => g x.1 i * (c x.2 * D x.1 x.2)) cofinite (𝓝 0) :=
    prod_tendsto (K := fun j'' => g j'' i) (c := c) (G := fun j' j'' => D j'' j')
      zero_le_one (fun j'' => hg1 j'' i) hc hCD0
      (fun j' j'' => hCD j'' j') (fun j' => isNullColMatrix_tendsto_column hD j')
  have ht' : Tendsto (fun x : J × J => g x.2 i * (c x.1 * D x.2 x.1)) cofinite (𝓝 0) := by
    have h2 := ht.comp (Equiv.prodComm J J).injective.tendsto_cofinite
    refine h2.congr (fun x => ?_)
    rfl
  rw [← tsum_comm_of_tendsto_cofinite_zero (fun j' j'' => g j'' i * (c j' * D j'' j')) ht']
  refine tsum_congr (fun j'' => ?_)
  rw [← tsum_mul_right]
  exact tsum_congr (fun j' => by ring)

theorem semilinearMatrixAction_mul {I : Type} [Nonempty I] {H : Subgroup (baseGaloisGroup p)}
    {V : baseGaloisGroup p → I → I → ℂ_[p]} (hV : isIntegralContinuousCocycle p H V) {σ τ : baseGaloisGroup p} (hσ : σ ∈ H)
    (hτ : τ ∈ H) {v : I → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    semilinearMatrixAction p V (σ * τ) v = semilinearMatrixAction p V σ (semilinearMatrixAction p V τ v) := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  let mv : nullColMatrix ℂ_[p] I := ⟨equalColumnsMatrix₂ v, isMat_col hv⟩
  have hrho : ∀ ρ ∈ H, ∀ (w : I → ℂ_[p]) (hw : tendstoZeroCofinite p w),
      (cocycleRingElem H V hV ρ * entrywiseGaloisRingHom ρ ⟨equalColumnsMatrix₂ w, isMat_col hw⟩).1 =
        equalColumnsMatrix₂ (semilinearMatrixAction p V ρ w) := by
    intro ρ hρ w hw
    rw [nullColMatrix_val_mul, cocycleRingElem_val hV hρ]
    rfl
  set mτ := cocycleRingElem H V hV τ * entrywiseGaloisRingHom τ mv with hmτ
  have hτc : tendstoZeroCofinite p (semilinearMatrixAction p V τ v) := by
    have h := mτ.2.2 i0
    have e : (fun i => mτ.1 i i0) = semilinearMatrixAction p V τ v := by
      funext i; rw [hmτ, hrho τ hτ v hv]; rfl
    rw [← e]; exact h
  have hmτ' : mτ = ⟨equalColumnsMatrix₂ (semilinearMatrixAction p V τ v), isMat_col hτc⟩ :=
    Subtype.ext (by rw [hmτ, hrho τ hτ v hv])
  have key : cocycleRingElem H V hV (σ * τ) * entrywiseGaloisRingHom (σ * τ) mv =
      cocycleRingElem H V hV σ * entrywiseGaloisRingHom σ mτ := by
    rw [cocycleRingElem_mul hV hσ hτ, hmτ, map_mul, entrywiseGaloisRingHom_mul, mul_assoc]
  funext i
  have h1 := congrFun (congrFun (congrArg Subtype.val key) i) i0
  rw [hrho _ (mul_mem hσ hτ) v hv, hmτ', hrho σ hσ _ hτc] at h1
  exact h1

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
