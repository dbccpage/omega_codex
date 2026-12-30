import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Towers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology Asymptotics

variable {C B B' ι : Type} {P : ProfiniteGrp.{0}} [NormedField C] [NormedCommRing B] [NormedAlgebra C B]
  [MulSemiringAction P B] {l : Filter ι} {M : ι → OpenNormalSubgroup P} {ρ : ι → ℝ}

variable (l M) in
def along : Filter (ι × P) := comap Prod.fst l ⊓ 𝓟 {x | x.2 ∈ M x.1}

theorem eventually_along {Q : ι × P → Prop} : (∀ᶠ x in along l M, Q x) ↔ ∀ᶠ i in l, ∀ γ ∈ M i, Q (i, γ) := by
  simp only [along, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun i => by aesop)

omit [MulSemiringAction P B] in
theorem isLittleO_along (hρ : ∀ i, 0 < ρ i) {f : ι × P → B} :
    f =o[along l M] (ρ ·.1) ↔ ∀ δ > 0, ∀ᶠ i in l, ∀ γ ∈ M i, ‖f (i, γ)‖ ≤ δ * ρ i := by
  simp only [isLittleO_iff, eventually_along, Real.norm_of_nonneg (hρ _).le]

variable (l M ρ) in
def HasLimitRatio (U : Subalgebra C B) (α : P → C) (β : ι → P → C) (w : B) : Prop :=
  ∃ u : ι → B, (∀ i, u i ∈ U) ∧
    (fun x => x.2 • u x.1 - u x.1 - (β x.1 x.2 • 1 - α x.2 • w)) =o[along l M] (ρ ·.1)

namespace HasLimitRatio
variable {U : Subalgebra C B} {α : P → C} {β β' : ι → P → C} {w w' : B}

theorem zero : HasLimitRatio l M ρ U α 0 0 := ⟨0, fun _ => U.zero_mem, by simp⟩

theorem add (h : HasLimitRatio l M ρ U α β w) (h' : HasLimitRatio l M ρ U α β' w') :
    HasLimitRatio l M ρ U α (β + β') (w + w') := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  refine ⟨u + v, fun i => U.add_mem (hu i) (hv i), (h.add h').congr_left fun x => ?_⟩
  simp only [Pi.add_apply, smul_add, add_smul]
  ring

theorem const {N : OpenNormalSubgroup P} {β : P → C} (hM : ∀ᶠ i in l, M i ≤ N)
    (h : IsCoboundary N.toSubgroup U fun γ => β γ • 1 - α γ • w) : HasLimitRatio l M ρ U α (fun _ => β) w := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨fun _ => u, fun _ => hu, EventuallyEq.trans_isLittleO
    (eventually_along.2 (hM.mono fun i hi γ hγ => sub_eq_zero.2 (h γ (hi hγ)))) (isLittleO_zero _ _)⟩

variable [SMulCommClass P C B]

theorem smul (h : HasLimitRatio l M ρ U α β w) (c : C) : HasLimitRatio l M ρ U α (c • β) (c • w) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨c • u, fun i => U.smul_mem (hu i) c, (h.const_smul_left c).congr_left fun x => ?_⟩
  simp only [Pi.smul_apply, smul_comm _ c, smul_sub, smul_assoc]

theorem conj [IsIsometricSMul P B] (h : HasLimitRatio l M ρ U α β w) (hα : IsCharacter ⊤ α) (g : P)
    (hU : ∀ x ∈ U, g • x ∈ U) : HasLimitRatio l M ρ U α (fun i γ => β i (g⁻¹ * γ * g)) (g • w) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨g • u, fun i => hU _ (hu i), isLittleO_iff.2 fun δ hδ => eventually_along.2 ?_⟩
  filter_upwards [eventually_along.1 (h.def hδ)] with i hi γ hγ
  have := hi _ ((M i).isNormal'.conj_mem' γ hγ g)
  rw [← norm_conj g] at this
  simpa [mul_smul, smul_sub, smul_comm g (_ : C), hα.map_conj] using this

end HasLimitRatio

namespace Tower
variable [SMulCommClass P C B] [IsIsometricSMul P B] [IsUltrametricDist B] [NormOneClass B] (T : Tower C P B)
  (hP : ∀ M : OpenNormalSubgroup P, ∃ (n : ℕ) (e : Fin n → P) (β : Fin n → P → C), IsDualBasis M.toSubgroup e β)
include hP

theorem exists_hasLimitRatio (hM : Tendsto M l atBot) (hρ : ∀ i, 0 < ρ i)
    (hα : ∀ i, ∀ γ ∈ M i, ‖T.α₀ γ‖ ≤ ρ i ∧ ‖T.α₁ γ‖ ≤ ρ i) {w : B} (hU : w ∈ T.U) (hV : ↑T.t⁻¹ * w ∈ T.V) :
    ∃ β, (∀ i, IsCharacter (M i).toSubgroup (β i)) ∧ HasLimitRatio l M ρ T.U T.α₀ β w ∧
      HasLimitRatio l M ρ T.V T.α₁ β (↑T.t⁻¹ * w) := by
  obtain ⟨K, -, ax⟩ := T.ax
  obtain ⟨K', -, conn⟩ := T.connected
  obtain ⟨z, -, hz⟩ := T.hasRatio.3
  choose y hy near using fun i => ax (M i).toSubgroup z ((1 + ‖(T.t : B)‖) * ρ i)
    (by have := hρ i; positivity) fun γ hγ => by
      grw [hz γ trivial, norm_sub_le, norm_smul, norm_smul, (hα i γ hγ).1, (hα i γ hγ).2, norm_one]
      linarith
  have hw (δ) (hδ : 0 < δ) : ∀ᶠ i in l, ∀ γ ∈ M i, ‖γ • w - w‖ ≤ δ := by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      ((Metric.isOpen_ball (x := w) (ε := δ)).preimage (T.continuous_smul w)) (by simpa)
    exact (hM.eventually_le_atBot N).mono fun i hi γ hγ => (mem_ball_iff_norm.1 (hN (hi hγ))).le
  choose u hu hv using fun i => T.split (↑T.t⁻¹ * w * (z - y i))
  let v i := u i - ↑T.t⁻¹ * w * (z - y i)
  let f (x : ι × P) := x.2 • u x.1 - u x.1 + T.α₀ x.2 • w
  let f' (x : ι × P) := x.2 • v x.1 - v x.1 + T.α₁ x.2 • (↑T.t⁻¹ * w)
  have agree : (fun x => f x - f' x) =o[along l M] (ρ ·.1) := by
    have h₁ : (fun x : ι × P => x.2 • w - w) =o[along l M] fun _ => (1 : ℝ) :=
      isLittleO_iff.2 fun δ hδ => eventually_along.2 (by simpa using hw δ hδ)
    have h₂ : (fun x : ι × P => x.2 • (z - y x.1)) =O[along l M] (ρ ·.1) :=
      .of_bound (K * (1 + ‖(T.t : B)‖)) (.of_forall fun x => by
        simpa [abs_of_pos (hρ _), mul_assoc] using near x.1)
    refine ((h₁.mul_isBigO h₂).const_mul_left ↑T.t⁻¹).congr' (eventually_along.2 (.of_forall fun i γ hγ => ?_))
      (by simp)
    have := hz γ trivial
    simp only [f, f', v, smul_sub, smul_mul', T.smul_inv, hy i γ hγ, Algebra.smul_def] at this ⊢
    linear_combination -(↑T.t⁻¹ * w) * this + algebraMap C B (T.α₀ γ) * w * T.t.mul_inv
  choose ν hν using fun x => conn (f x) (add_mem (sub_mem (T.smul_mem_U _ _ (hu _)) (hu _)) (T.U.smul_mem hU _))
    (f' x) (add_mem (sub_mem (T.smul_mem_V _ _ (hv _)) (hv _)) (T.V.smul_mem hV _))
  have const := (isLittleO_along hρ).1 ((IsBigO.of_bound K' (.of_forall hν)).trans_isLittleO agree)
  choose n e b he using fun i => hP (M i)
  let β i := ∑ j, ν (i, e i j) • b i j
  have hβ i : IsCharacter (M i).toSubgroup (β i) := .sum (he i).isCharacter _
  have key : (fun x => f x - β x.1 x.2 • 1) =o[along l M] (ρ ·.1) := by
    refine (isLittleO_along hρ).2 fun δ hδ => ?_
    filter_upwards [const δ hδ, hw δ hδ] with i h₁ h₂
    refine (he i).norm_le (f := fun γ => f (i, γ) - β i γ • 1) ?_ (· • ·) norm_conj (fun γ hγ γ' hγ' => ?_)
      fun j => by simpa only [β, (he i).sum_apply] using h₁ _ ((he i).mem j)
    · dsimp only [f]
      exact (((T.continuous_smul (u i)).sub continuous_const).continuousOn.add
        ((T.isCharacter.mono le_top).1.smul continuousOn_const)).sub ((hβ i).1.smul continuousOn_const)
    calc _ = ‖-(T.α₀ γ' • (γ • w - w))‖ := by
          simp only [f, mul_smul, smul_sub, smul_add, smul_comm γ (_ : C), smul_one, add_smul,
            (hβ i).2 γ hγ γ' hγ', T.isCharacter.2 γ trivial γ' trivial]
          ring_nf
      _ ≤ _ := by grw [norm_neg, norm_smul, h₂ γ hγ, (hα i γ' hγ').1, mul_comm]
  exact ⟨β, hβ, ⟨u, hu, key.congr_left fun x => by ring⟩, v, hv, (key.sub agree).congr_left fun x => by ring⟩

variable [NormedCommRing B'] [NormedAlgebra C B'] [MulSemiringAction P B'] [SMulCommClass P C B']
  (T' : Tower C P B')

theorem exists_transport (h : ∀ (M : OpenNormalSubgroup P) β, HasRatio T.α₀ M.toSubgroup β (0 : B) →
      HasRatio T'.α₀ M.toSubgroup β (0 : B')) :
    ∃ θ : B →ₗ[C] OpenNormalSubgroup P → B',
      (∀ γ : P, ∀ w ∈ T.U, ↑T.t⁻¹ * w ∈ T.V → Tendsto (γ • θ w - θ (γ • w)) atBot (𝓝 0)) ∧
      ∀ (N : OpenNormalSubgroup P) β w (w' : B'), HasRatio T.α₀ N.toSubgroup β w →
        HasRatio T'.α₀ N.toSubgroup β w' → Tendsto ((fun _ => w') - θ w) atBot (𝓝 0) := by
  obtain ⟨K, -, growth⟩ := T'.growth _ _ T.isCharacter T.hasRatio.1
  choose M hM ρ hρ hα bound using growth
  replace hM : Tendsto M atBot atBot := tendsto_atBot_mono hM tendsto_id
  let R : Submodule C (B × (OpenNormalSubgroup P → B')) :=
    { carrier := {x | ∃ β, (∀ᶠ i in atBot, HasRatio T'.α₀ (M i).toSubgroup (β i) (x.2 i)) ∧
        HasLimitRatio atBot M ρ T.U T.α₀ β x.1 ∧ HasLimitRatio atBot M ρ T.V T.α₁ β (↑T.t⁻¹ * x.1)}
      zero_mem' := ⟨0, .of_forall fun _ => .zero, .zero, by simpa using .zero⟩
      add_mem' := fun ⟨β, a, b, c⟩ ⟨β', a', b', c'⟩ =>
        ⟨β + β', (a.and a').mono fun _ h => h.1.add h.2, b.add b', by simpa [mul_add] using c.add c'⟩
      smul_mem' := fun s _ ⟨β, a, b, c⟩ =>
        ⟨s • β, a.mono fun _ h => h.smul s, b.smul s, by simpa using c.smul s⟩ }
  obtain ⟨θ, hθ⟩ := exists_linear_selection R
  have unique (w y) (hy : (w, y) ∈ R) : Tendsto (y - θ w) atBot (𝓝 0) := by
    obtain ⟨β, hβ, ⟨u, hu, h₁⟩, v, hv, h₂⟩ := R.sub_mem hy (hθ w y hy)
    obtain ⟨K', near⟩ := T.exists_kernel_near
    refine tendsto_zero_of_norm_le_mul (K * K') fun δ hδ => ?_
    filter_upwards [hβ, (isLittleO_along hρ).1 h₁ δ hδ, (isLittleO_along hρ).1 h₂ δ hδ] with i hβ h₁ h₂
    obtain ⟨b, hb, near⟩ := near (M i) (β i) _ (hu i) _ (hv i) _ (mul_pos hδ (hρ i)) (by simpa using h₁)
      (by simpa using h₂)
    simpa [mul_assoc] using bound i _ _ (K' * δ) (hβ.sub (h _ _ hb)) (by simpa [mul_assoc] using near)
  refine ⟨θ, fun g w hU hV => unique _ _ ?_, fun N β w w' hw hw' => unique _ _ ?_⟩
  · obtain ⟨β, hβ, hw⟩ := T.exists_hasLimitRatio hP hM hρ hα hU hV
    choose y _ _ hy using fun i => T'.exists_ratio (M i) _ (hβ i)
    obtain ⟨β, a, b, c⟩ := hθ w y ⟨β, .of_forall hy, hw⟩
    exact ⟨_, a.mono fun i h => h.conj T'.isCharacter g, b.conj T.isCharacter g (T.smul_mem_U g), by
      simpa [T.smul_inv] using c.conj T.hasRatio.1 g (T.smul_mem_V g)⟩
  · have hN := hM.eventually_le_atBot N
    exact ⟨fun _ => β, hN.mono fun _ h => hw'.mono h, .const hN (T.isCoboundary_U hw),
      .const hN (T.isCoboundary_V hw)⟩

end Tower

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
