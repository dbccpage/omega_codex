import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DivisorPairing

open NumberField Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP Filter FastGrowingBounds
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

theorem monotone_condProj {X : Type*} {α : Type} [CatZeroCone X] [Lattice X] [IsSortingLattice X]
    [MulAction LocalPerm X] [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X]
    (mono : ∀ g : LocalPerm, Monotone (g • · : X → X)) (Z : SampleSpace → α) :
    Monotone (condProj Z : X → X) := by
  intro u v le
  set p := condProj Z u
  set q := condProj Z v
  obtain ⟨join, meet⟩ : DependsOnVar (p ⊔ q) Z ∧ DependsOnVar (p ⊓ q) Z :=
    forall₂_and.1 fun g hg => by
      simpa only [p, q, dependsOnVar_condProj Z _ g hg] using IsSortingLattice.map_sup_and_inf
        (mono g) (fun _ _ => (dist_smul ..).le) (dist_smul g p q).ge
  have sorted : dist u (p ⊓ q) ^ 2 + dist v (p ⊔ q) ^ 2 ≤ dist u p ^ 2 + dist v q ^ 2 := by
    simpa only [inf_of_le_left le, sup_of_le_right le] using
      IsSortingLattice.sort u p v q
  have nearer : dist u (p ⊓ q) ^ 2 ≤ dist u p ^ 2 := by
    grw [join.dist_condProj_le v] at sorted
    linarith
  exact inf_eq_left.1 (meet.eq_condProj_of_dist_le (le_of_sq_le_sq nearer dist_nonneg))

open RealFiltration

variable {I L : Type*} {α : Type} {𝒰 : Ultrafilter I} [CompleteMetricLattice L]
  [MulAction LocalPerm L] [IsValuedAction LocalPerm L] (Z : SampleSpace → α)

local notation "𝔛" => Ultralimit 𝒰 fun _ => RealFiltration L

theorem monotone_smul (g : LocalPerm) : Monotone (g • · : RealFiltration L → _) :=
  .of_map_sup fun _ _ => ext fun _ => IsValuedAction.smul_sup ..

theorem monotone_localPerm_smul (g : LocalPerm) : Monotone (g • · : 𝔛 → 𝔛) := fun _ _ le =>
  have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
  (hx.group_smul g).le (hy.group_smul g) (.of_forall fun i => monotone_smul g (le i))

theorem condProj_translate (x : RealFiltration L) (c : ℝ) :
    condProj Z (x.translate c) = (condProj Z x).translate c := by
  have fixed (c) : DependsOnVar (const c : RealFiltration L) Z := fun g _ => by
    rw [smul_eq_map, RealFiltration.map_const]
  have kept : ⟪const c, condProj Z x⟫ ≤ ⟪const c, x⟫ := by
    simpa [inner_comm (const c), inner_const_right] using (fixed (-c)).inner_le_inner_condProj x
  simpa only [coneAdd_const] using (fixed c).condProj_coneAdd kept

variable {Z} in
theorem dist_condProj_coneAdd_truncate_le {u : 𝔛} (zero : condProj Z u = 0) (f : 𝔛) (R : ℝ≥0) :
    dist (condProj Z (u ∔ f)) ((condProj Z (u ∔ f)).truncate R) ≤ 2 * dist f (f.truncate R) := by
  set x := condProj Z (u ∔ f)
  let y := condProj Z (u ∔ f.truncate R)
  have fixed (c) : DependsOnVar (ofConst 𝒰 (const c) : 𝔛) Z := fun g _ => by
    rw [← ofConst_group_smul, smul_eq_map, RealFiltration.map_const]
  have linear (c) : ⟪u, ofConst 𝒰 (const c)⟫ = c * u.mean := by
    simpa [Ultralimit.translate] using Ultralimit.inner_translate (ξ := u) (η := 0) c
  have constant (c) : condProj Z (u.translate c) = ofConst 𝒰 (const c) := by
    have acute : 0 ≤ ⟪ofConst 𝒰 (const c), u⟫ := by
      simpa [zero, linear, inner_comm _ u] using (fixed (-c)).inner_le_inner_condProj u
    rw [Ultralimit.translate, (fixed c).condProj_coneAdd (by simpa [zero]), zero, zero_coneAdd]
  have between {g g' : 𝔛} (le : g ≤ g') : condProj Z (u ∔ g) ≤ condProj Z (u ∔ g') :=
    monotone_condProj (X := 𝔛) monotone_localPerm_smul Z
      (by simpa only [coneAdd_comm u] using Ultralimit.monotone_coneAdd u le)
  have ordered : (ofConst 𝒰 (const (-R)) : 𝔛) ≤ ofConst 𝒰 (const R) :=
    (Represents.const _).le (.const _)
      (.of_forall fun _ => (isBounded_truncate 0 R).1.trans (isBounded_truncate 0 R).2)
  have upper : y ≤ ofConst 𝒰 (const R) := constant R ▸ between (sup_le inf_le_right ordered)
  have lower : ofConst 𝒰 (const (-R)) ≤ y := constant (-R) ▸ between le_sup_right
  have bounded : y.truncate R = y := by
    rw [Ultralimit.truncate, inf_of_le_left upper, sup_of_le_left lower]
  have near : dist x y ≤ dist f (f.truncate R) := by
    grw [(lipschitzWith_condProj Z).dist_le_mul, dist_coneAdd_coneAdd_le]
    simp
  calc dist x (x.truncate R) ≤ dist x y + dist (x.truncate R) (y.truncate R) := by
        grw [bounded, dist_triangle_right x _ y]
    _ ≤ _ := by grw [Ultralimit.dist_truncate_le, near, two_mul]

end ModP

namespace FiltrationCone

variable {F α κ : Type} [Field F] [NumberField F] [Fintype κ] [DecidableEq κ] {A : FiltrationCone F}
  {a b c : κ → DigitProfile} {V T : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α}

section

variable {β τ : Type} [Fintype τ] [DecidableEq τ] {e : κ ↪ τ} {a : τ → DigitProfile}
  {W : SampleSpace → τ → 𝓞 F} {U : SampleSpace → β} (h : A.HasFullNorm (a ∘ e) V)
  (hW : A.HasFullNorm a W) (known : V.FactorsThrough U) (indep : Independent U Z)
  {f : α → τ → 𝓞 F} (eq : ∀ o, W o = f (Z o) + Function.extend e (V o) 0)
include h hW known indep eq

theorem HasFullNorm.condProj_eq_of_eq_add {ϱ : ℝ≥0} (bounded : ∀ k, a (e k) ≤ ϱ • 1) :
    condProj U (A.digitPoint a W ∔ ϱ • info A Z) = A.digitPoint (a ∘ e) V := by
  set n := ϱ • info A Z
  have absorbs : A.AbsorbsTranslation (a ∘ e) V (A.reduce (A.digitPoint a W ∔ n)) := by
    have entries : A.AbsorbsTranslation (a ∘ e) (W · ∘ e) (A.reduce (A.digitPoint a W)) :=
      hW.absorbsTranslation.comp (.funLeft _ _ e) (by simp [Pi.single_apply])
    have noise : A.AbsorbsTranslation (a ∘ e) (fun o => -(f (Z o) ∘ e)) (A.reduce n) :=
      A.absorbsTranslation_info indep.right (.comp_left .rfl fun z => -(f z ∘ e)) bounded
    have sum : ((W · ∘ e) + fun o => -(f (Z o) ∘ e)) = V := by
      simp [funext_iff, eq, e.injective.extend_apply]
    simpa only [A.isConeEmbedding_reduce.map_coneAdd, sum] using! entries.coneAdd noise
  let y := A.digitPoint ((Set.range e)ᶜ.indicator a) W
  have hy : DependsOnVar y Z := by
    unfold y
    rw [← A.digitPoint_comp (.subtype (· ∉ Set.range e)) hW.isLocal (by simp)]
    exact dependsOnVar_digitPoint.mono fun o o' same => funext fun t => by
      simp [eq, same, Function.extend_apply' _ _ _ t.2]
  have split : A.digitPoint a W = A.digitPoint (a ∘ e) (W · ∘ e) ∔ y := by
    rw [← Set.indicator_range_comp, A.digitPoint_comp e hW.isLocal (by simp +contextual),
      ← digitPoint_add (by simpa), Set.indicator_self_add_compl]
  have near : dist (A.digitPoint a W ∔ n) (y ∔ n) ^ 2 ≤ profileInner (a ∘ e) (a ∘ e) := by
    grw [dist_coneAdd_right_le, split, dist_coneAdd_self,
      (hW.comp_of_injective e.injective).norm_sq_eq]
  have on_Z : DependsOnVar (y ∔ n) Z := hy.coneAdd ((dependsOnVar_info indep.right).nnreal_smul ϱ)
  have on_U : DependsOnVar (A.digitPoint (a ∘ e) V) U := dependsOnVar_digitPoint.mono known
  have sum : A.digitPoint a W ∔ n = y ∔ n ∔ A.digitPoint (a ∘ e) V :=
    (h.lifts_and_eq_coneAdd absorbs h.isCompactlySupported near
      (by simp [indep.inner_eq_zero on_U on_Z])).2
  rw [sum, indep.symm.condProj_coneAdd on_Z on_U .rfl, on_U.condProj_eq_self]

theorem HasFullNorm.lipschitzHeight_sub_le_of_eq_add {v : 𝓞 F} {η : A} [IsCentered η]
    (fixed : DependsOnVar η U) {Λ G : ℝ≥0} (le : meanLogAbs (v : F) * ‖η‖ ≤ G) :
    letI ξ := A.digitPoint (a ∘ e) V
    letI s := A.digitPoint a W
    lipschitzHeight Λ 0 ξ - (A.divisorPairing v).pair ξ η ≤
      lipschitzHeight (Λ + G + G) 0 s - (A.divisorPairing v).pair s η := by
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one (a ∘ e)
  set ξ := A.digitPoint (a ∘ e) V
  set s := A.digitPoint a W
  let o := ϱ • info A Z
  let fall (x : A) := (A.divisorPairing v).pair x η
  have moved : IsLocalSum G fall := isLocalSum_divisorPairing le
  have projection : condProj U (s ∔ o) = ξ := h.condProj_eq_of_eq_add hW known indep eq bounded
  have orthogonal : ⟪o, η⟫ = 0 :=
    indep.symm.inner_eq_zero ((dependsOnVar_info indep.right).nnreal_smul ϱ) fixed
  have acute : 0 ≤ fall o := by simpa [orthogonal] using (A.divisorPairing v).inner_le o η
  have free := calc lipschitzHeight (Λ + G) fall o
    _ ≤ lipschitzHeight (Λ + G + G) 0 o - fall o := moved.lipschitzHeight_le_sub le_rfl
    _ ≤ 0 := by rwa [lipschitzHeight_smul_info, sub_nonpos]
  calc lipschitzHeight Λ 0 ξ - fall ξ
    _ ≤ lipschitzHeight (Λ + G) fall ξ := moved.lipschitzHeight_sub_le
    _ ≤ lipschitzHeight (Λ + G) fall (s ∔ o) := by
        rw [← projection]
        exact lipschitzHeight_condProj_le _ fun g hg => divisorPairing_localPerm_smul v (fixed g hg)
    _ ≤ lipschitzHeight (Λ + G) fall s := by grw [lipschitzHeight_coneAdd_le, free, add_zero]
    _ ≤ lipschitzHeight (Λ + G + G) 0 s - fall s := moved.lipschitzHeight_le_sub le_rfl

end

theorem HasFullNorm.lipschitzHeight_le_of_cut {b : κ → DigitProfile} {H} {Λ : ℝ≥0}
    (h : A.HasFullNorm a V) (hb : A.HasFullNorm b H) (sum : A.HasFullNorm (b + a) (V + H))
    (level : ∀ k, b k = (b k + a k) ⊓ (1 : ℝ≥0) • 1) (indep : Independent V H) :
    lipschitzHeight Λ 0 (A.digitPoint a V) ≤ lipschitzHeight Λ 0
      (A.digitPoint (b + a) (V + H)) := by
  obtain ⟨_, G, u, hG, apart, eq⟩ := indep.symm.exists_eq_comp
  have known : V.FactorsThrough G := eq ▸ .comp_left .rfl u
  obtain ⟨C, le⟩ := exists_le_smul_one (b + a)
  obtain ⟨o, ho⟩ := hG.exists_isOppositeInfo A
  have on_V : DependsOnVar (A.digitPoint a V) G := dependsOnVar_digitPoint.mono known
  have on_G := on_V.coneAdd (dependsOnVar_info hG.isLocal)
  have on_H := (dependsOnVar_digitPoint (A := A) (a := b)).coneAdd
    ((dependsOnVar_info indep.right).nnreal_smul C)
  have recovered :
      condProj G (A.digitPoint (b + a) (V + H) ∔ (1 : ℝ≥0) • info A G ∔ C • info A H) ∔ o =
      A.digitPoint a V := by
    rw [(h.lifts_and_coneAdd_info_eq hb sum level le hG apart known .rfl sum.reduce_digitPoint).2,
      one_smul,
      coneAdd_comm (A.digitPoint a V ∔ _), apart.condProj_coneAdd on_H on_G .rfl,
      on_G.condProj_eq_self,
      (ho.splits on_V).coneAdd_coneAdd_eq_self ho.isOpposite]
  grw [← recovered, lipschitzHeight_coneAdd_le, lipschitzHeight_condProj_le _,
    lipschitzHeight_coneAdd_le, lipschitzHeight_coneAdd_le]
  simp only [lipschitzHeight_smul_info, ho.lipschitzHeight_eq_zero, add_zero, le_rfl]

theorem dist_smul_info_truncate_le (hZ : Uniform Z) {ϱ R : ℝ≥0} {t : ℝ}
    (le : ϱ * (2 ^ 17 * entropy Z + 5 + 2 * t) ≤ R) :
    dist (ϱ • info A Z) ((ϱ • info A Z).truncate R) ≤ ϱ * Real.exp (-t) := by
  obtain ⟨u, hu⟩ := hZ.exists_profile
  let x := A.filtration u
  have limit : Represents (fun _ => x) (info A Z) := hu A ▸ .const x
  have norm_eq : ‖x‖ ^ 2 = entropy Z := by
    simpa [norm_info_sq hZ.isLocal] using limit.tendsto_norm.pow 2
  refine le_of_tendsto' ((limit.smul ϱ).tendsto_dist ((limit.smul ϱ).truncate R)) fun _ => ?_
  obtain rfl | pos := eq_zero_or_pos ϱ
  ·
    simpa [RealFiltration.zero_smul] using RealFiltration.ext fun a => by
      grind [RealFiltration.step_truncate, RealFiltration.step_zero, R.coe_nonneg]
  obtain ⟨r, rfl⟩ : ∃ r, ϱ * r = R := mul_left_surjective₀ pos.ne' R
  replace le : _ ≤ (r : ℝ) := le_of_mul_le_mul_left le pos
  have tail := calc dist x (x.truncate r) ^ 2
    _ ≤ Real.exp (2 ^ 17 * ‖x‖ ^ 2 + 5 - r) := A.dist_truncate_sq_le u r
    _ ≤ Real.exp (-t + -t) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-t) ^ 2 := by rw [Real.exp_add, sq]
  grw [← x.smul_truncate, dist_smul_smul, le_of_sq_le_sq tail (Real.exp_nonneg _)]

theorem HasFullNorm.dist_truncate_le (h : A.HasFullNorm a V) {n : ℕ} {l : ℝ} (pos : 0 < l)
    {ϱ R : ℝ≥0} (bounded : ∀ k, a k ≤ ϱ • .window n l (3 * l)) {t : ℝ}
    (le : ϱ * (2 ^ 18 * (Fintype.card κ * n) + 5 + 2 * t) ≤ R) :
    dist (A.digitPoint a V) ((A.digitPoint a V).truncate R) ≤ 2 * ϱ * Real.exp (-t) := by
  obtain ⟨E, hE, fresh⟩ := h.isLocal.exists_uniform_independent (κ → ZMod (3 ^ (n * 1)))
  let φ (e : κ → ZMod (3 ^ (n * 1))) (k) : 𝓞 F := (e k).val
  have noise : A.HasFullNorm a (φ ∘ E) :=
    (hasFullNorm_window_val Nat.prime_three pos hE).of_le_smul (by simpa using bounded)
  have entropy_le : entropy E ≤ 2 * (Fintype.card κ * n) := by
    grw [LatticeBox.entropy_eq_card_mul_log hE, mul_one, Nat.cast_pow, Real.log_pow,
      Real.log_le_sub_one_of_pos (by simp)]
    exact le_of_eq (by push_cast; ring)
  let u := A.digitPoint a (φ ∘ E + V)
  let f := info A E
  have obtuse : ⟪condProj V u, u⟫ ≤ 0 :=
    noise.inner_digitPoint_add_nonpos (fresh.comp_left φ) .rfl (dependsOnVar_condProj V u)
  have hidden : condProj V u = 0 := by
    simpa [inner_comm _ u, inner_condProj_self, norm_def] using obtuse
  have recovered : condProj V (u ∔ ϱ • f) = A.digitPoint a V :=
    h.condProj_digitPoint_add_coneAdd_info fresh (.comp_left .rfl φ) .rfl
      fun k => (bounded k).trans (by grw [DigitProfile.window_le_one]; rfl)
  grw [← recovered, dist_condProj_coneAdd_truncate_le hidden,
    dist_smul_info_truncate_le hE (le.trans' ?_), mul_assoc]
  grw [entropy_le, ← mul_assoc, ← pow_succ]

end FiltrationCone
