import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.SubtractInformation
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.CoordinateSums
import Gln.ForMathlib.Analysis.TensorPowerTrick
import Gln.ForMathlib.Probability.FibreResampling

open Function Filter Topology Finset Real Discrete CatZeroCone EuclideanCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace BigOperators

namespace ModP

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {α β γ Γ Δ : Type}
  [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] {Z : SampleSpace → α} {Z' : SampleSpace → β}

theorem infoComp_const (a : α) : infoComp X (fun _ : Γ => a) = 0 :=
  CenteredFamily.ext fun _ hD => by simpa [infoComp_apply _ hD] using! info_const a

theorem inner_one_infoComp (κ : Γ → α) : ⟪1, infoComp X κ⟫ = ‖infoComp X κ‖ ^ 2 := by
  have hE := uniform_uniformVariable Γ
  simpa only [← infoComp_apply, ← CenteredFamily.one_apply, CenteredFamily.inner_apply,
    CenteredFamily.norm_apply, hE] using hE.inner_info (X := X) (.comp_left .rfl κ)

local notation "F[" Γ "]" => (1 : CenteredFamily X Γ)

open CenteredFamily in
theorem norm_one_sq_le_of_card_le (le : card Γ ≤ card Δ) : ‖F[Γ]‖ ^ 2 ≤ ‖F[Δ]‖ ^ 2 := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le le
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro (nonempty_commRing Γ) (nonempty_commRing Δ)
  let s (p : Δ × Γ) := p.1 + f p.2
  have balanced : IsBalanced s := isBalanced_fst.comp (isBalanced_shear f)
  let n := (1 : ℝ≥0) • F[Δ]
  let y := n.comap Prod.fst isBalanced_fst ∔ n.comap s balanced
  have first : LeAlong Prod.fst n y := ((one_le_one.smul 1).comap_right _).coneAdd_right _
  have second : LeAlong s n y := ((one_le_one.smul 1).comap_right _).coneAdd_left _
  have above : (1 : ℝ≥0) • F[Δ × Γ] ≤ y :=
    first.of_factorsThrough second fun p q eq => by grind [f.injective, AddMonoidHom.id_apply]
  have mass : ‖(1 : ℝ≥0) • F[Δ × Γ]‖ ^ 2 ≤ ‖F[Δ]‖ ^ 2 + ‖F[Δ]‖ ^ 2 := by
    simpa [y, n, inner_one_add, inner_self] using
      above.inner_le_inner_comap (one_le_one.smul 1) isBalanced_id
  rw [← prod_smul_one, norm_prod_sq] at mass
  simpa using mass

theorem norm_one_sq : ‖F[Γ]‖ ^ 2 = log (card Γ) := by
  let Bit := Pattern {(2, 0)}
  have bit : ‖F[Bit]‖ ^ 2 = log (card Bit) := by
    simp [Bit, ← CenteredFamily.norm_apply 1 (pattern _), uniform_pattern, info_pattern,
      EntropyCone.norm_point_sq]
  have power {Γ : Type} [Fintype Γ] [Nonempty Γ] (k : ℕ) :
      ‖F[Fin k → Γ]‖ ^ 2 = k * ‖F[Γ]‖ ^ 2 := by
    simp [← CenteredFamily.pi_one, ← inner_self, CenteredFamily.inner_pi]
  have mono {Γ Δ : Type} [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] (k j : ℕ)
      (le : card Γ ^ k ≤ card Δ ^ j) : k * ‖F[Γ]‖ ^ 2 ≤ j * ‖F[Δ]‖ ^ 2 := by
    rw [← power, ← power]
    exact norm_one_sq_le_of_card_le (by simpa)
  have two : 1 < card Bit := by simp [Bit]
  have ratio : ‖F[Γ]‖ ^ 2 * log (card Bit) = ‖F[Bit]‖ ^ 2 * log (card Γ) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos two mono mono
  rwa [bit, mul_comm, mul_right_inj' (log_pos (mod_cast two)).ne'] at ratio

omit [Nonempty Γ] in
theorem _root_.Discrete.Uniform.norm_info_sq {T : SampleSpace → Γ} (hT : Uniform T) :
    ‖info X T‖ ^ 2 = log (card Γ) := by
  have := hT.nonempty
  rw [← CenteredFamily.one_apply hT, CenteredFamily.norm_apply, norm_one_sq]

theorem norm_infoComp_sq_le (κ : Γ → α) {U} (hU : Uniform U) :
    ‖infoComp X κ‖ ^ 2 ≤ entropy (κ ∘ U) := by
  classical
  obtain ⟨_⟩ := nonempty_commRing Γ
  obtain ⟨E, R, h⟩ := exists_uniform_pair Γ (Γ → Table κ)
  let Y := (fun (e, r) => (e, Table.diagonal fun t => r (t - e))) ∘ pair E R
  have reindex : Bijective fun ((e, r) : Γ × (Γ → Table κ)) => (e, fun t => r (t - e)) :=
    (Equiv.prodCongrRight fun e => (Equiv.subRight e).symm.arrowCongr (.refl (Table κ))).bijective
  have hY : Uniform Y :=
    h.comp ((isBalanced_id.prodMap Table.isBalanced_diagonal).comp (.of_bijective reindex))
  have loss {δ : Type} {W : SampleSpace → δ} (known : W.FactorsThrough Y) :
      dist (info X Y) (info X W) ^ 2 = log (card Γ) + log (card (Table κ)) - ‖info X W‖ ^ 2 := by
    simp [dist_sq_eq, hY.inner_info known, hY.norm_info_sq, log_mul, two_mul]
  let w (s : Γ) := Prod.map κ id ∘ Table.lookUp κ ∘ Prod.map (· + s) id
  have norm (s) : ‖info X (w s ∘ Y)‖ ^ 2 = ‖infoComp X κ‖ ^ 2 + log (card (Table κ)) := by
    have bijective := Table.bijective_lookUp.comp
      ((AddGroup.addRight_bijective s).prodMap (bijective_id (α := Table κ)))
    rw [← infoComp_apply _ hY, CenteredFamily.norm_apply,
      ← infoComp_comap (.of_bijective bijective),
      CenteredFamily.norm_comap, ← prod_infoComp, CenteredFamily.norm_prod_sq,
      ← norm_one_sq (X := X)]
    rfl
  have hides (s) : (w s ∘ Y).FactorsThrough (pair E (tuple fun j : {j // j ≠ s} => (R · j))) := by
    intro ω ω' eq
    obtain ⟨index, others⟩ : E ω = E ω' ∧ ∀ j ≠ s, R ω j = R ω' j := by
      simpa [funext_iff, tuple] using eq
    simp only [w, Y, comp_apply, Prod.map_apply, id, index]
    exact Table.lookUp_congr fun t ne => by simp [Table.diagonal, others, sub_eq_iff_eq_add', ne]
  have efron_stein := calc log (card (Table κ))
    _ = dist (info X Y) (condProj E (info X Y)) ^ 2 := by
      have known : E.FactorsThrough Y := .comp_left .rfl Prod.fst
      simp [hY.condProj_info known, loss known, h.fst.norm_info_sq]
    _ ≤ ∑ s, dist (info X Y) (info X (w s ∘ Y)) ^ 2 :=
      dist_condProj_sq_le_sum h ((dependsOnVar_info hY.isLocal).mono (.comp_left .rfl _)) fun s =>
        (dependsOnVar_info (hY.isLocal.comp _)).mono (hides s)
    _ = card Γ * (log (card Γ) - ‖infoComp X κ‖ ^ 2) := by
      simp [loss (.comp_left .rfl _), norm, mul_sub]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < card Γ)
  linarith [hU.card_mul_entropy_add κ]

open CenteredFamily in
theorem CenteredFamily.LeAlong.exists_sub_infoComp {M : Type} [Fintype M] [AddCommGroup M]
    {φ : Δ → M} {κ : Δ → α} {θ : ℝ≥0} {y : CenteredFamily X Δ} (h : LeAlong φ (θ • 1) y)
    (known : κ.FactorsThrough φ) :
    ∃ y' : CenteredFamily X Δ, (∀ ⦃D⦄, Uniform D → ⟪y', 1⟫ + θ * entropy (κ ∘ D) ≤ ⟪y, 1⟫) ∧
      ∀ {M : Type} [Fintype M] [AddCommGroup M] {f : Δ → M} {x δ},
        LeAlong f (x ∔ θ • 1) y δ → LeAlong f x y' δ := by
  classical
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro (nonempty_commRing Δ) (nonempty_commRing (Table κ))
  let A := Prod.snd ∘ Table.lookUp κ
  have hA : IsBalanced A := isBalanced_snd.comp (.of_bijective Table.bijective_lookUp)
  let u := y.comap _ isBalanced_fst ∔ (θ • F[Table κ]).comap A hA
  let w (p : Δ × Table κ) := ((Table.lookUp κ p).1, p.1)
  let v := θ • infoComp X w
  have from_u : LeAlong A (θ • 1) u := ((one_le_one.smul θ).comap_right hA).coneAdd_left _
  have from_v {M : Type} [Fintype M] [AddCommGroup M] (f : Δ × Δ → M) : LeAlong (f ∘ w) (θ • 1) v :=
    (one_leAlong_infoComp f w).smul θ
  have from_y : LeAlong (φ ∘ Prod.fst) (θ • 1) u := (h.comap_right _).coneAdd_right _
  have index : LeAlong Prod.fst (θ • 1) u := by
    refine from_y.of_factorsThrough from_u fun (e, d) (e', d') eq => ?_
    obtain ⟨same, tables⟩ : φ e = φ e' ∧ A (e, d) = A (e', d') := Prod.mk.inj eq
    rw [← Table.apply_lookUp e d, ← Table.apply_lookUp e' d', known same]
    exact congr($(tables).1 _)
  have twice : LeAlong Prod.fst ((θ + θ) • 1) (u ∔ v) := by
    simpa only [smul_coneAdd_smul] using! index.leAlong_coneAdd (from_v Prod.snd)
  obtain ⟨y', sum⟩ : ∃ y', y' ∔ (θ + θ) • 1 = (u ∔ v).mapFst :=
    ⟨_, (map_right (f := id) twice).subSmulOne_add injective_id⟩
  refine ⟨y', fun D hD => ?mass, fun {M _ _ f x δ} le => .of_add_smul_one (θ := θ + θ) ?absorbs⟩
  case absorbs =>
    have added : LeAlong (f ∘ Prod.fst) (x ∔ θ • 1 ∔ θ • 1) (u ∔ v) δ :=
      ((le.comap_right _).coneAdd_right _).leAlong_coneAdd (from_v (f ∘ Prod.snd))
    rw [coneAdd_smul_coneAdd_smul] at added
    exact sum ▸ added.map_right
  case mass =>
    have entry : LeAlong (Prod.fst ∘ w) (θ • 1) (u ∔ v) := (from_v _).coneAdd_left u
    have rest : LeAlong Prod.snd (θ • 1) (u ∔ v) := entry.of_factorsThrough (from_u.coneAdd_right v)
      (Table.bijective_lookUp.1.factorsThrough _)
    have seen : θ * ‖F[Table κ]‖ ^ 2 ≤ ⟪u ∔ v, .comap 1 _ isBalanced_snd⟫ := by
      simpa [EuclideanCone.inner_smul_right, inner_self, inner_comm (u ∔ v)] using
        rest.inner_le_inner_comap (one_le_one.smul 1) isBalanced_snd
    have hS := uniform_uniformVariable (Δ × Table κ)
    have pair_le : ‖infoComp X w‖ ^ 2 + entropy (κ ∘ D) ≤ 2 * ‖F[Δ]‖ ^ 2 := by
      have fibre (p) : κ (Table.lookUp κ p).1 = κ p.1 := p.2.2 p.1
      calc _ ≤ entropy (w ∘ _) + entropy (κ ∘ D) := by grw [norm_infoComp_sq_le w hS]
        _ ≤ 2 * log (card Δ) := hD.entropy_pair_add_le hS isBalanced_fst fibre
        _ = _ := by rw [norm_one_sq]
    have mass_u : ⟪1, u⟫ = ⟪y, 1⟫ + θ * ‖F[Table κ]‖ ^ 2 := by
      simp [u, inner_comm _ F[_], inner_one_add, EuclideanCone.inner_smul_right, inner_self]
    have mass_v : ⟪1, v⟫ = θ * ‖infoComp X w‖ ^ 2 := by
      rw [EuclideanCone.inner_smul_right, inner_one_infoComp]
    have forget : ⟪(u ∔ v).mapFst, 1⟫ + θ * ‖F[Table κ]‖ ^ 2 ≤ ⟪u ∔ v, 1⟫ := by
      grw [seen, inner_map_one_add_le bijective_id]
    have masses := calc ⟪y', 1⟫ + θ * (2 * ‖F[Δ]‖ ^ 2)
      _ = ⟪(u ∔ v).mapFst, 1⟫ := by
        simp [← sum, inner_comm _ F[Δ], inner_add_smul_one, inner_self, two_mul, add_mul, mul_add]
      _ ≤ ⟪u ∔ v, 1⟫ - θ * ‖F[Table κ]‖ ^ 2 := le_sub_iff_add_le.2 forget
      _ = ⟪y, 1⟫ + θ * ‖infoComp X w‖ ^ 2 := by
        rw [inner_comm, inner_one_add, mass_u, mass_v]
        ring
    linarith [mul_le_mul_of_nonneg_left pair_le θ.coe_nonneg]

theorem norm_info_sq (hZ : IsLocal Z) : ‖info X Z‖ ^ 2 = entropy Z := by
  obtain ⟨I, hI⟩ := hZ
  obtain ⟨κ, rfl⟩ := exists_eq_comp_pattern hI
  have hT := uniform_pattern I
  rw [← infoComp_apply _ hT, CenteredFamily.norm_apply]
  refine (norm_infoComp_sq_le κ hT).antisymm ?_
  have above : LeAlong (invFun κ ∘ κ) ((1 : ℝ≥0) • 1) ((1 : ℝ≥0) • infoComp X κ) :=
    (CenteredFamily.one_leAlong_infoComp _ κ).smul 1
  obtain ⟨y, mass, -⟩ := above.exists_sub_infoComp (κ := κ) fun _ _ eq => by
    simpa [invFun_eq] using congrArg κ eq
  calc entropy (κ ∘ pattern I)
    _ ≤ ⟪y, 1⟫ + (1 : ℝ≥0) * entropy (κ ∘ pattern I) := by
      simpa using (CenteredFamily.inner_comap_one_mem_Icc isBalanced_id y).1
    _ ≤ ⟪(1 : ℝ≥0) • infoComp X κ, 1⟫ := mass hT
    _ = ‖infoComp X κ‖ ^ 2 := by rw [one_smul, inner_comm, inner_one_infoComp]

theorem norm_info_le (hZ : IsLocal Z) : ‖info X Z‖ ≤ √(entropy Z) :=
  le_sqrt_of_sq_le (norm_info_sq hZ).le

theorem dist_info_pair_le (hZ : IsLocal Z) (hZ' : IsLocal Z') :
    dist (info X (pair Z Z')) (info X Z') ≤ √(entropy Z) := by
  refine Real.le_sqrt_of_sq_le ?_
  grw [dist_sq_eq, ← norm_sq_le_inner_info (hZ.prodMk hZ') (factorsThrough_pair_right ..),
    norm_info_sq (hZ.prodMk hZ'), norm_info_sq hZ', entropy_pair_le hZ hZ']
  linarith

theorem dist_info_le_of_factorsThrough {V : SampleSpace → γ} (hZ : IsLocal Z) (hZ' : IsLocal Z')
    (hV : IsLocal V) (h : Z.FactorsThrough (pair V Z')) (h' : Z'.FactorsThrough (pair V Z)) :
    dist (info X Z) (info X Z') ≤ 2 * √(entropy V) := by
  have same : info X (pair V Z) = info X (pair V Z') :=
    info_congr (fun _ _ eq => Prod.ext (Prod.mk.inj eq).1 (h eq))
      fun _ _ eq => Prod.ext (Prod.mk.inj eq).1 (h' eq)
  grw [dist_triangle_left _ _ (info X (pair V Z)), dist_info_pair_le hV hZ, same,
    dist_info_pair_le hV hZ', two_mul]

end ModP
