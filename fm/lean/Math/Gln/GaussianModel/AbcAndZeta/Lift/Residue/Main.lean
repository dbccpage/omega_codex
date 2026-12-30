import Gln.GaussianModel.AbcAndZeta.Lift.Residue.OneDigit
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone.LocalFrame

variable {α β F R κ δ Γ Γ' : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  [DecidableEq κ] [Fintype δ] [AddCommGroup Γ] [AddCommGroup Γ'] [Fintype Γ] [Fintype Γ']
  {A : FiltrationCone F} {Φ : LocalFrame A R κ δ} {ρ : R →+ Γ} {π : R →+ Γ'}
      {a c : κ → DigitProfile}
  {n : ℕ} {l l' ε : ℝ} {lo : ℝ≥0} {ϖ : R} {ϖ' : 𝓞 F} {V X Y : SampleSpace → R}

namespace IsOneDigitExtension

variable (h : Φ.IsOneDigitExtension a c n l l' lo Γ π) {G : SampleSpace → α} {f : α → R}
include h

local notation "error" W:max =>
  (taylorNormLoss (linearPolynomialCoords κ) (Sum.elim a c) W A * pencilNorm a c)

section Pencil

omit [Fintype δ] [AddCommGroup Γ]

theorem eventually_exists_meetsConditions (τ : ℝ≥0) {C : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ {W} (hW : IsLocal W) {𝒩 : Finset (OnePoint (𝓞 F))} {b},
      𝒩.card ≤ Φ.p + 3 → b ≤ C * i → error W ≤ 1 / i ^ 8 →
      letI 𝒞 := pencil A h.toIsPencilProfile hW
      ∃ ζ, 𝒞.IsMean ζ ∧ ζ.MeetsConditions (𝒞.IsInfoCondition b 𝒩 τ) (𝒞.degree + ε) := by
  let K := (profileMass a + profileMass c) / (2 * lo) + lo
  have total : ∀ᶠ i : ℕ in atTop, K * (i : ℝ)⁻¹ ^ 2 + (Φ.p + 3) ^ 2 * τ ^ 2 * C * (i : ℝ)⁻¹ ≤ ε :=
    tendsto_inv_atTop_nhds_zero_nat.eventually (p := fun x => K * x ^ 2 + _ * x ≤ ε) <|
      (Continuous.continuousAt (by fun_prop)).eventually_le_const (by simpa)
  filter_upwards [total, eventually_gt_atTop 0] with i total pos W hW 𝒩 b few light small
  set 𝒞 := pencil A h.toIsPencilProfile hW
  let t := (i : ℝ≥0)⁻¹ ^ 4
  let m := i ^ 6
  have multiples (s : 𝓞 F) : 𝒞.IsCondition s (t • 𝒞.fibre s) (t * ‖𝒞.fibre s‖ ^ 2 - K * t ^ 2) := by
    refine 𝒞.isCondition_mono
      (isLocalDegreeCondition_smul_digitPoint h.isCompactlySupported hW h.lo_pos
      (h.hasSmallGaps le_rfl) t) ?_
    grw [small, h.profileInner_eq, sub_sub]
    exact le_of_eq (congrArg _ (by push_cast [K, t]; ring))
  have bounded {s y v} (test : 𝒞.IsInfoCondition b 𝒩 τ s y v) :
      𝒞.IsCondition s y v ∧ s ∈ 𝒩 ∧ ‖y‖ ^ 2 ≤ τ ^ 2 * (C * i) := by
    have norm_le : ‖y‖ ^ 2 ≤ τ ^ 2 * (C * i) := by grw [test.norm_sq_le, light]
    cases test
    exact ⟨‹_›, ‹_›, norm_le⟩
  obtain ⟨T, off, card_eq⟩ :
      ∃ T : Finset (𝓞 F), (∀ s ∈ T, OnePoint.some s ∉ 𝒩) ∧ T.card = m + 1 :=
    (𝒩.finite_toSet.preimage OnePoint.coe_injective.injOn).infinite_compl.exists_subset_card_eq _
  have cost : 𝒞.degree + m * (K * t ^ 2) + 𝒩.card ^ 2 * (τ ^ 2 * (C * i)) / (m * t) ≤
      𝒞.degree + ε := calc
    _ = 𝒞.degree + (K * (i : ℝ)⁻¹ ^ 2 + 𝒩.card ^ 2 * τ ^ 2 * C * (i : ℝ)⁻¹) := by
        push_cast [m, t]
        field
    _ ≤ 𝒞.degree + ε := by grw [few, Nat.cast_add, Nat.cast_ofNat, total]
  obtain ⟨ζ, mean, meets, -⟩ := 𝒞.exists_isMean_meetsConditions (by positivity) (by positivity)
    off card_eq (fun s _ => multiples s) bounded (by positivity) cost
  exact ⟨ζ, mean, meets⟩

theorem dist_fibre_sq_le {B : SampleSpace → β} (fresh : Independent B V)
    (known : (pair X Y).FactorsThrough B) (hW : IsLocal (Φ.pairSheetImages (V + X) Y)) (s : 𝓞 F) :
    dist ((pencil A h.toIsPencilProfile hW).fibre s) (Φ.digitPoint A a V ∔ info A B) ^ 2 ≤
      ‖info A B‖ ^ 2 - profileMass c + 2 * error (Φ.pairSheetImages (V + X) Y) := by
  set W := Φ.pairSheetImages (V + X) Y
  replace fresh : Independent B (Φ.hom ∘ V) := fresh.comp id Φ.hom
  have compact (k) : (a k).IsCompactlySupported := h.isCompactlySupported (.inl k)
  let T : (κ → 𝓞 F) →ₗ[𝓞 F] κ ⊕ κ → 𝓞 F := .pi (Sum.elim .proj 0)
  have split : charted s W = T ∘ Φ.hom ∘ V + charted s (Φ.pairSheetImages X Y) := by
    simp [W, T, funext_iff, add_assoc]
  have left : A.AbsorbsTranslation (Sum.elim a c) (T ∘ Φ.hom ∘ V)
      (A.limitDigitFiltration a (Φ.hom ∘ V)) :=
    (A.absorbsTranslation_limitDigitFiltration compact fresh.right).comp T
      (by simp +contextual [T, Pi.single_apply])
  have right : A.AbsorbsTranslation (Sum.elim a c) (charted s (Φ.pairSheetImages X Y))
      (A.reduce ((1 : ℝ≥0) • info A B)) :=
    A.absorbsTranslation_info fresh.left ((known.comp_left Φ.prod.hom).comp_left _)
      h.isIndicator.le_one
  have norm_a : profileInner a a = profileMass a :=
    IsIndicator.profileInner_self (h.isIndicator <| .inl ·)
  calc _ = dist (A.digitPoint (Sum.elim a c) (charted s W))
        (A.digitPoint a (Φ.hom ∘ V) ∔ (1 : ℝ≥0) • info A B) ^ 2 := by rw [one_smul]; rfl
    _ ≤ profileInner a a + ‖info A B‖ ^ 2 - profileInner (Sum.elim a c) (Sum.elim a c) +
        2 * error W := by
        grw [A.dist_digitPoint_coneAdd_sq_le (U := charted s W) compact h.isCompactlySupported
          fresh (split ▸ left.coneAdd right) (hW.comp _), sqrt_normLoss_le_taylorNormLoss, one_smul]
    _ = _ := by rw [norm_a, h.profileInner_eq, add_sub_add_left_eq_sub]

theorem dist_reducedDigitPoint_sq_le {B : SampleSpace → β} (joint : Uniform (pair B G))
    (known : (pair X Y).FactorsThrough B) {hW : IsLocal (Φ.pairSheetImages (f ∘ G + X) Y)} {ζ}
    (hζ : (pencil A h.toIsPencilProfile hW).IsMean ζ) (r) :
    letI w := (Φ.place.redBundleFiltration ζ).fibre r
    dist w (Φ.reducedDigitPoint a (f ∘ G)) ^ 2 ≤
      profileMass c + 2 * (profileMass a - ⟪w, Φ.reducedInfo G⟫) +
      2 * error (Φ.pairSheetImages (f ∘ G + X) Y) := by
  set w := (Φ.place.redBundleFiltration ζ).fibre r
  let ξ := Φ.digitPoint A a (f ∘ G)
  let φ := info A B
  have on_G : (f ∘ G).FactorsThrough G := .comp_left .rfl f
  have inside := h.dist_fibre_sq_le (joint.independent.mono .rfl on_G) known hW
  have ball : dist w (Φ.place.red (ξ ∔ φ)) ^ 2 ≤
      ‖φ‖ ^ 2 - profileMass c + 2 * error (Φ.pairSheetImages (f ∘ G + X) Y) := by
    rw [← Real.le_sqrt dist_nonneg ((sq_nonneg _).trans (inside 0))]
    exact (Φ.dist_fibre_redBundleFiltration_le ..).trans
      (hζ.dist_le fun s => Real.le_sqrt_of_sq_le (inside s))
  replace on_G : DependsOnVar ξ G := Φ.dependsOnVar_digitPoint.mono on_G
  have cut : ⟪w, Φ.place.red (ξ ∔ φ)⟫ + ⟪w, Φ.reducedInfo G⟫ ≤
      ⟪w, Φ.place.red ξ⟫ + (profileMass a + profileMass c) :=
    Φ.inner_coneAdd_add_le (fun ho => (neg_le_inner_redBundleFiltration _ _ hζ ho).trans
      (LimitBundleFiltration.inner_const_le_inner_fibre ..)) joint on_G
  have norm_eq : ‖Φ.place.red (ξ ∔ φ)‖ ^ 2 = ‖Φ.place.red ξ‖ ^ 2 + ‖φ‖ ^ 2 := by
    simpa [Φ.norm_red, norm_coneAdd_sq] using
      joint.independent.symm.inner_eq_zero on_G (dependsOnVar_info joint.fst.isLocal)
  linarith only [ball, cut, norm_eq, dist_sq_eq w (Φ.place.red ξ),
    dist_sq_eq w (Φ.place.red (ξ ∔ φ))]

end Pencil

variable (hG : Uniform G) (uniform : Uniform (ρ ∘ f ∘ G))
  {I : Ideal R} (hϖ : ∀ᶠ i : ℕ in atTop, Φ.IsResidueStep ρ π I ϖ ϖ' (Φ.p ^ i))
include hG uniform hϖ

theorem exists_dist_reducedInfo_sq_le (hε : 0 < ε) : ∃ (D : SampleSpace → Γ') (w : _),
    Uniform (pair D G) ∧ dist w (Φ.reducedInfo (pair (ρ ∘ f ∘ G) D)) ^ 2 ≤ ε ∧
      dist w (Φ.reducedDigitPoint a (f ∘ G)) ^ 2 ≤
        profileMass c + 2 * (profileMass a - ⟪w, Φ.reducedInfo G⟫) + ε := by
  let C : ℝ := (1 + Φ.p) * (Φ.p * (1 + Fintype.card κ * n) + 1 / lo)
  obtain ⟨θ, hθ, θ_le⟩ : ∃ θ ∈ Set.Ioc (0 : ℝ≥0) 1, 6 * (C * θ) ≤ ε :=
    Eventually.exists (f := 𝓝[>] 0) <| .and (Ioc_mem_nhdsGT one_pos)
      ((Continuous.continuousWithinAt (by fun_prop)).eventually_le_const (by simp [hε]))
  obtain ⟨B₁, bounded⟩ := exists_coordLE Φ.basis (hG.isLocal.comp f).finite_range
  obtain ⟨B₂, scaled⟩ := exists_coordLE_smul Φ.basis ϖ
  let B := B₁ + B₂ + Φ.p
  have θ_pos : (0 : ℝ) < θ ^ 2 := pow_pos hθ.1 2
  have hp := Φ.prime.out.one_lt
  have ratio : ∀ᶠ i : ℕ in atTop, i ^ 4 * (2 * B + 1) ≤ Φ.p ^ i :=
    eventually_pow_mul_le_pow hp 4 (2 * B)
  have carry : ∀ᶠ i : ℕ in atTop, (1 + pencilNorm a c * (2 * √(Fintype.card δ))) / i ≤ θ ^ 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const θ_pos
  have tiny : ∀ᶠ i : ℕ in atTop, 2 / i ≤ ε :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const hε
  have descent :=
    eventually_taylorNormLoss_mul_le Φ.basis B hp A Φ.toSplittingHoms h.isCompactlySupported
  have solve := h.eventually_exists_meetsConditions (Φ.p * lo)
    (C := Fintype.card δ * (5 * Real.log Φ.p)) (by positivity) θ_pos
  refine (eventually_const (α := ℕ) (f := atTop)).1 ?_
  filter_upwards [hϖ, ratio, descent, solve, carry, tiny, eventually_gt_atTop 0]
    with i step ratio descent solve carry tiny pos
  set q := Φ.p ^ i
  have one_le : (1 : ℝ) ≤ i := mod_cast pos
  have short : CoordLE Φ.basis (f ∘ G) (B * q ^ 3) :=
    (bounded _ fun _ => ⟨_, rfl⟩).mono (by grw [← NeZero.one_le (n := q ^ 3)]; omega)
  have kills (x : R) : ρ (q ^ 4 • x) = 0 := step.left.map_nsmul_eq_zero (step.pow_mem 3) x
  obtain ⟨T, Y, _, P, box, residue, hP, fresh, known⟩ :=
    exists_isBoxPair kills uniform hG.isLocal (.comp_left .rfl f) short one_le (mod_cast ratio)
  replace scaled : CoordLE Φ.basis (ϖ • Y) (B * q ^ 3) :=
    (scaled box.nearBox_right.coordLE).mono (by gcongr <;> omega)
  have hW : IsLocal (Φ.pairSheetImages (f ∘ G + T) Y) :=
    Φ.isLocal_pairSheetImages box.independent.left box.independent.right
  have small : error (Φ.pairSheetImages (f ∘ G + T) Y) ≤ 1 / i :=
    (descent box).trans (by grw [← le_self_pow₀ one_le (by simp)])
  have rare : error (Φ.pairSheetImages (f ∘ G + T) Y) + pencilNorm a c * (2 * √(Fintype.card δ) / i) ≤
      θ ^ 2 := by
    grw [small, ← mul_div_assoc, ← add_div, carry]
  have entropy_le : Fintype.card δ * (5 * Real.log q) ≤ Fintype.card δ * (5 * Real.log Φ.p) * i :=
    le_of_eq (by simp [q]; ring)
  obtain ⟨ζ, hζ, meets⟩ := solve hW (card_viewPoints_le (ϖ' := ϖ') _ q) entropy_le (descent box)
  let w := (Φ.place.redBundleFiltration ζ).fibre (Φ.toResidue 0)
  have close : dist w (Φ.reducedInfo (pair (ρ ∘ f ∘ G) (π ∘ Y))) ^ 2 +
      (pencilNorm a c ^ 2 - ‖ζ‖ ^ 2) ≤ 6 * (0 + C * θ) := by
    rw [← residue]
    exact h.dist_sq_add_le box hW hθ rare (Nat.le_add_left ..) step scaled (N := fun _ => 0)
      (sees := fun _ _ le => by simpa using hζ.le_inner le) (free := by simp) meets
  have long : ‖ζ‖ ^ 2 ≤ pencilNorm a c ^ 2 :=
    pow_le_pow_left₀ (EuclideanCone.norm_nonneg ζ) hζ.norm_le 2
  have joint : Uniform (pair (π ∘ Y) G) := uniform_pair_iff.2 ⟨(step.uniform_pair box).snd, hG,
    fresh.mono (known.comp_left (π ·.2)) .rfl⟩
  refine ⟨π ∘ Y, w, joint, by linarith only [close, long, θ_le], ?_⟩
  calc dist w (Φ.reducedDigitPoint a (f ∘ G)) ^ 2
    _ ≤ profileMass c + 2 * (profileMass a - ⟪w, Φ.reducedInfo G⟫) +
      2 * error (Φ.pairSheetImages (f ∘ G + T) Y) :=
        h.dist_reducedDigitPoint_sq_le (uniform_pair_iff.2 ⟨hP, hG, fresh⟩) known hζ _
    _ ≤ _ := by grw [small, mul_one_div, tiny]

theorem reducedDigitPoint_eq_reducedInfo :
    Φ.reducedDigitPoint a (f ∘ G) = Φ.reducedInfo (ρ ∘ f ∘ G) := by
  set E := ρ ∘ f ∘ G
  set x := Φ.reducedDigitPoint a (f ∘ G)
  set x' := Φ.reducedInfo E
  let y := Φ.reducedInfo G
  have known : E.FactorsThrough G := .comp_left .rfl (ρ ∘ f)
  have norm_x' : ‖x'‖ ^ 2 = profileMass a := by
    rw [Φ.norm_red, uniform.norm_info_sq, h.profileMass_left]
  suffices near : ∀ ε > 0, dist x x' ^ 2 + profileMass c ≤
      (ε + √(profileMass c + 2 * (ε * ‖y‖) + ε ^ 2)) ^ 2 by
    have limit :=
      ge_of_tendsto (Continuous.continuousWithinAt (s := Set.Ioi 0) (x := 0) (by fun_prop))
      (eventually_mem_nhdsWithin.mono near)
    simpa [Real.sq_sqrt, h.profileMass_right, Real.log_natCast_nonneg] using limit
  intro ε pos
  obtain ⟨D, w, joint, left, right⟩ :=
    h.exists_dist_reducedInfo_sq_le hG uniform hϖ (pow_pos pos 2)
  set z := Φ.reducedInfo (pair E D)
  have residues := uniform_pair_iff.2 ⟨uniform, joint.fst, joint.independent.symm.mono known .rfl⟩
  have on_E : DependsOnVar (info A E) G := (dependsOnVar_info uniform.isLocal).mono known
  have full := calc profileMass a
    _ ≤ ⟪info A E, info A G⟫ := by
        grw [← norm_x', Φ.norm_red, norm_sq_le_inner_info hG.isLocal known, inner_comm]
    _ = ⟪info A (pair E D), info A G⟫ := by
        rw [info_pair residues.independent, coneAdd_comm, joint.independent.inner_coneAdd_left
          (dependsOnVar_info joint.fst.isLocal) on_E (dependsOnVar_info hG.isLocal)]
    _ ≤ ⟪z, y⟫ := Φ.inner_le_inner_red ..
  replace left : dist w z ≤ ε := le_of_sq_le_sq left pos.le
  replace right : dist w x ^ 2 ≤ profileMass c + 2 * (ε * ‖y‖) + ε ^ 2 := by
    linarith only [right, full, inner_le_inner_add_of_dist_le left y]
  obtain ⟨o, ho⟩ := joint.exists_isOppositeInfo A
  let v := Φ.place.red (info A G ∔ o)
  have acute : 0 ≤ ⟪x, v⟫ := (ho.inner_info_coneAdd_nonneg joint.independent
    (Φ.dependsOnVar_digitPoint.mono (.comp_left .rfl f))).trans (Φ.inner_le_inner_red ..)
  have undo : z ∔ v = x' := by
    simpa only [← info_pair residues.independent] using Φ.red_coneAdd_info_coneAdd ho joint on_E
  have cut : ⟪x, z⟫ ≤ ⟪x, x'⟫ := by grw [← undo, ← inner_add_inner_le, ← acute, add_zero]
  have norm_z : ‖z‖ ^ 2 = profileMass a + profileMass c := by
    rw [Φ.norm_red, h.norm_info_sq residues]
  calc _ ≤ dist x z ^ 2 := by linarith only [cut, norm_z, norm_x', dist_sq_eq x z, dist_sq_eq x x']
    _ ≤ _ := by grw [dist_triangle_left x z w, left, Real.le_sqrt_of_sq_le right, add_comm]

end IsOneDigitExtension

open DigitProfile in
theorem reducedDigitPoint_ofCount_eq_reducedInfo {Γ : ℕ → Type} [∀ j, AddCommGroup (Γ j)]
    [∀ j, Fintype (Γ j)] {ρ : ∀ j, R →+ Γ j}
    (card : ∀ r : ℕ, Fintype.card (Γ r) = (Φ.p ^ r) ^ Fintype.card κ)
    {𝔮 : Ideal R} (hϖ : ∀ {r i}, r < i → Φ.IsResidueStep (ρ (r + 1)) (ρ r) (𝔮 ^ r) ϖ ϖ' (Φ.p ^ i))
    {r : ℕ} {g}
    (stack : IsIndicatorSum Φ.p r g)
    (hV : IsLocal V) (uniform : Uniform (ρ r ∘ V)) :
    Φ.reducedDigitPoint (fun _ => ofCount g stack.measurable) V = Φ.reducedInfo (ρ r ∘ V) := by
  induction stack generalizing V with
  | zero =>
    have : Subsingleton (Γ 0) := Fintype.card_le_one_iff_subsingleton.1 (by simp [card])
    have profile : (fun _ : κ => ofCount 0 measurable_zero) = 0 := by ext; simp [ofCount_apply]
    have residue : ρ 0 ∘ V = fun _ => 0 := Subsingleton.elim ..
    rw [profile, residue, reducedInfo, info_const, reducedDigitPoint, Φ.digitPoint_zero]
  | @succ r g t stack ht ih =>
    have stack' := stack.succ ht
    set g' := g + (Set.Ioc t (Φ.p * t)).indicator 1
    have count (μ) : g' μ = g μ ∨ g' μ = g μ + 1 ∧ μ ∈ Set.Ioc t (Φ.p * t) := by
      by_cases mem : μ ∈ Set.Ioc t (Φ.p * t) <;> simp [g', mem, -Set.mem_Ioc]
    let θ := ofCount g stack.measurable
    let a := ofCount g' stack'.measurable
    have window (i μ) (ne : a i μ ≠ θ i μ) : μ ∈ Set.Ioc t (Φ.p * t) := by
      grind [ofCount_apply, count μ]
    obtain ⟨n, l, pos, l', inside⟩ := stack'.isCompactlySupported_ofCount
    have step : Φ.IsOneDigitExtension (fun _ => a) (fun _ => θ) n l l' ⟨t, ht.le⟩
        (Γ (r + 1)) (ρ r) :=
      { pos
        inside _ := inside
        interlaced _ := interlaced_ofCount fun μ => by grind [count μ]
        isIndicator := by rintro (_ | _) i μ <;> grind [ofCount_apply]
        lo_pos := ht
        gap _ := window
        profileMass_left := by
          simp [a, profileMass, card, stack'.logMass_ofCount_eq_mul_log
            (mod_cast Φ.prime.out.one_le)]
        profileMass_right := by
          simp [θ, profileMass, card, stack.logMass_ofCount_eq_mul_log
            (mod_cast Φ.prime.out.one_le)]
        reducedDigitPoint_eq := ih }
    obtain ⟨I, hI⟩ := hV
    obtain ⟨f, rfl⟩ := exists_eq_comp_pattern hI
    exact step.reducedDigitPoint_eq_reducedInfo (uniform_pattern I) uniform
      ((eventually_gt_atTop r).mono fun _ => hϖ)

end FiltrationCone.LocalFrame
