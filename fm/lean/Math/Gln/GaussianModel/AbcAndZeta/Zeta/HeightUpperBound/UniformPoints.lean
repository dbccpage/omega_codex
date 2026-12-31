import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Rules
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.FamilyOrder
import Gln.ForMathlib.Probability.SmallCarry
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Γ Δ G α κ κ' : Type}
    [Fintype Γ]
  [Fintype Δ] [Nonempty Δ] [AddCommGroup Γ] [AddCommGroup G] {e δ : ℝ} {ψ : Δ → Γ}

section Carry

variable {φ : Γ → G} {t : Δ → G}

theorem HasSmallCarry.leAlong_infoComp_of_factorsThrough {X : Type*} [CatZeroCone X]
    [MulAction LocalPerm X] [EntropyCone X] (h : HasSmallCarry e φ ψ t) {π : Δ → α}
    (hπ : t.FactorsThrough π) : LeAlong ψ (infoComp X φ) (infoComp X π) (2 * e) := by
  intro E D hE
  let carry := φ ∘ (E + ψ ∘ D) - (φ ∘ E + t ∘ D)
  have determines {o o'} (same : carry o = carry o') (known : π (D o) = π (D o')) :
      φ (E o + ψ (D o)) = φ (E o' + ψ (D o')) ↔ φ (E o) = φ (E o') := by
    simp only [carry, comp_apply, Pi.sub_apply, Pi.add_apply, hπ known] at same
    grind only
  have moved := hE.shear ψ
  calc _ = dist (info X (pair (φ ∘ (E + ψ ∘ D)) (π ∘ D))) (info X (pair (φ ∘ E) (π ∘ D))) := by
        rw [infoComp_apply _ hE.fst, infoComp_apply _ hE.snd, infoComp_apply _ moved.fst,
          info_pair (hE.independent.comp φ π), info_pair (moved.independent.comp φ π)]
    _ ≤ 2 * √(entropy carry) :=
        dist_info_le_of_factorsThrough (moved.isLocal.comp (Prod.map φ π))
          (hE.isLocal.comp (Prod.map φ π)) (isLocal_carry φ ψ t hE)
          (fun o o' => by simp +contextual [@determines o o'])
          (fun o o' => by simp +contextual [← @determines o o'])
    _ ≤ 2 * e := by grw [h hE]

theorem infoComp_congr {β : Type} {π : Δ → α} {π' : Δ → β}
    (iff : ∀ d d', π d = π d' ↔ π' d = π' d') :
    infoComp X π = infoComp X π' := CenteredFamily.ext fun _ hD => by
  rw [infoComp_apply _ hD, infoComp_apply _ hD]
  exact info_congr (fun _ _ => (iff ..).2) fun _ _ => (iff ..).1

end Carry

variable [Fintype κ] [Fintype κ']

variable (X) in
def digitFamily (a : κ → DigitProfile) (φ : Δ → κ → 𝓞 L) : CenteredFamily X Δ :=
  .mk (fun D => digitPoint a (φ ∘ D)) fun g _ _ => X.smul_digitPoint g

variable (X) in
structure HasIsometricDigits (γ : DigitProfile) (φ : Δ → κ → 𝓞 L) : Prop where
  le_one : γ ≤ 1
  hasFullNorm : ∀ ⦃D⦄, Uniform D → HasFullNorm X (fun _ => γ) (φ ∘ D)

variable {γ : DigitProfile} {ϱ ϱ' : ℝ≥0} {a b : κ → DigitProfile}

section Laws

variable {φ : Δ → κ → 𝓞 L} {D : SampleSpace → Δ}

theorem digitFamily_apply (hD : Uniform D) : digitFamily X a φ D = digitPoint a (φ ∘ D) :=
  CenteredFamily.mk_apply hD

theorem digitFamily_comap {Δ' : Type} [Fintype Δ'] [Nonempty Δ'] {π : Δ' → Δ} (hπ : IsBalanced π) :
    (digitFamily X a φ).comap π hπ = digitFamily X a (φ ∘ π) := CenteredFamily.ext fun _ hD => by
  rw [CenteredFamily.comap_apply _ _ _ hD, digitFamily_apply hD, digitFamily_apply (hD.comp hπ)]
  rfl

theorem digitFamily_smul (c : ℝ≥0) : digitFamily X (fun k => c • a k) φ = c • digitFamily X a φ :=
  CenteredFamily.ext fun _ hD => by
    rw [CenteredFamily.nnreal_smul_apply, digitFamily_apply hD, digitFamily_apply hD]
    exact X.digitPoint_smul c

theorem digitFamily_linearMap_comp [DecidableEq κ] {T : (κ → 𝓞 L) →ₗ[𝓞 L] κ → 𝓞 L} (hT : T.det ≠ 0)
    (le : ∀ k l, LinearMap.toMatrix' T k l ≠ 0 → a k ≤ a l) :
    digitFamily X a (T ∘ φ) = digitFamily X a φ := CenteredFamily.ext fun D hD => by
  rw [digitFamily_apply hD, digitFamily_apply hD, comp_assoc,
    X.digitPoint_linearMap (hD.isLocal.comp φ) hT le]

theorem digitFamily_const_comp [DecidableEq κ] (g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) :
    digitFamily X (fun _ => γ) (g ∘ φ) = digitFamily X (fun _ => γ) φ :=
  digitFamily_linearMap_comp (T := g.toLinearMap) g.isUnit_det'.ne_zero fun _ _ _ => le_rfl

namespace HasIsometricDigits

variable (h : HasIsometricDigits X γ φ)
include h

omit [Fintype Δ] [Nonempty Δ] in
theorem linearEquiv_comp (T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) : HasIsometricDigits X γ (T ∘ φ) :=
  ⟨h.le_one, fun _ hD => (h.hasFullNorm hD).linearMap (T := T.toLinearMap) T.isUnit_det'.ne_zero⟩

theorem digitFamily_sum {ι : Type} {I : Finset ι} {a : ι → κ → DigitProfile}
    (le : ∀ k, (∑ i ∈ I, a i) k ≤ ϱ • γ) :
    digitFamily X (∑ i ∈ I, a i) φ = coneSum I fun i => digitFamily X (a i) φ :=
      CenteredFamily.ext fun _ hD => by
  simp only [CenteredFamily.coneSum_apply, digitFamily_apply hD,
    ((h.hasFullNorm hD).of_le_smul le).digitPoint_sum]

variable (ha : ∀ k, a k ≤ ϱ • γ)
include ha

omit [Fintype Δ] [Nonempty Δ] in
theorem le_smul_one : a ≤ ϱ • 1 :=
  fun k => (ha k).trans (smul_le_smul_of_nonneg_left h.le_one zero_le)

theorem inner_digitFamily (hb : ∀ k, b k ≤ ϱ' • γ) :
    ⟪digitFamily X a φ, digitFamily X b φ⟫ = profileInner a b := by
  have hD := uniform_uniformVariable Δ
  rw [← CenteredFamily.inner_apply _ _ (uniformVariable Δ), digitFamily_apply hD,
    digitFamily_apply hD]
  exact HasFullNorm.inner_digitPoint <| (h.hasFullNorm hD).of_le_smul fun k =>
    add_smul ϱ ϱ' γ ▸ add_le_add (ha k) (hb k)

theorem inner_digitFamily_one : ⟪digitFamily X a φ, 1⟫ = profileMass a := by
  have hD := uniform_uniformVariable Δ
  rw [← CenteredFamily.inner_apply _ _ (uniformVariable Δ), digitFamily_apply hD,
    CenteredFamily.one_apply hD]
  exact HasFullNorm.inner_digitPoint_info ((h.hasFullNorm hD).of_le_smul ha) hD
    (.comp_left .rfl φ)

theorem isCompactlySupported (k : κ) : (a k).IsCompactlySupported :=
  ((h.hasFullNorm (uniform_uniformVariable Δ)).of_le_smul ha).isCompactlySupported k

theorem inner_digitFamily_nonneg (x : CenteredFamily X Δ) : 0 ≤ ⟪digitFamily X a φ, x⟫ := by
  have hD := uniform_uniformVariable Δ
  rw [← CenteredFamily.inner_apply _ _ (uniformVariable Δ), digitFamily_apply hD, inner_comm]
  exact ((h.hasFullNorm hD).of_le_smul ha).inner_digitPoint_nonneg (x.isFinitelySupported hD)

end HasIsometricDigits

variable [DecidableEq κ] {n p q : ℕ} {lo hi : ℝ} {ρ : Δ → κ → ℤ}

omit [Fintype Δ] [Nonempty Δ] in
theorem hasIsometricDigits_piIntCastHom (covers : HasWindowModulus p q fun _ : κ => .window n lo hi)
    (uniform : ∀ ⦃D⦄, Uniform D → UniformMod (Pi.basisFun ℤ κ) q (ρ ∘ D)) :
    HasIsometricDigits X (.window n lo hi) (piIntCastHom κ L ∘ ρ) :=
  ⟨DigitProfile.window_le_one _ _ _, fun _ hD => covers.hasFullNorm_intCast (uniform hD)⟩

theorem digitFamily_window_leastResidue [NeZero q] (fills : IsWindowSum p q (.window n lo hi)) :
    digitFamily X (fun _ => .window n lo hi) (piIntCastHom κ L ∘ leastResidue (q := q)) = 1 :=
      CenteredFamily.ext fun _ hE => by
  rw [digitFamily_apply hE, CenteredFamily.one_apply hE, leastResidue_eq]
  exact fills.digitPoint_eq_info (C := .intCoordinates L κ) _ hE

end Laws

omit [Fintype Δ] [Nonempty Δ] in
theorem digitPoint_add_coneAdd_info {Δ' : Type} [Fintype Δ'] [Nonempty Δ'] {φ : Δ' → κ → 𝓞 L}
    {t : Δ → κ → 𝓞 L} {E D} (hP : Uniform (pair E D)) (hφ : HasIsometricDigits X γ φ)
    (hb : ∀ k, b k ≤ ϱ • γ)
    {π : Δ → α} (hπ : t.FactorsThrough π) : digitPoint b (φ ∘ E + t ∘ D) ∔ ϱ • info X (π ∘ D) =
      digitFamily X b φ E ∔ ϱ • info X (π ∘ D) := by
  rw [digitFamily_apply hP.fst]
  exact HasFullNorm.digitPoint_add_coneAdd_info ((hφ.hasFullNorm hP.fst).of_le_smul hb)
    (hP.independent.comp φ π)
    (hπ.comp_right D) (hφ.le_smul_one hb)

variable {φ : Γ → κ → 𝓞 L} {t : Δ → κ → 𝓞 L} {E : SampleSpace → Γ} {D : SampleSpace → Δ}

omit [Fintype Δ] [Nonempty Δ] in
theorem HasSmallCarry.dist_digitFamily_le (adds : HasSmallCarry e φ ψ t) (le : a ≤ ϱ • 1)
    (hE : Uniform (pair E D)) :
    dist (digitFamily X a φ (E + ψ ∘ D)) (digitPoint a (φ ∘ E + t ∘ D)) ≤ 4 * ϱ * e := by
  grw [digitFamily_apply (hE.shear ψ).fst, ← adds hE]
  exact X.dist_digitPoint_le_mul_sqrt_entropy (hE.isLocal.comp fun p => φ (p.1 + ψ p.2))
    (hE.isLocal.comp fun p => φ p.1 + t p.2) le

omit [Fintype Γ] [Fintype Δ] [Nonempty Δ] [AddCommGroup Γ] in
theorem HasIsometricDigits.add (h : HasIsometricDigits X γ φ) (t : Δ → κ → 𝓞 L) :
    HasIsometricDigits X γ (φ ∘ Prod.fst + t ∘ Prod.snd) :=
  ⟨h.le_one, fun P (hP : Uniform (pair (Prod.fst ∘ P) (Prod.snd ∘ P))) =>
    (h.hasFullNorm hP.fst).add_of_independent (hP.independent.comp φ t)⟩

section Seen

omit [AddCommGroup Γ]
variable [Nonempty Γ] {y : CenteredFamily X Δ}

theorem HasIsometricDigits.inner_prod_add_le (h : HasIsometricDigits X γ φ) {t'}
    (h' : HasIsometricDigits X γ t')
    (ha : ∀ k, a k ≤ ϱ • γ) (le : b ≤ a) (x : CenteredFamily X Γ) :
    ⟪x.prod y, digitFamily X b (φ ∘ Prod.fst + (t - t') ∘ Prod.snd)⟫ +
      ⟪x.prod y, digitFamily X a (φ ∘ Prod.fst + t ∘ Prod.snd)⟫ ≤
        ⟪y, digitFamily X b t'⟫ + ⟪x, digitFamily X a φ⟫ := by
  obtain ⟨U, D, hP⟩ := exists_uniform_pair Γ Δ
  let V := φ ∘ U + t ∘ D
  let W := t' ∘ D
  let v := X.digitPoint a V
  set p := digitFamily X a φ
  set q := digitFamily X b t'
  let n : CenteredFamily X Δ := ϱ • 1
  have hU : HasFullNorm X a (φ ∘ U) := (h.hasFullNorm hP.fst).of_le_smul ha
  have hV : HasFullNorm X a V := hU.add_of_independent (hP.independent.comp φ t)
  have hW : HasFullNorm X b W := (h'.hasFullNorm hP.snd).of_le_smul fun k => (le k).trans (ha k)
  have unseen (z : CenteredFamily X Δ) : ⟪z D, v⟫ = 0 :=
    (hU.inner_digitPoint_add_nonpos (hP.independent.comp_left φ) (.comp_left .rfl t)
      (z.dependsOnVar hP.snd)).antisymm (hV.inner_digitPoint_nonneg (z.isFinitelySupported hP.snd))
  have regroup (z z' : CenteredFamily X Δ) : z D ∔ z' D ∔ v = z D ∔ (z' D ∔ v) :=
    coneAdd_assoc_of_additive (by simpa [inner_comm v, unseen] using (unseen (z ∔ z')).le)
  have exchange : X.digitPoint b (V - W) ∔ v = q D ∔ v := by
    have obtuse := (unseen q).le
    rw [digitFamily_apply hP.snd] at obtuse ⊢
    exact hW.digitPoint_sub_coneAdd_digitPoint hV le obtuse
  have absorbs : v ∔ n D = p U ∔ n D := by
    simpa [n, hP.snd] using digitPoint_add_coneAdd_info hP h ha (π := id) fun _ _ => congrArg t
  have depends (z : CenteredFamily X Γ) : DependsOnVar (z U) U := z.dependsOnVar hP.fst
  have moved := calc digitPoint b (V - W) ∔ v ∔ n D
    _ = q D ∔ (n D ∔ p U) := by
      rw [exchange, coneAdd_comm, ← regroup, coneAdd_comm (n D), regroup, coneAdd_comm _ v, absorbs,
        coneAdd_comm (p U)]
    _ = (q ∔ n) D ∔ p U := by
      simpa using q.coneAdd_coneAdd n hP.snd hP.swap.independent (.zero U) (depends p)
  calc _ = ⟪y D ∔ x U, digitPoint b (V - W)⟫ + ⟪y D ∔ x U, v⟫ := by
        simp only [← CenteredFamily.inner_apply _ _ (pair U D), CenteredFamily.prod_pair hP,
          digitFamily_apply hP, coneAdd_comm (x U), V, add_sub_assoc]
        rfl
    _ ≤ ⟪y D ∔ x U, digitPoint b (V - W) ∔ v⟫ := inner_add_inner_le ..
    _ ≤ ⟪y, q⟫ + ⟪x U, p U⟫ :=
        y.inner_le_of_coneAdd_smul_one_eq q hP.snd hP.swap.independent (depends x) (depends p) moved
    _ = ⟪y, q⟫ + ⟪x, p⟫ := by rw [CenteredFamily.inner_apply]

theorem HasIsometricDigits.inner_digitFamily_mono (h : HasIsometricDigits X γ φ)
    (ha : ∀ k, a k ≤ ϱ • γ)
    (le : b ≤ a) (x : CenteredFamily X Γ) : ⟪x, digitFamily X b φ⟫ ≤ ⟪x, digitFamily X a φ⟫ := by
  have exchange := h.inner_prod_add_le (t := φ) (y := 0) h ha le x
  grw [inner_comm _ (digitFamily X a _), ← (h.add φ).inner_digitFamily_nonneg ha] at exchange
  simpa [CenteredFamily.prod, ← digitFamily_comap isBalanced_fst] using exchange

theorem HasIsometricDigits.inner_digitFamily_le (h : HasIsometricDigits X γ φ)
    (full : digitFamily X (fun _ => γ) φ = 1)
    (ha : ∀ k, a k ≤ (1 : ℝ≥0) • γ) (x : CenteredFamily X Γ) : ⟪x, digitFamily X a φ⟫ ≤ ⟪x, 1⟫ :=
  full ▸ h.inner_digitFamily_mono (fun _ => (one_smul ..).ge) (by simpa using! ha) x

variable (φ t b y) in
def randomShiftPairing (x : CenteredFamily X Γ := 1) : ℝ :=
  ⟪x.prod y, digitFamily X b (φ ∘ Prod.fst + t ∘ Prod.snd)⟫

theorem randomShiftPairing_comap {Δ' : Type} [Fintype Δ'] [Nonempty Δ'] {π : Δ' → Δ}
    (hπ : IsBalanced π) :
    randomShiftPairing b φ (t ∘ π) (y.comap π hπ) = randomShiftPairing b φ t y := by
  rw [randomShiftPairing, randomShiftPairing,
    ← CenteredFamily.inner_comap _ _ _ (isBalanced_id.prodMap hπ),
    digitFamily_comap]
  simp only [CenteredFamily.prod, CenteredFamily.comap_add, CenteredFamily.comap_comap]
  rfl

variable (h : HasIsometricDigits X γ φ) {τ : Δ → α}
include h

theorem HasIsometricDigits.profileInner_le_inner_prod (hb : ∀ k, b k ≤ ϱ • γ)
    (known : t.FactorsThrough τ) :
    profileInner b (fun _ => γ) ≤ ⟪digitFamily X b (φ ∘ Prod.fst + t ∘ Prod.snd),
      (digitFamily X (fun _ => γ) φ).prod (infoComp X τ)⟫ := by
  let ζ (a) := digitFamily X a (φ ∘ Prod.fst + t ∘ Prod.snd)
  let v : CenteredFamily X (Γ × Δ) := .prod 0 (infoComp X τ)
  have chart : HasIsometricDigits X γ (φ ∘ Prod.fst + t ∘ Prod.snd) := h.add t
  have γ_le (_ : κ) : γ ≤ (1 : ℝ≥0) • γ := (one_smul ..).ge
  have absorbs : (digitFamily X (fun _ => γ) φ).prod (infoComp X τ) = ζ (fun _ => γ) ∔ v := by
    obtain ⟨E, D, hP⟩ := exists_uniform_pair Γ Δ
    refine CenteredFamily.eq_of_apply_eq (pair E D) ?_
    simpa [ζ, v, CenteredFamily.prod_pair hP, digitFamily_apply hP, infoComp_apply _ hP.snd] using!
      (digitPoint_add_coneAdd_info hP h γ_le known).symm
  calc profileInner b (fun _ => γ)
    _ = ⟪ζ b, ζ fun _ => γ⟫ := (chart.inner_digitFamily hb γ_le).symm
    _ ≤ ⟪ζ b, ζ fun _ => γ⟫ + ⟪ζ b, v⟫ :=
        le_add_of_nonneg_right (chart.inner_digitFamily_nonneg hb v)
    _ ≤ ⟪ζ b, ζ (fun _ => γ) ∔ v⟫ := inner_add_inner_le ..
    _ = ⟪ζ b, (digitFamily X (fun _ => γ) φ).prod (infoComp X τ)⟫ := by rw [absorbs]

theorem HasIsometricDigits.randomShiftPairing_le_coneAdd (hb : ∀ k, b k ≤ ϱ • γ)
    (v : CenteredFamily X Δ) :
    randomShiftPairing b φ t y ≤ randomShiftPairing b φ t (y ∔ v) := by
  grw [randomShiftPairing, randomShiftPairing, ← coneAdd_zero 1, ← CenteredFamily.prod_add_prod,
    coneAdd_zero, inner_comm,
    inner_comm (_ ∔ _), ← inner_add_inner_le,
    ← (h.add t).inner_digitFamily_nonneg hb (.prod 0 v), add_zero]

variable (full : digitFamily X (fun _ => γ) φ = 1) (ha : ∀ k, a k ≤ ϱ • γ) (le : b ≤ a)
    {t' : Δ → κ → 𝓞 L}
  (known : (t - t').FactorsThrough τ)
include full ha le known

theorem HasIsometricDigits.randomShiftPairing_add_le_inner (h' : HasIsometricDigits X γ t') :
    randomShiftPairing a φ t y + profileMass b ≤
      ⟪y ∔ infoComp X τ, digitFamily X b t'⟫ + profileMass a := by
  set z := y ∔ infoComp X τ
  have hb (k) := (le k).trans (ha k)
  have difference := calc profileMass b
    _ = ⟪digitFamily X b φ, digitFamily X (fun _ => γ) φ⟫ := by
        rw [full, h.inner_digitFamily_one hb]
    _ = profileInner b fun _ => γ := h.inner_digitFamily hb fun _ => (one_smul ℝ≥0 γ).ge
    _ ≤ ⟪digitFamily X b (φ ∘ Prod.fst + (t - t') ∘ Prod.snd),
          (digitFamily X (fun _ => γ) φ).prod (infoComp X τ)⟫ :=
        h.profileInner_le_inner_prod hb known
    _ = randomShiftPairing b φ (t - t') (infoComp X τ) := by
        rw [full, inner_comm, randomShiftPairing]
    _ ≤ randomShiftPairing b φ (t - t') z := by
        grw [h.randomShiftPairing_le_coneAdd hb y, coneAdd_comm]
  have enlarged : randomShiftPairing a φ t y ≤ randomShiftPairing a φ t z :=
    h.randomShiftPairing_le_coneAdd ha _
  calc randomShiftPairing a φ t y + profileMass b
    _ ≤ randomShiftPairing b φ (t - t') z + randomShiftPairing a φ t z := by
        linarith only [difference, enlarged]
    _ ≤ ⟪z, digitFamily X b t'⟫ + ⟪1, digitFamily X a φ⟫ := h.inner_prod_add_le h' ha le 1
    _ = ⟪z, digitFamily X b t'⟫ + profileMass a := by rw [inner_comm 1, h.inner_digitFamily_one ha]

theorem HasIsometricDigits.randomShiftPairing_add_le :
    randomShiftPairing a φ t y + profileMass b ≤ randomShiftPairing b φ t'
      (y ∔ infoComp X τ) + profileMass a := by
  let σ := Prod.map (id : Γ → Γ) τ
  have determines : (t ∘ Prod.snd - (φ ∘ Prod.fst + t' ∘ Prod.snd)).FactorsThrough σ := by
    intro p q same
    obtain ⟨left : p.1 = q.1, right⟩ := Prod.mk.inj same
    simpa [left, ← sub_sub, sub_right_comm _ (φ _)] using known right
  obtain ⟨E, D, hP⟩ := exists_uniform_pair Γ Δ
  have info_eq : infoComp X σ = .prod 1 (infoComp X τ) :=
    CenteredFamily.eq_of_apply_eq (pair E D) <| by
    rw [CenteredFamily.prod_pair hP, infoComp_apply _ hP, CenteredFamily.one_apply hP.fst,
      infoComp_apply _ hP.snd]
    exact info_pair (hP.independent.comp id τ)
  have sum_eq : y.comap _ isBalanced_snd ∔ infoComp X σ = .prod 1 (y ∔ infoComp X τ) := by
    rw [info_eq, show y.comap _ isBalanced_snd = .prod 0 y by simp [CenteredFamily.prod],
      CenteredFamily.prod_add_prod, zero_coneAdd]
  rw [← randomShiftPairing_comap (isBalanced_snd (α := Γ)), randomShiftPairing.eq_def (b := b),
    ← sum_eq]
  exact h.randomShiftPairing_add_le_inner full ha le determines (h.add t')

omit known in
theorem HasIsometricDigits.randomShiftPairing_add_profileMass_le :
    randomShiftPairing a φ t y + profileMass b ≤ randomShiftPairing b φ t y + profileMass a := by
  simpa [infoComp_const] using h.randomShiftPairing_add_le full ha le (τ := fun _ => ())
    (t := t) fun _ _ _ => by simp

omit known le in
theorem HasIsometricDigits.randomShiftPairing_le_inner (h' : HasIsometricDigits X γ t) :
    randomShiftPairing a φ t y ≤ ⟪y, digitFamily X a t⟫ := by
  simpa [infoComp_const] using h.randomShiftPairing_add_le_inner full ha le_rfl (τ := fun _ => ())
    (t := t) (fun _ _ _ => by simp) h'

end Seen

end HeightUpperBound
