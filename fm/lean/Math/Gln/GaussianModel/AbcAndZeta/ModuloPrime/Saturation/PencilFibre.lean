import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Saturation.LeastSaturatingFamily
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {G : GaussianModel K}
  [G.IsModP p] {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {f f' : CenteredFamily G.M.Filtration Γ}

local notation "ℙ" => primeFieldPoint p K

variable (p G) in
include G in
theorem exists_pow_eq_add_one : ∃ t : K, t ^ p = t + 1 :=
  (IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p (-1) 1 1 dvd_rfl
    (Fact.out : p.Prime).two_le one_ne_zero).imp fun _ root => by linear_combination -root

local notation "t" => Exists.choose (exists_pow_eq_add_one p G)
local notation "ht" => Exists.choose_spec (exists_pow_eq_add_one p G)
local notation "τ" => shearHom (AddMonoidHom.id Γ)

local notation "c" => leastSaturating p f
local notation "b" => (p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)

local notation "n" => translates (multiples p (-AddMonoidHom.id Γ)) c b c

variable (p f) in
abbrev pencilFibre : CenteredFamily G.M.Filtration (Γ × Γ) := harderNarasimhanFibre ℙ n (t : K)

local notation "η" => pencilFibre p

variable [f.IsSelfAbsorbing]

theorem pencilFibre_mono [f'.IsSelfAbsorbing] (le : f ≤ f') : η f ≤ η f' := by
  have carry : f.restrict (nsmulAddMonoidHom p) ≤ f'.restrict (nsmulAddMonoidHom p) :=
    restrict_leAlong_iff.2 (.of_le_left le leAlong_joinAlong_left)
  have fibres : LeAlong _ (η f) (η f') := harderNarasimhanFibre_translates_leAlong (χ := 0)
    le.leastSaturating (carry.smul p) le.leastSaturating (by simp)
  exact fibres.congr (by simp)

theorem pencilFibre_smul_leAlong : LeAlong τ (η ((p : ℝ≥0) • f)) ((p : ℝ≥0) • η f) := by
  let e : OnePoint (ZMod p) ≃ OnePoint (ZMod p) := (Equiv.addRight 1).optionCongr
  have nodes : ∀ s, (ℙ s).map (1 * · + 1) = ℙ (e s) :=
    OnePoint.rec rfl fun s => congrArg OnePoint.some (by simp [-ZMod.castHom_apply])
  have moved := calc η ((p : ℝ≥0) • f)
    _ = harderNarasimhanFibre ℙ ((p : ℝ≥0) • n ·) (t : K) := by
      unfold pencilFibre
      congr! with s
      cases s <;>
        simp [translates, prod, smul_coneAdd, leastSaturating_smul, smul_joinAlong, ← comap_smul]
    _ = (p : ℝ≥0) • harderNarasimhanFibre ℙ n (1 * t + 1 : K) := by
      simpa [ht, RationalMap.pow_apply] using! harderNarasimhanFibre_pullback _ (.some t)
        (RationalMap.hasFibres_pow_char (map_pow_primeFieldPoint (p := p) (K := K) 1))
    _ = (p : ℝ≥0) • harderNarasimhanFibre ℙ (n <| e ·) (t : K) := by
      rw [harderNarasimhanFibre_comp_equiv _ _ one_ne_zero 1 e nodes]
  have carries : LeAlong (p • ·) c b :=
    .of_le_left leastSaturating_le (leAlong_joinAlong_left.smul p)
  have node (s : ZMod p) : LeAlong τ (n (s + 1 :)) (n s) := by
    obtain ⟨k, carry⟩ : (p : ℤ) ∣ s.val + 1 - (s + 1).val :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (by simp)
    have absorbs : LeAlong (fun (A, B) => (A + k • p • B, B)) (prod c b) (prod c b) :=
      (le_self.prod_right (carries.zsmul k)).prod_left le_self.prod_snd
    refine absorbs.comap (shearHom _) _ _ (funext fun (A, B) => Prod.ext ?_ rfl)
    show A + B + (s + 1).val • -B = A + s.val • -B + k • p • B
    linear_combination (norm := module) carry • B
  have infty : LeAlong τ (prod 0 c) (prod 0 c) := LeAlong.zero_left.prod_left le_self.prod_snd
  rw [moved]
  exact .smul (.harderNarasimhanFibre ℙ _ (OnePoint.rec infty node)) p

local notation "𝔸" => artinSchreierPoint ht

theorem saturates_pencilFibre :
    Saturates 𝔸 (fun v => multiples p (.fst Γ Γ) v.1 + multiples p (.snd Γ Γ) v.2) f (η f) := by
  refine .harderNarasimhanFibre ht (OnePoint.rec (fun i => ?vertical) fun s j => ?sloped)
  case vertical =>
    exact saturates_leastSaturating.mono_right (g := .snd Γ Γ) le_self.prod_snd
      (multiples p (.fst Γ Γ) i) fun _ _ => add_comm ..
  choose k carry using fun i : ZMod p => show (p : ℤ) ∣ (j - s * i).val - (j.val - s.val * i.val)
    from (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (by simp)
  have absorbed : Saturates ℙ (k · • nsmulAddMonoidHom p) f b := by
    simpa using Saturates.of_leAlong (ν := ℙ) fun i => leAlong_joinAlong_left.zsmul (k i)
  have both : Saturates ℙ (fun i => (multiples p (.id Γ) i).coprod (k i • nsmulAddMonoidHom p)) f
      (prod c b) := saturates_leastSaturating.prod absorbed
  refine both.mono_right (g := shearHom _) (le_self.comap_right _) (j.val • .snd Γ Γ)
    fun i (A, B) => ?_
  show i.val • (A + s.val • -B) + k i • p • B + j.val • B = i.val • A + (j - s * i).val • B
  linear_combination (norm := module) -carry i • B

theorem smul_leastSaturating_le_restrict : (p : ℝ≥0) • c ≤ (η f).restrict (.inl Γ Γ) := by
  set r := (η f).restrict (.inl Γ Γ)
  have plane : Saturates 𝔸 (multiples p (.id Γ) ∘ Prod.fst) f r :=
    saturates_pencilFibre.mono_right leAlong_joinAlong_left 0 (by simp [-ZMod.natCast_val])
  obtain ⟨_, cover⟩ := exists_hasFibres_artinSchreierPoint ht
  have line : Saturates ℙ (multiples p (.id Γ)) f ((p : ℝ≥0)⁻¹ • r) :=
    (saturates_iff_of_hasFibres cover).1 (by simpa [NeZero.ne p] using plane)
  simpa [NeZero.ne p] using smul_le_smul line.leastSaturating_le p

theorem meetAlong_pencilFibre_leAlong :
    LeAlong (AddMonoidHom.inr Γ Γ) ((η f).meetAlong 0 (.inl Γ Γ)) (c ∔ (p : ℝ≥0) • b) := by
  rw [meetAlong_eq_of_le_restrict (f := c) (by simpa using smul_leastSaturating_le_restrict),
    ZMod.card]
  exact LeAlong.zero_left.prod_left le_self

theorem saturates_leastSaturating_self (killed : f.restrict (nsmulAddMonoidHom p) = 0) :
    Saturates ℙ (multiples p (-.id Γ)) c c :=
  .of_le_restrict (s := (t : K))
    (by simpa [pencilFibre, killed] using smul_leastSaturating_le_restrict (f := f))

end ModP.CenteredFamily
