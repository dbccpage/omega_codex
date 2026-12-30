import Gln.ForMathlib.Probability.SmallCarry
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.ProjectionsAndTails
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.OrdersOfMagnitude
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ModP FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight

def DigitWeight.DependsOnHeavier {n : ℕ} {R σ τ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (g : (σ → R) →ₗ[R] τ → R) (a : τ → DigitWeight n) (c : σ → DigitWeight n) : Prop :=
  ∀ t α, g.toMatrix' t α ≠ 0 → a t ≤ c α

namespace HeightScales

open DigitWeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n) {σ τ β : Type}
  [Fintype σ] [Fintype τ] {Z : SampleSpace → β}

variable (σ) in
@[ext] structure DigitUniformTuple where
  toFun : SampleSpace → σ → 𝓞 F
  hasFullNorm : S.HasFullNorm (fun _ => .window n 2⁻¹ (3 / 2)) toFun

instance :
    CoeFun (S.DigitUniformTuple σ) fun _ => SampleSpace → σ → 𝓞 F := ⟨DigitUniformTuple.toFun⟩

variable (τ) in
theorem exists_independent_mem_ball [DecidableEq τ] (hZ : IsLocal Z) :
    ∃ T : S.DigitUniformTuple τ, Independent T Z ∧
      (∀ ω b, T ω b ∈ Subring.logHouseBall ⊥ (S.U / 2)) ∧
      S.HasFullNorm (fun _ => .window n 2⁻¹ (9 / 2)) T ∧ ∀ P : τ → Prop,
        Independent (fun ω (b : {b // P b}) => T ω b) fun ω (b : {b // ¬P b}) => T ω b := by
  obtain ⟨B, hB, fresh⟩ := hZ.exists_uniform_independent (τ → ZMod (3 ^ (n * 2)))
  have full : S.HasFullNorm (fun _ => .window n 2⁻¹ (9 / 2)) fun ω b => ((B ω b).val : 𝓞 F) := by
    convert hasFullNorm_window_val Nat.prime_three (l := 2⁻¹) (by norm_num) hB
    norm_num
  have side_le : (3 : ℝ) ^ (n * 2) ≤ Real.exp (S.U / 2) :=
    calc _ ≤ (S.W : ℝ) := (pow_mul' ..).trans_le (S.pow_le_W S.scales.le_monomial)
      _ ≤ S.U / 2 := S.scales.le_monomial
      _ ≤ _ := by linarith [Real.add_one_le_exp (S.U / 2)]
  let lift {ι : Type} (k : ι → ZMod (3 ^ (n * 2))) (b : ι) : 𝓞 F := (k b).val
  have small (ω b) : lift (B ω) b ∈ Subring.logHouseBall ⊥ (S.U / 2) :=
    Subring.natCast_mem_logHouseBall (side_le.trans' (mod_cast (B ω b).val_le))
  let T : S.DigitUniformTuple τ :=
    ⟨lift ∘ B, full.of_le fun _ => DigitProfile.window_mono le_rfl (by norm_num)⟩
  exact ⟨T, fresh.comp_left lift, small, full, fun P => (hB.independent_parts P).comp lift lift⟩

structure IsModerate (A : σ → DigitWeight n) : Prop where
  card_le : Fintype.card σ ≤ S.U
  le : ∀ α, A α ≤ (S.U : ℝ≥0) • low n n

variable {S} in
theorem IsModerate.le_smul_window {A : σ → DigitWeight n} (h : S.IsModerate A) (α) :
    (A α).1 ≤ (S.U * 2 : ℝ≥0) • .window n 2⁻¹ (3 / 2) := by
  grw [Subtype.coe_le_coe.2 (h.le α), Submodule.coe_smul, low_le_smul_window, smul_smul]

namespace DigitUniformTuple

variable {S} (E : S.DigitUniformTuple σ) {A A' : σ → DigitWeight n}

theorem isLocal : IsLocal E := E.hasFullNorm.isLocal

def addComp (indep : Independent E Z) (f : β → σ → 𝓞 F) : S.DigitUniformTuple σ :=
  ⟨E + f ∘ Z, E.hasFullNorm.add_of_independent (indep.comp id f)⟩

def map (T : (σ → 𝓞 F) →ₗ[𝓞 F] σ → 𝓞 F) (det : T.det ≠ 0) : S.DigitUniformTuple σ :=
  ⟨T ∘ E, E.hasFullNorm.linearMap det⟩

def restrict (i : τ ↪ σ) : S.DigitUniformTuple τ :=
  ⟨(E · ∘ i), E.hasFullNorm.comp_of_injective i.injective⟩

omit [NumberField F] in
theorem det_pi_smul_proj_ne_zero {c : σ → 𝓞 F} (ne : ∀ α, c α ≠ 0) :
    (LinearMap.pi fun α => (c α • .id : 𝓞 F →ₗ[𝓞 F] 𝓞 F) ∘ₗ .proj α).det ≠ 0 := by
  simpa [LinearMap.det_pi, prod_eq_zero_iff] using ne

def mul (c : σ → 𝓞 F) (ne : ∀ α, c α ≠ 0) : S.DigitUniformTuple σ where
  toFun ω α := c α * E ω α
  hasFullNorm := E.hasFullNorm.linearMap (det_pi_smul_proj_ne_zero ne)

variable (A) in
def point : S.Cone := S.digitPoint (A ·) E

instance : IsCentered (E.point A) := inferInstanceAs (IsCentered (S.digitPoint ..))

variable (A) in
theorem hasFullNorm_weight : S.HasFullNorm (A ·) E :=
  let ⟨_, le⟩ := exists_le_smul_window (isSupportedIn <| A ·)
  E.hasFullNorm.of_le_smul le

theorem point_smul (t : ℝ≥0) : E.point (t • A) = t • E.point A := S.digitPoint_smul (a := (A ·)) t

theorem point_zero : E.point 0 = 0 := by
  simpa [EuclideanCone.zero_smul] using E.point_smul (A := 0) 0

theorem point_add : E.point (A + A') = E.point A ∔ E.point A' :=
  HasFullNorm.digitPoint_add (a := (A ·)) (b := (A' ·)) (E.hasFullNorm_weight (A + A'))

theorem inner_point : ⟪E.point A, E.point A'⟫ = profileInner (A ·) (A' ·) :=
  HasFullNorm.inner_digitPoint (E.hasFullNorm_weight (A + A'))

theorem norm_point_sq : ‖E.point A‖ ^ 2 = profileInner (A ·) (A ·) :=
  (E.hasFullNorm_weight A).norm_sq_eq

theorem point_restrict_comp (i : τ ↪ σ) (zero : ∀ α ∉ Set.range i, A α = 0) :
    (E.restrict i).point (A ∘ i) = E.point A :=
  S.digitPoint_comp (a := (A ·)) i E.isLocal fun α off => congrArg _ (zero α off)

theorem point_map [DecidableEq σ] {T : (σ → 𝓞 F) →ₗ[𝓞 F] σ → 𝓞 F} {det}
    (h : DependsOnHeavier T A A) : (E.map T det).point A = E.point A :=
  S.digitPoint_linearMap E.isLocal det h

theorem point_congr {E E' : S.DigitUniformTuple σ} (h : ∀ α, A α ≠ 0 → ∀ ω, E ω α = E' ω α) :
    E.point A = E'.point A := by
  classical
  have eq : E.restrict (.subtype (A · ≠ 0)) = E'.restrict (.subtype (A · ≠ 0)) :=
    DigitUniformTuple.ext (funext₂ fun ω α => h α α.2 ω)
  simp only [← point_restrict_comp _ (.subtype (A · ≠ 0)) (A := A) (by simp), eq]

theorem point_mul [DecidableEq σ] (c ne) : (E.mul c ne).point = E.point :=
  funext fun A => E.point_map (det := det_pi_smul_proj_ne_zero ne)
    (by simp +contextual [DependsOnHeavier, Pi.single_apply])

theorem point_single [DecidableEq σ] (α : σ) (a : DigitWeight n) :
    E.point (Pi.single α a) = (E.restrict (.punit α)).point fun _ => a := by
  rw [← E.point_restrict_comp (.punit α) fun β off => by
    simp [show β ≠ α from fun eq => off ⟨(), eq.symm⟩]]
  simp [Function.comp_def, Function.Embedding.punit]

theorem dependsOnVar_point : DependsOnVar (E.point A) E := dependsOnVar_digitPoint

theorem absorbsTranslation [DecidableEq σ] [DecidableEq τ] {B : τ → DigitWeight n}
    {g : (σ → 𝓞 F) →ₗ[𝓞 F] τ → 𝓞 F} (reads : DependsOnHeavier g B A) :
    S.AbsorbsTranslation (B ·) (g ∘ E) (S.reduce (E.point A)) :=
  (E.hasFullNorm_weight A).absorbsTranslation.comp g reads

theorem norm_point_le (h : S.IsModerate A) : ‖E.point A‖ ≤ S.U ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [norm_point_sq, profileInner_self_le_card_mul h.le, h.card_le, NNReal.coe_natCast]
  exact S.scales.le_monomial

theorem dist_point_truncate_le [DecidableEq σ] (h : S.IsModerate A) :
    dist (E.point A) ((E.point A).truncate (S.U ^ 3)) ≤ 4 * S.U * Real.exp (-S.U) := by
  have range_le : (S.U * 2 : ℝ≥0) * (2 ^ 18 * (Fintype.card σ * n) + 5 + 2 * S.U : ℝ) ≤
      (S.U ^ 3 : ℝ≥0) := by
    grw [h.card_le]
    push_cast
    exact S.scales.le_monomial
  calc _ ≤ 2 * (S.U * 2 : ℝ≥0) * Real.exp (-S.U) :=
        (E.hasFullNorm_weight A).dist_truncate_le (l := 2⁻¹) (by norm_num) h.le_smul_window range_le
    _ = _ := by
        push_cast
        ring

end DigitUniformTuple

end HeightScales

end DigitHeight
