import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaRecurrenceStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke.Translates
open Filter Matrix ProP.Family ProP.Family.Varieties
open ProP.Count (Mat)
open ProP.Motives.Subvarieties (riemannForm_mul_self riemannForm_map intCast_mul)

variable {g : ℕ} {ι : ℂ ≃+* ℂ_[2]} {X Y : Mat g ℂ} {M Γ : Mat (g + g) ℤ} {k : ℤ}

theorem symplectic_iff : Mᵀ * riemannForm ℤ g * M = k • riemannForm ℤ g ↔ rosati M * M = k • 1 := by
  have : IsUnit (riemannForm ℤ g) := .of_mul_eq_one (-riemannForm ℤ g) (by simp [riemannForm_mul_self])
  rw [← riemannForm_mul_rosati, mul_assoc, ← mul_smul_one, this.mul_right_inj]

theorem mul_rosati (hk : k ≠ 0) (h : rosati M * M = k • 1) : M * rosati M = k • 1 := by
  have : M.det ≠ 0 := right_ne_zero_of_mul (a := (rosati M).det) <| by
    rw [← det_mul, h, det_smul]
    simp [hk]
  refine (isRegular_of_isLeftRegular_det (mul_right_injective₀ this)).right ?_
  simp only [mul_assoc, h, mul_smul_one, smul_one_mul]

theorem rosati_mul_eq_one (h : IsOddSymplectic Γ 1) : rosati Γ * Γ = 1 :=
  rosati_mul_self_of_symplectic (by simpa using h.symplectic)

theorem mul_rosati_eq_one (h : IsOddSymplectic Γ 1) : Γ * rosati Γ = 1 := mul_eq_one_comm.1 (rosati_mul_eq_one h)

theorem exists_isHom (h : IsOddSymplectic Γ 1) (hX : IsPeriodMatrix X) : ∃ X', IsPeriodMatrix X' ∧ IsHom X' X Γ := by
  have : (rosati Γ)ᵀ * riemannForm ℤ g * rosati Γ = riemannForm ℤ g := by
    rw [← riemannForm_mul_rosati, rosati_rosati, mul_assoc, mul_rosati_eq_one h, mul_one]
  obtain ⟨X', A, hX', -, -, e⟩ := MumfordTateTateForms.AH.exists_act (β := rosati Γ) this hX
  exact ⟨X', hX', rosati_rosati Γ ▸ isHom_rosati hX hX' ⟨A, e⟩⟩

theorem exists_mul_eq {Y' : Mat g ℂ} {M' K : Mat (g + g) ℤ} (hk : k ≠ 0) (hM : rosati M * M = k • 1)
    (hM' : rosati M' * M' = k • 1) (congr : M' = M + (32 * k) • K) (hX : IsPeriodMatrix X)
    (hY : IsPeriodMatrix Y) (hom : IsHom X Y M) (hom' : IsHom X Y' M') :
    ∃ δ, IsOddSymplectic δ 1 ∧ IsHom Y Y' δ ∧ δ * M = M' := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + 32 • (K * rosati M) := ⟨_, rfl⟩
  have e : k • δ = M' * rosati M := by
    rw [hδ, congr, add_mul, mul_rosati hk hM, smul_mul_assoc]
    module
  have cancel := smul_right_injective (Mat (g + g) ℤ) hk
  have unitary : rosati δ * δ = 1 := cancel <| cancel <| by
    dsimp only
    rw [← mul_smul, ← smul_mul_smul_comm, ← rosati_smul, e, rosati_mul, rosati_rosati, mul_assoc,
      ← mul_assoc _ M', hM', smul_one_mul, mul_smul_comm, mul_rosati hk hM]
  refine ⟨δ, ⟨odd_one, ?_, _, by rw [hδ, one_smul]⟩,
    isHom_of_smul hk (e ▸ isHom_mul hom' (isHom_rosati hX hY hom)), cancel ?_⟩
  · simp [← riemannForm_mul_rosati, mul_assoc, unitary]
  · dsimp only
    rw [← smul_mul_assoc, e, mul_assoc, hM, mul_smul_one]

theorem thetaGerm_ofReal (β : Quarter g) (x : Fin (g + g) → ℝ) : thetaGerm X 1 0 β (fun i => x i) = coord X x β := by
  simp [thetaGerm, complexWeyl, coord, ProP.Reduction.dotProduct_riemannForm_mulVec, complexTheta, theta]

theorem coeff_zero_thetaJet_eq_torsionPoint (T N m β) : (thetaJet X T N m β).coeff 0 = torsionPoint X N m β := by
  refine (MumfordTateTateForms.taylorCoeff_zero₄ _).trans ?_
  simp [torsionPoint, thetaGerm, complexWeyl, coord, ProP.Reduction.dotProduct_riemannForm_mulVec,
    complexTheta, theta]

theorem exists_coord_eq_igusa_transformation (law : MumfordIsogenyFormula₂) (h : IsOddSymplectic Γ 1) (hX : IsPeriodMatrix X)
    (hY : IsPeriodMatrix Y) (hom : IsHom X Y Γ) :
    ∃ κ ≠ (0 : ℂ), ∀ x β, coord Y (Γ.map Int.cast *ᵥ x) β = κ * coord X x β := by
  obtain ⟨κ, hκ, H⟩ := law g 1 Γ X Y h hX hY hom
  refine ⟨κ, hκ, fun x β => ?_⟩
  rw [← thetaGerm_ofReal, ← thetaGerm_ofReal, ← H, Fintype.sum_unique]
  congr 1 <;> ext <;> simp [mulVec, dotProduct]

theorem torsionPoint_mulVec (N m) :
    torsionPoint X N (Γ *ᵥ m) = coord X (Γ.map Int.cast *ᵥ fun i => 8 * m i / N) := by
  rw [torsionPoint]
  refine congrArg (coord X) (funext fun i => ?_)
  simp only [mulVec, dotProduct, Int.cast_sum, Finset.mul_sum, Finset.sum_div, map_apply, Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (ι) in
def IsNear (δ : ℝ) (u v : Quarter g → ℂ) : Prop := ∃ c : ℂ, ∀ β, ‖ι (u β - c * v β)‖ ≤ δ

namespace IsNear
variable {δ δ' : ℝ} {u u' v v' : Quarter g → ℂ}

theorem mono (h : IsNear ι δ u v) (le : δ ≤ δ') : IsNear ι δ' u v := h.imp fun _ h β => (h β).trans le

theorem of_eq_smul (h : IsNear ι δ u v) (e : ∃ c : ℂ, v = c • v') : IsNear ι δ u v' := by
  obtain ⟨⟨a, h⟩, c, rfl⟩ := And.intro h e
  exact ⟨a * c, by simpa only [mul_assoc] using! h⟩

theorem total (h : IsNear ι δ u v) (h' : IsNear ι δ u' v) : IsNear ι δ u u' ∨ IsNear ι δ u' u := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  wlog le : ‖ι a‖ ≤ ‖ι b‖ generalizing u u' a b
  · exact (this b h' a h (le_of_not_ge le)).symm
  have e : a / b * b = a := div_mul_cancel_of_imp fun h => by simpa [h] using le
  refine .inl ⟨a / b, fun β => ?_⟩
  rw [show u β - a / b * u' β = u β - a * v β + -(a / b * (u' β - b * v β)) by linear_combination -v β * e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h β) ?_)
  rw [map_neg, norm_neg, map_mul, norm_mul, map_div₀, norm_div]
  exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ le (norm_nonneg _))).trans (h' β)

end IsNear

variable (ι) in
def LabelsAreNearest : Prop :=
  ∀ (g : ℕ) (X : Mat g ℂ), 0 < g → IsPeriodMatrix X → GoodReduction (ι : ℂ →+* ℂ_[2]) X → ∀ ε > (0 : ℝ),
    ∃ δ > (0 : ℝ), ∀ Y, IsPeriodMatrix Y → IsNear ι δ (null X) (null Y) → ∃ y : Transport ι ε X Y,
      ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ a m m', IsNear ι δ (torsionPoint X (l ^ a) m) (torsionPoint Y (l ^ a) m') →
        Int.cast ∘ m' = (y.tate l).map (PadicInt.toZModPow a) *ᵥ (Int.cast ∘ m)

theorem labelsAreNearest (exist : TransportsExist ι) (regular : TransportsAreRegular ι)
    (near : TransportsAreNear ι) (apart : Model.OddPointsAreApart ι) : LabelsAreNearest ι := by
  intro g X hg hX good ε hε
  obtain ⟨δ₁, hδ₁, apart⟩ := apart g X hX good
  obtain ⟨C, near⟩ := near g X hg hX
  obtain ⟨ε₁, hε₁, near⟩ := near δ₁ hδ₁
  obtain ⟨ε₂, hε₂, regular⟩ := regular g X hg hX
  obtain ⟨δ₂, hδ₂, exist⟩ := exist g X hg hX (ε ⊓ (ε₁ ⊓ ε₂)) (by positivity)
  refine ⟨δ₁ ⊓ δ₂, by positivity, fun Y hY h => ?_⟩
  obtain ⟨c, h⟩ := h.mono inf_le_right
  obtain ⟨y⟩ := exist Y c hY fun β => by simpa only [map_sub, norm_sub_rev] using h β
  replace regular := regular _ (by simp) Y y
  refine ⟨y.mono inf_le_left, fun l hl odd a m m' h => ?_⟩
  rw [show (y.mono inf_le_left).tate l = y.tate l from rfl, regular.map_tate_of_ne_two l odd]
  have hN : Odd (l ^ a) := (hl.out.odd_of_ne_two odd).pow
  generalize l ^ a = N at h hN
  have unit : IsUnit ((y.label N).map (Int.cast : ℤ → ZMod N)) :=
    .of_mul_eq_one_right _ <| rosati_mul_self_of_symplectic <| by
      simpa only [intCast_mul, riemannForm_map, transpose_map] using regular.label_symplectic N hN
  obtain ⟨n, hn⟩ := (mulVec_surjective_iff_isUnit.2 unit).comp ZMod.intCast_surjective.comp_left (Int.cast ∘ m')
  have h' : IsNear ι δ₁ (torsionPoint X N n) (torsionPoint Y N (y.label N *ᵥ n)) := ⟨y.scalar, fun β => by
    rw [map_sub, norm_sub_rev, ← map_sub]
    simpa only [coeff_zero_thetaJet_eq_torsionPoint, map_zero, pow_zero, mul_one] using! near Y (y.mono (by simp)) N hN n β 0⟩
  replace h' := h'.of_eq_smul (torsionPoint_congr (m' := m') hY fun i =>
    ((Int.castRingHom (ZMod N)).map_mulVec _ _ i).trans (congrFun hn i))
  refine hn.symm.trans (congrArg (mulVec _) (funext fun i => ?_))
  obtain ⟨c, h⟩ | ⟨c, h⟩ := h'.total (h.mono inf_le_left)
  exacts [apart N _ _ c hN h i, (apart N _ _ c hN h i).symm]

structure IsMarking (X : Mat g ℂ) (X' : ℕ → Mat g ℂ) (Γ : ℕ → Mat (g + g) ℤ) : Prop where
  isPeriodMatrix : ∀ j, IsPeriodMatrix (X' j)
  isHom : ∀ j, IsHom (X' j) X (Γ j)
  symplectic : ∀ j, IsOddSymplectic (Γ j) 1
  cauchy : ∀ N : ℕ, N ≠ 0 → ∃ j₀, ∀ j ≥ j₀, ∃ K, Γ j = Γ j₀ + N • K

theorem exists_transport (law : MumfordIsogenyFormula₂) (nearest : LabelsAreNearest ι) {X' Γ} (hg : 0 < g)
    (hX : IsPeriodMatrix X) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) X) (h : IsMarking X X' Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (Y' : ℕ → Mat g ℂ) (M : Mat (g + g) ℤ) (k : ℤ), 0 < k → rosati M * M = k • 1 →
      (∀ j, IsPeriodMatrix (Y' j)) → (∀ j, IsHom (X' j) (Y' j) M) →
      (∀ N, Odd N → ∀ m, ∀ᶠ j in atTop, IsNear ι δ (torsionPoint X N (Γ j *ᵥ m)) (torsionPoint (Y' j) N m)) →
      ∃ (Y : _) (y : Transport ι ε X Y) (ψ : _), IsHom X Y ψ ∧ rosati ψ * ψ = k • 1 ∧
        ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ a, ∀ᶠ j in atTop, (ψ * Γ j).map Int.cast =
          (y.tate l).map (PadicInt.toZModPow a) * (Γ j * M).map (Int.cast : ℤ → ZMod (l ^ a)) := by
  obtain ⟨δ, hδ, nearest⟩ := nearest g X hg hX good ε hε
  refine ⟨δ, hδ, fun Y' M k hk hM hY hom near => ?_⟩
  lift k to ℕ using hk.le
  obtain ⟨j₁, cauchy⟩ := h.cauchy (32 * k) (by omega)
  obtain ⟨j₀, le, near₀⟩ := ((eventually_ge_atTop j₁).and (near 1 odd_one 0)).exists
  obtain ⟨y, hy⟩ := nearest _ (hY j₀) (by simpa [torsionPoint, null, ← Pi.zero_def] using near₀)
  have mul {A B : Mat (g + g) ℤ} (hA : rosati A * A = (k : ℤ) • 1) (hB : rosati B * B = 1) :
      rosati (A * B) * (A * B) = (k : ℤ) • 1 := by
    rw [rosati_mul, mul_assoc, ← mul_assoc _ A, hA, smul_one_mul, mul_smul_comm, hB]
  have homψ := isHom_mul (hom j₀) (isHom_rosati (h.isPeriodMatrix j₀) hX (h.isHom j₀))
  have hψ := mul (B := rosati (Γ j₀)) hM (by rw [rosati_rosati, mul_rosati_eq_one (h.symplectic j₀)])
  refine ⟨_, y, _, homψ, hψ, fun l hl odd a => ?_⟩
  filter_upwards [eventually_ge_atTop j₁,
    eventually_all.2 fun i => near (l ^ a) (hl.out.odd_of_ne_two odd).pow (M.col i)] with j le' near
  obtain ⟨K, hK⟩ : ∃ K, Γ j = Γ j₀ + (32 * k : ℤ) • K := by
    obtain ⟨⟨K, e⟩, K', e'⟩ := And.intro (cauchy j le') (cauchy j₀ le)
    exact ⟨K - K', by rw [e, e']; module⟩
  obtain ⟨η, hη, homη, e⟩ := exists_mul_eq (K := M * rosati (Γ j₀) * K) hk.ne' hM
    (mul hψ (rosati_mul_eq_one (h.symplectic j)))
    (by rw [hK, mul_add, mul_smul_comm, mul_assoc M, rosati_mul_eq_one (h.symplectic j₀), mul_one])
    (h.isPeriodMatrix j) (hY j) (hom j) (isHom_mul homψ (h.isHom j))
  obtain ⟨κ, hκ, law⟩ := exists_coord_eq_igusa_transformation law hη (hY j) (hY j₀) homη
  rw [← e]
  ext i' i
  refine congrFun (hy l odd a _ (η *ᵥ M.col i) ((near i).of_eq_smul ⟨κ⁻¹, funext fun β => ?_⟩)) i'
  rw [torsionPoint_mulVec, Pi.smul_apply, law, smul_eq_mul, inv_mul_cancel_left₀ hκ, torsionPoint]

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke.Translates
