import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Matrix Classical
noncomputable section
namespace ArtinAllFieldsProofs.RefinedCrystallinePoints
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem resDeg_pos (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : 0 < resDeg 𝒦 := by
  obtain ⟨g, hg, f, f0, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open (p := p) (U := 𝒦.fixingSubgroup)
    (IntermediateField.fixingSubgroup_isOpen 𝒦)
  have hne : {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}.Nonempty :=
    ⟨f, f0, g, hg, fun x hx => by simpa using hd x hx⟩
  exact (Nat.sInf_mem hne).1

variable {E : PField p} {B : Dom E} {n : ℕ}

theorem det_unit {G : Type} [Group G] [TopologicalSpace G] {ρ : G → Mat n B} (h : IsLift ρ) (b : B.Pt) (g : G) :
    IsUnit (pt ρ b g).det := by
  have e : (ρ g).map (IsLocalRing.residue B) = 1 := by
    ext i j
    have := h.res g i j
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, Matrix.sub_apply,
      map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hu : IsUnit (IsLocalRing.residue B (ρ g).det) := by
    rw [RingHom.map_det]
    show IsUnit ((ρ g).map (IsLocalRing.residue B)).det
    rw [e, Matrix.det_one]; exact isUnit_one
  have := ((isUnit_map_iff (IsLocalRing.residue B) _).1 hu).map b.f
  rw [RingHom.map_det] at this
  exact this

variable {𝒦 : PField p}

theorem toL_point_val {ρ : 𝒦.fixingSubgroup → Mat n B} (h : IsLift ρ) (b : B.Pt) {g : PadicAbsoluteGaloisGroup₂ p} (hg : g ∈ 𝒦.fixingSubgroup) :
    (toL (pt ρ b) g).val = pt ρ b ⟨g, hg⟩ := by
  simp only [toL, dif_pos hg, dif_pos (det_unit h b ⟨g, hg⟩)]
  rfl

theorem integral_finite_rep_point_of_isLift {ρ : 𝒦.fixingSubgroup → Mat n B} (h : IsLift ρ) (b : B.Pt)
    (hr : PadicHodge.IsRepL 𝒦.fixingSubgroup (toL (pt ρ b))) : Classicality.IsIntegralRepOverFiniteExt 𝒦.fixingSubgroup (toL (pt ρ b)) := by
  obtain ⟨E', -, fd, hE'⟩ := b.finite
  refine ⟨hr, fun g hg s t => ?_, E', fd, fun g hg s t => ?_⟩
  · have h1 : toL (pt ρ b) 1 = 1 := mul_eq_left.1 (by
      rw [← hr.2.1 1 (one_mem _) 1 (one_mem _), one_mul])
    have hi : (toL (pt ρ b) g)⁻¹ = toL (pt ρ b) g⁻¹ := by
      rw [inv_eq_iff_mul_eq_one, ← hr.2.1 g hg g⁻¹ (inv_mem hg), mul_inv_cancel, h1]
    rw [hi, toL_point_val h b hg, toL_point_val h b (inv_mem hg)]
    exact ⟨b.le _, b.le _⟩
  · rw [toL_point_val h b hg]
    exact hE' _

theorem refPt {ρ : 𝒦.fixingSubgroup → Mat n B} (h : IsLift ρ) (b : B.Pt)
    {W : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} (hc : IsCrys 𝒦 W (toL (pt ρ b))) (hW : ∀ δ, StrictMono (W δ))
    {α₀ α : Fin (n + 1) → PadicAlgCl p} (hα : Function.Injective α)
    (he : ∏ l, (Polynomial.X - Polynomial.C (α₀ l)) = ∏ l, (Polynomial.X - Polynomial.C (α l)))
    (hR : Roots 𝒦 (pt ρ b) α₀) : Classicality.IsRefinedCrystallinePoint 𝒦.fixingSubgroup (resDeg 𝒦) W α (toL (pt ρ b)) := by
  refine ⟨integral_finite_rep_point_of_isLift h b hc.1.1, hc.1, fun δ => ⟨hW δ, ?_⟩, hα, ?_⟩
  · obtain ⟨-, hw⟩ := ((PhiModuleTheory.T.deRhamBasis_laws p).dR _ _ _).1 (PadicHodge.W.deRham_of_crystalline hc.1)
    obtain ⟨w, hdb⟩ := hw δ
    have e := (((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ δ w hdb).has hc.1.1).uniq (hc.2 δ)
    obtain ⟨π, hπ⟩ := PeriodModule.WeightCountPermutation.perm_of w (W δ) (hW δ).injective e
    rw [← hπ]
    exact PeriodModule.WeightCountPermutation.deRhamBasis_comp_equiv π hdb
  · obtain ⟨A, hA, hA'⟩ := hR
    exact ⟨A, hA, hA'.trans he⟩

theorem norm_point_principalUnit_eq_one {c : B} {I : Ideal B} (hI : I ≤ IsLocalRing.maximalIdeal B) (hc : c - 1 ∈ I) (b : B.Pt) : ‖b.f c‖ = 1 := by
  have h1 := b.lt _ ((IsLocalRing.mem_maximalIdeal _).1 (hI hc))
  rw [map_sub, map_one] at h1
  have : ‖b.f c - 1 + 1‖ = max ‖b.f c - 1‖ ‖(1 : PadicAlgCl p)‖ :=
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h1.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h1.le] at this
  exact this

theorem roots_inj {N : ℕ} {f : ℕ} (hf : 0 < f) {e : Fin N → ℤ} (he : Function.Injective e) {z : Fin N → PadicAlgCl p}
    (hz : ∀ j, ‖z j‖ = 1) : Function.Injective fun j => (p : PadicAlgCl p) ^ (-((f : ℤ) * e j)) * z j := by
  intro i j hij
  refine he ?_
  have h1 := congrArg norm hij
  simp only [norm_mul, norm_zpow, hz, mul_one] at h1
  have hp : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  rw [hp] at h1
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h2 := zpow_right_injective₀ (a := ((p : ℝ)⁻¹)) (by positivity) (inv_ne_one.2 (by linarith)) h1
  exact mul_left_cancel₀ (by exact_mod_cast hf.ne') (neg_injective h2)

theorem slope_inj (C : Const p) {w : ℕ} (hd : (p ^ 2 - 1) ∣ w) (hw : w = 0 ∨ 2 * (C.h 0 - C.h (Fin.last _)) < w) :
    Function.Injective fun j : Fin C.N => C.h j + if j = Fin.last _ then ((w / 2 : ℕ) : ℤ) else 0 := by
  have hκ : (p ^ 2 - 1) ∣ C.κ := (Dvd.intro_left _ rfl).trans C.dvd_κ
  have h3 : 3 ≤ p ^ 2 - 1 := by
    have := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2
    omega
  have hne : w ≠ 4 * C.b * C.κ + 1 := fun e => by
    have := (Nat.dvd_add_right (hκ.mul_left (4 * C.b))).1 (e ▸ hd)
    have := Nat.le_of_dvd one_pos this
    omega
  have h4 : w = 0 ∨ 4 * (C.b : ℤ) * C.κ + 2 ≤ w := by
    rcases hw with hw | hw
    · exact .inl hw
    · have : ((4 * C.b * C.κ + 1 : ℕ) : ℤ) ≠ w := fun e => hne (by exact_mod_cast e.symm)
      simp only [Const.h, Fin.val_zero, Fin.val_last] at hw
      push_cast at hw this
      right; nlinarith [lt_of_le_of_ne (show 4 * (C.b : ℤ) * C.κ + 1 ≤ w by nlinarith) this]
  have key : ∀ j : Fin C.N, j ≠ Fin.last _ → C.h j ≠ C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ) := by
    intro j hj e
    have h5 : (j : ℕ) < 2 * C.b := by
      have := j.isLt
      have : (j : ℕ) ≠ 2 * C.b := fun h => hj (Fin.ext h)
      unfold Const.N at *
      omega
    simp only [Const.h, Fin.val_last] at e
    push_cast at e
    have h5' : ((j : ℕ) : ℤ) + 1 ≤ 2 * C.b := by exact_mod_cast h5
    have hk : (0 : ℤ) < C.κ := by exact_mod_cast C.κ_pos
    rcases h4 with h4 | h4
    · subst h4; simp at e; rcases e with e | e <;> [omega; exact C.κ_pos.ne' e]
    · have : 2 * (C.b : ℤ) * C.κ < ((w / 2 : ℕ) : ℤ) := by
        have : (w : ℤ) ≤ 2 * ((w / 2 : ℕ) : ℤ) + 1 := by omega
        linarith
      push_cast at this
      nlinarith
  intro i j e
  simp only at e
  by_cases hi : i = Fin.last _ <;> by_cases hj : j = Fin.last _
  · rw [hi, hj]
  · rw [if_pos hi, if_neg hj, hi, add_zero] at e; exact absurd e.symm (key j hj)
  · rw [if_neg hi, if_pos hj, hj, add_zero] at e; exact absurd e (key i hi)
  · rw [if_neg hi, if_neg hj, add_zero, add_zero] at e
    simp only [Const.h] at e
    have := mul_left_cancel₀ (show (C.κ : ℤ) ≠ 0 by exact_mod_cast C.κ_pos.ne') e
    exact Fin.ext (by omega)

theorem hodge_mono (C : Const p) (w : ℕ) (γ : PadicAbsoluteGaloisGroup₂ p) : StrictMono (hodge C w γ) := by
  intro i j hij
  have hj : j ≠ 0 := fun h => by simp [h] at hij
  have hk : (0 : ℤ) < C.κ := by exact_mod_cast C.κ_pos
  have h1 : ((i : ℕ) : ℤ) < (j : ℕ) := by exact_mod_cast hij
  simp only [hodge, hj, false_and, if_false, sub_zero, Const.h]
  split_ifs <;> nlinarith [Int.natCast_nonneg w]

end ArtinAllFieldsProofs.RefinedCrystallinePoints
