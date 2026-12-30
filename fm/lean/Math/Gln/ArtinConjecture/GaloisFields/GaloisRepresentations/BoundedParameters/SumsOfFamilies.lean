import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.InducedEigencharacters
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (WD lf)

section g
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ofForm_sph {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : Sph f.φ := by
  obtain ⟨-, π, -, hR, -⟩ := h
  exact hR.2.2.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩

theorem family_iso_of_ofForm (hM : Main) (hO : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {f : RamanujanSelberg.Form F} {φ ψ : Fam F} (h1 : OfForm r f φ) (h2 : OfForm r f ψ) : IsLocallyIsomorphicFamily φ ψ := by
  have e := (hO.1 a ε r hL F F).2.2.2.2.2
  have hs : ∀ i, Sph ((single f).f i).φ := fun _ => ofForm_sph h1
  obtain ⟨h3, h4⟩ := (hM.comp a ε r hL F (single f) hs).2 φ ((e f φ).2 h1) |>.2.2.2 ψ ((e f ψ).2 h2)
  exact ⟨h3, h4⟩

theorem res_of_family_iso {φ ψ : Fam F} {θ : Fam K} (hf : IsLocallyIsomorphicFamily φ ψ) (hr : Res φ θ) : Res ψ θ := by
  obtain ⟨⟨hre, hco⟩, hn, hiso⟩ := hf
  obtain ⟨h, hfin, h2, h3, h4⟩ := hr
  refine ⟨hn.symm.trans h, fun w e he => ?_, fun w hw hv => by rw [h2, hre], fun w hw hv => by rw [h3, hre],
    fun w hw hv => by rw [h4, hco]⟩
  exact isRes_iso_cast hn h _ _ _ (hfin w e he) (hiso _)
end g

section add
variable {F : Type} [Field F] [NumberField F]

theorem tr_add (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {φ ψ η : Fam F} (h : Add φ ψ η) (v : RamanujanSelberg.Pl F) :
    (η.fin v).tr = (φ.fin v).tr + (ψ.fin v).tr := by
  rw [tr_isSum hR _ _ _ (h.1 v)]
  simp [Fintype.sum_bool, nrm_zero]
  funext w; simp [LocalCorrespondence.LF.nrm]
  all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))

theorem poly_add (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {φ ψ η : Fam F} (h : Add φ ψ η) (h1 : Poly φ) (h2 : Poly ψ) : Poly η := by
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  have hn : η.n = φ.n + ψ.n := ((hR.2.1 F φ ψ η).2 h)
  refine ⟨max B₁ B₂, (hB₁.and hB₂).mono fun v hv w => ?_⟩
  obtain ⟨h1, h2⟩ := hv
  have hq : (1 : ℝ) ≤ RamanujanSelberg.q v := by
    show (1 : ℝ) ≤ ((lf v).q : ℝ); exact_mod_cast (one_lt_q (lf v)).le
  have m1 : RamanujanSelberg.q v ^ (B₁ * |(LocalCorrespondence.LF.deg w : ℝ)|) ≤ RamanujanSelberg.q v ^ (max B₁ B₂ * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
    Real.rpow_le_rpow_of_exponent_le hq (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have m2 : RamanujanSelberg.q v ^ (B₂ * |(LocalCorrespondence.LF.deg w : ℝ)|) ≤ RamanujanSelberg.q v ^ (max B₁ B₂ * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
    Real.rpow_le_rpow_of_exponent_le hq (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  rw [tr_add hR h v, Pi.add_apply, hn]
  push_cast
  calc ‖(φ.fin v).tr w + (ψ.fin v).tr w‖ ≤ ‖(φ.fin v).tr w‖ + ‖(ψ.fin v).tr w‖ := norm_add_le _ _
    _ ≤ φ.n * RamanujanSelberg.q v ^ (B₁ * |(LocalCorrespondence.LF.deg w : ℝ)|) + ψ.n * RamanujanSelberg.q v ^ (B₂ * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
        add_le_add (h1 w) (h2 w)
    _ ≤ φ.n * RamanujanSelberg.q v ^ (max B₁ B₂ * |(LocalCorrespondence.LF.deg w : ℝ)|) + ψ.n * RamanujanSelberg.q v ^ (max B₁ B₂ * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
        add_le_add (mul_le_mul_of_nonneg_left m1 (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg _))
    _ = _ := by ring

theorem mult_add (hWa : WDa) (hWb : WDb) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {φ ψ η : Fam F} (h : Add φ ψ η) (v : RamanujanSelberg.Pl F)
    (t : ℂ) : mult (η.fin v) (normQuasiCharacter t) = mult (φ.fin v) (normQuasiCharacter t) + mult (ψ.fin v) (normQuasiCharacter t) := by
  obtain ⟨c, -, hc⟩ := (hWb (lf v)).1 (normQuasiCharacter t) (isOpen_normQuasiCharacter_eq_one_or_deg_ne_zero t)
  rw [(hWb _).2.1 _ _ c _ hc, (hWb _).2.1 _ _ c _ hc, (hWb _).2.1 _ _ c _ hc]
  let d' : Fin 2 → ℕ := ![φ.n, ψ.n]
  let V' : ∀ j : Fin 2, WD (lf v) (d' j) := @Fin.cases 1 (fun j => WD (lf v) (d' j)) (φ.fin v)
    (fun i => @Fin.cases 0 (fun i => WD (lf v) (d' i.succ)) (ψ.fin v) (fun j => j.elim0) i)
  have e0 : (V' 0).tr = (φ.fin v).tr := rfl
  have e1 : (V' 1).tr = (ψ.fin v).tr := rfl
  have h0 : hom (V' 0) c = hom (φ.fin v) c := rfl
  have h1 : hom (V' 1) c = hom (ψ.fin v) c := rfl
  have := (hWa (lf v)).2.2.2.1 1 2 1 (fun _ => η.n) d' (fun _ => η.fin v) V' c
    (by rw [Fin.sum_univ_two, e0, e1, Fin.sum_univ_one, tr_add hR h v])
  rw [Fin.sum_univ_one, Fin.sum_univ_two, h0, h1] at this
  exact this

theorem functional_add (hM : Main) (hO : Ops) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {φ ψ η : Fam F} (h : Add φ ψ η) (h1 : Functional ε r φ) (h2 : Functional ε r ψ) (p1 : Poly φ) (p2 : Poly ψ) :
    Functional ε r η := by
  rintro η₁ ⟨χ, c, hχ, hc, hT⟩
  obtain ⟨φ₁, hφ₁⟩ := ((hO.1 a ε r hL F F).1 φ c).1
  obtain ⟨ψ₁, hψ₁⟩ := ((hO.1 a ε r hL F F).1 ψ c).1
  have hA := (hO.2.2.1 F F).2.2.2.1 φ ψ η c φ₁ ψ₁ η₁ h hφ₁ hψ₁ hT
  have hsc : IsSum (single χ) := ⟨fun _ => rfl, fun _ => ofForm_sph hc⟩
  have hcs : OfSum r (single χ) c := ((hO.1 a ε r hL F F).2.2.2.2.2 χ c).2 hc
  have pc : Poly c := ((hO.2.1 a ε r hL F F).2.2.2.2.1 c c).2.2 (hM.small a ε r hL F (single χ) c hsc hcs)
  have pT := fun {φ ψ η : Fam F} (hT : IsTensorFamily₃ φ ψ η) => ((hO.2.1 a ε r hL F F).2.2.1 φ ψ η hT).2.1
  have pη := poly_add hR h p1 p2
  refine (hO.2.2.2.2 a ε r hL F F).1 2 0 η₁ ![φ₁, ψ₁] Fin.elim0 ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
    (pT hT pη pc) (fun i => ?_) (fun j => j.elim0)
  · simp [Fintype.sum_option, Fin.sum_univ_two]; exact tr_add hR hA v
  · simp [Fintype.sum_option, Fin.sum_univ_two]; exact hA.2.1 w hw
  · simp [Fintype.sum_option, Fin.sum_univ_two]; exact hA.2.2 w hw
  · fin_cases i
    · exact ⟨pT hφ₁ p1 pc, h1 φ₁ ⟨χ, c, hχ, hc, hφ₁⟩⟩
    · exact ⟨pT hψ₁ p2 pc, h2 ψ₁ ⟨χ, c, hχ, hc, hψ₁⟩⟩
end add

section chain
variable {F : Type} [Field F] [NumberField F]

theorem add_chain (hM : Main) (hO : Ops) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hWa : WDa) (hWb : WDb) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (v : RamanujanSelberg.Pl F) : ∀ (k : ℕ) (Zs : Fin (k + 1) → Fam F) (b : Fin (k + 1) → Dat F),
    (∀ i, Functional ε r (Zs i) ∧ HasAutomorphicDeterminant r (Zs i) ∧ Poly (Zs i) ∧ HasDat (Zs i) (b i) ∧
      ∀ t : ℝ, 0 < t → mult ((Zs i).fin v) (normQuasiCharacter (t : ℂ)) = 0) →
    ∃ Z : Fam F, Functional ε r Z ∧ HasAutomorphicDeterminant r Z ∧ Poly Z ∧ HasDat Z (∑ i, b i) ∧ Z.n = ∑ i, (Zs i).n ∧
      ∀ t : ℝ, 0 < t → mult (Z.fin v) (normQuasiCharacter (t : ℂ)) = 0
  | 0, Zs, b, h => ⟨Zs 0, (h 0).1, (h 0).2.1, (h 0).2.2.1, by simpa using (h 0).2.2.2.1, by simp, (h 0).2.2.2.2⟩
  | k + 1, Zs, b, h => by
    obtain ⟨Z₀, hF, hD, hP, hH, hn, hm⟩ := add_chain hM hO hR hWa hWb hL v k (fun i => Zs i.castSucc)
      (fun i => b i.castSucc) (fun i => h _)
    obtain ⟨Z, hA⟩ := ((hO.1 a ε r hL F F).1 Z₀ (Zs (Fin.last _))).2.2.1
    have hl := h (Fin.last _)
    have hK := (hO.2.1 a ε r hL F F).2.2.2.1 Z₀ (Zs (Fin.last _)) Z hA
    refine ⟨Z, functional_add hM hO hR hL hA hF hl.1 hP hl.2.2.1, hK.1 hD hl.2.1, poly_add hR hA hP hl.2.2.1, ?_, ?_,
      fun t ht => ?_⟩
    · rw [Fin.sum_univ_castSucc]; exact hK.2 _ _ hH hl.2.2.2.1
    · rw [Fin.sum_univ_castSucc, ← hn]; exact (hR.2.1 F Z₀ (Zs (Fin.last _)) Z).2 hA
    · rw [mult_add hWa hWb hR hA, hm t ht, hl.2.2.2.2 t ht]
end chain
end ArtinGaloisProofs.e_l1c
