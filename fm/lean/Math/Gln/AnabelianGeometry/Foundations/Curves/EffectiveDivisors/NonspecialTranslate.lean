import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.EffectiveRepresentative

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem NonspecialTranslate.wd (hDe : DerivationStatement) : SpecialDivisorStatements.NoUniversallySpecialPlace := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC d hd a H
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Δ⟩ := hDe p K k Ω hp hU C hC
  have hdp : ∀ V : C.CurvePlace₂, B.HDiv.deg (C.pnt V) = 1 := fun V => PointDivisorDegreeEll.deg_pointDivisor hU hC V
  have hpn : ∀ V : C.CurvePlace₂, (0 : C.Dv) ≤ C.pnt V := fun V => Finsupp.single_nonneg.2 zero_le_one
  have hstep : ∀ E : C.Dv, 0 ≤ E → E.deg = d → ∀ b : C.CurvePlace₂, ∃ E' : C.Dv, 0 ≤ E' ∧
      E'.deg = d ∧ E' - (E + C.pnt a - C.pnt b) ∈ B.Prin Ω C.F := by
    intro E hE0 hEd b
    have h2 := H E hE0 hEd
    have h3 := riemannRochDim_le_sub_point_add_one hU hC Δ (E + C.pnt a) b
    obtain ⟨E', hE'0, hE'P⟩ := EffectiveRepresentative₂.eff hp hU hC (D := E + C.pnt a - C.pnt b) (by omega)
    refine ⟨E', hE'0, ?_, hE'P⟩
    have hz := EffectiveRepresentative₂.deg_eq_zero_of_principal₂ hU hC hE'P
    rw [PointDivisorDegreeEll.deg_sub, PointDivisorDegreeEll.deg_sub, PointDivisorDegreeEll.deg_add, hdp, hdp] at hz
    show B.HDiv.deg E' = d
    have : B.HDiv.deg E = d := hEd
    omega
  have hiter : ∀ m : ℕ, ∀ Bd : C.Dv, 0 ≤ Bd → Bd.deg = m → ∃ E' : C.Dv, 0 ≤ E' ∧
      E'.deg = d ∧ E' - ((d + m) • C.pnt a - Bd) ∈ B.Prin Ω C.F := by
    intro m
    induction m with
    | zero =>
      intro Bd h0 hdeg
      have hB : Bd = 0 := by
        by_contra hne
        have := EffectiveRepresentative₂.deg_pos hU hC h0 hne
        have h' : B.HDiv.deg Bd = 0 := by exact_mod_cast hdeg
        omega
      subst hB
      refine ⟨d • C.pnt a, nsmul_nonneg (hpn a) d, ?_, ?_⟩
      · show B.HDiv.deg (d • C.pnt a) = d
        rw [EffectiveRepresentative₂.deg_nsmul_divisor₃, hdp, mul_one]
      · simp only [add_zero, sub_zero, sub_self]; exact (B.Prin Ω C.F).zero_mem
    | succ m ih =>
      intro Bd h0 hdeg
      have hne : Bd ≠ 0 := by
        rintro rfl
        have h' : B.HDiv.deg (0 : C.Dv) = 0 := by
          show B.degHom Ω C.F 0 = 0; exact map_zero _
        have h'' : B.HDiv.deg (0 : C.Dv) = ((m + 1 : ℕ) : ℤ) := hdeg
        omega
      obtain ⟨b, hb⟩ : ∃ b, Bd b ≠ 0 := by
        by_contra h; push_neg at h; exact hne (Finsupp.ext h)
      have hb0 := Finsupp.le_def.1 h0 b
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hb0
      have hB'0 : 0 ≤ Bd - C.pnt b := by
        rw [Finsupp.le_def]
        intro V
        have hV0 := Finsupp.le_def.1 h0 V
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hV0
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Cv.pnt,
          Finsupp.single_apply]
        split_ifs with hbV
        · subst hbV; omega
        · omega
      have hdegB' : (Bd - C.pnt b).deg = m := by
        show B.HDiv.deg (Bd - C.pnt b) = m
        rw [PointDivisorDegreeEll.deg_sub, hdp]
        have : B.HDiv.deg Bd = ((m + 1 : ℕ) : ℤ) := hdeg
        omega
      obtain ⟨E'', h1, h2, h3⟩ := ih _ hB'0 hdegB'
      obtain ⟨E', h4, h5, h6⟩ := hstep E'' h1 h2 b
      refine ⟨E', h4, h5, ?_⟩
      have e : E' - ((d + (m + 1)) • C.pnt a - Bd) =
          (E' - (E'' + C.pnt a - C.pnt b)) + (E'' - ((d + m) • C.pnt a - (Bd - C.pnt b))) := by
        rw [show d + (m + 1) = (d + m) + 1 by omega, succ_nsmul]; abel
      rw [e]; exact add_mem h6 h3
  have hall : ∀ D : C.Dv, D.deg = d → 1 ≤ C.ℓ D := by
    intro D hD
    have hXdeg : B.HDiv.deg ((d + C.g) • C.pnt a - D) = C.g := by
      rw [PointDivisorDegreeEll.deg_sub, EffectiveRepresentative₂.deg_nsmul_divisor₃, hdp]
      have : B.HDiv.deg D = d := hD
      push_cast; omega
    have hℓX : 1 ≤ C.ℓ ((d + C.g) • C.pnt a - D) := by
      have := (hC.2.1.1 ((d + C.g) • C.pnt a - D)).2
      unfold Cv.ℓ
      rw [hXdeg] at this
      omega
    obtain ⟨Bd, hB0, hBP⟩ := EffectiveRepresentative₂.eff hp hU hC hℓX
    have hBdeg : Bd.deg = C.g := by
      have hz := EffectiveRepresentative₂.deg_eq_zero_of_principal₂ hU hC hBP
      rw [PointDivisorDegreeEll.deg_sub, hXdeg] at hz
      show B.HDiv.deg Bd = C.g
      omega
    obtain ⟨E', hE'0, -, hE'P⟩ := hiter C.g Bd hB0 hBdeg
    have hED : E' - D ∈ B.Prin Ω C.F := by
      have e : E' - D = (E' - ((d + C.g) • C.pnt a - Bd)) - (Bd - ((d + C.g) • C.pnt a - D)) := by
        abel
      rw [e]; exact sub_mem hE'P hBP
    obtain ⟨f, hf0, hfD⟩ := hED
    have hfL : f ∈ B.LSp D := RiemannRochConstantValue.mem_riemannRochSpace_of_isDivOf₃ hfD (by simpa using hE'0)
    have hfd := (hC.2.1.1 D).1
    unfold Cv.ℓ
    exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1
      (Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, hfL⟩, fun h => hf0 (congrArg Subtype.val h)⟩))
  obtain ⟨Φ, -⟩ := JacobianConstruction.fr p K k Ω hp hU C hC
  have hN : (0 : ℤ) ≤ ((C.g - 1 - d : ℕ) : ℤ) := Int.natCast_nonneg _
  have hZdeg : (Φ.D₀ - C.nInf ((C.g - 1 - d : ℕ) : ℤ)).deg = d := by
    show B.HDiv.deg (Φ.D₀ - C.nInf ((C.g - 1 - d : ℕ) : ℤ)) = d
    rw [PointDivisorDegreeEll.deg_sub, PointDivisorDegreeEll.deg_nInf hU hC]
    have := Φ.hdeg
    have h1 : 1 ≤ C.g := hC.2.2.1
    push_cast [Nat.cast_sub h1, Nat.cast_sub (show d ≤ C.g - 1 by omega)]
    omega
  have hle : Φ.D₀ - C.nInf ((C.g - 1 - d : ℕ) : ℤ) ≤ Φ.D₀ := by
    refine sub_le_self _ ?_
    rw [Finsupp.le_def]
    intro V
    simp only [Cv.nInf, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> omega
  have hfd0 := (hC.2.1.1 Φ.D₀).1
  have hm : C.ℓ (Φ.D₀ - C.nInf ((C.g - 1 - d : ℕ) : ℤ)) ≤ C.ℓ Φ.D₀ :=
    Submodule.finrank_mono (PadicSections.G.riemannRochSpace_mono₄ hle)
  have := hall _ hZdeg
  rw [Φ.hℓ] at hm
  omega

end PadicSections.G.Mv
