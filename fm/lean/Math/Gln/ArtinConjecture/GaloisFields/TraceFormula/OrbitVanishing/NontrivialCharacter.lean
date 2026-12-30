import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitVanishing.Stabiliser
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbitVanishing
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem exists_t (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k)
    (hc : ∀ a : k, c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) (hcc : ∀ x, c (c x) = x)
    (ψ : AddChar (RamanujanSelberg.Ad k) Circle) (hψ1 : ∀ x, c x = x → ψ x = 1) (hne : ψ ≠ 1) (a : k)
    (ha : IsCMField.complexConj k a ≠ a) : ∃ t, c t = t ∧ ψ (t * algebraMap k _ a) ≠ 1 := by
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (AddChar.ext ψ 1 fun x => by rw [h x, AddChar.one_apply])
  set cj := IsCMField.complexConj k
  have hcc' : ∀ b : k, cj (cj b) = b := IsCMField.complexConj_apply_apply k
  set d : k := a - cj a with hd_def
  have hd : d ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hcd : cj d = -d := by rw [hd_def, map_sub, hcc']; ring
  have h2 : cj (2⁻¹ : k) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  set y := x - c x with hy_def
  have hcy : c y = -y := by rw [hy_def, map_sub, hcc]; ring
  set r : k := d⁻¹ * ((a + cj a) * 2⁻¹) with hr_def
  have hr : d⁻¹ * a = r + 2⁻¹ := by
    have e : (a + cj a) * 2⁻¹ + d * 2⁻¹ = a := by rw [hd_def]; ring
    calc d⁻¹ * a = d⁻¹ * ((a + cj a) * 2⁻¹ + d * 2⁻¹) := by rw [e]
      _ = r + 2⁻¹ := by rw [hr_def, mul_add, ← mul_assoc d⁻¹ d, inv_mul_cancel₀ hd, one_mul]
  have hcr : cj r = -r := by
    rw [hr_def, map_mul, map_mul, map_inv₀, hcd, inv_neg, map_add, hcc', h2]; ring
  refine ⟨y * algebraMap k _ d⁻¹, ?_, ?_⟩
  · rw [map_mul, hcy, hc, map_inv₀, hcd, inv_neg, map_neg]; ring
  · have e1 : y * algebraMap k _ d⁻¹ * algebraMap k _ a = y * algebraMap k _ r + y * algebraMap k _ 2⁻¹ := by
      rw [mul_assoc, ← map_mul, hr, map_add, mul_add]
    have e2 : ψ (y * algebraMap k _ r) = 1 := hψ1 _ (by rw [map_mul, hcy, hc, hcr, map_neg]; ring)
    have e3 : x = (x + c x) * algebraMap k _ 2⁻¹ + y * algebraMap k _ 2⁻¹ := by
      rw [hy_def, ← add_mul]
      have : (algebraMap k (RamanujanSelberg.Ad k)) 2⁻¹ * 2 = 1 := by rw [← map_ofNat (algebraMap k (RamanujanSelberg.Ad k)) 2, ← map_mul]; simp
      linear_combination (-x) * this
    have e4 : ψ ((x + c x) * algebraMap k _ 2⁻¹) = 1 :=
      hψ1 _ (by rw [map_mul, map_add, hcc, hc, h2, add_comm])
    rw [e1, AddChar.map_add_eq_mul, e2, one_mul]
    intro h
    apply hx
    rw [e3, AddChar.map_add_eq_mul, e4, one_mul, h]

theorem S_val (g : GlobalChoices k) (s₀ : g.RationalSymmetricSpaceModCenter N) :
    (s₀.out.1.1 : RamanujanSelberg.G k N).val = (representativeRationalMatrix g s₀).map (algebraMap k (RamanujanSelberg.Ad k)) := by
  have h := (MonoidHom.mem_range.mp s₀.out.1.2).choose_spec
  rw [← h]; rfl

theorem fixed_and_superdiagonalSum_not_real (g : GlobalChoices k) (s₀ : g.RationalSymmetricSpaceModCenter N) (hN : ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsNonContributing (representativeRationalMatrix g s₀)) :
    ∃ u : Matrix (Fin N) (Fin N) k, ArtinGalois.KA.IsUpperUnitriangular₆ u ∧ u * representativeRationalMatrix g s₀ = representativeRationalMatrix g s₀ * conjMatrix₂ u ∧
      IsCMField.complexConj k (ArtinGalois.KA.superdiagonalSum u) ≠ ArtinGalois.KA.superdiagonalSum u := by
  obtain ⟨u, v, z, hu, hvu, -, heq, hne⟩ := hN
  refine ⟨u, hu, ?_, hne⟩
  have huv : u * v = 1 := mul_eq_one_comm.1 hvu
  set M₀ := (MonoidHom.mem_range.mp s₀.out.1.2).choose
  have hM : representativeRationalMatrix g s₀ = M₀.val := rfl
  have hNpos : N ≠ 0 := by
    rintro rfl
    exact hne (by simp [ArtinGalois.KA.superdiagonalSum])
  have e1 : representativeRationalMatrix g s₀ * conjMatrix₂ u = z • (u * representativeRationalMatrix g s₀) := by
    have := congrArg (u * ·) heq
    simp only [← mul_assoc, huv, Matrix.one_mul, Matrix.mul_smul] at this
    exact this
  have e2 : representativeRationalMatrix g s₀ * conjMatrix₂ u * (M₀⁻¹ : GL (Fin N) k).val = z • u := by
    rw [e1, Matrix.smul_mul, mul_assoc, hM, Units.mul_inv, Matrix.mul_one]
  have htr := congrArg Matrix.trace e2
  rw [Matrix.trace_mul_cycle, hM, Units.inv_mul, Matrix.one_mul, Matrix.trace_smul] at htr
  have h1 : Matrix.trace (conjMatrix₂ u) = (N : k) := by
    simp [Matrix.trace, conjMatrix₂, hu.1]
  have h2 : Matrix.trace u = (N : k) := by simp [Matrix.trace, hu.1]
  rw [h1, h2, smul_eq_mul] at htr
  have hz : z = 1 := by
    have hn : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hNpos
    have : (N : k) * (z - 1) = 0 := by rw [mul_sub, mul_one, mul_comm, ← htr, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hn)
  rw [e1, hz, one_smul]

theorem exists_h0 (g : GlobalChoices k) (s₀ : g.RationalSymmetricSpaceModCenter N) (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hN : ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsNonContributing (representativeRationalMatrix g s₀)) :
    ∃ h₀ : AdelicUpperUnipotent k N, h₀ ∈ Stab g s₀.out.1.1 ∧ (g.Z N).χ h₀.1 ≠ 1 := by
  obtain ⟨u, hu, hcomm, hne⟩ := fixed_and_superdiagonalSum_not_real g s₀ hN
  have hcc := (hCS k g.c g.hc).1
  have hcon : ∀ a : k, g.c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := g.hc.2
  obtain ⟨t, hct, hψt⟩ := exists_t g.c hcon hcc (g.Z N).ψ
    (fun x hx => by rw [g.hψ.1 N]; exact g.hψ.2 x hx) (g.Z N).ne (ArtinGalois.KA.superdiagonalSum u) hne
  set f := algebraMap k (RamanujanSelberg.Ad k) with hf
  set P : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) := 1 + t • (u - 1).map f with hP
  have hPl : ∀ i j, j < i → P i j = 0 := by
    intro i j hij
    have hne' : i ≠ j := fun e => by rw [e] at hij; exact lt_irrefl _ hij
    simp [hP, Matrix.one_apply_ne hne', hu.2 i j hij]
  have hPd : ∀ i, P i i = 1 := by intro i; simp [hP, hu.1 i]
  have hdet : IsUnit P.det := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => hPl i j hij)]
    simp [hPd]
  set P' : RamanujanSelberg.G k N := Matrix.nonsingInvUnit P hdet
  have hPv : P'.val = P := rfl
  have hPU : P' ∈ AdelicUpperUnipotent k N := by
    apply (ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq (k := k) (r := N)).ge
    show P'.val.BlockTriangular id ∧ ∀ i, P'.val i i = 1
    rw [hPv]; exact ⟨fun i j hij => hPl i j hij, hPd⟩
  refine ⟨⟨P', hPU⟩, ?_, ?_⟩
  · show g.act s₀.out.1.1 P' = s₀.out.1.1
    suffices hs : s₀.out.1.1 * g.bar P' = P' * s₀.out.1.1 by
      unfold GlobalChoices.act; rw [mul_assoc, hs, inv_mul_cancel_left]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    have hbar : (g.bar P').val = 1 + t • (conjMatrix₂ (u - 1)).map f := by
      ext i j
      show g.c (P i j) = _
      by_cases hij : i = j
      · subst hij; simp [hP, conjMatrix₂, hu.1 i]
      · simp [hP, conjMatrix₂, Matrix.one_apply_ne hij, hcon, hct]
    have hcb : representativeRationalMatrix g s₀ * conjMatrix₂ (u - 1) = (u - 1) * representativeRationalMatrix g s₀ := by
      have : conjMatrix₂ (u - 1) = conjMatrix₂ u - 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [conjMatrix₂]
        · simp [conjMatrix₂, Matrix.one_apply_ne hij]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm]
    rw [hbar, hPv, hP, S_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, hcb]
  · rw [chi_eq]
    have hsd : superdiagonalSum₂ (P' : RamanujanSelberg.G k N).val = t * f (ArtinGalois.KA.superdiagonalSum u) := by
      rw [hPv]
      unfold superdiagonalSum₂ ArtinGalois.KA.superdiagonalSum
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · have hne' : i ≠ j := fun e => by rw [e] at hij; omega
        simp [hP, Matrix.one_apply_ne hne']
      · simp
    show ((g.Z N).ψ (superdiagonalSum₂ (P' : RamanujanSelberg.G k N).val) : ℂ) ≠ 1
    rw [hsd]
    intro h
    exact hψt (Circle.ext (by rw [h, Circle.coe_one]))

end ArtinGaloisProofs.NoncontributingOrbitVanishing
