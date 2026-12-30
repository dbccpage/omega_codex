import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ConductorShift
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceData
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_l5s
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {m : ℕ}

theorem exists_glob (v : RamanujanSelberg.Pl F) {b : (LocalCorrespondence.lf v).K} (hb : b ≠ 0) :
    ∃ f : F, ‖algebraMap F (LocalCorrespondence.lf v).K f‖ = ‖b‖ := by
  have ho : IsOpen (Metric.ball b ‖b‖) := Metric.isOpen_ball
  obtain ⟨f, hf⟩ := (v.denseRange_algebraMap (K := F)).exists_mem_open ho ⟨b, Metric.mem_ball_self (norm_pos_iff.2 hb)⟩
  refine ⟨f, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := algebraMap F (LocalCorrespondence.lf v).K f - b) (y := b) hf.ne
  rw [sub_add_cancel, max_eq_right hf.le] at e
  exact e

theorem exists_shift (hS : LocalCorrespondence.LocalDataNonempty) (Q : QS G) : ∃ (c : Q.y.Kˣ) (δ' : k) (h1 : G.c.σ δ' = -δ') (h0 : δ' ≠ 0)
    (D : LocalCorrespondence.Ms Q.x) (Dy : LocalCorrespondence.Ms Q.y) (Dm : LocalCorrespondence.Ms Q.x) (DF : LocalCorrespondence.Ms Q.x)
    (hF : ∀ a, Dy.ψ a = D.ψ (2 * algebraMap k (LocalCorrespondence.lf Q.w).K δ' * Q.e.f a))
    (hm : Dm.ψ = D.ψ⁻¹ ∧ Dm.dx = D.dx) (hD : ∀ a, DF.ψ a = D.ψ (2 * algebraMap k (LocalCorrespondence.lf Q.w).K δ' * a)),
    (∀ a, D.ψ a = Q.D.ψ (Q.e.f c.val * a)) ∧ IsCompactMeasureNormalized D ∧ IsCompactMeasureNormalized Dy ∧
      SplitAdditiveCharactersUnramified ⟨G.c, δ', h1, h0⟩ ⟨Q.v, Q.w, Q.e, Q.hover, Q.deg1, D, Dy, hF, Dm, hm, DF, hD⟩ := by
  obtain ⟨c0, hu⟩ := unr_shift Q.D.ψ Q.D.cont Q.D.ne
  obtain ⟨c1, hc1⟩ := surj Q.e Q.deg1 c0.val
  have c1n : c1 ≠ 0 := fun h => c0.ne_zero (by rw [← hc1, h, map_zero])
  have d0 : (2 : Q.x.K) * algebraMap k Q.x.K G.δ ≠ 0 :=
    mul_ne_zero two_ne_zero ((map_ne_zero _).2 G.δne)
  obtain ⟨b, hb⟩ := surj Q.e Q.deg1 ((2 : Q.x.K) * algebraMap k Q.x.K G.δ)⁻¹
  have bn : b ≠ 0 := fun h => inv_ne_zero d0 (by rw [← hb, h, map_zero])
  obtain ⟨f, hf⟩ := exists_glob Q.v bn
  have fn : f ≠ 0 := fun h => bn (norm_eq_zero.1 (by rw [← hf, h, map_zero, norm_zero]))
  let δ' : k := algebraMap F k f * G.δ
  let d : Q.x.K := 2 * algebraMap k Q.x.K δ'
  have dn : ‖d‖ = 1 := by
    have e : ‖algebraMap k Q.x.K (algebraMap F k f)‖ = ‖((2 : Q.x.K) * algebraMap k Q.x.K G.δ)⁻¹‖ := by
      rw [← Q.hover, norm_f Q.e Q.deg1, hf, ← hb, norm_f Q.e Q.deg1]
    have : d = algebraMap k Q.x.K (algebraMap F k f) * (2 * algebraMap k Q.x.K G.δ) := by
      simp only [d, δ', map_mul]; ring
    rw [this, norm_mul, e, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 d0)]
  have dne : d ≠ 0 := fun h => by rw [h, norm_zero] at dn; exact zero_ne_one dn
  obtain ⟨D, hD, nD⟩ := exists_measureData_normalized hS (AddChar.mulShift Q.D.ψ c0.val) (shift_cont _ Q.D.cont _) (unr_ne hu)
  let χ : AddChar Q.y.K Circle := (AddChar.mulShift D.ψ d).compAddMonoidHom Q.e.f.toAddMonoidHom
  have hχ : HasConductorZero χ := by
    refine ⟨fun a ha => ?_, ?_⟩
    · show D.ψ (d * Q.e.f a) = 1
      rw [hD]
      exact hu.1 _ (by rw [norm_mul, dn, one_mul, norm_f Q.e Q.deg1]; exact ha)
    · obtain ⟨a, ha, ha'⟩ := hu.2
      obtain ⟨a', rfl⟩ := surj Q.e Q.deg1 a
      obtain ⟨u, hu'⟩ := surj Q.e Q.deg1 d⁻¹
      refine ⟨u * a', ?_, ?_⟩
      · rw [norm_mul, ← norm_f Q.e Q.deg1 u, hu', norm_inv, dn, inv_one, one_mul, q_eq Q.e Q.deg1,
          ← norm_f Q.e Q.deg1]
        exact ha
      · show D.ψ (d * Q.e.f (u * a')) ≠ 1
        rw [map_mul Q.e.f, hu', ← mul_assoc, mul_inv_cancel₀ dne, one_mul, hD]
        exact ha'
  obtain ⟨Dy, hy, ny⟩ := exists_measureData_normalized hS χ ((shift_cont _ D.cont d).comp Q.e.cont) (unr_ne hχ)
  obtain ⟨Dm, hm⟩ := exists_neg D
  obtain ⟨DF, hF, -⟩ := exists_measureData_normalized hS (AddChar.mulShift D.ψ d) (shift_cont _ D.cont d) (fun h => by
    obtain ⟨a, -, ha⟩ := hχ.2
    exact ha (DFunLike.congr_fun h (Q.e.f a)))
  refine ⟨Units.mk0 c1 c1n, δ', ?_, mul_ne_zero ((map_ne_zero _).2 fn) G.δne, D, Dy, Dm, DF, ?_, hm, ?_, ?_, nD, ny,
    ⟨?_, ?_⟩⟩
  · show G.c.σ (algebraMap F k f * G.δ) = -δ'
    rw [map_mul, AlgEquiv.commutes, G.δσ, mul_neg]
  · intro a; rw [hy]; rfl
  · intro a; rw [hF]; rfl
  · intro a; rw [hD, Units.val_mk0, hc1]; rfl
  · show HasConductorZero D.ψ
    rw [hD]; exact hu
  · show HasConductorZero Dy.ψ
    rw [hy]; exact hχ

theorem d1_det {K : Type} [Field K] (h : Matrix (Fin m) (Fin m) K) : (QL.d1 h).det = h.det := by
  rw [Matrix.det_succ_row (QL.d1 h) (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have : (QL.d1 h).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = h := by
      ext i j
      simp [QL.d1, Fin.succAbove_last]
    rw [this]
    simp [QL.d1]
  · intro j _ hj
    simp [QL.d1, Ne.symm hj]
  · simp

def D1 {x : LF} (h : x.G m) : x.G (m + 1) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (QL.d1 h.val) (by rw [d1_det]; exact (h.val.isUnit_iff_isUnit_det.1 h.isUnit).ne_zero)

theorem D1_val {x : LF} (h : x.G m) : (D1 h).val = QL.d1 h.val := rfl

theorem per_eq (Q : QS G) (W₁ W₂ : Q.x.G (m + 1) → ℂ) :
    Q.per W₁ W₂ = LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h => W₁ (D1 (Q.up h)) * W₂ (D1 (Q.up h)) := by
  unfold QS.per
  congr 1
  funext h
  rw [← D1_val, LocalFunctionalEquation.ev_val, LocalFunctionalEquation.ev_val]

theorem AA_mul_D1_eq_D1_diagonal_mul {x y : LF} (e : Ext y x) (c : y.Kˣ) (h : y.G m) :
    (AA (Units.map (e.f : y.K →* x.K) c) : x.G (m + 1)) * D1 (upE e h) =
      D1 (upE e (diagonalUnit (fun i : Fin m => tA c i.castSucc) * h)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, D1_val, D1_val, AA, diagonalUnit_val, Matrix.diagonal_mul]
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · simp [QL.d1, hi, hj, -map_mul, extensionMap_apply, diagonalUnit_val, Matrix.diagonal_mul, tA, map_mul e.f]
    · have : i ≠ j := fun he => hj (he ▸ hi)
      simp [QL.d1, hi, hj]
  · have : tA (Units.map (e.f : y.K →* x.K) c) i = 1 := by
      have := i.isLt
      have e0 : m - i.val = 0 := by omega
      rw [tA, e0, pow_zero]
    rw [this, Units.val_one, one_mul]
    simp [QL.d1, hi]

theorem per_shift (Q : QS G) {G' : Glob F k} (D : LocalCorrespondence.Ms Q.x) (Dy : LocalCorrespondence.Ms Q.y)
    (hF : ∀ a, Dy.ψ a = D.ψ (2 * algebraMap k (LocalCorrespondence.lf Q.w).K G'.δ * Q.e.f a))
    (Dm : LocalCorrespondence.Ms Q.x) (hm : Dm.ψ = D.ψ⁻¹ ∧ Dm.dx = D.dx) (DF : LocalCorrespondence.Ms Q.x)
    (hD : ∀ a, DF.ψ a = D.ψ (2 * algebraMap k (LocalCorrespondence.lf Q.w).K G'.δ * a)) (c : Q.y.Kˣ) :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ W₁ W₂ : Q.x.G (m + 1) → ℂ,
      Q.per (fun g => W₁ (AA (Units.map (Q.e.f : Q.y.K →* Q.x.K) c) * g))
          (fun g => W₂ (AA (Units.map (Q.e.f : Q.y.K →* Q.x.K) c) * g)) =
        K * QS.per (⟨Q.v, Q.w, Q.e, Q.hover, Q.deg1, D, Dy, hF, Dm, hm, DF, hD⟩ : QS G') W₁ W₂ := by
  obtain ⟨C, hC, hC'⟩ := integral_diagonalUnit_left_translate Q.Dy (fun i : Fin m => tA (r := m) c i.castSucc)
  obtain ⟨a, ha, ha'⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property Q.y Q.Dy m
  obtain ⟨b, hb, hb'⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property Q.y Dy m
  refine ⟨C * a / b, div_ne_zero (mul_ne_zero hC ha) hb, fun W₁ W₂ => ?_⟩
  rw [per_eq, per_eq]
  have := hC' 1 fun h => W₁ (D1 (upE Q.e h)) * W₂ (D1 (upE Q.e h))
  simp only [one_mul, ← AA_mul_D1_eq_D1_diagonal_mul] at this
  refine this.trans ?_
  rw [ha']
  show _ = _ * LocalCorrespondence.iwasawaIntegral₂ Dy _
  rw [hb']
  show C * (a * AutomorphicRepresentationsGL.intN fun h => W₁ (D1 (upE Q.e h)) * W₂ (D1 (upE Q.e h))) =
    C * a / b * (b * AutomorphicRepresentationsGL.intN fun h => W₁ (D1 (upE Q.e h)) * W₂ (D1 (upE Q.e h)))
  field_simp

end ArtinGaloisProofs.DeepPlaceData
