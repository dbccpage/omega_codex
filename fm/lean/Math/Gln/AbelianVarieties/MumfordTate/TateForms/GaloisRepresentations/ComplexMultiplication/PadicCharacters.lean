import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.HodgeFormCriterion
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Eigenbasis
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.ComplexMultiplication.PadicEigenvectors

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {X : GalRep K (g + g)}
  {b : Fin (g + g) → Fin g → ℂ}

theorem CMRep.exists_chars (D : CMRep X b) (E : Eigen b D.a D.α)
    {p : ℕ} [Fact p.Prime] (hp : D.m₀ < p) (ι : Qb →+* PadicAlgCl p)
    (h₁ : ∀ x ∈ IntermediateField.adjoin ℚ (Set.range E.lam), ι x ∈ Set.range (algebraMap ℚ_[p] _))
    (h₂ : ∀ i j, i ≠ j → ‖ι (E.lam i) - ι (E.lam j)‖ = 1) :
    ∃ (v : Mat ℚ_[p] (g + g)) (ρ : Fin (g + g) → (ℂ ≃ₐ[K] ℂ) →* ℤ_[p]ˣ),
      v.map (algebraMap ℚ_[p] (PadicAlgCl p)) = E.v.map ι ∧ (∀ i, Cont (ρ i)) ∧
      (∀ γ (R : Mat ℤ_[p] (g + g)), (∀ ν, R.map (PadicInt.toZModPow ν) = X.r (p ^ ν) γ) →
        R.map (↑) * v = v * diagonal fun i => ((ρ i γ : ℤ_[p]) : ℚ_[p])) ∧
      (∀ (q : ℕ) [Fact q.Prime], D.m₀ < q → q ≠ p → ∀ (ι' : Qb →+* PadicAlgCl q) γ,
        Inert ι' γ.toRingEquiv → ∀ i, ρ i γ = 1) ∧
      ∀ (τ : Qb ≃+* Qb) γ, Inert (ι.comp τ) γ.toRingEquiv → ∀ i j, τ (E.lam j) = E.lam i →
        ρ i γ = if j ∈ E.Φ then cyclotomicCharacter ℂ p γ.toRingEquiv else 1 := by
  classical
  have hpp : p.Prime := Fact.out
  obtain ⟨R₀, hR₀⟩ := X.exists_padic p
  have hφinj : Function.Injective (algebraMap ℚ_[p] (PadicAlgCl p)) :=
    (algebraMap ℚ_[p] (PadicAlgCl p)).injective
  have hφn : ∀ x : ℚ_[p], ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ = ‖x‖ := fun x =>
    PadicAlgCl.norm_extends (p := p) x
  have hv : ∀ r i, ∃ y : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) y = ι (E.v r i) :=
    fun r i => h₁ _ (E.mem r i)
  choose V hV using hv
  obtain ⟨Vm, hVm⟩ : ∃ Vm : Mat ℚ_[p] (g + g),
      ∀ r i, algebraMap ℚ_[p] (PadicAlgCl p) (Vm r i) = ι (E.v r i) := ⟨Matrix.of V, hV⟩
  have hl : ∀ i, ∃ y : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) y = ι (E.lam i) := fun i =>
    h₁ _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))
  choose lam hlam using hl
  have hVmap : Vm.map (algebraMap ℚ_[p] (PadicAlgCl p)) = E.v.map ι := by
    ext r i; simp only [Matrix.map_apply]; exact hVm r i
  have hinjm : ∀ A B : Mat ℚ_[p] (g + g), A.map (algebraMap ℚ_[p] (PadicAlgCl p)) =
      B.map (algebraMap ℚ_[p] (PadicAlgCl p)) → A = B := fun A B h =>
    Matrix.ext fun r s => hφinj (by
      have := congrFun (congrFun h r) s
      simpa only [Matrix.map_apply] using this)
  have hVdet : Vm.det ≠ 0 := by
    intro h0; apply E.det
    have h1 := RingHom.map_det (algebraMap ℚ_[p] (PadicAlgCl p)) Vm
    rw [h0, map_zero, RingHom.mapMatrix_apply, hVmap, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det] at h1
    exact (map_eq_zero ι).1 h1.symm
  have hlinj : Function.Injective lam := fun i j h =>
    E.inj (ι.injective (by rw [← hlam, ← hlam, h]))
  have hVeig : D.α.map (Int.cast : ℤ → ℚ_[p]) * Vm = Vm * diagonal lam := by
    apply hinjm
    rw [Matrix.map_mul, Matrix.map_mul, hVmap]
    have h1 : (D.α.map (Int.cast : ℤ → ℚ_[p])).map (algebraMap ℚ_[p] (PadicAlgCl p)) =
        (D.α.map (Int.cast : ℤ → Qb)).map ι := by
      ext r s; simp
    have h2 : (diagonal lam).map (algebraMap ℚ_[p] (PadicAlgCl p)) = (diagonal E.lam).map ι := by
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
      congr 1; funext i; exact hlam i
    rw [h1, h2, ← Matrix.map_mul, ← Matrix.map_mul, E.eig]
  have hcomm : ∀ γ, (R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) * D.α.map (Int.cast) =
      D.α.map (Int.cast) * (R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) := by
    intro γ
    have hz : R₀ γ * D.α.map (Int.cast : ℤ → ℤ_[p]) = D.α.map (Int.cast) * R₀ γ :=
      matrix_ext_toZModPow fun ν => by
        rw [Matrix.map_mul, Matrix.map_mul, hR₀ γ ν]
        have : (D.α.map (Int.cast : ℤ → ℤ_[p])).map (PadicInt.toZModPow ν) = D.α.map (Int.cast) := by
          ext; simp
        rw [this]
        exact D.comm _ (pow_ne_zero _ hpp.ne_zero) γ
    have hm : (D.α.map (Int.cast : ℤ → ℤ_[p])).map ((↑) : ℤ_[p] → ℚ_[p]) = D.α.map Int.cast := by
      ext r s; simp only [Matrix.map_apply]; exact PadicInt.coe_intCast _
    have := congrArg (fun M => M.map ((↑) : ℤ_[p] → ℚ_[p])) hz
    simp only [matrix_map_coe_padicInt_mul, hm] at this
    exact this
  obtain ⟨ρ', heig⟩ : ∃ ρ' : (ℂ ≃ₐ[K] ℂ) → Fin (g + g) → ℚ_[p],
      ∀ γ, (R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) * Vm = Vm * diagonal (ρ' γ) :=
    ⟨_, fun γ => mul_eq_mul_diagonal_of_commute _ _ _ lam hlinj hVdet hVeig (hcomm γ)⟩
  have hcol : ∀ γ i, (R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) *ᵥ (fun r => Vm r i) =
      ρ' γ i • (fun r => Vm r i) := fun γ i => mulVec_col_of_mul_eq_mul_diagonal _ _ _ (heig γ) i
  have hnorm : ∀ γ i, ‖ρ' γ i‖ ≤ 1 := fun γ i =>
    norm_eigenvalue_le_of_entries_le _ _ (col_ne_zero_of_det_ne_zero Vm hVdet i) _ (hcol γ i) 1 zero_le_one
      (fun k l => PadicInt.norm_le_one (R₀ γ k l))
  have hmul : ∀ γ γ', ρ' (γ * γ') = ρ' γ * ρ' γ' := by
    intro γ γ'
    apply diagonal_eq_of_mul_diagonal_eq Vm hVdet
    rw [← heig (γ * γ'), map_mul, matrix_map_coe_padicInt_mul, Matrix.mul_assoc, heig γ', ← Matrix.mul_assoc,
      heig γ, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    rfl
  have hone : ρ' 1 = 1 := by
    apply diagonal_eq_of_mul_diagonal_eq Vm hVdet
    rw [← heig 1, map_one, Matrix.map_one _ PadicInt.coe_zero PadicInt.coe_one, Matrix.one_mul]
    simp
  have hn1 : ∀ γ i, ‖ρ' γ i‖ = 1 := by
    intro γ i
    have h3 : ‖ρ' γ i‖ * ‖ρ' γ⁻¹ i‖ = 1 := by
      rw [← norm_mul]
      have := congrFun (hmul γ γ⁻¹) i
      rw [mul_inv_cancel, hone] at this
      simp only [Pi.mul_apply, Pi.one_apply] at this
      rw [← this, norm_one]
    have h1 := hnorm γ i
    have h2 := hnorm γ⁻¹ i
    nlinarith [norm_nonneg (ρ' γ i), norm_nonneg (ρ' γ⁻¹ i)]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin (g + g) → (ℂ ≃ₐ[K] ℂ) →* ℤ_[p]ˣ,
      ∀ i γ, ((ρ i γ : ℤ_[p]) : ℚ_[p]) = ρ' γ i :=
    ⟨fun i =>
      { toFun := fun γ => PadicInt.mkUnits (hn1 γ i)
        map_one' := Units.ext (PadicInt.ext (by simp [PadicInt.mkUnits_eq, hone]))
        map_mul' := fun γ γ' => Units.ext (PadicInt.ext (by
          beta_reduce
          rw [Units.val_mul, PadicInt.coe_mul, PadicInt.mkUnits_eq, PadicInt.mkUnits_eq,
            PadicInt.mkUnits_eq, hmul]
          rfl)) },
      fun i γ => rfl⟩
  have hρ1 : ∀ i γ, ρ' γ i = 1 → ρ i γ = 1 := fun i γ h =>
    Units.ext (PadicInt.ext (by rw [hρ, h]; simp))
  refine ⟨Vm, ρ, hVmap, ?_, ?_, ?_, ?_⟩
  · intro i ν
    obtain ⟨F, hF, hFγ⟩ := D.cont (p ^ ν) (pow_ne_zero _ hpp.ne_zero)
    refine ⟨F, hF, fun γ hγ => ?_⟩
    have hX1 := hFγ γ hγ
    rw [← map_one (PadicInt.toZModPow ν), toZModPow_eq_iff_norm_sub_le₄, hρ, PadicInt.coe_one]
    refine norm_eigenvalue_le_of_entries_le ((R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) - 1) (fun r => Vm r i)
      (col_ne_zero_of_det_ne_zero Vm hVdet i) _ ?_ _ (zpow_nonneg (Nat.cast_nonneg _) _) ?_
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, hcol γ i, sub_smul, one_smul]
    · intro k l
      have h1 : PadicInt.toZModPow ν (R₀ γ k l) =
          PadicInt.toZModPow ν ((1 : Mat ℤ_[p] (g + g)) k l) := by
        have e := congrFun (congrFun ((hR₀ γ ν).trans hX1) k) l
        rw [Matrix.map_apply] at e
        rw [e]
        by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl]
      have h2 := (toZModPow_eq_iff_norm_sub_le₄ ν _ _).1 h1
      show ‖((R₀ γ k l : ℤ_[p]) : ℚ_[p]) - (1 : Mat ℚ_[p] (g + g)) k l‖ ≤ _
      by_cases hkl : k = l <;> simpa [Matrix.one_apply, hkl] using h2
  · intro γ R hR
    have hRR : R = R₀ γ := matrix_ext_toZModPow fun ν => (hR ν).trans (hR₀ γ ν).symm
    subst hRR
    rw [heig γ]
    simp only [hρ]
  · intro q _ hq hqp ι' γ hin i
    apply hρ1
    have hX : ∀ ν, X.r (p ^ ν) γ = 1 := fun ν => D.unr q hq ι' γ hin (p ^ ν)
      (Nat.Coprime.pow_left ν ((Nat.coprime_primes hpp Fact.out).2 (Ne.symm hqp)))
    have hR1 : R₀ γ = 1 := matrix_ext_toZModPow fun ν => by
      rw [hR₀ γ ν, hX ν, Matrix.map_one _ (map_zero _) (map_one _)]
    have h := heig γ
    rw [hR1, Matrix.map_one _ PadicInt.coe_zero PadicInt.coe_one, Matrix.one_mul] at h
    have h' := diagonal_eq_of_mul_diagonal_eq Vm hVdet (d := fun _ => 1) (d' := ρ' γ) (by rw [← h]; simp)
    exact (congrFun h' i).symm
  · intro τ γ hin i j hτ
    obtain ⟨π, hπ, hev⟩ := E.conj τ
    have hπj : π j = i := E.inj ((hπ j).symm.trans hτ)
    have hA : ∀ j', j' ∉ E.Φ → ρ' γ (π j') = 1 := by
      intro j' hj'
      have ht := eq_one_of_fixes_eigenvectors_zmod_pow (R₀ γ) D.α (fun r => Vm r (π j')) (col_ne_zero_of_det_ne_zero Vm hVdet _)
        (ρ (π j') γ : ℤ_[p]) (lam (π j')) (by rw [hρ]; exact hcol γ _)
        (mulVec_col_of_mul_eq_mul_diagonal _ _ _ hVeig _) (by
          intro ν hν m hm w hw
          rw [hR₀ γ ν]
          refine D.loc p hp (ι.comp τ) γ hin m (∏ k ∈ E.Φ, ((m : Qb) - E.lam k)) ?_ ?_ ν w hw
          · rw [E.char, Polynomial.eval_prod]
            show algebraMap Qb ℂ _ = _
            rw [map_prod]
            refine Finset.prod_congr rfl fun k _ => ?_
            simp
          · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, map_prod, map_sub, map_natCast,
              hπ, norm_prod]
            refine Finset.prod_eq_one fun k hk => ?_
            rw [← hlam, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, ← map_sub, hφn]
            have hne : π k ≠ π j' := fun h => hj' (π.injective h ▸ hk)
            have h1 : ‖lam (π j') - lam (π k)‖ = 1 := by
              rw [← hφn, map_sub, hlam, hlam]; exact h₂ _ _ hne.symm
            have hp1 : (p : ℝ) ^ (-(ν : ℤ)) < 1 := by
              rw [_root_.zpow_neg, zpow_natCast]
              exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hpp.one_lt) (by omega))
            have h2 : ‖(m : ℚ_[p]) - lam (π j')‖ < 1 := lt_of_le_of_lt hm hp1
            rw [show (m : ℚ_[p]) - lam (π k) = ((m : ℚ_[p]) - lam (π j')) + (lam (π j') - lam (π k))
              by ring]
            rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h2.ne), h1]
            exact max_eq_right h2.le)
      rw [← hρ, ht]
      rfl
    by_cases hj : j ∈ E.Φ
    · rw [if_pos hj]
      have hzero : ∀ r s, r ∈ E.Φ → s ∈ E.Φ → (E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v) r s = 0 := by
        intro r s hr hs
        obtain ⟨h, hh, -⟩ := existsUnique_hodgeMatrix D.span Complex.I
        have hD := D.hodge Complex.I h hh
        rw [Complex.normSq_I, one_smul] at hD
        have hE := E.hodge Complex.I h hh
        have hDc : (h.map ((↑) : ℝ → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g * h.map ((↑) : ℝ → ℂ) = StandardAlternatingMatrix₂ ℂ g := by
          have := congrArg (fun M => M.map Complex.ofRealHom) hD
          simp only [Matrix.map_mul, Matrix.transpose_map, symplecticForm_map_ringHom₂] at this
          exact this
        have key : (E.v.map ((↑) : Qb → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g * E.v.map ((↑) : Qb → ℂ) =
            diagonal (fun i => if i ∈ E.Φ then Complex.I else (starRingEnd ℂ) Complex.I) *
              ((E.v.map ((↑) : Qb → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g * E.v.map ((↑) : Qb → ℂ)) *
              diagonal (fun i => if i ∈ E.Φ then Complex.I else (starRingEnd ℂ) Complex.I) := by
          calc _ = (E.v.map ((↑) : Qb → ℂ))ᵀ * ((h.map ((↑) : ℝ → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g * h.map ((↑) : ℝ → ℂ)) *
                E.v.map ((↑) : Qb → ℂ) := by rw [hDc]
            _ = (h.map ((↑) : ℝ → ℂ) * E.v.map ((↑) : Qb → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g *
                (h.map ((↑) : ℝ → ℂ) * E.v.map ((↑) : Qb → ℂ)) := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = _ := by
                rw [hE]; simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        have e := congrFun (congrFun key r) s
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos hr, if_pos hs] at e
        have hMc : (E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v).map (algebraMap Qb ℂ) =
            (E.v.map ((↑) : Qb → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g * E.v.map ((↑) : Qb → ℂ) := by
          simp only [Matrix.map_mul, Matrix.transpose_map, symplecticForm_map_ringHom₂]
          rfl
        have e2 : algebraMap Qb ℂ ((E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v) r s) = 0 := by
          have := congrFun (congrFun hMc r) s
          rw [Matrix.map_apply] at this
          rw [this]
          linear_combination (1 / 2 : ℂ) * e + (1 / 2 : ℂ) * ((E.v.map ((↑) : Qb → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g * E.v.map ((↑) : Qb → ℂ)) r s *
            Complex.I_sq
        exact (map_eq_zero _).1 e2
      have hdet : (E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v).det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        have hEs := (Matrix.isUnit_det_of_right_inverse (B := -StandardAlternatingMatrix₂ Qb g)
          (by rw [Matrix.mul_neg, symplecticForm_sq_eq_neg_one, neg_neg])).ne_zero
        exact mul_ne_zero (mul_ne_zero E.det hEs) E.det
      obtain ⟨j', hj'⟩ : ∃ j', (E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v) j j' ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hdet (Matrix.det_eq_zero_of_row_eq_zero j hc)
      have hj'Φ : j' ∉ E.Φ := fun h => hj' (hzero j j' hj h)
      have hevE : ∀ I : Fin 2 → Fin (g + g),
          ev (fun x : Fin 2 → Fin (g + g) => ((StandardAlternatingMatrix₂ ℚ g (x 0) (x 1) : ℚ) : Qb)) E.v I =
            (E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v) (I 0) (I 1) := by
        intro I
        rw [← ev_bilinear_eq_transpose_mul]
        congr 1
        funext x
        rw [← symplecticForm_map_ringHom₂ (Rat.castHom Qb) g]
        rfl
      have hw := hev (Fin 2) (fun x => StandardAlternatingMatrix₂ ℚ g (x 0) (x 1)) ![j, j']
      simp only [hevE, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, hπj] at hw
      have hM : (E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v) i (π j') ≠ 0 := hw.2 hj'
      have hMq : (Vmᵀ * StandardAlternatingMatrix₂ ℚ_[p] g * Vm) i (π j') ≠ 0 := by
        intro h0
        apply hM
        have e : (Vmᵀ * StandardAlternatingMatrix₂ ℚ_[p] g * Vm).map (algebraMap ℚ_[p] (PadicAlgCl p)) =
            (E.vᵀ * StandardAlternatingMatrix₂ Qb g * E.v).map ι := by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
            Matrix.transpose_map, hVmap, symplecticForm_map_ringHom₂, symplecticForm_map_ringHom₂]
        have := congrFun (congrFun e i) (π j')
        simp only [Matrix.map_apply, h0, map_zero] at this
        exact (map_eq_zero ι).1 this.symm
      have hE : (StandardAlternatingMatrix₂ ℤ_[p] g).map ((↑) : ℤ_[p] → ℚ_[p]) = StandardAlternatingMatrix₂ ℚ_[p] g :=
        symplecticForm_map_ringHom₂ PadicInt.Coe.ringHom g
      have hz : (R₀ γ)ᵀ * StandardAlternatingMatrix₂ ℤ_[p] g * R₀ γ =
          ((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) • StandardAlternatingMatrix₂ ℤ_[p] g :=
        matrix_ext_toZModPow fun ν => by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hR₀ γ ν, symplecticForm_map_ringHom₂,
            D.tate _ (pow_ne_zero _ hpp.ne_zero) γ, ← X.chi_eq p γ ν,
            ← symplecticForm_map_ringHom₂ (PadicInt.toZModPow ν) g]
          ext a c
          exact (map_mul (PadicInt.toZModPow ν) _ _).symm
      have hs : (((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) • StandardAlternatingMatrix₂ ℤ_[p] g).map
          ((↑) : ℤ_[p] → ℚ_[p]) =
            (((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • StandardAlternatingMatrix₂ ℚ_[p] g := by
        rw [← hE]
        ext a c
        exact PadicInt.coe_mul _ _
      have hT : ((R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]))ᵀ * StandardAlternatingMatrix₂ ℚ_[p] g * (R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) =
          (((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • StandardAlternatingMatrix₂ ℚ_[p] g := by
        have := congrArg (fun M => M.map ((↑) : ℤ_[p] → ℚ_[p])) hz
        simp only [matrix_map_coe_padicInt_mul, Matrix.transpose_map, hE, hs] at this
        exact this
      have key : ρ' γ i * (Vmᵀ * StandardAlternatingMatrix₂ ℚ_[p] g * Vm) i (π j') * ρ' γ (π j') =
          (((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
            (Vmᵀ * StandardAlternatingMatrix₂ ℚ_[p] g * Vm) i (π j') := by
        have e : Vmᵀ * (((R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]))ᵀ * StandardAlternatingMatrix₂ ℚ_[p] g *
            (R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p])) * Vm =
              diagonal (ρ' γ) * (Vmᵀ * StandardAlternatingMatrix₂ ℚ_[p] g * Vm) * diagonal (ρ' γ) := by
          have h' : ((R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) * Vm)ᵀ * StandardAlternatingMatrix₂ ℚ_[p] g *
              ((R₀ γ).map ((↑) : ℤ_[p] → ℚ_[p]) * Vm) =
                (Vm * diagonal (ρ' γ))ᵀ * StandardAlternatingMatrix₂ ℚ_[p] g * (Vm * diagonal (ρ' γ)) := by
            rw [heig γ]
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc] at h' ⊢
          exact h'
        rw [hT, Matrix.mul_smul, Matrix.smul_mul] at e
        have := congrFun (congrFun e i) (π j')
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at this
        exact this.symm
      rw [hA j' hj'Φ, mul_one] at key
      have hρi := mul_right_cancel₀ hMq key
      exact Units.ext (PadicInt.ext (by rw [hρ, hρi]))
    · rw [if_neg hj, ← hπj]
      exact hρ1 _ _ (hA j hj)

end MumfordTateTateForms
