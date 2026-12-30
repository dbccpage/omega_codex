import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.KernelGenerators
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {d : ℕ}


theorem X_max_gen {σ O : Type} [CommRing O] [IsLocalRing O] (i : σ) :
    (X i : MvPowerSeries σ O) ∈ maximalIdeal (MvPowerSeries σ O) :=
  mem_max.2 (by rw [constantCoeff_X]; exact zero_mem _)

theorem isAdicComplete_mvPowerSeries_sum (fd : FiniteDimensional ℚ_[p] E) : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E))) (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) :=
  (mvPowerSeriesCompleteLocal fd (Fin d ⊕ Fin d)).complete

theorem isAdicComplete_iterated_mvPowerSeries (fd : FiniteDimensional ℚ_[p] E) : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E)))) (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))) := by
  have := noethO fd
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) (OE E))) (MvPowerSeries (Fin d) (OE E)) := (mvPowerSeriesCompleteLocal fd (Fin d)).complete
  have := ps_prec (σ := Fin d) (O := (MvPowerSeries (Fin d) (OE E)))
  exact ⟨⟩

theorem ex_k0 (fd : FiniteDimensional ℚ_[p] E) : ∃ k0 : (MvPowerSeries (Fin d) (OE E)) →+* (MvPowerSeries (Fin d ⊕ Fin d) (OE E)),
    (∀ a, k0 (C a) = C a) ∧ ∀ i, k0 (X i) = X (Sum.inl i) := by
  have := isAdicComplete_mvPowerSeries_sum (d := d) fd
  exact Ultrapatching.exists_lift (maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E))) C (fun i => X (Sum.inl i)) fun i => X_max_gen _

def k0 (fd : FiniteDimensional ℚ_[p] E) : (MvPowerSeries (Fin d) (OE E)) →+* (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) := (ex_k0 (d := d) fd).choose
theorem k0_C (fd : FiniteDimensional ℚ_[p] E) (a : OE E) : k0 (d := d) fd (C a) = C a :=
  (ex_k0 fd).choose_spec.1 a
theorem k0_X (fd : FiniteDimensional ℚ_[p] E) (i : Fin d) : k0 fd (X i) = X (Sum.inl i) :=
  (ex_k0 fd).choose_spec.2 i

theorem exists_iteratedPowerSeries_hom (fd : FiniteDimensional ℚ_[p] E) : ∃ kk : (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))) →+* (MvPowerSeries (Fin d ⊕ Fin d) (OE E)),
    (∀ a, kk (C a) = k0 fd a) ∧ ∀ i, kk (X i) = X (Sum.inr i) := by
  have := isAdicComplete_mvPowerSeries_sum (d := d) fd
  exact Ultrapatching.exists_lift (maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E))) (k0 fd) (fun i => X (Sum.inr i)) fun i => X_max_gen _

def kk (fd : FiniteDimensional ℚ_[p] E) : (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))) →+* (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) := (exists_iteratedPowerSeries_hom (d := d) fd).choose
theorem kk_C_eq_k0 (fd : FiniteDimensional ℚ_[p] E) (a : (MvPowerSeries (Fin d) (OE E))) : kk fd (C a) = k0 fd a :=
  (exists_iteratedPowerSeries_hom fd).choose_spec.1 a
theorem kk_X_eq_X_inr (fd : FiniteDimensional ℚ_[p] E) (i : Fin d) : kk fd (X i) = X (Sum.inr i) :=
  (exists_iteratedPowerSeries_hom fd).choose_spec.2 i

theorem ex_th (fd : FiniteDimensional ℚ_[p] E) : ∃ th : (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) →+* (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))),
    (∀ a, th (C a) = C (C a)) ∧ ∀ s, th (X s) = Sum.elim (fun i => C (X i)) (fun i => X i) s := by
  have := isAdicComplete_iterated_mvPowerSeries (d := d) fd
  refine Ultrapatching.exists_lift (maximalIdeal (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E)))) (C.comp C) _ fun s => ?_
  cases s with
  | inl i => exact mem_max.2 (by simp only [Sum.elim_inl, constantCoeff_C]; exact X_max_gen i)
  | inr i => exact X_max_gen i

def th (fd : FiniteDimensional ℚ_[p] E) : (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) →+* (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))) := (ex_th (d := d) fd).choose
theorem th_C (fd : FiniteDimensional ℚ_[p] E) (a : OE E) : th (d := d) fd (C a) = C (C a) :=
  (ex_th fd).choose_spec.1 a
theorem th_X (fd : FiniteDimensional ℚ_[p] E) (s : Fin d ⊕ Fin d) :
    th fd (X s) = Sum.elim (fun i => C (X i)) (fun i => X i) s :=
  (ex_th fd).choose_spec.2 s

theorem kk_apply_th (fd : FiniteDimensional ℚ_[p] E) (g : (MvPowerSeries (Fin d ⊕ Fin d) (OE E))) : kk fd (th (d := d) fd g) = g := by
  have := noethO fd
  have e : (kk fd).comp (th (d := d) fd) = RingHom.id _ := Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)))
    (fun a => by simp [th_C, kk_C_eq_k0, k0_C])
    (fun s => by cases s <;> simp [th_X, kk_C_eq_k0, kk_X_eq_X_inr, k0_X])
    (fun s => by cases s <;> simpa [th_X, kk_C_eq_k0, kk_X_eq_X_inr, k0_X] using X_max_gen _)
  exact RingHom.congr_fun e g

theorem th_k0 (fd : FiniteDimensional ℚ_[p] E) (a : (MvPowerSeries (Fin d) (OE E))) : th fd (k0 (d := d) fd a) = C a := by
  have := noethO fd
  have e : (th fd).comp (k0 (d := d) fd) = C := Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))))
    (fun a => by simp [th_C, k0_C])
    (fun i => by simp [th_X, k0_X])
    (fun i => by simp [th_X, k0_X]; exact mem_max.2 (by rw [constantCoeff_C]; exact X_max_gen i))
  exact RingHom.congr_fun e a

theorem iteratedPowerSeries_leftInverse (fd : FiniteDimensional ℚ_[p] E) (F : (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E)))) : th fd (kk (d := d) fd F) = F := by
  have := noethO fd
  have e : (th fd).comp (kk (d := d) fd) = RingHom.id _ := Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))))
    (fun a => by simp [kk_C_eq_k0, th_k0])
    (fun i => by simp [kk_X_eq_X_inr, th_X])
    (fun i => by simpa [kk_X_eq_X_inr, th_X] using X_max_gen _)
  exact RingHom.congr_fun e F

end ArtinGaloisProofs.PointPowerSeriesRing
