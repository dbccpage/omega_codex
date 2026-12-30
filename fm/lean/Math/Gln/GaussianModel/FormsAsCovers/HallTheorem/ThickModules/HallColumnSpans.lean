import Gln.GaussianModel.FormsAsCovers.HallTheorem.Main

namespace FormsAsCovers.Hall.Pad

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent RamanujanBound

variable {R : Type} [OpField R] [IsHard (lin R)] {C : Type*} [Category C] [Abelian C] [SemiLength C] {Y : C} {S Q : Set Site}
  {W J : Type} [Finite W] [Finite J] {κ ι : J → Type} [∀ l, Finite (κ l)] [∀ l, Fintype (ι l)] {ε : ℝ}

theorem hall_rows (ρ : R →+* End Y) (cS : S.Countable) (cQ : Q.Countable) (φ : W → End Y) (u : J → End Y) (wild : ∀ v, ActsOn ρ ρ S (φ v))
    (wild' : ∀ l, ActsOn ρ ρ S (u l)) (π : ∀ l, κ l → W) (Z Z' : ∀ l, κ l → ι l → R) (e e' : W → R) (off : Lies Qᶜ (Z, Z', e, e'))
    (comm : ∀ l k i, φ (π l k) * ρ (Z l k i) = ρ (Z' l k i) * u l) (pos : 0 < ε) :
    ∃ ψ : W → R, Lies Qᶜ ψ ∧ (∀ v, RamanujanBound.rank (ρ (e' v) * φ v * ρ (e v)).asHom ≤ len Y * (‖e' v * ψ v * e v‖ + ε)) ∧
      ∀ l (x : ι l → R), ∃ x' : ι l → R, ∀ k, ‖ψ (π l k) * ∑ i, Z l k i * x i - ∑ i, Z' l k i * x' i‖ ≤ ε := by
  classical
  obtain z | large := (len_nonneg Y).eq_or_lt
  · exact ⟨0, .of_fixed smul_zero, fun _ => (rank_le_src _).trans (by simp [← z]), fun _ _ => ⟨0, by simp [pos.le]⟩⟩
  obtain ⟨n, big⟩ := Finite.exists_le fun l => Fintype.card (ι l)
  have η0 : 0 < ε / (n + 1) := by positivity
  obtain ⟨ψ, eq, large⟩ := hall (ι := W ⊕ Σ l, ι l × ι l) ρ cS (φ := Sum.elim φ fun p => if p.2.1 = p.2.2 then u p.1 else 0)
    (by
      rintro (v | p)
      · exact wild v
      dsimp only [Sum.elim_inr]; split
      exacts [wild' _, fun _ _ => Limits.comp_zero.trans Limits.zero_comp.symm])
    (fun p : Σ l, κ l × ι l => ⟨0, (1, .inl (π p.1 p.2.1), Z p.1 p.2.1 p.2.2) :: Finset.univ.toList.map fun m => (-Z' p.1 p.2.1 m, .inr ⟨p.1, m, p.2.2⟩, 1)⟩)
    (by simp [Affine.eval, Function.comp_def, comm, -End.mul_def, -End.one_def]) (fun v : W => ⟨0, [(e' v, .inl v, e v)]⟩) η0
  replace eq l k i : ‖ψ (.inl (π l k)) * Z l k i - ∑ m, Z' l k m * ψ (.inr ⟨l, m, i⟩)‖ ≤ ε / (n + 1) := by
    simpa [Affine.eval, Function.comp_def, sub_eq_add_neg] using eq ⟨l, k, i⟩
  obtain ⟨g, fix, o⟩ := off.exists_copy cQ (Nominal.lies ψ)
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at fix
  refine ⟨fun v => g • ψ (.inl v), lies_pi.2 fun v => o.apply (.inl v), fun v => ?_, fun l x => ⟨fun m => ∑ i, g • ψ (.inr ⟨l, m, i⟩) * x i, fun k => ?_⟩⟩
  · have h := large v
    simp only [Affine.eval, map_zero, zero_add, List.map_cons, List.map_nil, List.sum_singleton, Sum.elim_inl, RingHom.id_apply] at h
    rw [← Laurent.rank_smul g] at h; simp only [smul_mul', fix] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by grw [div_le_self pos.le (by simp)]) (len_nonneg Y))
  replace eq i := (Laurent.rank_smul g _).trans_le (eq l k i)
  simp only [smul_sub, smul_mul', Finset.smul_sum, fix] at eq
  calc _ = ‖∑ i, (g • ψ (.inl (π l k)) * Z l k i - ∑ m, Z' l k m * g • ψ (.inr ⟨l, m, i⟩)) * x i‖ := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    _ ≤ ∑ _ : ι l, ε / (n + 1) := norm_sum_le_of_le _ fun i _ => (rank_mul_le_left ..).trans (eq i)
    _ ≤ ε := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; grw [big l, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith

end FormsAsCovers.Hall.Pad
