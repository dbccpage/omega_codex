import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.RationalToPadic

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingWordEvaluation

open Module Polynomial AnticommutingRightComposition AnticommutingRationalToPadic

variable {l : ℕ} [Fact l.Prime] {E V : Type} [AddCommGroup E] [AddCommGroup V]
  [Module ℚ_[l] E] [Module ℚ_[l] V]

noncomputable def evV (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (a : Module.End ℚ_[l] V) :
    FreeAlgebra ℤ (Fin 5) →ₐ[ℤ] Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) :=
  FreeAlgebra.lift ℤ (Fin.lastCases (RightComp₂ a) (fun i => (T i).1))

theorem word_eval_generator_last (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (a : Module.End ℚ_[l] V) :
    evV T a (FreeAlgebra.ι ℤ (Fin.last 4)) = RightComp₂ a := by
  simp only [evV, FreeAlgebra.lift_ι_apply, Fin.lastCases_last]

theorem word_eval_generator_castSucc (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (a : Module.End ℚ_[l] V)
    (i : Fin 4) : evV T a (FreeAlgebra.ι ℤ (Fin.castSucc i)) = (T i).1 := by
  simp only [evV, FreeAlgebra.lift_ι_apply, Fin.lastCases_castSucc]

theorem sa_zsmul {L : AddSubgroup (V →ₗ[ℚ_[l]] E)} {x : V →ₗ[ℚ_[l]] E} {N : ℤ} (hN : N ≠ 0)
    (h : IsInSaturation L (N • x)) : IsInSaturation L x := by
  obtain ⟨M, hM, hx⟩ := h
  exact ⟨M * N, mul_ne_zero hM hN, by rwa [mul_smul]⟩

theorem sa_of_zsmul {L : AddSubgroup (V →ₗ[ℚ_[l]] E)} {x : V →ₗ[ℚ_[l]] E} (N : ℤ)
    (h : IsInSaturation L x) : IsInSaturation L (N • x) := by
  obtain ⟨M, hM, hx⟩ := h
  exact ⟨M, hM, by rw [smul_comm]; exact L.zsmul_mem hx N⟩

theorem sa_add {L : AddSubgroup (V →ₗ[ℚ_[l]] E)} {x y : V →ₗ[ℚ_[l]] E} (hx : IsInSaturation L x) (hy : IsInSaturation L y) :
    IsInSaturation L (x + y) := by
  obtain ⟨M, hM, hx⟩ := hx
  obtain ⟨N, hN, hy⟩ := hy
  refine ⟨M * N, mul_ne_zero hM hN, ?_⟩
  rw [smul_add]
  refine L.add_mem ?_ ?_
  · rw [mul_comm, mul_smul]; exact L.zsmul_mem hx N
  · rw [mul_smul]; exact L.zsmul_mem hy M

theorem sa_rat {L : AddSubgroup (V →ₗ[ℚ_[l]] E)} {x : V →ₗ[ℚ_[l]] E} (q : ℚ) (hx : IsInSaturation L x) :
    IsInSaturation L ((q : ℚ_[l]) • x) := by
  apply sa_zsmul (N := (q.den : ℤ)) (by exact_mod_cast q.den_nz)
  have e : ((q.den : ℤ) • ((q : ℚ_[l]) • x)) = q.num • x := by
    rw [← Int.cast_smul_eq_zsmul ℚ_[l], ← Int.cast_smul_eq_zsmul ℚ_[l] q.num, smul_smul]
    congr 1
    have h1 : (q : ℚ) * q.den = q.num := Rat.mul_den_eq_num q
    have h2 : ((q * q.den : ℚ) : ℚ_[l]) = ((q.num : ℚ) : ℚ_[l]) := by rw [h1]
    push_cast at h2
    rw [mul_comm]; exact_mod_cast h2
  rw [e]; exact sa_of_zsmul _ hx

theorem sa_comp {L : AddSubgroup (V →ₗ[ℚ_[l]] E)} {a : Module.End ℚ_[l] V}
    (ha : ∀ j ∈ L, IsInSaturation L (j ∘ₗ a)) {x : V →ₗ[ℚ_[l]] E} (hx : IsInSaturation L x) : IsInSaturation L (x ∘ₗ a) := by
  obtain ⟨N, hN, hNx⟩ := hx
  apply sa_zsmul hN
  have e : N • (x ∘ₗ a) = (N • x) ∘ₗ a := by
    rw [← Int.cast_smul_eq_zsmul ℚ_[l], ← Int.cast_smul_eq_zsmul ℚ_[l], LinearMap.smul_comp]
  rw [e]; exact ha _ hNx

noncomputable def WordOperator (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (a : Module.End ℚ_[l] V)
    (P : Fin 4 → Fin 4 → FreeAlgebra ℤ (Fin 5)) (N : Fin 4 → Fin 4 → ℤ) (k k' : Fin 4) :
    Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) :=
  ((N k k' : ℚ_[l])⁻¹) • evV T a (P k k')

end AnticommutingWordEvaluation
end PadicSections.G.LocalCurveModels
