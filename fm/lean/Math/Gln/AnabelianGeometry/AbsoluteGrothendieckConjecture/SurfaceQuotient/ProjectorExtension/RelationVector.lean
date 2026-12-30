import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.FreeGroupIdentities.RelatorBlocks

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
noncomputable section

section
variable {R : Type} [CommRing R] {g n : ℕ}

theorem ex_rho_blk (u : Gen g n → Rˣ) (s : Gen g n) (i : Fin g)
    (hs : ∀ k : Fin g, k ≠ i → ga k ≠ s ∧ gb k ≠ s) (hx : ∀ c : Fin n, gx c ≠ s) :
    ∃ v : Rˣ, rho u s = v * (relatorBlocks (heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R)) (Fin.castAdd n i)).a := by
  have e : rho u s = (List.ofFn (relatorBlocks (heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R)))).prod.a := by
    rw [← surfaceRelator₄_blk]
    rfl
  rw [e]
  apply exists_unit_prod_a_eq_mul
  intro k hk
  induction k using Fin.addCases with
  | left k =>
    have hk' : k ≠ i := fun h => hk (by rw [h])
    obtain ⟨h1, h2⟩ := hs k hk'
    have m1 : heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R) (ga k) ∈ heisenbergAZeroSubgroup :=
      mem_subgroupOfPredicate_iff.2 (by simp [heisenbergGenerators, h1])
    have m2 : heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R) (gb k) ∈ heisenbergAZeroSubgroup :=
      mem_subgroupOfPredicate_iff.2 (by simp [heisenbergGenerators, h2])
    rw [relatorBlocks, Fin.append_left]
    exact (heisenbergAZeroSubgroup (R := R)).mul_mem ((heisenbergAZeroSubgroup (R := R)).mul_mem ((heisenbergAZeroSubgroup (R := R)).mul_mem m1 m2)
      ((heisenbergAZeroSubgroup (R := R)).inv_mem m1)) ((heisenbergAZeroSubgroup (R := R)).inv_mem m2)
  | right c =>
    rw [relatorBlocks, Fin.append_right]
    simp [heisenbergGenerators, hx c]

theorem relationVector_snd_eq_unit_mul (u : Gen g n → Rˣ) (i : Fin g) : ∃ v : Rˣ, rho u (gb i) = v * ((u (ga i) : R) - 1) := by
  obtain ⟨v, hv⟩ := ex_rho_blk u (gb i) i (fun k hk => ⟨by simp, by simp [hk]⟩) (fun c => by simp)
  refine ⟨v, ?_⟩
  rw [hv, relatorBlocks, Fin.append_left]
  congr 1
  simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def]
  ring

theorem relationVector_fst_eq_unit_mul (u : Gen g n → Rˣ) (i : Fin g) : ∃ v : Rˣ, rho u (ga i) = v * ((u (gb i) : R) - 1) := by
  obtain ⟨v, hv⟩ := ex_rho_blk u (ga i) i (fun k hk => ⟨by simp [hk], by simp⟩) (fun c => by simp)
  refine ⟨-v, ?_⟩
  rw [hv, relatorBlocks, Fin.append_left]
  simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def]
  have hu : (u (ga i) : R) * ((u (ga i))⁻¹ : Rˣ) = 1 := Units.mul_inv _
  linear_combination (-(v : R) * (u (gb i) : R)) * hu

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
