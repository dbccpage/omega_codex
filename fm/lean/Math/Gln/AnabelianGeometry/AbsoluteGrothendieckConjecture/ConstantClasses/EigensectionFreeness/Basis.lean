import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelEigensections

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

theorem fr_pid {O M ι : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M]
    [Finite ι] (Φ : M →ₗ[O] (ι → O)) (hΦ : Function.Injective Φ) : ∃ k : ℕ, Nonempty (Module.Basis (Fin k) O M) := by
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun O ι) (LinearMap.range Φ)
  exact ⟨k, ⟨b.map (LinearEquiv.ofInjective Φ hΦ).symm⟩⟩

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PlaneClassData p h R)

theorem fr_TT_pid (D : PB p h) (n : ℕ) : IsPrincipalIdealRing (TT D.K (D.ρ n)) := by
  obtain ⟨c, -, h1, h2⟩ := D.ρ_val n
  exact TT_pid h1 h2

def frS (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])) :
    ((Fin h → ℤ_[p]) → Fin R → IteratedPowerSeries D.K) →ₗ[TT D.K (D.ρ n)] (Fin R → IteratedPowerSeries D.K) where
  toFun g := ∑ a ∈ Ξ, D.br a • g a
  map_add' g g' := by simp [Finset.sum_add_distrib]
  map_smul' f g := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, fr_smul]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

theorem fr_S_apply (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])) (g) (r : Fin R) :
    frS D n Ξ g r = ∑ a ∈ Ξ, ex (D.β a) (D.γ a) * g a r := by
  simp [frS, Finset.sum_apply, PB.br]

def frG (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])) :
    Submodule (TT D.K (D.ρ n)) ((Fin h → ℤ_[p]) → Fin R → IteratedPowerSeries D.K) where
  carrier := {g | (∀ a r, T2 (D.r n) (D.ρ n) (g a r)) ∧ ∀ a, a ∉ Ξ → g a = 0}
  zero_mem' := by
    obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
    exact ⟨fun _ _ => (hS _).1 (zero_mem _), fun _ _ => rfl⟩
  add_mem' := fun {v w} hv hw => by
    obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
    exact ⟨fun a r => (hS _).1 (add_mem ((hS _).2 (hv.1 a r)) ((hS _).2 (hw.1 a r))),
      fun a ha => by rw [Pi.add_apply, hv.2 a ha, hw.2 a ha, add_zero]⟩
  smul_mem' := fun f w hw => by
    obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
    refine ⟨fun a r => ?_, fun a ha => by rw [Pi.smul_apply, hw.2 a ha, smul_zero]⟩
    rw [Pi.smul_apply, fr_smul]
    exact (hS _).1 (mul_mem ((hS _).2 (fr_C_T2 D.toPB f.2)) ((hS _).2 (hw.1 a r)))

theorem fr_slice {n : ℕ} {f : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) (i : ℕ) : PowerSeries.coeff i f ∈ TT D.K (D.ρ n) :=
  (fr_TT_iff (D.ρ_pos n) _).2 (((T2_slice (D.r_pos n) (D.ρ_pos n) f).1 hf).1 i)

theorem fr_G_zero {n : ℕ} {Ξ} (hΞ : D.IsLevelTransversal n Ξ) {g} (hg : g ∈ frG D n Ξ) (h0 : frS D n Ξ g = 0) : g = 0 := by
  funext a r
  by_cases ha : a ∈ Ξ
  · refine D.rep_zero (D.Xi_sep hΞ) (g := fun a => g a r) ⟨?_, fun a _ => ⟨hg.1 a r, fun _ _ => Subfield.mem_top _⟩⟩ a ha
    rw [← fr_S_apply, h0]; rfl
  · rw [hg.2 a ha]; rfl

theorem fr_G_onto {n : ℕ} {Ξ} (hΞ : D.IsLevelTransversal n Ξ) {w : Fin R → IteratedPowerSeries D.K} (hw : ∀ r, w r ∈ frA D.toPB n) :
    ∃ g ∈ frG D n Ξ, frS D n Ξ g = w := by
  classical
  choose g hg using fun r => D.A_rep le_top hΞ ((fr_mem _ _ _).1 (hw r))
  refine ⟨fun a r => if a ∈ Ξ then g r a else 0, ⟨fun a r => ?_, fun a ha => by funext r; simp [ha]⟩, ?_⟩
  · by_cases ha : a ∈ Ξ
    · simpa [ha] using ((hg r).2 a ha).1
    · simpa [ha] using (frG D n Ξ).zero_mem.1 a r
  · funext r
    rw [fr_S_apply, (hg r).1]
    exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]

theorem isThetaEigenvector_eq_zero_of_X_sq_dvd {y : D.K} {w : Fin R → IteratedPowerSeries D.K} (hw : IsThetaEigenvector D.T y w)
    (h0 : ∀ r, (PowerSeries.X : IteratedPowerSeries D.K) ^ 2 ∣ w r) : w = 0 := by
  obtain ⟨C, hC⟩ := D.idem
  have : CharZero (PowerSeries D.K) := charZero_of_injective_ringHom (PowerSeries.C_injective (R := D.K))
  exact eig_zero D.T C hC (PowerSeries.C y) w hw fun i =>
    ⟨PowerSeries.X_pow_dvd_iff.1 (h0 i) 0 (by omega), PowerSeries.X_pow_dvd_iff.1 (h0 i) 1 (by omega)⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
