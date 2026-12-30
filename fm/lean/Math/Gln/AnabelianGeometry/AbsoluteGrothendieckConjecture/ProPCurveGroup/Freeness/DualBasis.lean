import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.CharacterCount

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_dual {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) (fr_L p F)) :
    ∃ x : Fin m → F, ∀ i j, (b j : F → ZMod p) (x i) = if i = j then 1 else 0 := by
  classical
  have hadd : ∀ j y y', (b j : F → ZMod p) (y * y') = (b j : F → ZMod p) y + (b j : F → ZMod p) y' :=
    fun j => (b j).2.1
  have hpow : ∀ j y (n : ℕ), (b j : F → ZMod p) (y ^ n) = n * (b j : F → ZMod p) y := by
    intro j y n
    induction n with
    | zero => simp [fr_L_one p (b j).2]
    | succ n ih => rw [pow_succ, hadd, ih]; push_cast; ring
  let A : Submodule (ZMod p) (Fin m → ZMod p) :=
    { carrier := Set.range fun y j => (b j : F → ZMod p) y
      add_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
        exact ⟨y * y', funext fun j => hadd j y y'⟩
      zero_mem' := ⟨1, funext fun j => fr_L_one p (b j).2⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl⟩
        exact ⟨y ^ c.val, funext fun j => by
          show (b j : F → ZMod p) (y ^ c.val) = c * (b j : F → ZMod p) y
          rw [hpow, ZMod.natCast_zmod_val]⟩ }
  have hA : A = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top A (lt_top_iff_ne_top.2 hne)
    apply hφ0
    set a : Fin m → ZMod p := fun i => φ (fun j => if i = j then 1 else 0)
    have h1 : ∀ y, ∑ i, (b i : F → ZMod p) y * a i = 0 := fun y => by
      have h2 : φ (fun j => (b j : F → ZMod p) y) = 0 := hφ ⟨y, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ] at h2
      simpa [smul_eq_mul] using h2
    have hsum : ∑ i, a i • b i = 0 := by
      apply Subtype.ext
      funext y
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply]
      rw [← h1 y]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have ha0 : ∀ i, a i = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent a hsum
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      show v i • a i = 0
      rw [ha0, smul_zero]
  have hx : ∀ i, ∃ y : F, (fun j => (b j : F → ZMod p) y) = fun j => if i = j then 1 else 0 := fun i => by
    have h1 : (fun j => if i = j then (1 : ZMod p) else 0) ∈ A := hA ▸ Submodule.mem_top
    exact h1
  choose x hx using hx
  exact ⟨x, fun i j => congrFun (hx i) j⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
