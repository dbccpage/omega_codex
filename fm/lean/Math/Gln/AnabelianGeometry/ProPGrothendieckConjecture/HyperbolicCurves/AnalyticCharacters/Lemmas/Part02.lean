import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries Matrix
theorem exists_ne_zero_algebraMap_comp_eq_smul {Λ F : Type} [CommRing Λ] [IsDomain Λ] [Field F] [Algebra Λ F] [IsFractionRing Λ F] {r : ℕ} {u : Fin r → F} (hu : u ≠ 0) :
    ∃ (b : F) (v : Fin r → Λ), v ≠ 0 ∧ algebraMap Λ F ∘ v = b • u := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Λ) u
  choose v hv using hb
  have e : algebraMap Λ F ∘ v = algebraMap Λ F b • u := funext fun i => (hv i).trans (Algebra.smul_def _ _)
  refine ⟨_, v, ?_, e⟩
  rintro rfl
  exact smul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2) hu (e.symm.trans (funext fun _ => map_zero _))
theorem analyticCharAux_holds : IR := by
  intro C _ _ r K ok M sv
  by_contra! h
  obtain ⟨u, um, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  obtain ⟨b, v, v0, hv⟩ := exists_ne_zero_algebraMap_comp_eq_smul (Λ := K.Λ) u0
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top M h.2.lt_top
  obtain ⟨a, l, l0, hl⟩ := exists_ne_zero_algebraMap_comp_eq_smul (Λ := K.Λ) (u := fun i => f (Pi.single i 1)) fun e => f0 ((Pi.basisFun K.F (Fin r)).ext fun i => by simpa using congrFun e i)
  have kl : ∀ w : Fin r → K.Λ, algebraMap _ K.F ∘ w ∈ M → l ⬝ᵥ w = 0 := fun w m => IsFractionRing.injective K.Λ K.F (by
    have := hf m
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    rw [RingHom.map_dotProduct, hl, smul_dotProduct, map_zero, dotProduct_comm]
    refine smul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this)
    exact congrArg (_ * f ·) (funext fun j => by simp [Pi.single_apply, eq_comm]))
  obtain ⟨k, hk⟩ := Function.ne_iff.1 l0
  obtain ⟨δ, δ0, le⟩ := ok.le
  refine smul_ne_zero (mul_ne_zero δ0 hk) v0 (ok.van _ fun ζ z => ?_)
  rw [show K.ev ζ ∘ ((δ * l k) • v) = (K.ev ζ δ * K.ev ζ (l k)) • K.ev ζ ∘ v from funext fun i => by simp, dotProduct_smul, smul_eq_mul, mul_eq_zero, mul_eq_zero, or_iff_not_imp_left, not_or]
  rintro ⟨n1, n2⟩
  have q : ∀ z, MvPolynomial.eval (K.y ζ z) (∑ i, MvPolynomial.X i * MvPolynomial.C (K.ev ζ (v i))) = K.y ζ z ⬝ᵥ (K.ev ζ ∘ v) := fun z => by simp [dotProduct]
  refine (q z).symm.trans (ok.zz ζ _ (fun s => ?_) z)
  obtain ⟨γ, P, z, L, hz⟩ := (le ζ n1).2 _ s
  have m0 : (γ ∘ l) ᵥ* P.adjugate = 0 := funext fun i => by
    obtain ⟨c, c0, hc⟩ := L.sv M sv _ rfl _ ⟨v, hv ▸ M.smul_mem b um, rfl⟩ i
    have w0 : (P *ᵥ (γ ∘ v)) i ≠ 0 := fun e => hz i (by
      have := congrArg constantCoeff e
      refine (q _).trans ?_
      simpa [mulVec, dotProduct, ← L.at0.1, ← L.at0.2] using this)
    have : ∀ w ∈ Submodule.span C⟦X⟧ {w | ∃ v : Fin r → K.Λ, algebraMap _ K.F ∘ v ∈ M ∧ w = P *ᵥ (γ ∘ v)}, ((γ ∘ l) ᵥ* P.adjugate) ⬝ᵥ w = 0 := fun w m => by
      induction m using Submodule.span_induction with
      | mem _ m =>
        obtain ⟨w, m, rfl⟩ := m
        have : (γ ∘ l) ⬝ᵥ (γ ∘ w) = 0 := ((γ : K.Λ →+* C⟦X⟧).map_dotProduct l w).symm.trans (by rw [kl w m, map_zero])
        rw [← dotProduct_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, this, smul_zero]
      | zero => simp
      | add _ _ _ _ a b => rw [dotProduct_add, a, b, add_zero]
      | smul _ _ _ a => rw [dotProduct_smul, a, smul_zero]
    simpa [c0, w0] using this _ hc
  have := congrFun (congrArg (· ᵥ* P) m0) k
  simp only [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, zero_vecMul, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero, L.det, false_or, Function.comp] at this
  exact n2 (by rw [← L.at0.1, this, map_zero])
end ProPGrothendieck.HyperbolicCurves
