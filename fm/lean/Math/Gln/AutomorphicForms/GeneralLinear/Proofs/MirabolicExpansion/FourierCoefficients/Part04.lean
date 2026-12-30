import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k]
theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
theorem cont_col {n l : ℕ} : Continuous (col l : (Fin l → Ad k) → G k n) :=
  cont_uni.comp (continuous_pi fun p => by split_ifs <;> fun_prop)

theorem col_zero {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) (l : ℕ) : (col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  have := (hm.col l 0 0).2.1
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)

theorem ra_smul_dotProduct {ι : Type} [Fintype ι] (c : k) (η : ι → k) (x : ι → Ad k) :
    ra (c • η) ⬝ᵥ x = algebraMap k _ c * (ra η ⬝ᵥ x) := by
  simp only [dotProduct, ra, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem psi_zero (hp : St_psi) : psi (0 : Ad k) = 1 := by
  have := (hp k).2.2.2.1 0
  rwa [map_zero] at this

variable [AdeleTopologyProperties k]

theorem rel (hp : St_psi) (hf : St_four) (hm : St_mat) (hr : St_rep) (h1 : St_co1) (h2 : St_co2) (h3 : CoefficientColumnMeanZero)
    (n : ℕ) (c : k) (φ : AdelicBoundedContinuous k n) (hc : c ≠ 0) (hφ : IsCuspidalFunction₂ φ) (p : ℕ) (h : p < n) (h0 : 0 < p) :
    Rel p h.le (co c p φ) (co c (p - 1) φ) := by
  intro g hs
  obtain ⟨L, -, hL⟩ := (h1 k n c).clm p
  obtain ⟨iq, -, hcf⟩ := h2 k n c φ hφ.1 p
  set F : (Fin p → Ad k) → ℂ := fun x => co c p φ (col p x * g) with hF
  have cF : Continuous F := by
    rw [hF, ← hL φ]; exact (L φ).continuous.comp (cont_col.mul continuous_const)
  have pF : Per F := by
    intro ξ x
    have e : (col p (ra ξ) : G k n) = rat (col p ξ) := (((hm k n).map (Ad k) (algebraMap k (Ad k))).1 p ξ).symm
    have q : IsUnipotentFromRow p (col p ξ : GL (Fin n) k) := ((hm k n).qz p h.le _).2 ⟨_, 1, ((hm k n).col p ξ ξ).1, by simp⟩
    simp only [hF]
    rw [((hm (Ad k) n).col p (ra ξ) x).2.1, e, mul_assoc, iq _ _ q]
  have c0 : cf F 0 = 0 := by
    have : ∀ x : Fin p → Ad k, ra (0 : Fin p → k) ⬝ᵥ x = 0 := fun x => by simp [ra, dotProduct]
    simp only [cf, this, psi_zero hp, map_one, mul_one]
    exact h3 k n c φ hφ p g h0 h
  have c1 : ∀ ξ : NonzeroVector k p, cf F (c • ξ.1) = co c (p - 1) φ (rat (up h.le (rep ξ.1)) * g) := by
    intro ξ
    rw [← hcf h (rep ξ.1) g h0, ((hr k n p h.le h0).1 ξ.1 ξ.2)]
    simp only [cf, ra_smul_dotProduct, hF]
  have inj : Function.Injective (fun ξ : NonzeroVector k p => c • ξ.1) := fun a b e => Subtype.ext (smul_right_injective _ hc e)
  have out : ∀ ξ ∉ Set.range (fun ξ : NonzeroVector k p => c • ξ.1), cf F ξ = 0 := by
    intro ξ hξ
    by_cases z : ξ = 0
    · rw [z, c0]
    · exact absurd ⟨⟨c⁻¹ • ξ, smul_ne_zero (inv_ne_zero hc) z⟩, by simp [smul_smul, hc]⟩ hξ
  have sm : Summable fun ξ => ‖cf F ξ‖ := by
    rw [← inj.summable_iff (fun ξ hξ => by rw [out ξ hξ, norm_zero])]
    simpa only [Function.comp_def, c1] using hs
  have := hf k (Fin p) F cF pF sm 0
  simp only [dotProduct_zero, psi_zero hp, mul_one] at this
  rw [← inj.hasSum_iff out] at this
  simp only [Function.comp_def, c1] at this
  simpa only [hF, col_zero (hm (Ad k) n), one_mul] using this

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_four → ReductionTheory.St_mat → ReductionTheory.St_rep → St_co1 → St_co2 → CoefficientColumnMeanZero → CoefficientFourierRelation := by
  intro hp hf hm hr h1 h2 h3 k _ _ _ n c φ hc hφ
  have R := fun p h h0 => rel hp hf hm hr h1 h2 h3 n c φ hc hφ p h h0
  refine ⟨R, fun hne hz => hne ?_⟩
  have all : ∀ p, p < n → co c p φ = 0 := by
    intro p
    induction p with
    | zero => exact fun _ => hz
    | succ p ih =>
      intro h
      have r := R (p + 1) h p.succ_pos
      rw [Nat.add_sub_cancel, ih (by omega)] at r
      funext g
      have := r g (by simp)
      simpa using (this.unique (by simp))
  have top := (h1 k n c).top (n - 1) φ (by omega)
  rcases Nat.eq_zero_or_pos n with e | e
  · subst e
    exact DFunLike.coe_injective (by rw [← top]; exact hz)
  · exact DFunLike.coe_injective (by rw [← top]; exact all _ (by omega))

end GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart
