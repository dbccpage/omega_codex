import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Subspace
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Statements
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem commute_aeval_of_commute_padic {l : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra ℚ_[l] A] (a b : A) (h : Commute a b)
    (p : Polynomial ℚ_[l]) : Commute a (Polynomial.aeval b p) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

theorem pow_apply_mem_addSubgroup {G : Type} [AddCommGroup G] (H : AddSubgroup G) (A : Module.End ℤ G) (hA : ∀ x ∈ H, A x ∈ H)
    (i : ℕ) : ∀ x ∈ H, (A ^ i) x ∈ H := by
  induction i with
  | zero => intro x hx; simpa using hx
  | succ i ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hA _ (ih x hx)

theorem aeval_apply_mem_addSubgroup {G : Type} [AddCommGroup G] (H : AddSubgroup G) (A : Module.End ℤ G) (hA : ∀ x ∈ H, A x ∈ H)
    (p : Polynomial ℤ) : ∀ x ∈ H, Polynomial.aeval A p x ∈ H := by
  intro x hx
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  exact AddSubgroup.sum_mem _ fun i _ => by
    rw [LinearMap.smul_apply]
    exact AddSubgroup.zsmul_mem _ (pow_apply_mem_addSubgroup H A hA i x hx) _

section L
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem map_torsion_basis_eq_matrix_apply (hTM : ArtinSchreierPicard.TM) (T : PicardTorsionBasis l Ω F) (f : Pic Ω F →+ Pic Ω F) (v : Fin T.w → ℚ_[l]) :
    f (T.b v) = T.b (mq T f v) := by
  have h := (hTM l Ω F T).1 T.w (f.comp T.b) (fun v hv => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, (T.ker v).2 hv, map_zero])
  have hs := epsilon_spec (p := fun N : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (N *ᵥ v))
    (by obtain ⟨N, hN, -⟩ := h; exact ⟨N, hN⟩)
  unfold mq
  rw [Matrix.toLin'_apply]
  exact hs v

theorem commute_matrix_map_of_mul_comm (T : PicardTorsionBasis l Ω F) (f f' : Pic Ω F →+ Pic Ω F) (h : T.mt f * T.mt f' = T.mt f' * T.mt f) :
    Commute (mq T f) (mq T f') := by
  unfold PicardTorsionBasis.mt at h
  rw [← Matrix.map_mul, ← Matrix.map_mul] at h
  have h2 := Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective h
  unfold Commute SemiconjBy mq
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, h2]

theorem liftableThetaPart_stable_of_commute (hTM : ArtinSchreierPicard.TM) (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l])
    (f : Pic Ω F →+ Pic Ω F) (hf : ∀ x ∈ M.SameDiscClasses, f x ∈ M.SameDiscClasses) (hc : Commute (mq T f) (mq T φ)) :
    ∀ v ∈ LiftableThetaPart T M φ θ, mq T f v ∈ LiftableThetaPart T M φ θ := by
  intro v hv
  refine ⟨?_, fun n => ?_⟩
  · have h1 : Polynomial.aeval (mq T φ) (minpoly ℚ_[l] θ) v = 0 := hv.1
    have h2 := congrArg (fun g : Module.End ℚ_[l] (Fin T.w → ℚ_[l]) => g v)
      (commute_aeval_of_commute_padic (mq T f) (mq T φ) hc (minpoly ℚ_[l] θ)).eq
    simp only [Module.End.mul_apply, h1, map_zero] at h2
    exact h2.symm
  · rw [← map_smul, ← map_torsion_basis_eq_matrix_apply hTM]
    exact hf _ (hv.2 n)

def GaloisAndEndomorphismAction (T : PicardTorsionBasis l Ω F) (k₀ : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (φ : Pic Ω F →+ Pic Ω F) :
    Option (Au l) → Module.End ℚ_[l] (Fin T.w → ℚ_[l]) :=
  fun o => o.elim (mq T φ) fun σ => if IsIsometryFixingField k₀ σ then mq T (Pic.push (τ σ)) else 0

def StableSubspaceRestriction₂ {n : ℕ} (V : Submodule ℚ_[l] (Fin n → ℚ_[l])) (A : Option (Au l) → Module.End ℚ_[l] (Fin n → ℚ_[l]))
    (hA : ∀ o, ∀ v ∈ V, A o v ∈ V) : Option (Au l) → Module.End ℚ_[l] V :=
  fun o => (A o).restrict (hA o)

theorem stableSubspaceRestriction_apply {n : ℕ} (V : Submodule ℚ_[l] (Fin n → ℚ_[l])) (A : Option (Au l) → Module.End ℚ_[l] (Fin n → ℚ_[l]))
    (hA : ∀ o, ∀ v ∈ V, A o v ∈ V) (o : Option (Au l)) (v : V) : (StableSubspaceRestriction₂ V A hA o v).1 = A o v := rfl

theorem galoisAndEndomorphismAction_mem_liftableThetaPart (hTM : ArtinSchreierPicard.TM) (hyp252 : SemilinearAutPreservesPicSubgroup) {k : FinitePadicSubfield l} {a : κ} (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (k₀ : FinitePadicSubfield l)
    (τ : Au l → ConstantPreservingAut₃ Ω F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) (ζ ζ' : ConstantPreservingAut₃ Ω F) (hG : GoodChartCondition M k₀ k τ a)
    (hS : IsSourceData T M k₀ k τ φ θ ζ ζ') : ∀ o, ∀ v ∈ LiftableThetaPart T M φ θ, GaloisAndEndomorphismAction T k₀ τ φ o v ∈ LiftableThetaPart T M φ θ := by
  have hFixedPointSumPushforward : ∀ s : ConstantPreservingAut₃ Ω F, (∀ c, ∃ c', s.σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) →
      s.σ M.t = M.t → ∀ x ∈ M.SameDiscClasses, Pic.push s x ∈ M.SameDiscClasses := fun s h1 h2 => hyp252 l Ω κ F b M s h1 h2
  have hζ : ∀ x ∈ M.SameDiscClasses, Pic.push ζ x ∈ M.SameDiscClasses :=
    hFixedPointSumPushforward ζ (fun c => ⟨c, by rw [hS.2.1 c]; rfl, Iff.rfl⟩) hS.2.2.2.1
  obtain ⟨m, q, -, -, hq, -⟩ := hS.2.2.2.2.2.2
  have hφ : ∀ x ∈ M.SameDiscClasses, φ x ∈ M.SameDiscClasses := by
    intro x hx
    have e := congrArg (fun g : Module.End ℤ (Pic Ω F) => g x) hq
    simp only [AddMonoidHom.coe_toIntLinearMap] at e
    rw [e]
    exact aeval_apply_mem_addSubgroup M.SameDiscClasses _ hζ q x hx
  intro o v hv
  cases o with
  | none => exact liftableThetaPart_stable_of_commute hTM T M φ θ φ hφ (Commute.refl _) v hv
  | some σ =>
    show (if IsIsometryFixingField k₀ σ then mq T (Pic.push (τ σ)) else 0) v ∈ _
    split_ifs with hσ
    · refine liftableThetaPart_stable_of_commute hTM T M φ θ _ ?_ ?_ v hv
      · refine hFixedPointSumPushforward (τ σ) (fun c => ?_) (hG.2.2.1 σ hσ)
        obtain ⟨c', h1, h2⟩ := hG.1.cst σ hσ c
        refine ⟨c', h1, ?_⟩
        rw [b.ok.2.2.1, b.ok.2.2.1, h2, hσ.1]
      · exact commute_matrix_map_of_mul_comm T _ _ (hS.1.cm σ hσ)
    · simp only [LinearMap.zero_apply]
      exact zero_mem _
end L
end PadicSections.G.LocalCurveModels
