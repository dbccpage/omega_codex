import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.SmoothVectorNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂

theorem exε {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ u ∈ S, 0 < f u) : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ S, ε ≤ f u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  | insert a S _ ih =>
    obtain ⟨ε, h1, h2⟩ := ih fun u hu => hf u (Finset.mem_insert_of_mem hu)
    refine ⟨min ε (f a), lt_min h1 (hf a (Finset.mem_insert_self a S)), fun u hu => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | h
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (h2 u h)

theorem noC {R : Type} [Ring R] (e' : R ≃+* ℝ) (e : R ≃+* ℂ) : False := by
  have h : (e' (e.symm I)) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
  nlinarith [sq_nonneg (e' (e.symm I))]

theorem main : ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerAtOneNonvanishing → AdelicAnalysis.St_cmp → St_vec := by
  intro hmod hcs hnz hcmp F _ _ _ _ A μ p hμ hj hsame hvec f L τ hf hL
  obtain ⟨S, a, hp⟩ := eig_par hf
  obtain ⟨M, 𝒰, _, hCS, hne, hSat⟩ := hcs F f S a hp
  obtain ⟨L₁, _, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod F ℝ μ _ A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : ℝ)) ≠ 0 := by simp
  choose Fi hF hF1 using fun j => hnz ℝ μ hμ f.n (((1 : ℤ) : ℝ)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm Fi hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : F)) 0 (⇑(0 : AdelicBoundedContinuous F f.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  have hCl := (hCS.2 v hv𝒰).1.resolve_left hv0
  obtain ⟨hcu, hsm, _⟩ := id hCl
  have hLev := (hCS.2 v hv𝒰).2.1
  let g : Form F := ⟨f.n, f.pos, v, hcu⟩
  have e1 : p f = p g := hsame f g hsm
  obtain ⟨ε, hε, hεS⟩ := exε S (fun u => ‖pv u M.val‖) fun u _ => norm_pos_iff.2 (Units.map (pv u).toMonoidHom M).ne_zero
  have hLvl : Lvl S ε g.φ := by
    intro u hu x hx hxe y
    refine hLev (finitePlaceEmbedding u x) y ⟨?_, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
    · rw [((hcmp F f.n).jF u x).1, Units.val_one, sub_self]
      exact le_of_eq norm_zero
    · by_cases hw : w = u
      · subst hw
        rw [((hcmp F f.n).jF w x).2.1]
        exact ⟨hx, fun a b => le_trans (hxe a b) (hεS w hu)⟩
      · rw [((hcmp F f.n).jF u x).2.2 w hw]
        exact ⟨one_mem _, fun a b => by simp⟩
  have hInf : ∀ τ', HasInfinitesimalCharacter τ' g.φ ((L τ' : Multiset CharacterEntry).map Prod.snd) := by
    intro τ'
    have h1 := ((hL.2 v hCl τ').2 hSmA).1
    have e2 : (L τ' : Multiset CharacterEntry).map (rA ℝ) = (L τ' : Multiset CharacterEntry).map Prod.snd := by
      refine Multiset.map_congr rfl fun x _ => ?_
      unfold rA
      rw [show dd ℝ = 1 from Module.finrank_self ℝ]; simp
    rw [e2] at h1
    refine ⟨fun e => by rw [← hj f.n τ' e]; exact h1, fun e _ _ => ?_⟩
    exact (noC (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal (InfinitePlace.mk τ'))) e).elim
  rw [e1, hvec S ε g a (fun τ' => (L τ' : Multiset CharacterEntry).map Prod.snd) hε (fun u hu => hSat v hv𝒰 u hu) hLvl hInf]

end GeneralLinearForms.Proofs₂.SmoothVectorNonvanishing
