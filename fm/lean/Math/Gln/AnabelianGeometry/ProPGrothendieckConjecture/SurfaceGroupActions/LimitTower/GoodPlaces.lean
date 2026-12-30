import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Metric AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionLimitTower.A Classical
open scoped Pointwise IntermediateField Matrix

theorem exists_ringEquiv_extending_of_isAlgClosed {k K : Type} [Field k] [Field K] [IsAlgClosed K] (x : k →+* K) (α : k ≃+* k) :
    ∃ τ : K ≃+* K, ∀ f, τ (x f) = x (α f) := by
  let _ : Algebra k K := x.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let φ : Algebra.adjoin k (Set.range ((↑) : s → K)) ≃+* Algebra.adjoin k (Set.range ((↑) : s → K)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s α).trans hs.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K K φ, fun f => ?_⟩
  have h1 : x f = algebraMap (Algebra.adjoin k (Set.range ((↑) : s → K))) K (algebraMap k _ f) := rfl
  have h2 : φ (algebraMap k _ f) = algebraMap k _ (α f) := by
    show hs.1.aevalEquiv (MvPolynomial.mapEquiv s α (hs.1.aevalEquiv.symm (algebraMap k _ f))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap, h2]
  rfl

theorem norm_p_padicComplex_eq_inv₂ (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] p := by simp
  rw [this, norm_algebraMap', Padic.norm_p]

theorem ultrafilter_eq_of_ker_eq {k K : Type} [Field k] [Field K] (μ : (ℕ → k) →+* K) {U U' : Ultrafilter ℕ}
    (h : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (h' : ∀ f, μ f = 0 ↔ ∀ᶠ l in U', f l = 0) : U = U' := by
  refine Ultrafilter.ext fun s => ?_
  have hs : {l | (if l ∈ s then (0 : k) else 1) = 0} = s := by
    ext l; by_cases hl : l ∈ s <;> simp [hl]
  have := (h fun l => if l ∈ s then (0 : k) else 1).symm.trans (h' fun l => if l ∈ s then (0 : k) else 1)
  simpa only [Filter.Eventually, hs, Ultrafilter.mem_coe] using this

theorem fo_map_ringEquiv {K m : Type} [Field K] [Fintype m] (τ : K ≃+* K) {R : ℕ} {F : MvPolynomial (m ⊕ m) K} (h : IsFormWithoutRadical R F) :
    IsFormWithoutRadical R (map (τ : K →+* K) F) := by
  have key : ∀ v, τ (eval v F) = eval (fun i => τ (v i)) (map (τ : K →+* K) F) := fun v => by
    rw [MvPolynomial.eval_map]
    exact MvPolynomial.eval₂_comp_left (τ : K →+* K) (RingHom.id K) v F
  refine ⟨h.1.map _, h.2.1, fun e => h.2.2.1 (MvPolynomial.map_injective _ τ.injective (by rw [e, map_zero])), fun w hw => ?_⟩
  have h0 := h.2.2.2 (fun i => τ.symm (w i)) fun a b => τ.injective (by
    rw [key, key]
    have e1 : (fun i => τ (Sum.elim (a + fun i => τ.symm (w i)) b i)) = Sum.elim ((fun i => τ (a i)) + w) (fun i => τ (b i)) := by
      funext i; cases i <;> simp
    have e2 : (fun i => τ (Sum.elim a b i)) = Sum.elim (fun i => τ (a i)) (fun i => τ (b i)) := by
      funext i; cases i <;> simp
    rw [e1, e2, hw])
  funext i
  have := congrFun h0 i
  simpa using congrArg τ this

theorem ringAut_smul_eq_algEquiv_smul {F0 k : Type} [Field F0] [Field k] [Algebra F0 k] (s : k ≃ₐ[F0] k) (r : RingAut k) (hr : ∀ z, r z = s z) (W : ValuationSubring k) :
    r • W = s • W := by
  have : r = s.toRingEquiv := RingEquiv.ext hr
  subst this
  ext z; rfl

theorem gd_of_gridRelationsBaseChange_of_ultrapower : GridRelationsBaseChange → EqualRelationsEqualOrbits → UltrapowerProperties → GenericPointStatement₃ → FormsAtGenericPoint := fun _ hO hU hG => by
  intro p _ k _ _ _ F0 E _ _ π _ ι t _ σ G _ _ κ' h R B ρ F hι ht hπ hl V hV hVi
  obtain ⟨⟨K, iK, μ, hμ⟩, -⟩ := hU (PadicAlgCl p) (G 0) (h 0) (R 0) (hl 0).1
  obtain ⟨hK0, hK1, hK2, U, hUμ, -⟩ := (hU (PadicAlgCl p) (G 0) (h 0) (R 0) (hl 0).1).2 K μ hμ
  have hl' : ∀ l, ∃ (ρ' : G l →* Matrix (Fin (h l)) (Fin (h l)) K) (F' : MvPolynomial (Fin (h l) ⊕ Fin (h l)) K),
      IsUltralimit μ (fun i => ρ (V i) l) (fun i => F (V i) l) ρ' F' ∧ IsFormWithoutRadical (R l) F' ∧
      ∀ q, q ∈ ProjectiveFixedPointElements ρ' F' ↔ ∀ᶠ i in U, q ∈ ProjectiveFixedPointElements (ρ (V i) l) (F (V i) l) := fun l => by
    obtain ⟨U', hU', H⟩ := ((hU (PadicAlgCl p) (G l) (h l) (R l) (hl l).1).2 K μ hμ).2.2.2
    obtain rfl := ultrafilter_eq_of_ker_eq μ hUμ hU'
    obtain ⟨ρ', F', h1, h2, h3, -⟩ := H (fun i => ρ (V i) l) (fun i => F (V i) l)
      (Filter.Eventually.of_forall fun i => (hl l).2.1 _ (hV i l))
    exact ⟨ρ', F', h1, h2, h3⟩
  choose ρ' F' hρF using hl'
  obtain ⟨x, hx⟩ := hG p ℂ_[p] (norm_p_padicComplex_eq_inv₂ p) (PadicAlgCl p) k ι t (B 0) hι ht K μ V hμ (fun i => hV i 0) hVi
  have hxl := fun l => hx (G l) (h l) (R l) (B l) (fun W => ρ W l) (fun W => F W l) (ρ' l) (F' l) (hl l).1 (hl l).2.1
    (hρF l).1 (hρF l).2.1.1 (fun n => ((hl l).2.2 n).1)
  refine ⟨K, iK, hK0, hK1, μ, U, x, ρ', F', hμ.1, hUμ, hK2 p ⟨RingHom.id _⟩,
    fun l => ⟨(hρF l).1, (hρF l).2.1, (hρF l).2.2, fun n => (hxl l n).1⟩, fun e => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extending_of_isAlgClosed x (π e).toRingEquiv
  have hs : ∀ W : ValuationSubring k, ((π e).toRingEquiv : RingAut k) • W = π e • W := ringAut_smul_eq_algEquiv_smul (π e) _ fun _ => rfl
  refine ⟨τ, fun f => hτ f, fun l => ?_⟩
  exact hO K (G l) (h l) (R l) (hl l).1 (((τ.mapMatrix : Matrix (Fin (h l)) (Fin (h l)) K ≃+* _) : _ →* _).comp (ρ' l))
    ((ρ' l).comp (κ' l e).toMonoidHom) (map (τ : K →+* K) (F' l)) (F' l) (fo_map_ringEquiv τ (hρF l).2.1) (hρF l).2.1
    fun n => (hxl l n).2 (π e).toRingEquiv (σ e) (κ' l e) τ (hπ e).1 (hπ e).2 (fun f => hτ f) fun W hW hW' => by
      rw [hs W] at hW' ⊢
      exact ((hl l).2.2 n).2 e W hW hW'
end ProPGrothendieck.SurfaceActionLimitTower.C
