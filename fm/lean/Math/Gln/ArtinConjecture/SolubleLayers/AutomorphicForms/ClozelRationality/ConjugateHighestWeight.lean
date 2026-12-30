import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.TwistedWeights
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
noncomputable section
namespace ArtinSoluble.X.Clozel
variable {n d d' : ℕ}

def sG (s : ℂ ≃+* ℂ) (n : ℕ) : GL (Fin n) ℂ →* GL (Fin n) ℂ := Matrix.GeneralLinearGroup.map s.toRingHom

theorem mapGL_val_apply (s : ℂ ≃+* ℂ) (g : GL (Fin n) ℂ) (i j : Fin n) : (sG s n g).val i j = s (g.val i j) := rfl

theorem mapGL_symm_apply_apply (s : ℂ ≃+* ℂ) (g : GL (Fin n) ℂ) : sG s.symm n (sG s n g) = g := by
  ext i j
  simp [mapGL_val_apply]

theorem mapGL_apply_symm_apply (s : ℂ ≃+* ℂ) (g : GL (Fin n) ℂ) : sG s n (sG s.symm n g) = g := by
  ext i j
  simp [mapGL_val_apply]

def sRep (s : ℂ ≃+* ℂ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) : GL (Fin n) ℂ →* Mat d ℂ :=
  ((s.toRingHom.mapMatrix : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d) (Fin d) ℂ) : _ →* _).comp (ξ.comp (sG s.symm n))

theorem sRep_apply (s : ℂ ≃+* ℂ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) (g) : sRep s ξ g = (ξ (sG s.symm n g)).map s := rfl

theorem conjugateRep_mapGL (s : ℂ ≃+* ℂ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) (g) : sRep s ξ (sG s n g) = (ξ g).map s := by
  rw [sRep_apply, mapGL_symm_apply_apply]

theorem map_mv (s : ℂ ≃+* ℂ) (M : Mat d ℂ) (x : Fin d → ℂ) : M.map s *ᵥ (s ∘ x) = s ∘ (M *ᵥ x) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem s_alg (s : ℂ ≃+* ℂ) {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : UnitaryTraceComparison.Wt.Alg ξ) : UnitaryTraceComparison.Wt.Alg (sRep s ξ) := by
  obtain ⟨N, P, hP⟩ := h
  refine ⟨N, fun i j => MvPolynomial.map s.toRingHom (P i j), fun g i j => ?_⟩
  have h1 := congrArg s (hP (sG s.symm n g) i j)
  have h2 : s (sG s.symm n g).val.det = g.val.det := by
    have := RingHom.map_det s.toRingHom (sG s.symm n g).val
    refine this.trans (congrArg Matrix.det ?_)
    ext a b
    simp [mapGL_val_apply]
  have h3 : s (MvPolynomial.eval (fun p : Fin n × Fin n => (sG s.symm n g).val p.1 p.2) (P i j)) =
      MvPolynomial.eval (fun p : Fin n × Fin n => g.val p.1 p.2) (MvPolynomial.map s.toRingHom (P i j)) := by
    rw [MvPolynomial.eval_map]
    have e : (fun p : Fin n × Fin n => g.val p.1 p.2) = s.toRingHom ∘ fun p : Fin n × Fin n => (sG s.symm n g).val p.1 p.2 := by
      ext p
      simp [mapGL_val_apply]
    have e2 := MvPolynomial.eval₂_comp_left s.toRingHom (RingHom.id ℂ)
      (fun p : Fin n × Fin n => (sG s.symm n g).val p.1 p.2) (P i j)
    rw [MvPolynomial.eval₂_id, RingHom.comp_id] at e2
    rw [e]
    exact e2
  rw [map_mul, map_pow, h2, h3] at h1
  exact h1

theorem s_irr (s : ℂ ≃+* ℂ) {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : WeilDeligneTheory.Irred ξ) : WeilDeligneTheory.Irred (sRep s ξ) := by
  refine ⟨h.1, fun U hU => ?_⟩
  let U' : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {x | (s ∘ x) ∈ U}
      add_mem' := fun {a b} ha hb => by
        have e : (s ∘ (a + b)) = (s ∘ a) + (s ∘ b) := by ext i; simp
        rw [Set.mem_ofPred_eq, e]
        exact U.add_mem ha hb
      zero_mem' := by
        have e : (s ∘ (0 : Fin d → ℂ)) = 0 := by ext i; simp
        rw [Set.mem_ofPred_eq, e]
        exact U.zero_mem
      smul_mem' := fun c x hx => by
        have e : (s ∘ (c • x)) = s c • (s ∘ x) := by ext i; simp
        rw [Set.mem_ofPred_eq, e]
        exact U.smul_mem _ hx }
  have hinv : ∀ g, ∀ x ∈ U', ξ g *ᵥ x ∈ U' := fun g x hx => by
    have := hU (sG s n g) _ hx
    rw [conjugateRep_mapGL, map_mv] at this
    exact this
  have hb : ∀ u : Fin d → ℂ, s ∘ (s.symm ∘ u) = u := fun u => by ext i; simp
  rcases h.2 U' hinv with h0 | h1
  · left
    refine eq_bot_iff.2 fun u hu => ?_
    have h2 : (s.symm ∘ u) ∈ U' := by
      show s ∘ (s.symm ∘ u) ∈ U
      rwa [hb]
    rw [h0, Submodule.mem_bot] at h2
    have := hb u
    rw [h2] at this
    rw [Submodule.mem_bot, ← this]
    ext i
    simp
  · right
    refine eq_top_iff.2 fun u _ => ?_
    have h2 : (s.symm ∘ u) ∈ U' := by rw [h1]; exact Submodule.mem_top
    have h3 : s ∘ (s.symm ∘ u) ∈ U := h2
    rwa [hb] at h3

theorem isHighestWeight_conjugateRep (s : ℂ ≃+* ℂ) {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : DefiniteUnitaryGroup.IsHighestWeightRep a (sRep s ξ) := by
  obtain ⟨hA, hi, v, hv0, hv⟩ := h
  refine ⟨s_alg s hA, s_irr s hi, s ∘ v, fun e => hv0 ?_, fun b hb => ?_⟩
  · ext i
    have := congrFun e i
    simpa using this
  · have h1 : (sG s.symm n b).val.BlockTriangular id := fun i j hij => by
      rw [mapGL_val_apply, hb hij, map_zero]
    rw [sRep_apply, map_mv, hv _ h1]
    ext i
    simp [mapGL_val_apply, map_prod, map_zpow₀]
end ArtinSoluble.X.Clozel
