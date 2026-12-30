import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Reciprocity

open Module Matrix

namespace ArtinSoluble.Selmer

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S Z : Set (Place p)}
  {A R κ ι σ σ' : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Field κ] [Algebra A κ]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype σ']

theorem reciprocity (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) {ρ : MatRep K.toSubgroup ι R}
    (hρ : ρ.IsRep A S) {h h' : K.toSubgroup → ι → R} (hh : h ∈ ρ.cocycles A S) (hh' : h' ∈ (ρ.tate A).cocycles A S)
    {Q : Set (Place p)} {w : σ → Place p} (hQ : IsReps K Q w) {τ φ : σ → K.toSubgroup}
    (hq : ∀ i, Marked.IsDeep ⟨w i, τ i, φ i⟩ K) (hu : ∀ i, (w i).I ≤ K)
    (htriv : ∀ v ∈ S \ Q, h ∈ trivialOn ρ.lin {v} ∨ h' ∈ trivialOn (ρ.tate A).lin {v})
    (ψ : ℤ_[p] →+* A) (c : σ → ℤ_[p]) (C : ℤ_[p]) (hc : ∀ i, c i * (w i).tame (τ i) = C) :
    ∑ i, ψ (c i) • (h (τ i) ⬝ᵥ ρ.tate A (τ i) *ᵥ h' (φ i) - h (φ i) ⬝ᵥ ρ.tate A (φ i) *ᵥ h' (τ i)) = 0 :=
  reciprocity' hK hS hρ hh hh' (isPrimeSet_primesOf _ (Set.toFinite _)) (reps_primesOf hQ) hq hu
    (fun v hv => htriv v ⟨hv.1, fun h => hv.2 (subset_primesOf hQ h)⟩) ψ c C hc

variable {ρ : MatRep K.toSubgroup ι κ}

theorem finrank_Sel (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hZ : IsStable K Z) (hZS : Z ⊆ S)
    (hρ : ρ.IsRep A S) {v : σ → Place p} (hv : IsReps K Z v) {v' : σ' → Place p} (hv' : IsReps K (S \ Z) v') :
    finrank κ (ρ.SelmerClasses A S Z) + ∑ i, finrank κ (localInv ρ.lin (v i)) + finrank κ (ρ.tate A).lin.invariants +
      (∑ i, Dual.pDeg K (v i)) * Fintype.card ι =
    finrank κ ((ρ.tate A).SelmerClasses A S (S \ Z)) + ∑ i, finrank κ (localInv (ρ.tate A).lin (v' i)) + finrank κ ρ.lin.invariants +
      K.toSubgroup.index / 2 * Fintype.card ι := by
  have hρ' := hρ.tate hS.pPlaces_subset
  have := finite_cocycles hK hS hρ
  have := finite_cocycles hK hS hρ'
  have h1 := finrank_classes _ (hρ.range_cobd_le Z)
  have h2 := finrank_classes _ (hρ'.range_cobd_le (S \ Z))
  have h3 := finrank_selmerCocyclesTrivialOn hK hS hZ hZS hρ hv hv'
  linarith

theorem finrank_Sel_regular (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S) {Q : Set (Place p)}
    {w : σ → Place p} (hQ : IsReps K Q w) (hQS : Q ⊆ (S \ Z) \ E.P) (h : ∀ v ∈ Z, localInv ρ.lin v = ⊥)
    (h' : ∀ v ∈ (S \ Z) \ Q, localInv (ρ.tate A).lin v = ⊥) :
    finrank κ (ρ.SelmerClasses A S Z) = finrank κ ((ρ.tate A).SelmerClasses A S (S \ Z)) + ∑ i, finrank κ (localInv (ρ.tate A).lin (w i)) := by
  have hc := hZ.level.toIsPrimeSet.diff hZ.stable
  have hQ' := isPrimeSet_primesOf K (Set.toFinite (Place.char '' Set.range w))
  obtain ⟨n, v, hv⟩ := hZ.isPrimeSet.exists_reps
  obtain ⟨n', v', hv'⟩ := (hc.diff hQ'.stable).exists_reps
  have H := finrank_Sel hp (E.complex.mono hZ.le) hZ.level hZ.stable (fun _ h => (hZ.upper h).1) hρ hv
    (reps_sum hQ'.stable (by rintro _ ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩; exact hc.stable g hg _ (hQS (hQ.mem i)).1)
      (reps_primesOf hQ) hv')
  have h0 : ∀ (ρ : MatRep K.toSubgroup ι κ) (v : Place p), localInv ρ.lin v = ⊥ → ρ.lin.invariants = ⊥ :=
    fun ρ v h => eq_bot_iff.2 fun x hx => h.le fun g _ => hx g
  obtain ⟨a, ha⟩ := E.P_nonempty
  have e1 : ∑ i, finrank κ (localInv ρ.lin (v i)) = 0 := Finset.sum_eq_zero fun i _ => by rw [h _ (hv.mem i), finrank_bot]
  have e2 : ∑ i, finrank κ (localInv (ρ.tate A).lin (Sum.elim w v' i)) = ∑ i, finrank κ (localInv (ρ.tate A).lin (w i)) :=
    (Fintype.sum_sum_type _).trans (add_eq_left.2 (Finset.sum_eq_zero fun i _ =>
      Submodule.finrank_eq_zero.2 (h' _ ⟨(hv'.mem i).1, fun h => (hv'.mem i).2 (subset_primesOf hQ h)⟩)))
  rw [sum_pDeg_balanced hZ hv, h0 _ _ (h _ (hZ.lower E.nonempty_Pbar.some_mem)), e1, e2,
    h0 _ a (h' a ⟨⟨hZ.level.pPlaces_subset (E.P_subset ha), fun h => (hZ.upper h).2 ha⟩, fun h => (hQS h).2 ha⟩)] at H
  omega

theorem selDet_ne_zero_iff (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S)
    (h : ∀ v ∈ Z, localInv ρ.lin v = ⊥) : ρ.selmerDetGenerator A S Z ≠ 0 ↔ ρ.SelmerClasses A S Z = ⊥ := by
  obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hZ
  obtain ⟨k, v, hv⟩ := hZ.isPrimeSet.exists_reps
  have hne := E.nonempty_Pbar.mono hZ.lower
  have := finite_cocycles (E.complex.mono hZ.le) hZ.level hρ
  have : FiniteDimensional κ (ρ.SelmerClasses A S Z) := Module.Finite.map _ _
  have h1 := finrank_classes _ (hρ.range_cobd_le Z)
  have h2 := finrank_H1 hZ.stable hne hρ hv (P.equiv κ).finiteDimensional
  rw [show ρ.lin.invariants = ⊥ from eq_bot_iff.2 fun x hx => (h _ hne.some_mem).le fun g _ => hx g, finrank_bot,
    finrank_fintype_fun_eq_card] at h1
  rw [Finset.sum_eq_zero fun i _ => by rw [h _ (hv.mem i), finrank_bot], ← (P.equiv κ).finrank_eq] at h2
  rw [← Submodule.finrank_eq_zero, show finrank κ (ρ.SelmerClasses A S Z) = finrank κ (LinearMap.ker (matVecLin κ D)) by linarith,
    Submodule.finrank_eq_zero, Ne, ← Ideal.span_singleton_eq_bot, hρ.span_selDet hZ, MatRep.selmerDetIdeal, P.symbolIdeal_eq,
    Ideal.span_singleton_eq_bot, ← exists_mulVec_eq_zero_iff, LinearMap.ker_eq_bot']
  simp [not_imp_not]

end ArtinSoluble.Selmer
