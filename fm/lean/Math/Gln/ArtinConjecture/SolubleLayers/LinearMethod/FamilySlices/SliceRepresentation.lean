import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.ContinuityAndLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.BoundaryRing.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Polarisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching
namespace ArtinSoluble.L.Cut
open Polynomial ArtinSoluble.R.HeckeFamilyGluing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : R.Family D.toR} {X : R.Slice D.toR} [X.Principal] (C : Cut Y X)
  {θ : Bool → Bool → Rep.Sys D X.Λ} {ρ : Det D.GK (ZMod p) Y.𝕋}

theorem reverse_dvd {T A : Type} [CommRing T] [CommRing A] (f : T →+* A) {a b : Polynomial T} (h : a.reverse ∣ b) : (a.map f).reverse ∣ b.map f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := f) (p := a))
  refine dvd_trans ⟨reflect k 1, ?_⟩ (Polynomial.map_dvd f h)
  rw [reverse, reverse, ← reflect_mul _ _ le_rfl (by simp), mul_one, ← hk, reflect_map]

theorem exists_repAt (h : Rep.Imports θ) {t : Y.𝕋} (ht : C.f (algebraMap _ _ t) ≠ 0) : ∃ s : R.RepAt Y, s.φ t ≠ 0 := by
  obtain ⟨M, ties⟩ := h.exists_preRep
  have l := h.laws true
  obtain ⟨ρ, d⟩ := M.exists_descends l (ties true)
  have : CharZero M.A := charZero_of_injective_algebraMap M.injective
  have : PComplete p M.A := .of_mem (IsLocalRing.maximalIdeal _) (by
    simpa only [map_natCast] using map_nonunit (algebraMap X.Λ M.A) _ (PComplete.mem_maximalIdeal p X.Λ))
  refine ⟨⟨M.A, (algebraMap X.Λ _).comp (C.f.comp (algebraMap _ _)), M.ρ, M.isLift.isRep D.isGoodModulus_basePlaces.toIsModulus, M.isLift.N, d.trace_conjugate_eq_trace_inv l,
    fun w a b c φ f => ?_, fun w a τ φ b => ?_⟩, (map_ne_zero_iff _ M.injective).2 ht⟩
  · rw [d.frob l a b c f, C.H, Polynomial.map_map]
  have k := d.patching l a b
  rw [C.Hplus, C.Hminus, C.δ, ← Polynomial.map_mul, Polynomial.map_map] at k
  refine ⟨k.1, fun e x y => ?_⟩
  rw [← Polynomial.map_map]
  exact k.2 _ (reverse_dvd _ x) (by simpa using reverse_dvd (C.f.comp (algebraMap _ _)) y)

theorem isDet (h : R.IsRho Y ρ) {A : Type} [CommRing A] [IsLocalRing A] (f : Y.𝕋 →+* A) [IsLocalHom f] :
    Rep.IsDet (D := D) (ρ.map f) fun w => (Y.H w).map f := by
  refine ⟨fun i => ((h.cont i).localHom f).congr (by simp), fun g ⟨w, n, m⟩ x => ?_, fun w a b c φ k _ => congrArg (Polynomial.map f) (h.frob w a b c φ k)⟩
  have := h.level x (x⁻¹ * g * x⁻¹⁻¹) (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (conj_mem_ramKer x⁻¹.2 (I_le_ramKer _ n ⟨m, g.2⟩))))
  exact congrArg (Polynomial.map f) (by simpa [mul_assoc] using this)

theorem genericKuriharaRelation (h : Rep.Imports θ) (hρ : R.IsRho Y ρ) (irr : (ρ.map (C.f.comp (algebraMap _ _))).IrreducibleAt D.cyclotomicCharacterK.ker ⊥) (s b) :
    (θ s b).GenericKuriharaRelation₂ (ρ.map (C.f.comp (algebraMap _ _))) := by
  obtain ⟨M, ties⟩ := h.exists_preRep
  have l := h.laws s
  obtain ⟨σ, d⟩ := M.exists_descends l (ties s)
  suffices e : σ = ρ.map (C.f.comp (algebraMap _ _)) from e ▸ d.genericKuriharaRelation b
  refine R.Rigid.unique (cyc D.toR) (by simp [hρ.trace_conjugate_eq_trace_inv]) (fun g => M.injective ?_) irr
    (eq_of_frob D.toR (d.isDet.cont 1).neg ((isDet hρ _).cont 1).neg fun w φ k => ?_)
  · simpa only [← Det.trace_map, d.map_eq, Det.trace_of] using d.trace_conjugate_eq_trace_inv l g
  have : σ.poly φ = X.H w := Polynomial.map_injective _ M.injective
    ((congrArg (·.poly φ) d.map_eq).trans (d.frob l (k.notMem ∘ .inr) k.good k.deep k.frob))
  simp [Det.trace, this, hρ.goodFrob k, C.H]

end ArtinSoluble.L.Cut
