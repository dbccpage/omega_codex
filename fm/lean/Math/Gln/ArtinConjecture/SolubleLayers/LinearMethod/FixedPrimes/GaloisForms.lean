import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Lifting
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
noncomputable section
namespace ArtinSoluble.L.Fix
open Lines Matrix Selmer IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {A R ι ν : Type} [CommRing A] [CA.IsCNL A]
  [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {W : MatRep K.toSubgroup ν R} {Q : ι → Marked p} {ℓ : ι → ν → R} {E : ImagQuad p} {Z : Set (Place p)} {d : Finset ι → R}

theorem cycle_eq_zero {c} (hc : c ∈ Rep.cycles W) {h} (hh : h ∈ trivialOn W.lin (pPlaces p)) : (c.sum fun g a => a ⬝ᵥ h g) = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lsum R fun g => (dotProductBilin R R).flip (h g)))).2 ?_ hc
  rintro c ⟨v, hv, k⟩
  obtain ⟨x, hx⟩ := hh v hv
  change ∑ g ∈ c.support, c g ⬝ᵥ h g = 0
  refine Eq.trans ?_ ((congrArg (· ⬝ᵥ x) k.zero).trans (zero_dotProduct x))
  simp only [Finsupp.sum, sum_dotProduct, ← dotProduct_mulVec, sub_mulVec, one_mulVec]
  exact Finset.sum_congr rfl fun g hg => congrArg _ (hx g (k.mem g hg))

theorem exists_isKolyvaginClasses_of_mem_forms (hL : W.Lined A E S Z Q ℓ) (h : d ∈ Rep.forms A W S Q ℓ) :
    ∃ κ, IsKolyvaginClasses A W S Q ℓ (d ∅) κ ∧ ∀ i, sf K.toSubgroup Q ℓ (κ i) (.inr i) = d {i} := by
  obtain ⟨M, c, hc, rfl⟩ := h
  have hZ := hL.bal.level.toIsPrimeSet.diff (isLevel_pPlaces K.toSubgroup).stable
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ S \ pPlaces p, g • z ∈ S \ pPlaces p := fun g => hZ.stable g g.2
  have hW := hL.rep.mono (Set.subset_union_left (t := primes K Q))
  let u (g : K.toSubgroup) := M.u (M.z, g • M.z)
  let co := LinearMap.pi fun g => (u g).mulVecLin
  let N := fromRows M.B (.of (Sum.elim (fun k => (c k).sum fun g a => a ᵥ* u g) fun i => ℓ i ᵥ* u (inK _ (Q i).τ)))
  have e0 : M.num Q ℓ c ∅ = N.det := congrArg det (by ext (k | k | k) <;> simp [N, u])
  have Ns (x j) : sf K.toSubgroup Q ℓ (co x) (.inl j) = (N *ᵥ x) (.inr (.inr j)) := dotProduct_mulVec _ _ _
  rw [e0]
  refine ⟨fun i => co (N.cramer (Pi.single (.inr (.inr i)) 1)), ⟨fun i => ?_, fun i j => ?_, fun y hy => ?_⟩, fun i => ?_⟩
  · exact IsSymbol.cocycle ((M.presents R).mapsTo (funext fun k => (congrFun (N.mulVec_cramer _) (.inl k)).trans (by simp))) sZ M.mem
  · rw [Ns, mulVec_cramer]; simp [Pi.single_apply]
  · obtain ⟨r, v, hv⟩ := hZ.exists_reps
    obtain ⟨j, -⟩ := hv.surj _ M.mem
    choose a ha using fun i => hy.2 _ (hv.mem i).1
    obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hy.1 hW.cobd (mem_iff_of_reps hv hZ.stable) (fun i j g => hv.inj i j g g.2) a ha
    obtain ⟨x, hx, ex⟩ := (M.presents R).surjOn hb
    obtain ⟨w, hw⟩ : ∃ w, co x = y + cobd W.lin w := ⟨b (v j, M.z) - a j, funext fun g => (congrFun ex _).trans <| by
      have h1 := hb.add _ (hv.mem j) _ M.mem _ (sZ g _ M.mem)
      rw [← hb.add _ (hv.mem j) _ (sZ g _ (hv.mem j)) _ (sZ g _ M.mem), hb.equiv, e] at h1
      rw [Pi.add_apply, cobd_apply, map_sub]; linear_combination h1⟩
    have : N *ᵥ x = ∑ i, sf K.toSubgroup Q ℓ y (.inl i) • Pi.single (.inr (.inr i)) 1 := by
      ext (k | k | k)
      · exact (congrFun hx k).trans (by simp)
      · have := cycle_eq_zero (hc k) (h := co x) fun v h => hw ▸ (add_mem hy (hW.range_cobd_le _ ⟨w, rfl⟩)).2 v (hL.bal.level.pPlaces_subset h)
        refine (sum_dotProduct _ _ _).trans ((Finset.sum_congr rfl fun g _ => (dotProduct_mulVec _ _ _).symm).trans (this.trans (by simp)))
      · rw [← Ns, hw]; simp [Bundle.ρ_τ hL, Pi.single_apply]
    have := congrArg (fun v => co (N.cramer v)) this
    simp only [map_sum, map_smul] at this
    rw [← this, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, map_smul, hw, smul_add, sub_add_cancel_left]
    exact neg_mem (Submodule.smul_mem _ _ ⟨w, rfl⟩)
  · have : M.num Q ℓ c {i} = (N.updateRow (.inr (.inr i)) (ℓ i ᵥ* u (inK _ (Q i).φ))).det := congrArg det <| by
      ext (k | k | k)
      · simp [N]
      · simp [N, u]
      · by_cases h : k = i <;> simp [N, u, h]
    rw [this, ← cramer_transpose_apply]
    refine (dotProduct_mulVec _ _ _).trans ?_
    rw [cramer_eq_adjugate_mulVec, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose, dotProduct_mulVec, dotProduct_single_one]

theorem exists_isKolyvaginClasses_of_mem_span_forms (hL : W.Lined A E S Z Q ℓ) (h : d ∈ Submodule.span R (Rep.forms A W S Q ℓ)) :
    ∃ κ, IsKolyvaginClasses A W S Q ℓ (d ∅) κ ∧ ∀ i, sf K.toSubgroup Q ℓ (κ i) (.inr i) = d {i} := by
  induction h using Submodule.span_induction with
  | mem _ h => exact exists_isKolyvaginClasses_of_mem_forms hL h
  | zero => exact ⟨0, ⟨fun _ => zero_mem _, by simp, fun _ _ => by simp⟩, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨κ, a, e⟩ := a
    obtain ⟨κ', b, e'⟩ := b
    refine ⟨κ + κ', ⟨fun i => add_mem (a.mem i) (b.mem i), fun i j => ?_, fun z hz => ?_⟩, fun i => by simp only [Pi.add_apply, map_add, e, e']⟩
    · simp only [Pi.add_apply, map_add, a.s, b.s, ite_add_zero]
    · simpa only [Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem (a.strict z hz) (b.strict z hz)
  | smul a _ _ h =>
    obtain ⟨κ, h, e⟩ := h
    exact ⟨fun i => a • κ i, ⟨fun i => Submodule.smul_mem _ _ (h.mem i), fun i j => by rw [map_smul, Pi.smul_apply, h.s]; simp, fun z hz => by
      simpa only [Pi.smul_apply, smul_eq_mul, smul_sub, Finset.smul_sum, smul_smul, mul_comm] using Submodule.smul_mem _ a (h.strict z hz)⟩,
      fun i => by simp only [map_smul, Pi.smul_apply, e]⟩

end ArtinSoluble.L.Fix
