import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem exists_ringHom_approx_mem_kk (hD : AlgebraicPointsDense) (F : Set ℂ) (hF : F.Finite) (η : ℝ) (hη : η > 0) :
    ∃ (R : Subring ℂ) (φ : R →+* ℂ), (∀ x ∈ F, x ∈ R) ∧
      (∀ x : R, x.1 ∈ F → ‖φ x - x.1‖ < η) ∧ (∀ x, φ x ∈ kk) ∧ ∀ x : R, x.1 ∈ kk → φ x = x.1 := by
  have : Finite F := hF
  obtain ⟨c', h1, h2⟩ := hD F (fun x => x.1) η hη
  let a : MvPolynomial F kk →+* ℂ := (MvPolynomial.aeval (fun x : F => x.1)).toRingHom
  let b : MvPolynomial F kk →+* ℂ := (MvPolynomial.aeval c').toRingHom
  have hk : RingHom.ker a.rangeRestrict ≤ RingHom.ker b := by
    intro m hm
    rw [RingHom.ker_rangeRestrict] at hm
    exact h2 m hm
  let φ : a.range →+* ℂ := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨b, hk⟩
  have hφ : ∀ m, φ (a.rangeRestrict m) = b m := fun m =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ m
  refine ⟨a.range, φ, fun x hx => ⟨MvPolynomial.X ⟨x, hx⟩, by simp [a]⟩, ?_, ?_, ?_⟩
  · intro x hx
    have : x = a.rangeRestrict (MvPolynomial.X ⟨x.1, hx⟩) :=
      Subtype.ext (by rw [RingHom.coe_rangeRestrict]; simp [a])
    have e : φ x = c' ⟨x.1, hx⟩ := by
      conv_lhs => rw [this, hφ]
      simp [b]
    rw [e]; exact (h1 ⟨x.1, hx⟩).2
  · intro x
    obtain ⟨m, rfl⟩ := a.rangeRestrict_surjective x
    rw [hφ]
    induction m using MvPolynomial.induction_on with
    | C r => simp only [b, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C]; exact r.2
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa [b] using (h1 i).1)
  · intro x hx
    have : x = a.rangeRestrict (MvPolynomial.C ⟨x.1, hx⟩) :=
      Subtype.ext (by rw [RingHom.coe_rangeRestrict]; simp [a]; rfl)
    conv_lhs => rw [this, hφ]
    simp [b]; rfl

private def auxPolynomialInvariant {A : Type} [CommRing A] (g : A[X]) (d : ℕ) : A :=
  resultant g (derivative g) d (d - 1)

private theorem auxPolynomialInvariant_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : A[X]) (d : ℕ) :
    auxPolynomialInvariant (g.map f) d = f (auxPolynomialInvariant g d) := by
  unfold auxPolynomialInvariant
  rw [derivative_map, resultant_map_map]

private theorem separable_map_evalRingHom_iff (g : ℂ[X][X]) (hg : g.Monic) (z : ℂ) :
    (g.map (evalRingHom z)).Separable ↔ (auxPolynomialInvariant g g.natDegree).eval z ≠ 0 := by
  have hm := hg.map (evalRingHom z)
  have := auxPolynomialInvariant_map (evalRingHom z) g g.natDegree
  rw [coe_evalRingHom] at this
  rw [← this, separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero,
    natDegree_derivative, hg.natDegree_map, auxPolynomialInvariant]

theorem b1_specializationImplication : specializationImplication := by
  classical
  intro hD S u g hS hg hu
  set D := auxPolynomialInvariant g g.natDegree with hDdef
  have hDu : D.eval u.1 ≠ 0 := (separable_map_evalRingHom_iff g hg _).1 hu
  have hD0 : D ≠ 0 := by intro h; simp [h] at hDu
  let T : Finset ℂ := D.roots.toFinset.filter (· ∉ S)
  let t : Fin T.card → ℂ := fun i => (T.equivFin.symm i).1
  have htT : ∀ i, D.eval (t i) = 0 ∧ t i ∉ S := fun i => by
    have := (T.equivFin.symm i).2
    simp only [T, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hD0] at this
    exact this
  have hsur : ∀ z, D.eval z = 0 → z ∉ S → ∃ i, t i = z := fun z h1 h2 =>
    ⟨T.equivFin ⟨z, by simp [T, hD0, h1, h2]⟩, by simp [t]⟩
  refine ⟨T.card, t, Subtype.val_injective.comp T.equivFin.symm.injective,
    fun i => ⟨(htT i).2, fun h => hDu (h ▸ (htT i).1)⟩, ?_, ?_⟩
  · intro z hz
    rw [separable_map_evalRingHom_iff g hg]
    intro h
    exact hz ((em (z ∈ S)).imp id (hsur z h))
  intro η hη
  let F : Set ℂ := (⋃ p ∈ insert 0 g.coeffs, (insert 0 p.coeffs : Finset ℂ)) ∪
    (D.roots.toFinset ∪ {D.leadingCoeff, D.leadingCoeff⁻¹})
  have hF : F.Finite :=
    ((insert 0 g.coeffs).finite_toSet.biUnion fun p _ => Finset.finite_toSet _).union
      ((Finset.finite_toSet _).union (Set.toFinite _))
  have hc : ∀ i j, (g.coeff i).coeff j ∈ F := fun i j => by
    left
    simp only [Set.mem_iUnion]
    refine ⟨g.coeff i, ?_, ?_⟩
    · rw [Finset.mem_insert]
      exact (em _).imp id coeff_mem_coeffs
    · rw [Finset.mem_coe, Finset.mem_insert]
      exact (em _).imp id coeff_mem_coeffs
  have hr : ∀ z ∈ D.roots, z ∈ F := fun z hz => Or.inr (Or.inl (by simpa using hz))
  obtain ⟨R, φ, hR, hnear, hk, hfix⟩ := exists_ringHom_approx_mem_kk hD F hF η hη
  have hinj : Function.Injective (mapRingHom R.subtype) :=
    map_injective _ R.subtype_injective
  obtain ⟨G, hG⟩ : g ∈ lifts (mapRingHom R.subtype) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    have : g.coeff i ∈ lifts R.subtype := by
      rw [lifts_iff_coeff_lifts]
      intro j
      exact ⟨⟨_, hR _ (hc i j)⟩, rfl⟩
    exact this
  rw [coe_mapRingHom] at hG
  have hGm : G.Monic := monic_of_injective hinj (hG ▸ hg)
  have hGd : G.natDegree = g.natDegree := by rw [← hG, hGm.natDegree_map]
  have hGc : ∀ i j, ((G.coeff i).coeff j).1 = (g.coeff i).coeff j := fun i j => by
    rw [← hG]; simp
  have hm' := hGm.map (mapRingHom φ)
  have htF : ∀ i, t i ∈ F := fun i => hr _ ((mem_roots hD0).2 (htT i).1)
  refine ⟨G.map (mapRingHom φ), fun i => φ ⟨t i, hR _ (htF i)⟩, ⟨hm', fun i j => ?_⟩,
    fun i j => ?_, fun i => hnear _ (htF i), ?_⟩
  · simp only [coeff_map, coe_mapRingHom]
    rw [← hGc]
    refine ⟨hnear _ (hGc i j ▸ hc i j), fun h => ?_⟩
    rw [show (G.coeff i).coeff j = 0 from Subtype.ext h, map_zero]
  · simp only [coeff_map, coe_mapRingHom]; exact hk _
  intro z hz
  rw [separable_map_evalRingHom_iff _ hm', hGm.natDegree_map, auxPolynomialInvariant_map, hGd]
  let l : R := ⟨D.leadingCoeff, hR _ (Or.inr (Or.inr (by simp)))⟩
  let l' : R := ⟨D.leadingCoeff⁻¹, hR _ (Or.inr (Or.inr (by simp)))⟩
  have hl : φ l ≠ 0 := by
    have : l * l' = 1 := Subtype.ext (mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hD0))
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, this, map_one])
  let rs : Multiset R := D.roots.attach.map fun x => ⟨x.1, hR _ (hr _ x.2)⟩
  have hrs : rs.map (fun x : R => x.1) = D.roots := by
    simp [rs, Multiset.map_map]
  have hE : auxPolynomialInvariant G g.natDegree = C l * (rs.map fun r => X - C r).prod := by
    apply hinj
    rw [← auxPolynomialInvariant_map, hG, ← hDdef, (IsAlgClosed.splits D).eq_prod_roots, ← hrs]
    simp [l, Polynomial.map_multiset_prod, Multiset.map_map]
  rw [hE]
  simp only [coe_mapRingHom, Polynomial.map_mul, map_C, eval_mul, eval_C,
    Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map]
  refine mul_ne_zero hl (Multiset.prod_ne_zero ?_)
  intro h
  obtain ⟨r, hrr, h0⟩ := Multiset.mem_map.1 h
  have h0 : z = φ r := by simpa [sub_eq_zero] using h0
  have hroot : r.1 ∈ D.roots := hrs ▸ Multiset.mem_map_of_mem _ hrr
  apply hz
  by_cases hs : r.1 ∈ S
  · left; rw [h0, hfix r (hS.2 hs)]; exact hs
  · obtain ⟨i, hi⟩ := hsur _ ((mem_roots hD0).1 hroot) hs
    exact Or.inr ⟨i, by rw [h0]; exact congrArg φ (Subtype.ext hi)⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
