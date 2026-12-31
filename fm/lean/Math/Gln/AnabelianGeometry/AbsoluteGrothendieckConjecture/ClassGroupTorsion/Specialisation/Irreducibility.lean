import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Specialisation.GenericMonicPolynomials

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial
noncomputable section

def monicFactorizationEquations {R : Type} [CommRing R] (G : R[X][X]) (a b D : ℕ) (z : ℕ × ℕ) :
    MvPolynomial ((Fin a × Fin D) ⊕ (Fin b × Fin D)) R :=
  ((G.map (mapRingHom MvPolynomial.C) - monicBivariatePolynomial (fun y => MvPolynomial.X (Sum.inl y)) *
    monicBivariatePolynomial (fun y => MvPolynomial.X (Sum.inr y))).coeff z.1).coeff z.2

theorem map_coeff_monicBivariatePolynomial_mul {R S : Type} [CommRing R] [CommRing S] (G : R[X][X]) (a b D : ℕ) (z : ℕ × ℕ)
    (ψ : MvPolynomial ((Fin a × Fin D) ⊕ (Fin b × Fin D)) R →+* S) :
    ψ (monicFactorizationEquations G a b D z) = ((G.map (mapRingHom (ψ.comp MvPolynomial.C)) -
      monicBivariatePolynomial (fun y => ψ (MvPolynomial.X (Sum.inl y))) *
      monicBivariatePolynomial (fun y => ψ (MvPolynomial.X (Sum.inr y)))).coeff z.1).coeff z.2 := by
  rw [← monicBivariatePolynomial_map ψ, ← monicBivariatePolynomial_map ψ, ← mapRingHom_comp, ← Polynomial.map_map,
    ← Polynomial.map_mul, ← Polynomial.map_sub, coeff_map, coe_mapRingHom, coeff_map]
  rfl

theorem monicBivariatePolynomial_mul_ne_map {k : Type} [Field k] [IsAlgClosed k] (G : k[X][X]) (hm : G.Monic)
    (hG : Irreducible G) (D a b : ℕ) : ∃ C : Finset k, a ≠ 0 → b ≠ 0 → ∀ A : Subring k,
      (C : Set k) ⊆ A → ∀ (L : Type) [Field L] (φ : A →+* L) (G0 : A[X][X]),
      G0.map (mapRingHom A.subtype) = G → ∀ (u : Fin a × Fin D → L) (w : Fin b × Fin D → L),
        monicBivariatePolynomial u * monicBivariatePolynomial w ≠ G0.map (mapRingHom φ) := by
  by_cases hab : a ≠ 0 ∧ b ≠ 0
  swap
  · exact ⟨∅, fun ha hb => absurd ⟨ha, hb⟩ hab⟩
  obtain ⟨C, hC⟩ := exists_certificate_no_common_zero (monicFactorizationEquations G a b D) fun v hv => by
    have h1 : G - monicBivariatePolynomial (fun y => v (Sum.inl y)) * monicBivariatePolynomial (fun y => v (Sum.inr y)) = 0 := by
      ext i j
      have h2 := map_coeff_monicBivariatePolynomial_mul G a b D (i, j) (MvPolynomial.eval v)
      have h3 : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id k := by ext; simp
      have h4 : MvPolynomial.eval v (monicFactorizationEquations G a b D (i, j)) = 0 := hv (i, j)
      rw [h3, mapRingHom_id, Polynomial.map_id, h4] at h2
      simp only [MvPolynomial.eval_X] at h2
      rw [← h2]; rfl
    have h5 := ((hm.irreducible_iff_natDegree).1 hG).2 _ _ (gen_monic _) (gen_monic _)
      (sub_eq_zero.1 h1).symm
    rw [natDegree_monicBivariatePolynomial, natDegree_monicBivariatePolynomial] at h5
    exact h5.elim hab.1 hab.2
  refine ⟨C, fun _ _ A hA L _ φ G0 h0 u w e => hC A hA (monicFactorizationEquations G0 a b D) (fun z => ?_) L
    (MvPolynomial.eval₂Hom φ (Sum.elim u w)) fun z => ?_⟩
  · have h3 : (MvPolynomial.map (σ := (Fin a × Fin D) ⊕ (Fin b × Fin D)) A.subtype).comp
        MvPolynomial.C = MvPolynomial.C.comp A.subtype := by ext1; simp
    rw [map_coeff_monicBivariatePolynomial_mul, h3, ← mapRingHom_comp, ← Polynomial.map_map, h0]
    simp only [MvPolynomial.map_X]
    rfl
  · have h3 : (MvPolynomial.eval₂Hom φ (Sum.elim u w)).comp MvPolynomial.C = φ := by ext1; simp
    rw [map_coeff_monicBivariatePolynomial_mul, h3, ← e]
    simp

theorem irreducible_map_of_specialization {k : Type} [Field k] [IsAlgClosed k] (G : k[X][X]) (hm : G.Monic)
    (hG : Irreducible G) : ∃ C : Finset k, ∀ (A : Subring k), (C : Set k) ⊆ A →
      ∀ (L : Type) [Field L] (φ : A →+* L) (G0 : A[X][X]),
      G0.map (mapRingHom A.subtype) = G → Irreducible (G0.map (mapRingHom φ)) := by
  classical
  obtain ⟨D, hD⟩ := exists_bound_coeff_coeff_eq_zero G
  choose C hC using monicBivariatePolynomial_mul_ne_map G hm hG D
  refine ⟨(Finset.range (G.natDegree + 1) ×ˢ Finset.range (G.natDegree + 1)).biUnion
    fun z => C z.1 z.2, fun A hA L _ φ G0 h0 => ?_⟩
  have hm0 : G0.Monic :=
    monic_of_injective (f := mapRingHom A.subtype) (map_injective _ A.subtype_injective) (h0 ▸ hm)
  have hm1 := hm0.map (mapRingHom φ)
  have hd : (G0.map (mapRingHom φ)).natDegree = G.natDegree := by
    rw [← h0, hm0.natDegree_map, hm0.natDegree_map]
  have hD1 : ∀ i j, D ≤ j → ((G0.map (mapRingHom φ)).coeff i).coeff j = 0 := fun i j hj => by
    have h1 := hD i j hj
    rw [← h0, coeff_map, coe_mapRingHom, coeff_map] at h1
    rw [coeff_map, coe_mapRingHom, coeff_map, A.subtype_injective (h1.trans (map_zero _).symm),
      map_zero]
  refine hm1.irreducible_iff_natDegree.2 ⟨fun e => ?_, fun U W hU hW e => ?_⟩
  · rw [e, natDegree_one] at hd
    exact hG.ne_one (hm.natDegree_eq_zero.1 hd.symm)
  · by_contra hne
    push Not at hne
    have h2 := hU.natDegree_mul hW
    rw [e, hd] at h2
    refine hC U.natDegree W.natDegree hne.1 hne.2 A (fun c hc => hA (Finset.mem_biUnion.2
      ⟨(U.natDegree, W.natDegree), by simp; omega, hc⟩)) L φ G0 h0
      (fun z => (U.coeff z.1).coeff z.2) (fun z => (W.coeff z.1).coeff z.2) ?_
    rw [monicBivariatePolynomial_coeff_eq hU (bound_dvd hm1.ne_zero ⟨W, e.symm⟩ hD1),
      monicBivariatePolynomial_coeff_eq hW (bound_dvd hm1.ne_zero (Dvd.intro_left U e) hD1), e]
end
end AbsoluteGrothendieck.ClassGroupPTorsion
