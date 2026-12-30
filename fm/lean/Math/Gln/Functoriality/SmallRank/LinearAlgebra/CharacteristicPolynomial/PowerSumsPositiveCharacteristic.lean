import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section

open Polynomial
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂

theorem psum_eq {K : Type} [Field K] (p : ℕ) [CharP K p] {S S' : Multiset K} (hS : S.card < p)
    (hS' : S'.card < p) (h : ∀ k : ℕ, (S.map (· ^ k)).sum = (S'.map (· ^ k)).sum) : S = S' := by
  have hp : ∀ q : K[X], (S.map q.eval).sum = (S'.map q.eval).sum := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q a b => simp only [Polynomial.eval_add, Multiset.sum_map_add, a, b]
    | monomial k c => simp only [Polynomial.eval_monomial, Multiset.sum_map_mul_left, h]
  ext a
  let q : K[X] := ∏ b ∈ (S + S').toFinset.erase a, (X - C b)
  have e : ∀ N : Multiset K, N ≤ S + S' → (N.map q.eval).sum = N.count a * q.eval a := fun N le => by
    rw [Finset.sum_multiset_map_count, Finset.sum_eq_single a, nsmul_eq_mul]
    · intro b hb ne
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (i := b) (Finset.mem_erase.2 ⟨ne, Multiset.mem_toFinset.2
        (Multiset.mem_of_le le (Multiset.mem_toFinset.1 hb))⟩) (by simp), smul_zero]
    · intro h; rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 h), zero_smul]
  have q0 : q.eval a ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun b hb => by simpa [sub_eq_zero] using (Finset.mem_erase.1 hb).1.symm
  have := hp q
  rw [e _ le_self_add, e _ le_add_self] at this
  have hc := (CharP.natCast_eq_natCast K p).1 (mul_right_cancel₀ q0 this)
  exact Nat.ModEq.eq_of_lt_of_lt hc (lt_of_le_of_lt (Multiset.count_le_card _ _) hS)
    (lt_of_le_of_lt (Multiset.count_le_card _ _) hS')

theorem charpoly_fin_four_eq_prod_roots {K : Type} [Field K] [IsAlgClosed K] (M : Matrix (Fin 4) (Fin 4) K) :
    M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M.charpoly.roots :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    IsAlgClosed.card_roots_eq_natDegree).symm

theorem card_roots4 {K : Type} [Field K] [IsAlgClosed K] (M : Matrix (Fin 4) (Fin 4) K) :
    M.charpoly.roots.card = 4 := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem trace_pow_fin_four_eq_sum_roots_pow {K : Type} [Field K] [IsAlgClosed K] (M : Matrix (Fin 4) (Fin 4) K) (k : ℕ) :
    (M ^ k).trace = (M.charpoly.roots.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ (charpoly_fin_four_eq_prod_roots M) k, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem charpoly_eq_prod_of_trace_pow_eq {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p] (hp : 4 < p)
    (M : Matrix (Fin 4) (Fin 4) K) (a : Fin 4 → K) (h : ∀ k : ℕ, (M ^ k).trace = ∑ i, a i ^ k) :
    M.charpoly = ∏ i, (X - C (a i)) := by
  have e : M.charpoly.roots = Finset.univ.val.map a := by
    refine psum_eq p (by rw [card_roots4]; omega) (by simp; omega) fun k => ?_
    rw [← trace_pow_fin_four_eq_sum_roots_pow, h, Multiset.map_map]; rfl
  rw [charpoly_fin_four_eq_prod_roots, e, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl

theorem separable_prod_X_sub_C_fin_four {K : Type} [Field K] (a : Fin 4 → K) (ha : Function.Injective a) :
    (∏ i, (X - C (a i))).Separable := by
  rw [Polynomial.separable_prod_X_sub_C_iff']
  intro i _ j _ hij; exact ha hij

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial
open AutomorphyLiftingStatement
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem charP_kl' (E : Cf l) : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (rs E)]
  exact LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one)

theorem residueMap_eq_of_isResidue {T : CompleteNoetherianLocalAlgebra E} {a : T.R} {c : kl l} (h : Rsd T a c) : LocalLiftingRing.A.rr T a = c := by
  obtain ⟨o, h1, h2⟩ := h; rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1, h2]

theorem tr_red {m : ℕ} (r : Rep m (Ol l)) (g : G) : (red r g).val.trace = residue _ (r g).val.trace := by
  simp [red, Matrix.trace, map_sum]

theorem red_hom {m : ℕ} {H : Subgroup G} {r : Rep m (Ol l)} (h : IsHom H r) : IsHom H (red r) := by
  intro a ha b hb; simp [red, h a ha b hb]

theorem coeff_map_sum {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (Y : MonoidAlgebra A G)
    (u : G → B) : (MonoidAlgebra.mapRingHom G f Y).coeff.sum (fun g c => c * u g) =
      Y.coeff.sum (fun g c => f c * u g) := by
  have : (MonoidAlgebra.mapRingHom G f Y).coeff = Finsupp.mapRange f (map_zero f) Y.coeff := by
    ext g; simp
  rw [this, Finsupp.sum_mapRange_index (fun _ => zero_mul _)]

theorem isSupportedInSubgroup_mapRingHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {H : Subgroup G} {Y : MonoidAlgebra A G}
    (h : IsSupportedInSubgroup H Y) : IsSupportedInSubgroup H (MonoidAlgebra.mapRingHom G f Y) := by
  intro g hg
  refine h g (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hg ?_)
  simp [h0]

theorem tr_diag_pow {A : Type} [CommRing A] {m : ℕ} (d : Fin m → A) (k : ℕ) :
    ((Matrix.diagonal d) ^ k).trace = ∑ i, d i ^ k := by
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl

theorem psum_fam {k : Fld} {T : CompleteNoetherianLocalAlgebra E} {X J : Type} {x : X → T.R} {t : G → T.R} {r : J → Rep 4 (Ol l)}
    {val : J → X → Ol l} {ρ₁ ρ₂ : Rep 2 T.R} (hf : Fam (Gal k) T 4 x t r val) (hb : Blk (Gal k) T t ρ₁ ρ₂)
    (j : J) (Y : MonoidAlgebra T.R G) (hY : IsSupportedInSubgroup (Gal k) Y) (n : ℕ) :
    (monoidAlgebraLinearExtension (red (r j)) (MonoidAlgebra.mapRingHom G (LocalLiftingRing.A.rr T) Y) ^ n).trace =
      LocalLiftingRing.A.rr T ((monoidAlgebraLinearExtension ρ₁ Y ^ n).trace + (monoidAlgebraLinearExtension ρ₂ Y ^ n).trace) := by
  have hr : IsHom (Gal k) (red (r j)) := red_hom (hf.rep j).1
  rw [← monoidAlgebraLinearExtension_pow hr (isSupportedInSubgroup_mapRingHom _ hY), ← map_pow, trace_monoidAlgebraLinearExtension, coeff_map_sum, ← monoidAlgebraLinearExtension_pow hb.h₁ hY,
    ← monoidAlgebraLinearExtension_pow hb.h₂ hY, trace_monoidAlgebraLinearExtension, trace_monoidAlgebraLinearExtension, ← Finsupp.sum_add, map_finsuppSum]
  refine Finsupp.sum_congr fun g hg => ?_
  have hgH := isSupportedInSubgroup_pow hY n g hg
  rw [tr_red, ← residueMap_eq_of_isResidue (hf.mt j g hgH), ← map_mul, ← mul_add, ← hb.tr g hgH]

theorem natCast_fin_four_injective (E : Cf l) (hl : 4 < l) : Function.Injective fun i : Fin 4 => ((i : ℕ) : kl l) := by
  have := charP_kl' E
  intro i j h
  have hc := (CharP.natCast_eq_natCast (kl l) l).1 h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hc (by omega) (by omega))

theorem residually_multiplicity_free_of_blocks {k : Fld} {T : CompleteNoetherianLocalAlgebra E} {X J : Type} {x : X → T.R} {t : G → T.R} {r : J → Rep 4 (Ol l)}
    {val : J → X → Ol l} {ρ₁ ρ₂ : Rep 2 T.R} (hs : Std k T) (hf : Fam (Gal k) T 4 x t r val)
    (hb : Blk (Gal k) T t ρ₁ ρ₂) (j : J) : Crystallinity.IsResiduallyMultiplicityFree (Gal k) (r j) := by
  have := charP_kl' E
  haveI : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have hl : 4 < l := hs.2.2.2
  obtain ⟨y, hyH, h1, h2⟩ := hb.srj (Matrix.diagonal fun i : Fin 2 => ((i : ℕ) : T.R))
    (Matrix.diagonal fun i : Fin 2 => ((i : ℕ) + 2 : T.R))
  let Y : MonoidAlgebra T.R G := MonoidAlgebra.ofCoeff y
  have hY : IsSupportedInSubgroup (Gal k) Y := hyH
  have e1 : monoidAlgebraLinearExtension ρ₁ Y = Matrix.diagonal fun i : Fin 2 => ((i : ℕ) : T.R) := by rw [monoidAlgebraLinearExtension_apply]; exact h1
  have e2 : monoidAlgebraLinearExtension ρ₂ Y = Matrix.diagonal fun i : Fin 2 => ((i : ℕ) + 2 : T.R) := by rw [monoidAlgebraLinearExtension_apply]; exact h2
  refine ⟨(MonoidAlgebra.mapRingHom G (LocalLiftingRing.A.rr T) Y).coeff, fun g hg => isSupportedInSubgroup_mapRingHom _ hY g hg, ?_⟩
  rw [← monoidAlgebraLinearExtension_apply, charpoly_eq_prod_of_trace_pow_eq l hl _ (fun i : Fin 4 => ((i : ℕ) : kl l)) fun n => ?_]
  · exact separable_prod_X_sub_C_fin_four _ (natCast_fin_four_injective E hl)
  · rw [psum_fam hf hb j Y hY n, e1, e2, tr_diag_pow, tr_diag_pow]
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, map_add, map_pow, map_natCast, map_ofNat]
    simp; ring

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
