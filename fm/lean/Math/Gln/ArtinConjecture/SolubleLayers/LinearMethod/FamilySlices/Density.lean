import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
namespace ArtinSoluble.L.Cut
open Iwasawa ArtinGalois.Fam

theorem exists_char {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {h : Iwasawa A G} (hh : h ≠ 0) : ∃ N ≠ 0, ∀ (R : Type) [CommRing R] [IsDomain R] (f : A →+* R) (ζ : R), Function.Injective f →
      IsPrimitiveRoot ζ N → ∃ (χ : G →* Rˣ) (e : Iwasawa A G →+* R), IsOfFinOrder χ ∧
        ((∀ a, e (algebraMap A _ a) = f a) ∧ ∀ g, e (of A g) = χ g) ∧ e h ≠ 0 := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, proj U h ≠ 0 := by
    contrapose! hh; exact Iwasawa.ext fun U => by rw [hh U, map_zero]
  let Q := G ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  refine ⟨Monoid.exponent Q, Monoid.exponent_ne_zero_of_finite, fun R _ _ f ζ hf hζ => ?_⟩
  have : HasEnoughRootsOfUnity R (Monoid.exponent Q) := ⟨⟨ζ, hζ⟩, inferInstance⟩
  let v (q : Q) : (Q →* Rˣ) →* R := (Units.coeHom R).comp (MonoidHom.eval q)
  have li := (linearIndependent_monoidHom _ R).comp v fun q r e => by_contra fun n => by
    obtain ⟨φ, k⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q R (div_ne_one.2 n)
    exact k (by rw [map_div, div_eq_one]; exact Units.ext (DFunLike.congr_fun e φ))
  obtain ⟨φ, hφ⟩ : ∃ φ, ((proj U h).coeff.sum fun q a => f a * v q φ) ≠ 0 := by
    contrapose! hU
    have h0 : (proj U h).coeff.mapRange f f.map_zero = 0 := linearIndependent_iff.1 li _ <| by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      funext φ; simpa [Finsupp.sum, Finset.sum_apply] using hU φ
    exact MonoidAlgebra.coeff_injective (Finsupp.ext fun q => hf (by simpa using DFunLike.congr_fun h0 q))
  let χ : G →* Rˣ := φ.comp (QuotientGroup.mk' U.toSubgroup)
  have hχ (g) (hg : g ∈ U) : χ g = 1 := (congrArg φ ((QuotientGroup.eq_one_iff g).2 hg)).trans φ.map_one
  refine ⟨χ, (evalLevel f χ U hχ).comp (proj U).toRingHom, isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card Q, Nat.card_pos, MonoidHom.ext fun g => ?_⟩,
    ⟨fun a => ?_, fun g => ?_⟩, fun (e : evalLevel f χ U hχ (proj U h) = 0) => hφ (.trans ?_ e)⟩
  · exact (map_pow φ _ _).symm.trans ((congrArg φ pow_card_eq_one').trans φ.map_one)
  · change evalLevel f χ U hχ (proj U _) = _
    rw [proj_algebraMap, evalLevel_single]; simp
  · change evalLevel f χ U hχ (proj U _) = _
    rw [proj_of, evalLevel_single]; simp
  · conv_rhs => rw [← MonoidAlgebra.sum_coeff_single (proj U h), map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with | _ g => rw [evalLevel_single]; rfl

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : Coef J}

theorem exists_coef (c : Coef J) (N : ℕ) [NeZero N] : ∃ c' : Coef J, c.Ep ≤ c'.Ep ∧ ∃ ζ : c'.O, IsPrimitiveRoot ζ N := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl J.p) N
  have := c.fin
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[J.p]) ζ)
  refine ⟨⟨c.Ep ⊔ .adjoin _ {ζ}, inferInstance⟩, le_sup_left, ⟨ζ, le_sup_right (a := c.Ep) (IntermediateField.mem_adjoin_simple_self _ ζ), ?_⟩,
    IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (NeZero.ne N)).1 (by rw [← norm_pow, h.pow_eq_one, norm_one])).le

theorem exists_base {D : Datum J} {h : Iwasawa c.O (Dg D)} (hh : h ≠ 0) :
    ∃ (b : FiniteOrderDiamondBase D c) (f : _), (∃ ζ : b.c'.O, IsPrimitiveRoot ζ J.p) ∧ b.IsDiamondEvaluation f ∧ f h ≠ 0 := by
  obtain ⟨N, n, k⟩ := exists_char hh
  have : NeZero N := ⟨n⟩
  obtain ⟨c', le, ζ, hζ⟩ := exists_coef c (J.p * N)
  obtain ⟨χ, e, fin, k⟩ := k c'.O (Coef.inc le) _ (Subring.inclusion_injective _) (hζ.pow (NeZero.pos _) rfl)
  exact ⟨⟨c', le, χ, fin⟩, e, ⟨_, hζ.pow (NeZero.pos _) (mul_comm ..)⟩, k⟩

theorem exists_slice [PComplete J.p c.O] (hF : Main.FamilyTheorems) (G : Main.Ground Δ c) {t : G.fam.HeckeRingScalarExtension} (ht : t ≠ 0) :
    ∃ (b : _) (S : ArtinGalois.Fam.Slice G.axis b), (∃ ζ : b.c'.O, IsPrimitiveRoot ζ J.p) ∧ S.s t ≠ 0 := by
  obtain ⟨⟨h, h0, ex⟩, d⟩ := hF.f11_2b J _ c _ _ _ _ G.axis G.seed
  by_contra n
  refine ht (d {b : FiniteOrderDiamondBase G.D c // Nonempty (ArtinGalois.Fam.Slice G.axis b) ∧ ∃ ζ : b.c'.O, IsPrimitiveRoot ζ J.p} (·.1) (·.2.1.some)
    (fun a k => by_contra fun a0 => ?_) t fun i => by_contra fun e => n ⟨_, _, i.2.2, e⟩)
  obtain ⟨b, f, mu, ev, ne⟩ := exists_base (mul_ne_zero h0 a0)
  rw [f.map_mul] at ne
  exact right_ne_zero_of_mul ne (k ⟨b, ex b f ev (left_ne_zero_of_mul ne), mu⟩ f ev)

theorem exists_pow {p : ℕ} [hp : Fact p.Prime] {ι H : Type} [CommGroup H] {δ : Multiplicative (ι → ℤ_[p]) →* H} (h : IsOfFinOrder δ) :
    ∃ n : ℕ, ∀ d, δ d ^ p ^ n = 1 := by
  obtain ⟨N, N0, e⟩ := h.exists_pow_eq_one
  obtain ⟨n, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0.ne' p hp.1.ne_one
  obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 nd))).exists_right_inv
  refine ⟨n, fun d => ?_⟩
  have : Multiplicative.ofAdd (u • d.toAdd) ^ m = d := by rw [← ofAdd_nsmul, ← smul_assoc, nsmul_eq_mul, hu, one_smul]; rfl
  rw [← this, map_pow, ← pow_mul']; exact DFunLike.congr_fun e _

end ArtinSoluble.L.Cut
