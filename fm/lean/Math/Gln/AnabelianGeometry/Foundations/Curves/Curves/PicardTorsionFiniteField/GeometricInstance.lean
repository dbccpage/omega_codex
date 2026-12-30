import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveDivisorCountStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesOfFiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

theorem exists_isGenus_of_isFunField (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) : ∃ g : ℕ, IsGenus k F g := by
  obtain ⟨inst, hT, hfd⟩ := ClTorA_setup hF
  letI := inst
  haveI := hT
  haveI := hfd
  exact PadicSections.V.CPBase_genus (fun V => PadicSections.V.CPDeg1_main k F hF V)

theorem exists_abstractFrobeniusSetting_places (hM : ExistsFiniteFieldModel) (hB : ModelPlacePermProperties) (hC : InvariantEffectiveCountLargeDegree)
    (hK : InvariantEffectiveCountCanonical) (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) (g : ℕ) (hg : IsGenus k F g) :
    ∃ p : ℕ, p.Prime ∧ CharP k p ∧ ∃ (τ : Equiv.Perm (HPlace k F)) (P0 : HPlace k F) (Q : ℕ),
      (∃ e : ℕ, Q = p ^ e) ∧ AbstractFrobeniusSetting (HPlace k F) τ P0 (Prin k F) Q g := by
  obtain ⟨p, hp, hc, ⟨m⟩⟩ := hM k F hk hF
  obtain ⟨h1, h2, h3, h4⟩ := hB p k F hp hc hk hF m
  refine ⟨p, hp, hc, PlacePermOfAut m.pi, m.P0, p ^ m.s, ⟨m.s, rfl⟩, ?_⟩
  exact
    { two_le := le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp m.s_pos) p)
      fix0 := m.P0_rat
      degree_principal := h1
      principalIffMapPrincipal := h2
      fin := h3
      per := h4
      cnt := hC p k F hp hc hk hF g hg m
      cntK := fun hg1 r hr => hK p k F hp hc hk hF g hg hg1 m r hr }

def TorsionEquivOfAddEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) :
    {x : G | n • x = 0} ≃ {y : H | n • y = 0} :=
  e.toEquiv.subtypeEquiv fun x => by
    simp only [Set.mem_setOf_eq, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul,
      AddEquiv.map_eq_zero_iff]

theorem torsion_finite_of_addEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ)
    (h : {x : G | n • x = 0}.Finite) : {y : H | n • y = 0}.Finite := by
  haveI := h.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (TorsionEquivOfAddEquiv e n))

theorem card_torsion_eq_of_addEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) :
    Nat.card {x : G | n • x = 0} = Nat.card {y : H | n • y = 0} :=
  Nat.card_congr (TorsionEquivOfAddEquiv e n)

theorem picZero_torsion_finite_of_algebraicOverFiniteField (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) (n : ℕ) (hn : 1 ≤ n) :
    {x : PicardZero k F | n • x = 0}.Finite := by
  have h0 := ClTorB_fin k F hk hF n hn
  exact Set.finite_coe_iff.mp h0

theorem coprime_char_of_natCast_ne_zero {k : Type} [Field k] {p N : ℕ} (hp : p.Prime) [CharP k p] (hN0 : (N : k) ≠ 0) :
    N.Coprime p :=
  Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
    hN0 ((CharP.cast_eq_zero_iff k p N).2 h))

theorem picZero_divisible_by_prime_of_abstract (hI : PicZeroIsoAbstractPicZero) (hD : AbstractPicZeroPrimeDivisible) (k F : Type) [Field k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F)
    {τ : Equiv.Perm (HPlace k F)} {P0 : HPlace k F} {Q g : ℕ}
    (ax : AbstractFrobeniusSetting (HPlace k F) τ P0 (Prin k F) Q g) (l : ℕ) (hl : l.Prime) (y : PicardZero k F) :
    ∃ z : PicardZero k F, l • z = y := by
  obtain ⟨e⟩ := hI k F hF
  have hfin := torsion_finite_of_addEquiv e l (picZero_torsion_finite_of_algebraicOverFiniteField k F hk hF l hl.one_lt.le)
  obtain ⟨z, hz⟩ := hD _ τ P0 _ Q g ax l hl hfin (e y)
  exact ⟨e.symm z, by rw [← map_nsmul, hz, AddEquiv.symm_apply_apply]⟩

theorem picZeroDivisibleFiniteFieldClosure_of_prime (hI : PicZeroIsoAbstractPicZero) (hM : ExistsFiniteFieldModel) (hB : ModelPlacePermProperties)
    (hC : InvariantEffectiveCountLargeDegree) (hK : InvariantEffectiveCountCanonical) (hD : AbstractPicZeroPrimeDivisible) (hMD : DivisibleCoprimeOfDivisiblePrime) :
    PicZeroDivisibleFiniteFieldClosure := by
  intro k F _ _ _ _ hk hF N hN hN0 x
  obtain ⟨g, hg⟩ := exists_isGenus_of_isFunField k F hF
  obtain ⟨p, hp, hc, τ, P0, Q, -, ax⟩ := exists_abstractFrobeniusSetting_places hM hB hC hK k F hk hF g hg
  haveI := hc
  exact hMD (PicardZero k F) p hp (fun l hl _ y => picZero_divisible_by_prime_of_abstract hI hD k F hk hF ax l hl y) N hN
    (coprime_char_of_natCast_ne_zero hp hN0) x

theorem picZeroTorsionCardFiniteFieldClosure_of_prime (hI : PicZeroIsoAbstractPicZero) (hM : ExistsFiniteFieldModel) (hB : ModelPlacePermProperties)
    (hC : InvariantEffectiveCountLargeDegree) (hK : InvariantEffectiveCountCanonical) (hD : AbstractPicZeroPrimeDivisible) (hCA : AbstractPrimeTorsionCount)
    (hMC : TorsionCountCoprimeOfPrime) : PicZeroTorsionCardFiniteFieldClosure := by
  intro k F _ _ _ _ hk hF g hg N hN hN0
  obtain ⟨p, hp, hc, τ, P0, Q, ⟨e0, hQ⟩, ax⟩ := exists_abstractFrobeniusSetting_places hM hB hC hK k F hk hF g hg
  haveI := hc
  obtain ⟨e⟩ := hI k F hF
  have key := hMC (PicardZero k F) p (2 * g) hp (fun l hl hlp => by
    refine ⟨fun y => picZero_divisible_by_prime_of_abstract hI hD k F hk hF ax l hl y,
      picZero_torsion_finite_of_algebraicOverFiniteField k F hk hF l hl.one_lt.le, ?_⟩
    have hlQ : ¬ l ∣ Q := by
      rw [hQ]
      intro h
      exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h))
    rw [card_torsion_eq_of_addEquiv e l]
    exact hCA _ τ P0 _ Q g ax l hl hlQ (torsion_finite_of_addEquiv e l (picZero_torsion_finite_of_algebraicOverFiniteField k F hk hF l hl.one_lt.le))
      (torsion_finite_of_addEquiv e (l ^ 2) (picZero_torsion_finite_of_algebraicOverFiniteField k F hk hF (l ^ 2) (Nat.one_le_pow _ _ hl.pos))))
    N hN (coprime_char_of_natCast_ne_zero hp hN0)
  exact ⟨key.1.to_subtype, key.2⟩

end K
end PadicSections
