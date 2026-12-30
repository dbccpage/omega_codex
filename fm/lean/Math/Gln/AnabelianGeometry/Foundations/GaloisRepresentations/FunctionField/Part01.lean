import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.PlacesAndPoints.CentredValuation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.Main02
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution CentredValuation
theorem exists_function_tame_pole_order {ka K A : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [CommRing A] [IsDomain A] [Algebra ka A] [Algebra A K] [IsScalarTower ka A K] [IsFractionRing A K]
    (hK : B.IsFunField ka K) (h : Nice ka A 1) {u : A} (u0 : u ≠ 0) (hu : ∀ V : P ka K, algebraMap A K u ∈ V.1 → ∀ x : A, algebraMap A K x ∈ V.1) :
    ∃ f : A, ∀ (V : P ka K) t, B.IsUnif V t → (∀ x : A, algebraMap A _ x ∈ V.1) ∨ ∃ m : ℕ, (m : ka) ≠ 0 ∧ V.1.valuation (algebraMap A _ f * t ^ m) = 1 := by
  obtain ⟨b1, -, -, -, b2, -, -, b3, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hK
  choose t ht using b1
  let S := (finite_places_not_centred_off_zero_locus hK h).toFinset
  obtain ⟨x, hx⟩ := b3 S t t 2 fun V _ => ht V
  obtain ⟨b, c, hc, e⟩ := IsFractionRing.div_surjective (A := A) x
  have c0 : algebraMap A K c ≠ 0 := by simpa using nonZeroDivisors.ne_zero hc
  have u1 : algebraMap A K u ≠ 0 := by simpa using u0
  obtain ⟨D, hD⟩ := b2 _ c0
  obtain ⟨E, hE⟩ := b2 _ u1
  obtain ⟨p, hp⟩ := CharP.exists ka
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := (CharP.char_is_prime ka p).pos; omega⟩
  let N := S.sup (fun V => (D V).natAbs) + 1
  refine ⟨b * c ^ r * (u ^ N) ^ (r + 1), fun V s hs => or_iff_not_imp_left.2 fun n => ?_⟩
  have v : V ∈ S := by rw [Set.Finite.mem_toFinset]; exact fun a => n a.1
  have st : V.1.valuation (t V) = V.1.valuation s := (hs.2 _ (ht V).1).antisymm ((ht V).2 _ hs.1)
  have g1 : 1 < V.1.valuation (algebraMap A K u) := not_le.1 fun a => n (hu V ((V.1.valuation_le_one_iff _).1 a))
  have s0 : 0 < V.1.valuation s := lt_of_lt_of_le ((Valuation.pos_iff _).2 (inv_ne_zero u1)) (hs.2 _ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ g1))
  have vx : V.1.valuation x = V.1.valuation s := by
    rw [← st]
    refine Valuation.map_eq_of_sub_lt _ ((hx V v).trans_lt ?_)
    rw [st]; simpa using zpow_lt_zpow_right_of_lt_one₀ s0 hs.1 (show (1 : ℤ) < 2 by norm_num)
  have e0 : E V < 0 := by rwa [hE V s hs, one_lt_zpow_iff_right_of_lt_one₀ s0 hs.1] at g1
  have d0 : (D V).natAbs + 1 ≤ N := Nat.succ_le_succ (Finset.le_sup (f := fun V => (D V).natAbs) v)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -(D V + E V * N) - 1 = k := Int.eq_ofNat_of_zero_le (by
    have : D V + 1 ≤ N := by omega
    have : (0 : ℤ) ≤ N := by omega
    nlinarith)
  refine ⟨(r + 1) * k + r, ?_, ?_⟩
  · have := CharP.cast_eq_zero ka (r + 1)
    rw [Nat.cast_add, Nat.cast_mul, this, zero_mul, zero_add]
    intro z
    rw [Nat.cast_succ, z, zero_add] at this; exact one_ne_zero this
  · have : algebraMap A K (b * c ^ r * (u ^ N) ^ (r + 1)) = x * (algebraMap A K c * algebraMap A K u ^ N) ^ (r + 1) := by
      rw [← e]; simp only [map_mul, map_pow]; field_simp; ring
    rw [this]
    simp only [map_mul, vx, hD V s hs, hE V s hs, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ s0.ne', map_zpow₀, ← zpow_one_add₀ s0.ne']
    rw [← zpow_zero (V.1.valuation s)]
    congr 1
    push_cast
    rw [← hk]; ring
theorem functionFieldGaloisRep_lemma_holds : NonemptyPlaceSetProperty := by
  rintro ka K _ _ _ _ S hK ⟨V₀, v0⟩
  obtain ⟨u, hu⟩ := ConstantExtensionBaseChange.exists_poles_exactly_on_finset hK S
  obtain ⟨m, t, a, b⟩ := ChebotarevCoordinateRing.ring hK (u := u) fun e => by
    obtain ⟨c, rfl⟩ := hK.2.2 u e
    exact (hu V₀).1 (V₀.2.1 c) v0
  generalize hA : Algebra.adjoin ka (Set.range t) = A at a b
  have sub : ∀ V : ValuationSubring K, u ∈ V → ∀ x ∈ A, x ∈ V := fun V hV x hx => by
    rw [← hA, Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨W, rfl⟩ := hx
    exact IsCompactTestForm.ev_mem t V (b V hV).1 W
  have mem : ∀ x, (∀ V : ValuationSubring K, u ∈ V → x ∈ V) → x ∈ A := fun x hx => by
    let I : Ideal A :=
      { carrier := {c | x * c ∈ A}
        zero_mem' := by simp
        add_mem' := fun {c d} h h' => by simpa [mul_add] using add_mem h h'
        smul_mem' := fun c d h => by simpa [mul_left_comm] using mul_mem c.2 h }
    by_contra n
    obtain ⟨s, s1, s2⟩ := FrobeniusPower.dom A.val.toRingHom Subtype.val_injective I ((Ideal.ne_top_iff_one I).2 fun e => n (by simpa [I] using e))
    obtain ⟨y, hy, c, hc, v, rfl⟩ := (b s (s1 ⟨u, a⟩)).2 x (hx s (s1 ⟨u, a⟩))
    exact (s2 ⟨c, hc⟩ hy).ne v
  have fr : IsFractionRing A K := IsFractionRing.of_field A K fun x => by
    obtain ⟨y, hy, c, hc, v, rfl⟩ := (b ⊤ trivial).2 x trivial
    have : c ≠ 0 := by rintro rfl; simp at v
    exact ⟨⟨_, hy⟩, ⟨c, hc⟩, by simp [this]⟩
  have ic : IsIntegrallyClosed A := (isIntegrallyClosed_iff K).2 fun {x} hx => ⟨⟨x, mem x fun V hV => by
    let _ : Algebra A V := (A.val.toRingHom.codRestrict V fun a => sub V hV _ a.2).toAlgebra
    have : IsScalarTower A V K := .of_algebraMap_eq fun _ => rfl
    obtain ⟨z, h⟩ := (isIntegrallyClosed_iff K).1 inferInstance (IsIntegral.tower_top (A := V) hx)
    exact (show z.1 = x from h) ▸ z.2⟩, rfl⟩
  have ni : Nice ka A 1 := ⟨one_ne_zero, hA ▸ .adjoin_of_finite (Set.finite_range t),
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (1 : A)) (powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero)⟩
  let e := (FractionRing.algEquiv A K).symm
  have hK' : B.IsFunField ka (FractionRing A) := B.UnivA.isFunField_transfer (RingEquiv.refl ka) e.toRingEquiv (fun c => e.commutes (algebraMap ka A c)) hK
  obtain ⟨f, hf⟩ := exists_function_tame_pole_order hK' ni (u := ⟨u, a⟩) (fun z => (hu V₀).1 ((show u = 0 from congrArg Subtype.val z) ▸ zero_mem _) v0) fun V hV x => by
    rw [← e.commutes] at hV ⊢
    exact sub (V.1.comap e.toRingEquiv.toRingHom) hV x x.2
  refine ⟨A, f, fun x => ⟨fun hx V v => sub _ ((hu V).2 v) x hx, fun hx => mem x fun V hV => ?_⟩, fun V v => ⟨u, a, fun z => (hu V).1 z v⟩, fr, ni, hK', hf⟩
  by_cases z : V = ⊤
  · exact z ▸ trivial
  · exact hx (IsCompactTestForm.pl ka V z) ((hu _).1 hV)
end PadicSections.G.PurityGeneralLinear
