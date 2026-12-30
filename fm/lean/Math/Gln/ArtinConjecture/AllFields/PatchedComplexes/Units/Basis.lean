import Gln.ArtinConjecture.AllFields.PatchedComplexes.Units.Kummer
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
noncomputable section
namespace ArtinAllFields.Pat.UnitBasis
open ArtinSoluble Function Filter BaseChange₃.UnitsAndCharacters
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {r : ℕ} {b : Fin (r + 1) → S.H}

theorem primePower_q (F : Fld E) : PP p F.q := ⟨hp.out, F.q_spec.imp fun _ h => h.2⟩

theorem card_basis (h : S.Ample) (hb : S.IsUBasis b) : r + 1 = F.d + S.primes.card := by
  obtain ⟨e, -⟩ := hb
  have := primePower_q F
  rw [← h.rank_U, ← rk_congr e.toMulEquiv, rk_congr (MulEquiv.prodMultiplicative _ _), rk_prod (p := p), rk_free (.id ℤ_[p]), rk_zero, zero_add]
  refine fun χ c x => mul_left_cancel₀ F.cast_q_ne_zero ?_
  rw [← additiveCharacter_pow c, show x ^ F.q = 1 from Multiplicative.toAdd.injective (by simp), additiveCharacter_one c, mul_zero]

theorem exists_dual (h : S.HasSplitArtinAndInjectiveUnits) (hb : S.IsUBasis b) (a) :
    ∃ τ : S.H →* Multiplicative (ZMod F.q), IsLocallyConstant τ ∧ ∀ c, τ (b c) = .ofAdd (if a = c then 1 else 0) := by
  obtain ⟨e, e₀, e₁⟩ := hb
  have := primePower_q F
  obtain ⟨s, hs⟩ := h.split
  obtain ⟨π, hπ⟩ : ∃ π : S.H →* S.U, ∀ x : S.U, π x = x :=
    ⟨(MonoidHom.id _ / s.toMonoidHom.comp S.art.toMonoidHom).codRestrict _ fun x => S.mem_U.2 (by simp [hs]),
      fun x => by ext1; simp [S.mem_U.1 x.2]⟩
  suffices ∃ f : ZMod F.q × (Fin r → ℤ_[p]) →+ ZMod F.q, ∀ c, f (e.symm (π (b c))).toAdd = if a = c then 1 else 0 from
    let ⟨f, hf⟩ := this
    ⟨f.toMultiplicative.comp (e.symm.toMonoidHom.comp π), (IsLocallyConstant.iff_continuous _).2 (IsFiniteZpModule.continuous _), hf⟩
  induction a using Fin.cases with
  | zero => exact ⟨.fst _ _, Fin.cases (by simp [e₀, hπ]) fun c => by simp [e₁, hπ, c.succ_ne_zero.symm]⟩
  | succ a =>
    exact ⟨.mk' (fun x => rd F.q (x.2 a)) (by simp), Fin.cases (by simp [e₀, hπ]) fun c => by simp [e₁, hπ, Pi.single_apply]⟩

theorem exists_mu (h : S.HasSplitArtinAndInjectiveUnits) : ∃ u ∈ units S, u ^ F.q = 1 ∧ orderOf (unitReciprocityHom S u) = F.q := by
  obtain ⟨_ | k, pos, hk⟩ := F.q_spec
  · omega
  have ne : p ^ (k + 1) ≠ 0 := NeZero.ne _
  have roots := F.roots_st
  rw [hk] at roots ⊢
  have : ∀ m, ∃ u : (F.StageField m)ˣ, u ^ p ^ (k + 1) = 1 ∧ ((∃ ζ : F.StageField m, IsPrimitiveRoot ζ (p ^ (k + 1))) → u ^ p ^ k ≠ 1) := fun m => by
    by_cases e : ∃ ζ : F.StageField m, IsPrimitiveRoot ζ (p ^ (k + 1))
    · obtain ⟨ζ, e⟩ := e
      exact ⟨_, (e.isUnit_unit ne).pow_eq_one, fun _ => (e.isUnit_unit ne).pow_ne_one_of_pos_of_lt (NeZero.ne _) (Nat.pow_lt_pow_succ hp.out.one_lt)⟩
    · exact ⟨1, one_pow _, e.elim⟩
  choose u h1 h2 using this
  have u1 : u ^ p ^ (k + 1) = 1 := funext h1
  refine ⟨u, mem_units.2 fun m v _ => (pow_eq_one_iff_of_nonneg zero_le ne).1 ?_, u1,
    orderOf_eq_prime_pow (fun e => ?_) (by rw [← map_pow, u1, map_one])⟩
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, h1, map_one]; exact map_one _
  rw [← map_pow] at e
  obtain ⟨m, a, b, c⟩ := (roots.and ((h.units_st (k + 1)).and
    ((S.exists_pow_eq_localArtinSymbol_iff (k + 1) fun m => princ (u m ^ p ^ k)).1 ⟨1, (one_pow _).trans e.symm⟩))).exists
  have w1 : (u m ^ p ^ k) ^ p = 1 := by rw [← pow_mul, ← pow_succ, h1]
  obtain ⟨z, hz⟩ := b _ (fun v _ => (pow_eq_one_iff_of_nonneg zero_le hp.out.ne_zero).1 (by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, w1, map_one]; exact map_one _)) c
  have o : orderOf z = p ^ (k + 1 + 1) := orderOf_eq_prime_pow (hz ▸ h2 m ((a _).2 dvd_rfl)) (by rw [pow_succ p, pow_mul, hz, w1])
  have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 ((a _).1 ⟨z, IsPrimitiveRoot.coe_units_iff.2 (o ▸ IsPrimitiveRoot.orderOf z)⟩)
  omega

theorem exists_basis (h : S.Ample) : ∃ (r : ℕ) (u : Fin (r + 1) → ∀ m, (F.StageField m)ˣ), (∀ a, u a ∈ units S) ∧ u 0 ^ F.q = 1 ∧
    S.IsUBasis fun a => unitReciprocityHom S (u a) := by
  obtain ⟨z, hz, z1, o⟩ := exists_mu (h.hypU)
  obtain ⟨r, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.U
  have pos := (one_lt_q F).le
  let t : CommGroup.torsion S.U := ⟨⟨_, unitReciprocityHom_mem hz⟩, orderOf_pos_iff.1 (by rwa [Subgroup.orderOf_mk, o])⟩
  have ot : orderOf t = F.q := ((Subgroup.orderOf_coe t.1).trans (Subgroup.orderOf_coe t)).symm.trans o
  have card : Nat.card (CommGroup.torsion S.U) = F.q := by
    refine Nat.dvd_antisymm ?_ (ot ▸ orderOf_dvd_natCard t)
    rw [← h.orderOf_root, ← Nat.card_zpowers, ← Subgroup.card_subtype]
    exact Subgroup.card_dvd_of_le (Subgroup.map_le_iff_le_comap.2 fun x hx => h.torsion_U x.2 (S.U.subtype.isOfFinOrder hx))
  have gen : ∀ x, x ∈ Subgroup.zpowers t := (Subgroup.eq_top_iff' _).1 (Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ot, card]))
  obtain ⟨f, hf⟩ : ∃ f : Multiplicative (ZMod F.q) ≃* CommGroup.torsion S.U, f (.ofAdd 1) = t := ⟨zmodMulEquivOfGenerator gen card, by simp⟩
  have fi : S.art.toMonoidHom.range.FiniteIndex := by rw [MonoidHom.range_eq_top.2 (Fld.Lev.Ample.surj h)]; infer_instance
  choose u hu eu using fun a : Fin r => (S.mem_U_iff_st fi _).1 (e.symm (f 1, .ofAdd (Pi.single a 1))).2
  refine ⟨r, Matrix.vecCons z u, Fin.cases hz fun a => mem_units.2 (hu a), z1,
    ContinuousMulEquiv.trans ⟨(MulEquiv.prodMultiplicative _ _).trans (f.prodCongr (.refl _)),
      (continuous_of_discreteTopology (f := f)).prodMap continuous_id, (continuous_of_discreteTopology (f := f.symm)).prodMap continuous_id⟩ e.symm,
    ?_, eu⟩
  change _ = (e.symm (f (.ofAdd 1), 1)).1
  rw [hf, he]; rfl

end ArtinAllFields.Pat.UnitBasis
