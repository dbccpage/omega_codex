import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelRingDerivations
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Derivatives.Connection

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Derivatives

open MumfordTateTateForms.LG Filter

section Domain

variable {A ι : Type} [CommRing A] [IsDomain A] [Fintype ι] {R : Subring A} {n g N k : ℕ}

theorem isIntegral_of_valuation {x : A} (le : ∀ V : ValuationSubring (FractionRing A),
    (∀ r ∈ R, V.valuation (algebraMap A _ r) ≤ 1) → V.valuation (algebraMap A _ x) ≤ 1) :
    IsIntegral R x := by
  rw [← isIntegral_algebraMap_iff (B := FractionRing A)]
  by_contra not
  have : IsIntegrallyClosedIn (integralClosure R (FractionRing A)).toSubring (FractionRing A) :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure R (FractionRing A)) _)
  obtain ⟨V, hV, hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure R (FractionRing A)).toSubring) not
  exact hx (V.mem_of_valuation_le_one _ (le V fun r hr => (V.valuation_le_one_iff _).2
    (hV (isIntegral_algebraMap (x := (⟨r, hr⟩ : R))))))

theorem isIntegral_thetaJetTable {c : TowerCoefficients ι g A} {Z : Tab n ι g A} {ζ u : A} (rel : Rel c N Z) (per : Per N ζ Z)
    (two : (2 : A) ≠ 0) (pos : k ≠ 0) (hc : c.All (2 ^ k * · ∈ R)) (mem : u ∈ R) (unit : u * N = 1)
    (nonzero : ∀ m, ∃ i, Z m i 0 ≠ 0) (m i α) : IsIntegral R (2 ^ (k * (1 + 9 * α.degree)) * Z m i α) := by
  refine isIntegral_of_valuation fun V hV => ?_
  have injective := IsFractionRing.injective A (FractionRing A)
  generalize algebraMap A (FractionRing A) = φ at *
  generalize V.valuation = v at *
  have lower : 0 < v 2 ^ k :=
    pow_pos (v.pos_iff.2 (map_ofNat φ 2 ▸ (map_ne_zero_iff φ injective).2 two)) k
  have upper : v 2 ≤ 1 := mod_cast natCast_le_one v 2
  have key := jets_le v (C := (v 2 ^ k)⁻¹) (ζ := φ ζ) (rel.map φ)
    (hc.mono (Q := fun x => v (φ x) ≤ (v 2 ^ k)⁻¹) fun x hx => by
      rw [← mul_one _⁻¹, le_inv_mul_iff₀ lower]
      simpa only [map_mul, map_pow, map_ofNat] using hV _ hx)
    ((one_le_inv₀ lower).2 (pow_le_one' upper k))
    ⟨by rw [← map_pow, per.1, map_one], fun m m' e => (per.2 m m' e).imp fun _ he i α => by
      simp only [he, map_mul, map_pow]⟩
    ((natCast_le_one v N).antisymm <| le_of_eq_of_le
      (by rw [← map_natCast φ, ← map_mul, ← map_mul, unit, map_one, map_one])
      (mul_le_of_le_one_left' (hV u mem)))
    ((one_le_inv_mul₀ lower).2 (pow_le_of_le_one zero_le upper pos))
    (fun m => (nonzero m).imp fun _ => (map_ne_zero_iff φ injective).2) m i α
  rw [inv_pow, ← mul_one _⁻¹, le_inv_mul_iff₀ (pow_pos lower _)] at key
  simpa only [map_mul, map_pow, map_ofNat, pow_mul] using key

end Domain

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {R : Subring (BaseFunction Φ)}

theorem isIntegral_two_pow_mul {k k' : ℕ} {f : BaseFunction Φ} (h : IsIntegral R (2 ^ k * f)) (le : k ≤ k') :
    IsIntegral R (2 ^ k' * f) := two_pow_mul_mem (R := (integralClosure R (BaseFunction Φ)).toSubring) h le

theorem exists_isIntegral_two_pow_mul_torsionThetaJet (h : MumfordTateTateForms.LG.Std Φ K l) (le : RegK Φ K ≤ saturation R) :
    ∃ e : ℕ, ∀ N : ℕ, N ≠ 0 → cst Φ (N : ℂ)⁻¹ ∈ R → ∀ m i α,
      IsIntegral R (2 ^ (e * (1 + α.degree)) * dz Φ N m i α) := by
  have := isDomain_of_le_analyticSubring h.fam le_rfl
  obtain ⟨τ, hτ⟩ := h.fam.dom.2.1.nonempty
  obtain ⟨c, regular, rel⟩ := exists_thetaJet_relations h
  have scaled : ∀ᶠ k : ℕ in atTop, c.All (2 ^ k * · ∈ R) := by
    simpa only [TowerCoefficients.All, eventually_and, eventually_all] using
      regular.mono fun _ hf => eventually_mem (le hf)
  obtain ⟨k, pos, hk⟩ := ((eventually_ne_atTop 0).and scaled).exists
  obtain ⟨c, rfl⟩ := c.lift _ (regular.mono fun _ hf => regularSubring_le_analyticSubring h.fam hf)
  refine ⟨9 * k, fun N hN mem m i α => isIntegral_two_pow_mul (k := k * (1 + 9 * α.degree)) ?_ (by nlinarith)⟩
  have per := thetaJet_periodic h.fam hN
  have key := isIntegral_thetaJetTable (R := R.comap (AnalyticFunctionRing h.fam).subtype) (c := c) (N := N)
    (Z := fun m i α => ⟨dz Φ N m i α, thetaJet_mem_analytic h.fam m i α⟩) (ζ := ⟨ze Φ N, const_mem_analyticSubring h.fam _⟩)
    (u := ⟨_, const_mem_analyticSubring h.fam (N : ℂ)⁻¹⟩) (Rel.of_inj (Subring.subtype _) Subtype.val_injective (rel N hN))
    ⟨Subtype.ext per.1, fun m m' e => (per.2 m m' e).imp fun _ he i α => Subtype.ext (he i α)⟩
    (fun e => two_ne_zero (α := ℂ) (congrArg (·.1 ⟨τ, hτ⟩) e)) pos hk mem
    (Subtype.ext (funext fun _ => inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.2 hN)))
    (fun m => (exists_thetaJet_zero_ne_zero (N := N) h.fam m ⟨τ, hτ⟩).imp fun _ ne e => ne (congrArg (·.1 ⟨τ, hτ⟩) e)) m i α
  exact key.map_of_comp_eq ((AnalyticFunctionRing h.fam).subtype.restrict _ R fun _ hf => hf) (AnalyticFunctionRing h.fam).subtype rfl

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Derivatives
