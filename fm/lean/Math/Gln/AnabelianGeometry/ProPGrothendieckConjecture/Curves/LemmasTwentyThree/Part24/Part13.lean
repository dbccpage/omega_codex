import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A Module IntermediateField
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem x3_fn (R : IntermediateField k E) (T : ℕ → Submodule k E) (T1 : ∀ j, Module.Finite k (T j) ∧ finrank k (T j) ≤ j + 1) (T2 : ∀ i j a b, a ∈ T i → b ∈ T j → a * b ∈ T (i + j)) (T3 : ∀ i j, i ≤ j → T i ≤ T j)
    {c : ℤ} (rm : ∀ n : ℕ, ∃ M : Submodule k E, M ≤ T n ∧ (∀ u ∈ M, u ∈ R) ∧ (n : ℤ) - c ≤ finrank k M) {m : ℕ} {a : E} (am : a ∈ T m) : a ∈ R := by
  by_contra na
  obtain ⟨M, MT, MR, le⟩ := rm (m + 2 + 2 * c.toNat)
  have := (T1 (m + 2 + 2 * c.toNat)).1
  have := (T1 (m + (m + 2 + 2 * c.toNat))).1
  have : Module.Finite k M := Submodule.finiteDimensional_of_le MT
  let g : (M × M) →ₗ[k] E := LinearMap.coprod M.subtype ((LinearMap.mulLeft k a).comp M.subtype)
  have gm : ∀ z, g z ∈ T (m + (m + 2 + 2 * c.toNat)) := fun z => add_mem (T3 _ _ (Nat.le_add_left _ _) (MT z.1.2)) (T2 _ _ _ _ am (MT z.2.2))
  have inj : Function.Injective (LinearMap.codRestrict _ g gm) := (injective_iff_map_eq_zero _).2 fun z hz => by
    have e : (z.1 : E) + a * z.2 = 0 := congrArg Subtype.val hz
    have z2 : z.2 = 0 := by_contra fun n => na (by
      have n' : (z.2 : E) ≠ 0 := fun o => n (Subtype.ext o)
      rw [show a = -z.1 / z.2 by rw [eq_div_iff n']; linear_combination e]
      exact div_mem (neg_mem (MR _ z.1.2)) (MR _ z.2.2))
    rw [z2] at e
    exact Prod.ext (Subtype.ext (by simpa using e)) z2
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod] at h1
  have h2 := (T1 (m + (m + 2 + 2 * c.toNat))).2
  have h3 := Int.self_le_toNat c
  omega
theorem x3_ex {R : Type} [Field R] (v : Valuation R (WithZero (Multiplicative ℤ))) {t : R} (ht : v t ≤ WithZero.exp (-1)) : ∀ (n : ℕ) (u : R), v u ≤ WithZero.exp (n : ℤ) → v (u * t ^ n) ≤ 1
  | 0, u, h => by simpa using h
  | n + 1, u, h => by
    rw [pow_succ', ← mul_assoc]
    refine x3_ex v ht n (u * t) ?_
    rw [map_mul, show (n : ℤ) = ((n + 1 : ℕ) : ℤ) + -1 by push_cast; ring, WithZero.exp_add]
    exact mul_le_mul' h ht
theorem exists_submodule_subfield_sub_le_finrank [IsAlgClosed k] (R : IntermediateField k E) (fg : R.FG) (td : Algebra.trdeg k R = 1) {W : ValuationSubring E} (kW : ∀ c, algebraMap k E c ∈ W) {t : E} (tR : t ∈ R) (t0 : t ≠ 0) (tW : W.valuation t < 1)
    (T : ℕ → Submodule k E) (hT : ∀ (n : ℕ) (u : E), u ∈ R → u * t ^ n ∈ W →
      (∀ W' : ValuationSubring E, (∀ c, algebraMap k E c ∈ W') → W'.comap (algebraMap R E) ≠ W.comap (algebraMap R E) → u ∈ W') → u ∈ T n) :
    ∃ c : ℤ, ∀ n : ℕ, ∃ M : Submodule k E, M ≤ T n ∧ (∀ u ∈ M, u ∈ R) ∧ (n : ℤ) - c ≤ finrank k M := by
  obtain ⟨I, v, -, -, -, vO, vD, c, hc⟩ := MarkedExtensions₂.riemannInequality_of_subspaceExtensionStatement MarkedExtensions₂.subspaceExtensionStatement_holds k R (fg_top_iff.2 (essFiniteType_iff.2 fg)) td
  have nt : (⟨t, tR⟩ : R)⁻¹ ∉ W.comap (algebraMap R E) := fun h => inv_notMem_of_valuation_lt_one tW t0 (by simpa using ValuationSubring.mem_comap.1 h)
  obtain ⟨x0, h0⟩ := vO (W.comap (algebraMap R E)) (fun e => nt (e ▸ ValuationSubring.mem_top _)) fun c => kW c
  have t1 : v x0 ⟨t, tR⟩ ≤ WithZero.exp (-1) := by
    obtain ⟨D, hD, -⟩ := vD ⟨t, tR⟩ fun e => t0 (congrArg Subtype.val e)
    rw [h0, Valuation.mem_valuationSubring_iff, map_inv₀, hD, not_le, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp] at nt
    rw [hD, WithZero.exp_le_exp]
    omega
  refine ⟨c, fun n => ⟨(MarkedExtensions₂.RiemannRochSpace₂ k v (.single x0 n)).map R.val.toLinearMap, ?_, ?_, ?_⟩⟩
  · rw [Submodule.map_le_iff_le_comap, MarkedExtensions₂.RiemannRochSpace₂, Submodule.span_le]
    intro u hu
    refine hT n u u.2 ?_ fun W' kW' ne => ?_
    · have : u * ⟨t, tR⟩ ^ n ∈ W.comap (algebraMap R E) := by
        rw [h0, Valuation.mem_valuationSubring_iff]
        exact x3_ex _ t1 n u (by simpa using hu x0)
      simpa using ValuationSubring.mem_comap.1 this
    · by_cases tp : W'.comap (algebraMap R E) = ⊤
      · exact ValuationSubring.mem_comap.1 (tp ▸ ValuationSubring.mem_top u)
      · obtain ⟨x, hx⟩ := vO _ tp fun c => kW' c
        have xx : x ≠ x0 := fun e => ne (by rw [hx, h0, e])
        refine ValuationSubring.mem_comap.1 (hx ▸ (Valuation.mem_valuationSubring_iff _ _).2 ?_)
        simpa [Finsupp.single_apply, xx.symm] using hu x
  · rintro _ ⟨u, -, rfl⟩
    exact u.2
  · rw [← (Submodule.equivMapOfInjective R.val.toLinearMap Subtype.val_injective _).finrank_eq]
    simpa using hc (.single x0 n)
end ProPGrothendieck.CurveTowers.W
