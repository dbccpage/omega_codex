import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Statement
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)

theorem padicInt_hom_ext_of_continuous {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G] (f g : ℤ_[p] → G) (hf : Continuous f) (hg : Continuous g)
    (af : ∀ x y, f (x + y) = f x * f y) (ag : ∀ x y, g (x + y) = g x * g y) (h : f 1 = g 1) (x : ℤ_[p]) : f x = g x := by
  have f0 : f 0 = 1 := by simpa using af 0 0
  have g0 : g 0 = 1 := by simpa using ag 0 0
  refine congrFun (PadicInt.denseRange_natCast.equalizer hf hg (funext fun k => ?_)) x
  induction k with
  | zero => simp [f0, g0]
  | succ k ih =>
    simp only [Function.comp, Nat.cast_succ, af, ag, h] at ih ⊢
    rw [ih]

theorem isOfFinOrder_and_mem_zpowers_of_vanishing {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G] (z : Multiplicative ℤ_[p] →ₜ* G) (a : ℤ_[p]) (ha : a ≠ 0)
    (h : ∀ t, a ∣ t → z (ofAdd t) = 1) : IsOfFinOrder (z (ofAdd 1)) ∧ ∀ t, z t ∈ Subgroup.zpowers (z (ofAdd 1)) := by
  have hp : ∀ k : ℕ, z (ofAdd (k : ℤ_[p])) = z (ofAdd 1) ^ k := fun k => by
    rw [← map_pow, ← ofAdd_nsmul]; simp
  have h1 : IsOfFinOrder (z (ofAdd 1)) := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ a.valuation, pow_pos (Fact.out : p.Prime).pos _, ?_⟩
    rw [← hp]
    refine h _ ⟨((PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]ˣ), ?_⟩
    conv_rhs => enter [1]; rw [PadicInt.unitCoeff_spec ha]
    rw [mul_right_comm, Units.mul_inv]; simp
  refine ⟨h1, fun t => ?_⟩
  have hc : IsClosed (Subgroup.zpowers (z (ofAdd 1)) : Set G) := (show (Subgroup.zpowers (z (ofAdd 1)) : Set G).Finite from h1.finite_zpowers).isClosed
  have : ∀ s : ℤ_[p], z (ofAdd s) ∈ Subgroup.zpowers (z (ofAdd 1)) := fun s => by
    refine PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => z (ofAdd s) ∈ Subgroup.zpowers (z (ofAdd 1))) s
      (hc.preimage (z.continuous.comp continuous_ofAdd)) fun k => ?_
    rw [hp]; exact Subgroup.npow_mem_zpowers _ _
  exact this (toAdd t)

theorem exists_continuous_section_range_eq {E B : Type} [Group E] [TopologicalSpace E] [Pf E] [Group B] [TopologicalSpace B] [Pf B] (π : E →ₜ* B) (R : Subgroup E)
    (hc : IsClosed (R : Set E)) (hi : ∀ e ∈ R, π e = 1 → e = 1) (hs : ∀ x, ∃ e ∈ R, π e = x) :
    ∃ r : B →* E, Continuous r ∧ (∀ x, π (r x) = x) ∧ r.range = R := by
  have : CompactSpace R := isCompact_iff_compactSpace.1 hc.isCompact
  have hb : Function.Bijective (π.toMonoidHom.comp R.subtype) :=
    ⟨(injective_iff_map_eq_one _).2 fun e he => Subtype.ext (hi e e.2 he), fun x => by
      obtain ⟨e, he, h⟩ := hs x; exact ⟨⟨e, he⟩, h⟩⟩
  let β := MulEquiv.ofBijective _ hb
  have hβ : Continuous β.toEquiv := π.continuous.comp continuous_subtype_val
  refine ⟨R.subtype.comp β.symm.toMonoidHom, continuous_subtype_val.comp hβ.continuous_symm_of_equiv_compact_to_t2,
    fun x => β.apply_symm_apply x, ?_⟩
  ext e
  exact ⟨fun ⟨x, h⟩ => h ▸ (β.symm x).2, fun he => ⟨β ⟨e, he⟩, by simp⟩⟩

theorem orbifoldSectionLemma_of_orbifoldQuotientLemma2 : OrbifoldQuotientLemma2 → OrbifoldSectionLemma := by
  intro hTO p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f O i B₁ _ _ _ u g k M hy tf h1 ha hO hj
  obtain ⟨⟨ji, -, -, ob⟩, nv, ord, ol, -⟩ := hy
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨φ, pr, -, -, -, hc⟩ := ol w
  obtain ⟨v, hc⟩ := hc i
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  obtain ⟨-, -, -, to4, -⟩ := hTO p _ n _ D (L w).N.S φ a pr nv (Fin.pos i)
  have hφ : ∀ s : ℤ_[p], φ ((L w).N.S.c i (ofAdd s)) = c * m i (ofAdd (v * s)) * c⁻¹ := by
    refine padicInt_hom_ext_of_continuous _ _ (φ.continuous.comp (((L w).N.S.c i).continuous.comp continuous_ofAdd))
      ((continuous_const.mul ((m i).continuous.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))).mul continuous_const)
      (fun x y => by simp [ofAdd_add]) (fun x y => by simp [ofAdd_add, mul_add, mul_assoc]) (by rw [mul_one, hc])
  have hφ' : ∀ s, φ ((L w).N.S.c i (ofAdd ((v⁻¹ : ℤ_[p]ˣ) * toAdd s))) = c * m i s * c⁻¹ := fun s => by
    rw [hφ, Units.mul_inv_cancel_left, ofAdd_toAdd]
  have key : ∀ q t, q * m i (ofAdd 1) * q⁻¹ = m i t → ∃ r, q = m i r := fun q t h => by
    obtain ⟨q0, hq⟩ := pr.1 (c * q * c⁻¹)
    obtain ⟨-, r, hr⟩ := to4 i i q0 (ofAdd ((v⁻¹ : ℤ_[p]ˣ) * toAdd (ofAdd (1 : ℤ_[p])))) (ofAdd ((v⁻¹ : ℤ_[p]ˣ) * toAdd t))
      (by rw [map_mul, map_mul, map_inv, hφ', hφ', hq, ← h]; group)
      (by rw [hφ', ← h]; simpa [conj_eq_one_iff] using h1)
    have := hφ (toAdd r)
    rw [ofAdd_toAdd, ← hr, hq] at this
    exact ⟨_, by simpa using this⟩
  obtain ⟨fm, zm⟩ := isOfFinOrder_and_mem_zpowers_of_vanishing (m i) (a i) ha fun t => (ord i t).2
  obtain ⟨fz, zz⟩ := isOfFinOrder_and_mem_zpowers_of_vanishing (j.comp (m i)) (a i) ha fun t ht => by
    show j (m i (ofAdd t)) = 1
    rw [(ord i t).2 ht, map_one]
  change IsOfFinOrder (j (m i (ofAdd 1))) at fz
  change ∀ t, j (m i t) ∈ Subgroup.zpowers (j (m i (ofAdd 1))) at zz
  have hR : ∀ e, e ∈ Subgroup.normalizer (Subgroup.zpowers (j (m i (ofAdd 1))) : Set E) ↔
      ∃ t, e * j (m i (ofAdd 1)) * e⁻¹ = j (m i t) := fun e => by
    constructor
    · intro he
      obtain ⟨l, hl⟩ := (Subgroup.mem_normalizer_iff.1 he _).1 (Subgroup.mem_zpowers _)
      exact ⟨ofAdd 1 ^ l, by rw [map_zpow, map_zpow]; exact hl.symm⟩
    · rintro ⟨t, ht⟩
      have := fz.finite_zpowers
      refine Subgroup.mem_normalizer_fintype ?_
      rintro _ ⟨l, rfl⟩
      show e * j (m i (ofAdd 1)) ^ l * e⁻¹ ∈ Subgroup.zpowers _
      rw [← conj_zpow, ht]
      exact Subgroup.zpow_mem _ (zz t) l
  obtain ⟨r, r1, r2, r3⟩ := exists_continuous_section_range_eq M.π (Subgroup.normalizer (Subgroup.zpowers (j (m i (ofAdd 1))) : Set E)) (by
      have : ((Subgroup.normalizer (Subgroup.zpowers (j (m i (ofAdd 1))) : Set E) : Subgroup E) : Set E) =
          (fun e => e * j (m i (ofAdd 1)) * e⁻¹) ⁻¹' Set.range (fun t => j (m i t)) :=
        Set.ext fun e => (hR e).trans ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩
      rw [this]
      exact (isCompact_range (j.continuous.comp (m i).continuous)).isClosed.preimage (by fun_prop))
    (fun e he h => by
      obtain ⟨o, rfl⟩ := (M.ex e).1 h
      obtain ⟨t, ht⟩ := (hR _).1 he
      rw [hj, ← map_inv, ← map_mul, ← map_mul] at ht
      obtain ⟨s, hs⟩ := key _ _ (ji ht)
      obtain ⟨l, hl⟩ := zm s
      have : (o : D) = 1 := tf _ o.2 (by rw [hs, ← hl]; exact fm.zpow)
      rw [hj, this, map_one])
    (fun x => by
      obtain ⟨e, rfl⟩ := M.surj x
      obtain ⟨q, hq⟩ := ob e i
      obtain ⟨t, ht⟩ := hO q
      refine ⟨(M.j ⟨_, ht⟩)⁻¹ * e, (hR _).2 ⟨t⁻¹ * ofAdd (χ (π e) : ℤ_[p]) * t, ?_⟩, ?_⟩
      · rw [hj]
        have : ∀ y : E, y⁻¹ * e * j (m i (ofAdd 1)) * (y⁻¹ * e)⁻¹ = y⁻¹ * (e * j (m i (ofAdd 1)) * e⁻¹) * y := fun y => by group
        rw [this, hq]
        simp only [map_mul, map_inv]
        group
      · rw [map_mul, map_inv, (M.ex _).2 ⟨_, rfl⟩]; simp)
  exact ⟨r, r1, r2, fun e => by rw [r3]; exact hR e⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
