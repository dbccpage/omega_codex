import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.InertiaValues
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.ExceptionalParameters
open HE FunctionFieldLanglands InertiaValues
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
def HasTamePoleAt (f : K) (V : P ka K) : Prop := ∃ (t : K) (m : ℕ), B.IsUnif V t ∧ (m : ka) ≠ 0 ∧ V.1.valuation (f * t ^ m) = 1
theorem ram (hD : ProductFormulaTraceTheory.DifferentInCovers) (hl : (l : ka) ≠ 0) (hK : B.IsFunField ka K) {V : P ka K} {f : K} (hf : HasTamePoleAt f V) {s : ValuationSubring (Cl K)} (hs : below s = V.1)
    (ψ : AddChar ka (LadicAlgebraicClosure₂ l)) (hψ : ∃ c, ψ c ≠ 1) {τ y : Cl K} (hc : IsIntegral ka τ) (h0 : τ ≠ 0) (hy : y ^ Nat.card ka - y = τ * algebraMap K _ f) :
    ∃ (h : GK K) (c : ka), InertAt h s ∧ h y = y + algebraMap ka _ c ∧ ψ c ≠ 1 := by
  by_contra! n
  obtain ⟨t, m, ht, hm, e⟩ := hf
  have q := FrobeniusValuationCriterion.eqv s
  rw [hs] at q
  have e1 : s.valuation (algebraMap K _ (f * t ^ m)) = 1 := q.eq_one_iff_eq_one.1 e
  have t1 : s.valuation (algebraMap K _ t) < 1 := q.lt_one_iff_lt_one.1 ht.1
  rw [map_mul, map_pow, map_mul, map_pow] at e1
  have vv := fun u => val hD l hl hK ht hs (u := u)
  have fT : ∀ h : GK K, h (algebraMap K _ t) = _ := fun h => h.commutes t
  have sT : IsSeparable K (algebraMap K (Cl K) t) := isSeparable_algebraMap t
  generalize algebraMap K (Cl K) t = T at *
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have t0 : 0 < s.valuation T := zero_lt_iff.2 fun z => by simp [z, m0] at e1
  have e2 := congrArg s.valuation hy
  rw [map_mul, valuation_eq_one_of_isIntegral s hc h0, one_mul] at e2
  have y1 : 1 < s.valuation y := lt_of_not_ge fun z => by
    have : s.valuation (algebraMap K _ f) ≤ 1 := e2 ▸ s.valuation.map_sub_le (by rw [map_pow]; exact pow_le_one' z _) z
    exact ((mul_le_of_le_one_left' this).trans_lt (pow_lt_one₀ t0.le t1 m0)).ne e1
  rw [s.valuation.map_sub_eq_of_lt_left (by rw [map_pow]; exact lt_self_pow₀ y1 Finite.one_lt_card), map_pow] at e2
  let H : AddSubgroup ka :=
    { carrier := {c | ψ c = 1}
      add_mem' := fun {a b} x z => by rw [Set.mem_setOf_eq, AddChar.map_add_eq_mul, x, z, one_mul]
      zero_mem' := ψ.map_zero_eq_one
      neg_mem' := fun {a} x => by rw [Set.mem_setOf_eq, AddChar.map_neg_eq_inv, x, inv_one] }
  have := Fintype.ofFinite H
  have := Fintype.ofFinite ka
  let N : Cl K := ∏ c : H, (y + algebraMap ka _ c.1)
  have n1 : s.valuation N = s.valuation y ^ Nat.card H := by
    rw [map_prod, Finset.prod_congr rfl fun c _ => s.valuation.map_add_eq_of_lt_left
      (((s.valuation_le_one_iff _).2 (vle s (isIntegral_algebraMap (R := ka)))).trans_lt y1)]
    simp
  have n2 : ∀ h, InertAt h s → h N = N := fun h hi => by
    obtain ⟨c, e⟩ := mv hi hc hy
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.addLeft (⟨c, n h c hi e⟩ : H)) _ _ fun x => ?_
    rw [map_add, e, inertia_fixes_isIntegral hi (isIntegral_algebraMap (R := ka))]
    simp [add_assoc]
  have n3 : N ∈ separableClosure K (Cl K) := prod_mem fun c _ => add_mem (sep hc hy) (by
    rw [IsScalarTower.algebraMap_apply ka K]; exact IntermediateField.algebraMap_mem _ _)
  have a0 : (H.index : ka) = 0 := by
    obtain ⟨p, hp⟩ := CharP.exists ka
    obtain ⟨f, pp, hf⟩ := FiniteField.card ka p
    have := H.index_dvd_card
    rw [Nat.card_eq_fintype_card, hf] at this
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow pp).1 this
    rcases j with _ | j
    · obtain ⟨c, hc⟩ := hψ
      exact (hc ((AddSubgroup.index_eq_one.1 hj).ge (AddSubgroup.mem_top c))).elim
    · simp [hj]
  have ap : 0 < H.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  rw [← e2, ← H.card_mul_index, pow_mul, ← n1] at e1
  have r0 : m % H.index ≠ 0 := fun z => hm (by rw [← Nat.div_add_mod m H.index, z]; simp [a0])
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Nat.mod_lt m ap)
  have e3 : s.valuation (N * T ^ (m / H.index + 1)) ^ H.index = s.valuation T ^ (d + 1) := by
    rw [map_mul, map_pow, mul_pow, ← pow_mul, show (m / H.index + 1) * H.index = m + (d + 1) by
      have := Nat.div_add_mod' m H.index; rw [add_mul]; omega, pow_add, ← mul_assoc, e1, one_mul]
  have := vv (N * T ^ (m / H.index + 1)) (mul_mem n3 (pow_mem (show T ∈ separableClosure K (Cl K) from sT) _))
    (fun h hi => by rw [map_mul, map_pow, n2 h hi, fT]) (lt_of_not_ge fun z => (pow_lt_one₀ t0.le t1 (Nat.succ_ne_zero d)).not_ge (e3 ▸ one_le_pow₀ z))
  exact (pow_lt_pow_right_of_lt_one₀ t0 t1 (show d + 1 < H.index by omega)).not_ge (e3 ▸ pow_le_pow_left₀ zero_le this _)
variable {d : ℕ}
def Bad (ρ : GK K →* GL (Fin d) (LadicAlgebraicClosure₂ l)) (ψ : AddChar ka (LadicAlgebraicClosure₂ l)) (f : K) (s : ValuationSubring (Cl K)) (τ : Cl K) : Prop :=
  IsIntegral ka τ ∧ ∃ (y : Cl K) (v : Fin d → LadicAlgebraicClosure₂ l), y ^ Nat.card ka - y = τ * algebraMap K _ f ∧ v ≠ 0 ∧
    ∀ (h : GK K) (c : ka), InertAt h s → h y = y + algebraMap ka _ c → (ρ h).val.mulVec v = ψ c • v
variable {ρ : GK K →* GL (Fin d) (LadicAlgebraicClosure₂ l)} {ψ : AddChar ka (LadicAlgebraicClosure₂ l)} {f : K}
theorem fin1 (hD : ProductFormulaTraceTheory.DifferentInCovers) (hl : (l : ka) ≠ 0) (hK : B.IsFunField ka K) {V : P ka K} (hf : HasTamePoleAt f V) {s : ValuationSubring (Cl K)} (hs : below s = V.1)
    (hψ : ∃ c, ψ c ≠ 1) : {τ | Bad ρ ψ f s τ}.Finite := by
  choose y v h1 h2 h3 using fun τ : {τ | Bad ρ ψ f s τ} => τ.2.2
  refine (indep v (fun h : {h // InertAt h s} => (ρ h).val.mulVecLin) h2 (fun i j => ?_) fun a b n => ?_).finite
  · obtain ⟨c, e⟩ := mv j.2 i.2.1 (h1 i)
    exact ⟨_, h3 i _ c j.2 e⟩
  · obtain ⟨h, c, hi, e, nc⟩ := ram hD hl hK hf hs ψ hψ (y := y a - y b) (a.2.1.sub b.2.1) (sub_ne_zero.2 fun z => n (Subtype.ext z))
      (by rw [sub_pow_natCard]; linear_combination h1 a - h1 b)
    obtain ⟨c', e'⟩ := mv hi b.2.1 (h1 b)
    refine ⟨⟨h, hi⟩, _, _, fun z => nc ?_, h3 a h (c + c') hi (by rw [map_sub, e'] at e; rw [map_add]; linear_combination e), h3 b h c' hi e'⟩
    rw [← add_sub_cancel_right c c', AddChar.map_sub_eq_div, z, ← AddChar.map_sub_eq_div, sub_self, ψ.map_zero_eq_one]
omit [Finite ka] in
theorem cj {s : ValuationSubring (Cl K)} {τ : Cl K} (g : GK K) (h : Bad ρ ψ f s τ) : Bad ρ ψ f (act g⁻¹ s) (g⁻¹ τ) := by
  obtain ⟨h0, y, v, h1, h2, h3⟩ := h
  refine ⟨h0.map (g⁻¹.restrictScalars ka), g⁻¹ y, (ρ g⁻¹).val.mulVec v, by rw [← map_pow, ← map_sub, h1, map_mul, AlgEquiv.commutes], fun z => h2 ?_, fun h c hi e => ?_⟩
  · have := congrArg (ρ g).val.mulVec z
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · have i2 := PadicSections.G.InertiaConjugationOpen.inert_conj g h _ hi
    rw [show act g (act g⁻¹ s) = s from ValuationSubring.ext _ _ fun x => by simp [act, AlgEquiv.aut_inv]] at i2
    rw [← Matrix.mulVec_smul, ← h3 _ c i2 (by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, map_add, IsScalarTower.algebraMap_apply ka K, g.commutes]; simp [AlgEquiv.aut_inv]),
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    congr 3; group
theorem fin2 (hD : ProductFormulaTraceTheory.DifferentInCovers) (hl : (l : ka) ≠ 0) (hK : B.IsFunField ka K) (hψ : ∃ c, ψ c ≠ 1) {S : Set (P ka K)} (hS : S.Finite) (hf : ∀ V ∈ S, HasTamePoleAt f V)
    (kb : Type) [Field kb] [Algebra ka kb] : {t : kb | ∃ V ∈ S, ∃ s τ, below s = V.1 ∧ Bad ρ ψ f s τ ∧ aeval t (minpoly ka τ) = 0}.Finite := by
  refine (hS.biUnion (t := fun V => {t : kb | ∃ s τ, below s = V.1 ∧ Bad ρ ψ f s τ ∧ aeval t (minpoly ka τ) = 0}) fun V hV => ?_).subset fun t ⟨V, a, b⟩ => Set.mem_biUnion a b
  by_cases x : ∃ s, below s = V.1
  swap
  · exact Set.finite_empty.subset fun t ⟨s, _, e, _⟩ => x ⟨s, e⟩
  obtain ⟨s0, h0⟩ := x
  refine ((fin1 (ρ := ρ) hD hl hK (hf V hV) h0 hψ).biUnion fun τ _ => (minpoly ka τ).rootSet_finite kb).subset fun t ⟨s, τ, e, b, z⟩ => ?_
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj s s0 (e.trans h0.symm)
  have := cj g⁻¹ b
  rw [inv_inv, hg] at this
  refine Set.mem_biUnion this ?_
  rw [show minpoly ka (g τ) = minpoly ka τ from minpoly.algEquiv_eq (g.restrictScalars ka) τ]
  exact mem_rootSet.2 ⟨minpoly.ne_zero b.1, z⟩
end PadicSections.G.PurityGeneralLinear.ExceptionalParameters
