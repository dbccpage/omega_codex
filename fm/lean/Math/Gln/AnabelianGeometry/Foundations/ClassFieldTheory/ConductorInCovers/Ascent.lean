import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ConductorInCovers.NormOfDivisor
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Characters
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConductorAscent
open HE HR LocalFrobenius TwistingFormula ComapCoprimePartFixed FieldOfCover IntegralDerivations Characters₂ SeparableExtension NormOfDivisor
variable {K : Type} [Field K] {l p : ℕ} [Fact l.Prime] {H U : Subgroup (GK K)} {s : ClosureValuationSubring K} {y z t : Cl K} {c c' : ClosureValuationSubring K → ℤ} {Z : ValuationSubringSet K} {χ χ' : GK K → PadicAlgClosureIntegers₅ l} {n N e : ℕ}
def IsNearOneOver (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (s : ClosureValuationSubring K) (n N : ℕ) (y : Cl K) : Prop := ∀ s' t, s' ≠ ⊤ → IsUniformizerFixedBy H s' t → below s' ∈ Z →
  s'.valuation (y - 1) ≤ s'.valuation t ^ if ∃ g ∈ H, act g s = s' then n else N + 1
def SymbolTrivialNearOne (p : ℕ) (H : Subgroup (GK K)) (χ : GK K → PadicAlgClosureIntegers₅ l) (Z : ValuationSubringSet K) (s : ClosureValuationSubring K) (n N : ℕ) : Prop :=
  ∀ y c, ProductFormulaTraceTheory.IsSeparableFixedBy H y → IsOrderFunction H y c → IsNearOneOver H Z s n N y → dv p H (o1 χ) c = 1
theorem isNearOneOver_mono {n' N' : ℕ} (h : IsNearOneOver H Z s n N y) (a : n' ≤ n) (b : N' ≤ N) : IsNearOneOver H Z s n' N' y := fun s' t u v w =>
  (h s' t u v w).trans (pow_le_pow_right_of_le_one' v.2.1.le (by split_ifs <;> omega))
theorem isOpenKernelRepresentation_pow {J} (hH : IsOpenGaloisSubgroup₂ H) (h : IsOpenKernelRepresentation H J (o1 χ)) (n : ℕ) : IsOpenKernelRepresentation H J (o1 (χ ^ n)) := by
  induction n with
  | zero => rw [pow_zero]; exact rf_o1_one hH
  | succ n ih => rw [pow_succ]; exact isOpenKernelRepresentation_mul ih h
theorem characterOfDivisor_mul (h : IsInvariantDivisorOff H Z c) (a : χ 1 = 1) (b : χ' 1 = 1) : dv p H (o1 (χ * χ')) c = dv p H (o1 χ) c * dv p H (o1 χ') c := by
  have f : ∀ χ : GK K → PadicAlgClosureIntegers₅ l, χ 1 = 1 → (Function.mulSupport fun o : PlaceOrbitQuotient H => (o1 χ (fr p H o.out ^ (-c o.out))).det).Finite := fun χ a =>
    h.2.1.subset fun o ho e => ho (by simp [e, o1, a])
  exact Eq.trans (finprod_congr fun o => by simp [o1]) (finprod_mul_distrib (f χ a) (f χ' b))
theorem characterOfDivisor_pow (h : IsInvariantDivisorOff H Z c) (a : χ 1 = 1) (n : ℕ) : dv p H (o1 (χ ^ n)) c = dv p H (o1 χ) c ^ n := by
  induction n with
  | zero => simp [dv, o1]
  | succ n ih => rw [pow_succ, characterOfDivisor_mul h (by simp [a]) a, ih, pow_succ]
variable (k : LocalValuationFacts p K) (hH : IsOpenGaloisSubgroup₂ H)
include k hH
theorem valuation_eq_one_of_cn (h : IsNearOneOver H Z s n N y) (hn : 1 ≤ n) : ∀ s ≠ ⊤, below s ∈ Z → s.valuation y = 1 := fun s' a b => by
  obtain ⟨t, ht⟩ := (k.D H s' hH a).1
  exact v1 _ ((isNearOneOver_mono h hn (Nat.zero_le _) s' t a ht b).trans_lt (by simpa using ht.2.1))
theorem sharp (hs : s ≠ ⊤) (ht : IsUniformizerFixedBy H s t) (hy : ProductFormulaTraceTheory.IsSeparableFixedBy H y) (h : s.valuation y < s.valuation t ^ n) : s.valuation y ≤ s.valuation t ^ (n + 1) := by
  have h0 := pow_pos ((k.L H hH).2 s hs t ht).1 n
  have := ht.2.2 _ ((fx _).2 (div_mem ((fx _).1 hy) (pow_mem ((fx _).1 ht.1) n))) (by rwa [map_div₀, map_pow, div_lt_one₀ h0])
  rwa [map_div₀, map_pow, div_le_iff₀ h0, ← pow_succ'] at this
theorem tw [hp : Fact p.Prime] [CharP K p] (R : ReciprocityOnCoversWithConductor l p K) (hs : s ≠ ⊤) (hZ : Z.Finite) (h : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ)) (h' : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ'))
    (hw : ∀ g ∈ H, g ∈ WildInertiaOver p {below s} → χ' g = χ g) : ∃ N, ∀ y c, ProductFormulaTraceTheory.IsSeparableFixedBy H y → IsOrderFunction H y c → IsNearOneOver H Z s 1 N y → dv p H (o1 χ') c = dv p H (o1 χ) c := by
  obtain ⟨b, b0, hb⟩ := ord h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero b0
  have hψ := isOpenKernelRepresentation_mul h' (isOpenKernelRepresentation_pow hH h b)
  obtain ⟨V, oV, lV, nV, rV, kV⟩ := ker hψ
  have := fi oV
  obtain ⟨j, a, ha, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.FiniteIndex.index_ne_zero (H := V.subgroupOf H)) p hp.out.ne_one
  have x1 := (o1i _ _).1 h.1.1
  have x2 := (o1i _ _).1 h'.1.1
  have x3 := (o1i _ _).1 hψ.1.1
  have wV : H.carrier ∩ WildInertiaOver p {below s} ⊆ V := fun g hg => kV g hg.1 ((o1i _ _).2 (by
    rw [Pi.mul_apply, Pi.pow_apply, hw g hg.1 hg.2, ← pow_succ', hb g hg.1]))
  have dm := fun c (d : IsInvariantDivisorOff H Z c) => (characterOfDivisor_mul (p := p) (χ' := χ ^ b) d x2 (by simp [x1])).trans (congrArg _ (characterOfDivisor_pow d x1 b))
  generalize χ' * χ ^ b = ψ at *
  have pw : ∀ g ∈ H, ∀ n : ℕ, ψ (g ^ n) = ψ g ^ n := fun g hg n => map_pow (mh hψ.1) ⟨g, hg⟩ n
  obtain ⟨N1, h1⟩ := R H (ψ ^ a) (Z \ {below s}) hH hZ.sdiff ⟨(isOpenKernelRepresentation_pow hH hψ a).1, (isOpenKernelRepresentation_pow hH hψ a).2.1, fun g hg ⟨s', o, i⟩ => by
    by_cases z : below s' ∈ Z
    swap
    · exact (isOpenKernelRepresentation_pow hH hψ a).2.2 g hg ⟨s', ⟨o.1, z⟩, i⟩
    have z' : below s' = below s := by_contra fun e => o.2 ⟨z, e⟩
    have nd := tame k.E hH oV o.1 (z' ▸ wV)
    have : (V.subgroupOf (H ⊓ InertiaGroupAt s')).Normal := ⟨fun u hu g => nV.conj_mem ⟨u, u.2.1⟩ hu ⟨g, g.2.1⟩⟩
    have a1 := (o1i _ _).1 (rV.2 (g ^ _) ((V.subgroupOf (H ⊓ InertiaGroupAt s')).pow_index_mem ⟨g, hg, Subgroup.subset_closure i⟩))
    have a2 := (o1i _ _).1 (rV.2 (g ^ _) ((V.subgroupOf H).pow_index_mem ⟨g, hg⟩))
    rw [pw g hg, ← orderOf_dvd_iff_pow_eq_one] at a1 a2
    rw [o1i, Pi.pow_apply, ← orderOf_dvd_iff_pow_eq_one]
    exact (((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun d => nd (d.trans a1)).symm.pow_right j).dvd_of_dvd_mul_left (e ▸ a2)⟩
  obtain ⟨N2, h2⟩ := R H ψ Z hH hZ hψ
  refine ⟨N1, fun y c hy o hc => ?_⟩
  have d := dv_of_od k hH hy o (valuation_eq_one_of_cn k hH hc le_rfl)
  have y0 := ne_zero_of_isOrderFunction k hH o hs
  have m : ∀ o' : PlaceOrbitQuotient H, fr p H o'.out ^ (-c o'.out) ∈ H := fun o' => by
    by_cases e : c o'.out = 0
    · simp [e]
    · exact zpow_mem (k.E H hH _ (d.2.2 _ e).1).1 _
  have e1 := h1 y c hy y0 o.1 fun s' t u v => ⟨o.2 s' t u v, fun w => by
    have := hc s' t u v w.1
    rw [if_neg (by rintro ⟨g, -, rfl⟩; exact w.2 (below_act g s)), ← zpow_natCast] at this
    exact this⟩
  have e2 := h2 (y ^ p ^ N2) (fun s => c s * (p ^ N2 : ℕ)) ((fx _).2 (pow_mem ((fx _).1 hy) _)) (pow_ne_zero _ y0) (by simp [o.1]) fun s' t u v =>
    ⟨by rw [map_pow, o.2 s' t u v, zpow_mul, zpow_natCast], fun w => by
      have := isNearOneOver_mono hc le_rfl (Nat.zero_le _) s' t u v w
      rw [ite_self, pow_one] at this
      rw [← one_pow (M := Cl K) (p ^ N2), ← sub_pow_char_pow, map_pow, ← Nat.cast_succ, zpow_natCast]
      exact (pow_le_pow_left' this _).trans (pow_le_pow_right_of_le_one' v.2.1.le (Nat.lt_pow_self hp.out.one_lt))⟩
  have e3 : dv p H (o1 (ψ ^ p ^ N2)) c = 1 := Eq.trans (finprod_congr fun o' => by
    simp only [o1, Pi.pow_apply, ← pw _ (m o'), ← neg_mul, zpow_mul, zpow_natCast]) e2
  have e4 : dv p H (o1 (χ ^ (b + 1))) c = 1 := finprod_eq_one_of_forall_eq_one fun o' => by
    rw [(o1i (χ ^ (b + 1)) _).2 (hb _ (m o')), Matrix.det_one]
  rw [characterOfDivisor_pow d x3] at e1 e3
  rw [characterOfDivisor_pow d x1, pow_succ] at e4
  have e5 := (pow_eq_one_iff_of_coprime (((Nat.Prime.coprime_iff_not_dvd hp.out).2 ha).pow_left N2)).1 ⟨e3, e1⟩
  rw [← mul_one (dv p H (o1 χ') c), ← e4, ← mul_assoc, ← dm c d, e5, one_mul]
theorem symbolTrivialNearOne_ascent [Fact p.Prime] [CharP K p] (hU : IsOpenGaloisSubgroup₂ U) (hl : U ≤ H) (hs : s ≠ ⊤) (he : ee U s = e * ee H s) (hz : H.carrier ∩ InertiaOff₂ Z ⊆ U) (hχ : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ))
    (h : SymbolTrivialNearOne p H χ Z s (n + 1) N) : SymbolTrivialNearOne p U χ Z s (e * n + 1) (U.index * (n + N)) := by
  intro y c hy o hc
  have := fi hU
  have := Fintype.ofFinite (H ⧸ U.subgroupOf H)
  obtain ⟨d, hd⟩ := exists_isOrderFunction k hH (fixedBy_prod_cosets (H := H) hy) (Finset.prod_ne_zero_iff.2 fun q _ => by simpa [ap] using ne_zero_of_isOrderFunction k hU o hs)
  rw [nc k hH hU hl hz hχ hy o (valuation_eq_one_of_cn k hU hc (by omega)) hd]
  refine h _ d (fixedBy_prod_cosets hy) hd fun s' t u v w => ?_
  have a : ∀ s' t, s' ≠ ⊤ → IsUniformizerFixedBy H s' t → below s' ∈ Z → s'.valuation (y - 1) < s'.valuation t ^ if ∃ g ∈ H, act g s = s' then n else N := fun s' t u v w => by
    obtain ⟨τ, hτ⟩ := (k.D U s' hU u).1
    have m := ramificationIdx_eq_relIndex_mul (s := s') hl
    obtain ⟨-, -, -, hv⟩ := (k.D H s' hH u).2 U hl _ hU m
    rw [hv t τ v hτ, ← pow_mul]
    refine (hc s' τ u hτ w).trans_lt (pow_lt_pow_right_of_lt_one₀ ((k.L U hU).2 s' u τ hτ).1 hτ.2.1 ?_)
    by_cases b : ∃ g ∈ U, act g s = s'
    · rw [if_pos b, if_pos (b.imp fun g x => ⟨hl x.1, x.2⟩)]
      obtain ⟨g, hg, rfl⟩ := b
      rw [ramificationIdx_act_eq_of_open k.E hU hs hg, ramificationIdx_act_eq_of_open k.E hH hs (hl hg), he, mul_left_inj' (k.E H hH s hs).2.2.1] at m
      rw [← m]; omega
    · rw [if_neg b]
      refine Nat.lt_succ_of_le (Nat.mul_le_mul ?_ (by split_ifs <;> omega))
      rw [← Subgroup.relIndex_top_right]
      exact Subgroup.relIndex_le_of_le_right le_top (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : H ⧸ U.subgroupOf H => s'.valuation (ap q y - 1)
  have b := a _ t (act_ne q.out.1⁻¹ u) (uf_act_of_uf (H.inv_mem q.out.2) v) (by rwa [below_act])
  have i : (∃ g ∈ H, act g s = act q.out.1⁻¹ s') ↔ ∃ g ∈ H, act g s = s' :=
    ⟨fun x => (eqv H).trans x ((eqv H).symm ⟨_, H.inv_mem q.out.2, rfl⟩), fun x => (eqv H).trans x ⟨_, H.inv_mem q.out.2, rfl⟩⟩
  rw [← map_pow, RamificationIndexFormula.alt', inv_inv, map_sub, map_one, map_pow, map_pow, v.1.2 _ q.out.2] at b
  simp only [i] at b
  have := (valuation_prod_one_add_sub_le₂ s'.valuation Finset.univ _ _ (b.le.trans (pow_le_one' v.2.1.le _)) hq).1
  simp only [add_sub_cancel] at this
  rw [← apply_ite (· + 1)]
  exact sharp k hH u v ((fx _).2 (sub_mem ((fx _).1 (fixedBy_prod_cosets hy)) (one_mem _))) (this.trans_lt b)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConductorAscent
