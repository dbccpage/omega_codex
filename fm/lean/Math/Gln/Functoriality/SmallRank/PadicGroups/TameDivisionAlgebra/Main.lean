import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.UnitFiltration
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.TameDivisionAlgebra
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
section
open scoped NumberField Valued
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory

namespace BaseChangeAndInduction.T
theorem core' {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] [CharZero k]
    [DivisionRing D] [Algebra k D] [FiniteDimensional k D] [Algebra.IsCentral k D] [τ : TopologicalSpace D]
    [hτ : IsModuleTopology k D] {F : Type} [Field F] [Fintype F]
    (r : Res k F) {n : ℕ} (hn : 1 < n) (hd : Module.finrank k D = n ^ 2) (hq : n ∣ Fintype.card F - 1)
    (π : k) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hπ : ∀ c : k, c ≠ 0 → ∃ m : ℤ, ‖c‖ = ‖π‖ ^ m)
    {d : ℕ} (ρ : Dˣ →* Mat d ℂ) (hi : Irred ρ) (hd1 : 1 < d) (ho : IsOpen {g | ρ g = 1}) :
    ∃ (η : kˣ →* ℂˣ), Continuous η ∧ (orderOf η).Prime ∧ orderOf η ∣ n ∧ ∀ (g : Dˣ) (z : kˣ),
      (z : k) = reducedNorm₂ n k (g : D) → η z ≠ 1 → (ρ g).trace = 0 := by
  have hn0 : 0 < n := by omega
  have hu : IsUnit (n : k) := IsUnit.mk0 _ (by exact_mod_cast hn0.ne')
  have ex := exists_reducedCharpoly hn0 hd
  have mul := reducedNorm_mul₃ hn0 hd
  have e1 : τ = moduleTopology k D := eq_moduleTopology k D
  clear hτ
  subst e1
  revert ho
  obtain ⟨a, a1, a2, a3, H1⟩ := exists_abs hn0 hd hu ex mul
  let _ : NormedDivisionRing D :=
    { toDivisionRing := inferInstance, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist D := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let _ : NormedAlgebra k D :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  change ∀ x : D, ‖x‖ ^ n = _ at a1
  have := FiniteDimensional.proper k D
  have hmt : IsModuleTopology k D := isModuleTopologyOfFiniteDimensional
  rw [← eq_moduleTopology k D]
  intro ho
  obtain ⟨κ, _, _, ⟨R⟩⟩ := exists_res D
  obtain ⟨φ, hR⟩ := exists_alg r R
  let _ := φ.toAlgebra
  have H2 : ∀ x : D, (minpoly k x).natDegree ≤ n := fun x => by
    obtain ⟨q, h⟩ := ex x
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ (aeval_reducedCharpoly hn0 hd x q h)) h.1.ne_zero).trans_eq
      (natDegree_eq_of_isPrd hn0 hd h)
  have H3 : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ ^ n = ‖π‖ ^ m := fun x hx => by
    rw [a1]
    apply hπ
    rw [← norm_ne_zero_iff, ← a1]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  obtain ⟨hf, P, hP⟩ := e_f r R hR H1 H2 hn hd π h0 H3
  have H4 : ∀ x : D, spectralValue (minpoly k x) = ‖x‖ := fun x => by
    obtain ⟨q, h⟩ := ex x
    rw [← pow_left_inj₀ (spectralValue_nonneg _) (norm_nonneg _) hn0.ne', a1, reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu h, norm_mul,
      norm_coeff_zero_eq_spectralValue_pow hn0 hd h]
    simp
  let N : D →* k :=
    { toFun := reducedNorm₂ n k
      map_one' := by simpa using reducedNorm_algebraMap₂ hn0 hd (1 : k)
      map_mul' := mul }
  refine core r R hR N (reducedNorm_algebraMap₂ hn0 hd) (fun x hx => ?_) a1 (fun x hx => ?_) hf hn0 hq (Units.mk0 π h0) h1 hπ
    P hP ρ hi hd1 ho
  · obtain ⟨q, h⟩ := ex x
    have := norm_reducedNorm_sub_one_le_spectralValue hn0 hd hu h (by rw [H4]; exact hx.le)
    rwa [H4] at this
  · obtain ⟨a, ha⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out (K := k)
      (Subalgebra.mem_center_iff.2 fun y => (hx y).symm))
    exact ⟨a, ha.symm⟩
end BaseChangeAndInduction.T

theorem BaseChangeAndInduction.tameStep : BaseChangeAndInduction.TameStep := by
  intro c E _ _ w D iR _ _ _ _ hc hdiv hz hd hq d ρ hd1 ho hi
  have := res_fin w
  have := Fintype.ofFinite (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
  have hF := card_res w
  rw [Nat.card_eq_fintype_card] at hF
  have := properSpace_adicCompletion₂ w
  obtain ⟨r⟩ := nonempty_residueData_adicCompletion w
  obtain ⟨π, hπ⟩ := exists_unif w
  have h0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Ew E w) (by rw [hd]; positivity)
  obtain ⟨i, rfl⟩ : ∃ i : DivisionRing D, i.toRing = iR :=
    ⟨DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (hdiv x), rfl⟩
  have : CharZero (Ew E w) := charZero_of_injective_algebraMap (algebraMap E (Ew E w)).injective
  exact BaseChangeAndInduction.T.core' (k := Ew E w) r hc hd (hF ▸ hq) π h0
    ((nlt π).2 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp)) (nzpow hπ) ρ hi hd1 ho

end
section
open Polynomial DefiniteUnitaryGroup

namespace BaseChangeAndInduction.LocalFieldAuxiliary

theorem kummer_irr {K : Type} [Field K] {c : ℕ} (hc : 0 < c) {ζ : K} (hζ : IsPrimitiveRoot ζ c) {a : K}
    (ha : ∀ p, p.Prime → p ∣ c → ∀ b : K, b ^ p ≠ a) : Irreducible (X ^ c - C a : K[X]) := by
  rcases Nat.lt_or_ge 1 c with h1 | h1
  swap
  · obtain rfl : c = 1 := by omega
    exact irreducible_of_degree_eq_one (by rw [pow_one, degree_X_sub_C])
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
    exact ha p hp hpc 0 (zero_pow hp.ne_zero)
  have : NeZero c := ⟨hc.ne'⟩
  let L := AlgebraicClosure K
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) hc
  have hβ0 : β ≠ 0 := by
    rintro rfl; rw [zero_pow hc.ne'] at hβ; exact ha0 ((map_eq_zero _).1 hβ.symm)
  have hint : IsIntegral K β := ⟨X ^ c - C a, monic_X_pow_sub_C _ hc.ne', by simp [hβ]⟩
  have hdvd : minpoly K β ∣ X ^ c - C a := minpoly.dvd K β (by simp [hβ])
  have hζ' : IsPrimitiveRoot (algebraMap K L ζ) c := hζ.map_of_injective (algebraMap K L).injective
  have hsp : ((minpoly K β).map (algebraMap K L)).Splits := IsAlgClosed.splits _
  have hmon : ((minpoly K β).map (algebraMap K L)).Monic := (minpoly.monic hint).map _
  have hroot : ∀ r ∈ ((minpoly K β).map (algebraMap K L)).roots,
      ∃ t : K, t ≠ 0 ∧ r = algebraMap K L t * β := by
    intro r hr
    have h2 : IsRoot ((X ^ c - C a : K[X]).map (algebraMap K L)) r :=
      ((mem_roots hmon.ne_zero).1 hr).dvd (Polynomial.map_dvd _ hdvd)
    have h3 : r ^ c = algebraMap K L a := by
      simpa [sub_eq_zero] using h2
    have h1 : (r / β) ^ c = 1 := by rw [div_pow, h3, hβ, div_self ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one h1
    exact ⟨ζ ^ i, pow_ne_zero _ (hζ.ne_zero hc.ne'), by rw [map_pow, hi, div_mul_cancel₀ _ hβ0]⟩
  have hprod : ∀ s : Multiset L, (∀ r ∈ s, ∃ t : K, t ≠ 0 ∧ r = algebraMap K L t * β) →
      ∃ t : K, t ≠ 0 ∧ s.prod = algebraMap K L t * β ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; exact ⟨1, one_ne_zero, by simp⟩
    | cons r s ih =>
      intro h
      obtain ⟨t, ht, e⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
      obtain ⟨t', ht', e'⟩ := h r (Multiset.mem_cons_self r s)
      exact ⟨t' * t, mul_ne_zero ht' ht, by
        rw [Multiset.prod_cons, e, e', Multiset.card_cons, map_mul, pow_succ]; ring⟩
  obtain ⟨t, ht, et⟩ := hprod _ hroot
  have hcard : Multiset.card ((minpoly K β).map (algebraMap K L)).roots = (minpoly K β).natDegree := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hc0 := hsp.coeff_zero_eq_prod_roots_of_monic hmon
  rw [et, hcard, coeff_map, natDegree_map] at hc0
  set d := (minpoly K β).natDegree with hd
  have hta : algebraMap K L t ≠ 0 := (_root_.map_ne_zero _).2 ht
  have e1 : ((-1 : L) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  let S := (algebraMap K L).fieldRange
  have hS1 : β ^ d ∈ S := by
    refine ⟨(-1) ^ d * (minpoly K β).coeff 0 / t, ?_⟩
    rw [map_div₀, map_mul, hc0, map_pow, map_neg, map_one, ← mul_assoc, e1, one_mul,
      mul_div_cancel_left₀ _ hta]
  have hS2 : β ^ c ∈ S := ⟨a, hβ.symm⟩
  have hg : β ^ (Nat.gcd d c) ∈ S := by
    have : (β ^ (Nat.gcd d c) : L) = (β ^ d) ^ (Nat.gcdA d c) * (β ^ c) ^ (Nat.gcdB d c) := by
      rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add₀ hβ0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    rw [this]; exact S.mul_mem (S.zpow_mem hS1 _) (S.zpow_mem hS2 _)
  have hdc : d ≤ c := by
    have := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hc _)
    rwa [natDegree_X_pow_sub_C] at this
  have hd0 : 0 < d := minpoly.natDegree_pos hint
  have hdc' : d = c := by
    by_contra hne
    have hlt : d < c := lt_of_le_of_ne hdc hne
    set g := Nat.gcd d c
    have hgc : g ∣ c := Nat.gcd_dvd_right d c
    have hgd : g ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d c)
    obtain ⟨m, hm⟩ := hgc
    have hm1 : m ≠ 1 := by rintro rfl; omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨e, he⟩ := hpm
    obtain ⟨b0, hb0⟩ := hg
    apply ha p hp ⟨g * e, by rw [hm, he]; ring⟩ (b0 ^ e)
    apply (algebraMap K L).injective
    rw [← hβ, map_pow, map_pow, hb0, hm, he]; ring
  have := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C a hc.ne') hdvd
    (by rw [natDegree_X_pow_sub_C, ← hd, hdc'])
  rw [this]; exact minpoly.irreducible hint

section loc
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] [CharZero k]
  {F : Type} [Field F] [Fintype F] (r : Res k F) {c : ℕ}

omit [CharZero k] in
theorem hens_k (g : (closedUnitBallSubring₉ k)[X]) (a : F) (h0 : aeval a (g.map r.red) = 0)
    (h1 : aeval a (g.map r.red).derivative ≠ 0) :
    ∃ x : closedUnitBallSubring₉ k, r.red x = a ∧ aeval (x : k) (g.map (closedUnitBallSubring₉ k).subtype) = 0 := by
  have hρ : ∀ b, r.red (inc k b) = algebraMap F F (r.red b) := fun b => by
    rw [show inc k b = b from Subtype.ext (by simp [inc])]; rfl
  obtain ⟨x, hx, he⟩ := hensel r r hρ g a h0 h1
  exact ⟨x, hx, by rw [← coe_unitBallEval, he]; rfl⟩

omit [CharZero k] in
theorem gen_F : ∃ γ : Fˣ, orderOf γ = Fintype.card F - 1 := by
  classical
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨γ, by rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units]⟩

include r in
theorem exists_zeta (hc : 0 < c) (hq : c ∣ Fintype.card F - 1) : ∃ ζ : k, IsPrimitiveRoot ζ c := by
  have hF : NeZero (c : F) := ⟨BaseChangeAndInduction.T.cast_ne hq⟩
  have hk : NeZero (c : k) := ⟨Nat.cast_ne_zero.2 hc.ne'⟩
  obtain ⟨γ, hγ⟩ := gen_F (F := F)
  have hq0 : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F); omega
  have ho : orderOf (γ ^ ((Fintype.card F - 1) / c)) = c := by
    rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hq) hc).ne'
      (by rw [hγ]; exact Nat.div_dvd_of_dvd hq), hγ, Nat.div_div_self hq hq0]
  have ha : IsPrimitiveRoot ((γ ^ ((Fintype.card F - 1) / c) : Fˣ) : F) c :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 ho)
  have h0 : aeval ((γ ^ ((Fintype.card F - 1) / c) : Fˣ) : F) ((cyclotomic c (closedUnitBallSubring₉ k)).map r.red) = 0 := by
    rw [Polynomial.map_cyclotomic, coe_aeval_eq_eval]; exact isRoot_cyclotomic_iff.2 ha
  obtain ⟨x, -, hx⟩ := hens_k r _ _ h0 ((Polynomial.map_cyclotomic c r.red).symm ▸
    (separable_cyclotomic c F).aeval_derivative_ne_zero (by rwa [Polynomial.map_cyclotomic] at h0))
  rw [Polynomial.map_cyclotomic, coe_aeval_eq_eval] at hx
  exact ⟨x, isRoot_cyclotomic_iff.1 hx⟩

omit [CharZero k] in
include r in
theorem exists_pow_eq_principalUnit (hq : c ∣ Fintype.card F - 1) (t : k) (ht : ‖t - 1‖ < 1) :
    ∃ z : k, z ^ c = t ∧ ‖z - 1‖ < 1 := by
  have ht1 : ‖t‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (t - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le ht.le le_rfl)
  let t' : closedUnitBallSubring₉ k := ⟨t, ht1⟩
  have hr : r.red t' = 1 := by rw [← map_one r.red, r.eq]; exact ht
  obtain ⟨x, hx, he⟩ := hens_k r (X ^ c - C t') 1 (by simp [hr]) (by
    simp [hr, derivative_X_pow, BaseChangeAndInduction.T.cast_ne hq])
  refine ⟨x, ?_, ?_⟩
  · simpa [sub_eq_zero, t'] using he
  · have := r.eq.1 (hx.trans (map_one r.red).symm); simpa using this

omit [CharZero k] in
include r in
theorem exists_u (hq : c ∣ Fintype.card F - 1) :
    ∃ u : k, ‖u‖ = 1 ∧ ∀ p, p.Prime → p ∣ c → ∀ b : k, b ^ p ≠ u := by
  classical
  obtain ⟨γ, hγ⟩ := gen_F (F := F)
  obtain ⟨u, hu⟩ := r.surj (γ : F)
  refine ⟨u, r.ne.1 (hu ▸ γ.ne_zero), fun p hp hpc b hb => ?_⟩
  have hb1 : ‖b‖ = 1 := by
    have := congrArg norm hb
    rw [norm_pow, r.ne.1 (hu ▸ γ.ne_zero)] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 this
  let b' : closedUnitBallSubring₉ k := ⟨b, hb1.le⟩
  have hbu : b' ^ p = u := Subtype.ext (by simpa [b'] using hb)
  have hβ : r.red b' ≠ 0 := r.ne.2 hb1
  let β : Fˣ := Units.mk0 _ hβ
  have hγβ : γ = β ^ p := Units.ext (by simp [β, ← map_pow, hbu, hu])
  have hq0 : 0 < Fintype.card F - 1 := by have := Fintype.one_lt_card (α := F); omega
  have hpq : p ∣ Fintype.card F - 1 := hpc.trans hq
  have h1 : γ ^ ((Fintype.card F - 1) / p) = 1 := by
    rw [hγβ, ← pow_mul, Nat.mul_div_cancel' hpq, ← Fintype.card_units]; exact pow_card_eq_one
  have h2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hq0 hpq) hp.pos) (orderOf_dvd_of_pow_eq_one h1)
  rw [hγ] at h2
  have := Nat.div_lt_self hq0 hp.one_lt
  omega

end loc
end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open Polynomial Matrix DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction

namespace BaseChangeAndInduction.LocalFieldAuxiliary

theorem kummer_field {K : Type} [Field K] {c : ℕ} (hc : 0 < c) {ζ : K} (hζ : IsPrimitiveRoot ζ c) {u : K}
    (H : Irreducible (X ^ c - C u : K[X])) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L) (α : L)
      (σ : L ≃ₐ[K] L), Module.finrank K L = c ∧ α ^ c = algebraMap K L u ∧ σ α = algebraMap K L ζ * α ∧
      (∀ τ, τ ∈ Subgroup.zpowers σ) ∧
      ∀ l : L, ∃ f : ℕ → K, l = ∑ i ∈ Finset.range c, algebraMap K L (f i) * α ^ i := by
  have := Fact.mk H
  have : NeZero c := ⟨hc.ne'⟩
  have hζn : (primitiveRoots c K).Nonempty := ⟨ζ, (mem_primitiveRoots hc).2 hζ⟩
  let L := AdjoinRoot (X ^ c - C u)
  have hsp := isSplittingField_AdjoinRoot_X_pow_sub_C hζn H
  have hfd : FiniteDimensional K L := (AdjoinRoot.powerBasis H.ne_zero).finite
  have hg : IsGalois K L := isGalois_of_isSplittingField_X_pow_sub_C hζn H L
  have hr : Module.finrank K L = c := finrank_of_isSplittingField_X_pow_sub_C hζn H L
  let σ := autAdjoinRootXPowSubC c u hζ.toRootsOfUnity
  let α : L := AdjoinRoot.root (X ^ c - C u)
  have hσ : σ α = algebraMap K L ζ * α := by
    rw [autAdjoinRootXPowSubC_root, Algebra.smul_def, hζ.val_toRootsOfUnity_coe]
  have hα : α ^ c = algebraMap K L u := by rw [root_X_pow_sub_C_pow, AdjoinRoot.algebraMap_eq]
  have hα0 : 1 < c → α ≠ 0 := fun h1 h => by
    rw [h, zero_pow hc.ne', eq_comm, map_eq_zero] at hα
    exact ne_zero_of_irreducible_X_pow_sub_C' h1.ne' H hα
  have hpow : ∀ i : ℕ, (σ ^ i) α = algebraMap K L ζ ^ i * α := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, AlgEquiv.commutes, hσ, pow_succ]; ring
  have hcard : Nat.card (L ≃ₐ[K] L) = c := by
    first
    | exact (IsGalois.card_aut_eq_finrank K L).trans hr
    | exact Nat.card_eq_fintype_card.trans ((IsGalois.card_aut_eq_finrank K L).trans hr)
  have hord : orderOf σ = c := by
    rw [orderOf_eq_iff hc]
    refine ⟨?_, fun m hm hm0 e => ?_⟩
    · have := pow_card_eq_one' (G := L ≃ₐ[K] L) (x := σ)
      rwa [hcard] at this
    · have := hpow m
      rw [e, AlgEquiv.one_apply, ← map_pow] at this
      have h2 : algebraMap K L (ζ ^ m) = 1 :=
        mul_right_cancel₀ (hα0 (by omega)) (by rw [one_mul]; exact this.symm)
      rw [← map_one (algebraMap K L)] at h2
      exact hζ.pow_ne_one_of_pos_of_lt hm0.ne' hm ((algebraMap K L).injective h2)
  have htop : Subgroup.zpowers σ = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  refine ⟨L, inferInstance, inferInstance, hfd, hg, α, σ, hr, hα, hσ, fun τ => htop ▸ Subgroup.mem_top τ,
    fun l => ?_⟩
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective l
  have hm : (X ^ c - C u : K[X]).Monic := monic_X_pow_sub_C u hc.ne'
  have h1 : (X ^ c - C u : K[X]) ≠ 1 := fun h => by
    have := congrArg natDegree h; rw [natDegree_X_pow_sub_C, natDegree_one] at this; omega
  have e : AdjoinRoot.mk (X ^ c - C u) q = aeval α (q %ₘ (X ^ c - C u)) := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_mk]
    exact ⟨q /ₘ (X ^ c - C u), sub_eq_of_eq_add' (modByMonic_add_div q _).symm⟩
  have hd : (q %ₘ (X ^ c - C u)).natDegree < c := by
    have := natDegree_modByMonic_lt q hm h1; rwa [natDegree_X_pow_sub_C] at this
  refine ⟨fun i => (q %ₘ (X ^ c - C u)).coeff i, ?_⟩
  rw [e, aeval_eq_sum_range' hd]
  simp only [Algebra.smul_def]

theorem exists_pres {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
    {n : ℕ} {σ : L ≃ₐ[E] L} (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (a : E) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra E B) (_ : Nontrivial B) (ι : L →ₐ[E] B) (u : B),
      Pres n σ a ι u := by
  classical
  let ℓ := AlgebraicClosure L
  let ψ : L →+* ℓ := algebraMap L ℓ
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (ψ (algebraMap E L a)) h0
  let G := L ≃ₐ[E] L
  let j : L →+* Matrix G G ℓ := (diagonalRingHom G ℓ).comp (RingHom.pi fun g : G => ψ.comp (g : L →+* L))
  have hj : ∀ x, j x = diagonal fun g => ψ (g x) := fun x => rfl
  let U : Matrix G G ℓ := of fun g h => if h = g * σ then α else 0
  have hU : ∀ m, U ^ m = of fun g h => if h = g * σ ^ m then α ^ m else 0 := fun m => by
    induction m with
    | zero => ext g h; simp [one_apply, eq_comm]
    | succ m ih =>
      ext g h
      rw [pow_succ, ih, mul_apply, Finset.sum_eq_single (g * σ ^ m)] <;>
        simp +contextual [pow_succ, U, mul_assoc]
  have h1 : ∀ x, U * j x = j (σ x) * U := fun x => by
    ext g h
    rw [hj, hj, mul_diagonal, diagonal_mul]
    simp only [U, of_apply]
    split_ifs with e
    · rw [e, mul_comm]; rfl
    · simp
  have ho : orderOf σ = n := ord hn hσ
  have hja : j (algebraMap E L a) = diagonal fun _ => ψ (algebraMap E L a) := by
    rw [hj]; congr 1; funext g; exact congrArg ψ (g.commutes a)
  have h2 : U ^ n = j (algebraMap E L a) := by
    rw [hU, hja]
    ext g h
    simp only [of_apply, diagonal_apply]
    rw [← ho, pow_orderOf_eq_one, mul_one, ho, hα]
    split_ifs with e1 e2 e2
    · rfl
    · exact absurd e1.symm e2
    · exact absurd e2.symm e1
    · rfl
  have hs : ∀ e, j (algebraMap E L e) = algebraMap E (Matrix G G ℓ) e := fun e => by
    rw [hj, algebraMap_eq_diagonal]
    congr 1; funext g
    simp [IsScalarTower.algebraMap_apply E L ℓ, ψ]
    exact AlgEquiv.commutes _ _
  have mono : ∀ x k, j x * U ^ k ∈ (Phi n j U).range := fun x k => ⟨_, (mono_eq h0 h2 x k).symm⟩
  let B₀ : Subring (Matrix G G ℓ) :=
    { (Phi n j U).range with
      one_mem' := by simpa using mono 1 0
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨_, (Phi_mul h1 h0 h2 f g).symm⟩ }
  have hj' : ∀ x, j x ∈ B₀ := fun x => by simpa using! mono x 0
  let B : Subalgebra E (Matrix G G ℓ) :=
    { B₀ with algebraMap_mem' := fun e => by rw [← hs]; exact hj' _ }
  have : Nonempty G := ⟨1⟩
  let ι : L →ₐ[E] B := { j.codRestrict B hj' with commutes' := fun e => Subtype.ext (hs e) }
  let u : B := ⟨U, by simpa using! mono 1 1⟩
  refine ⟨B, inferInstance, inferInstance, inferInstance, ι, u,
    ⟨fun x => Subtype.ext (h1 x), Subtype.ext h2, ?_⟩⟩
  rintro ⟨_, f, rfl⟩
  refine ⟨f, Subtype.ext ?_⟩
  rw [Phi_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open Polynomial DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction

namespace BaseChangeAndInduction.LocalFieldAuxiliary

theorem charpoly_diag {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (φ : Module.End K L) : ∀ n : ℕ,
    (LinearMap.pi fun i : Fin n => φ ∘ₗ LinearMap.proj i).charpoly = φ.charpoly ^ n
  | 0 => by
    rw [pow_zero]
    exact (LinearMap.charpoly_monic _).natDegree_eq_zero.1 (by
      rw [LinearMap.charpoly_natDegree]; exact Module.finrank_zero_of_subsingleton)
  | n + 1 => by
    let e := Fin.consLinearEquiv K (fun _ : Fin (n + 1) => L)
    have h : e.symm.conj (LinearMap.pi fun i : Fin (n + 1) => φ ∘ₗ LinearMap.proj i) =
        φ.prodMap (LinearMap.pi fun i : Fin n => φ ∘ₗ LinearMap.proj i) := by
      apply LinearMap.ext; rintro ⟨x, f⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [e]
      · simp [e, Fin.tail]
    rw [← e.symm.charpoly_conj, h, LinearMap.charpoly_prodMap, charpoly_diag φ n, pow_succ']

section
variable {K L D : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Ring D] [Algebra K D] [Nontrivial D] {c : ℕ} {σ : L ≃ₐ[K] L} {a : K} {ι : L →ₐ[K] D} {u : D}
  (hn : Module.finrank K L = c) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ha : a ≠ 0) (h : Pres c σ a ι u)
include hn hσ ha h

noncomputable def eqv : (Fin c → L) ≃ₗ[K] D := LinearEquiv.ofBijective
  { Phi c (ι : L →+* D) u with map_smul' := fun t f => by simp [Phi_apply, Finset.smul_sum] } (h.bij hn hσ ha)

theorem eqv_apply (f : Fin c → L) : eqv hn hσ ha h f = ∑ i, ι (f i) * u ^ (i : ℕ) := by
  simp [eqv, Phi_apply]

theorem reducedCharpoly_embedding (l : L) :
    haveI := (h.dim hn hσ ha).1
    IsPrd c K (ι l) (LinearMap.mulLeft K l).charpoly := by
  have := (h.dim hn hσ ha).1
  refine ⟨LinearMap.charpoly_monic _, ?_⟩
  have hconj : (eqv hn hσ ha h).conj (LinearMap.pi fun i : Fin c => LinearMap.mulLeft K l ∘ₗ LinearMap.proj i) =
      LinearMap.mulLeft K (ι l) := by
    apply LinearMap.ext; intro x
    obtain ⟨f, rfl⟩ := (eqv hn hσ ha h).surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.mulLeft_apply]
    rw [eqv_apply, eqv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_mul, mul_assoc]
  rw [← charpoly_diag, ← hconj, LinearEquiv.charpoly_conj]

theorem reducedNorm_iota (hu : IsUnit (c : K)) (l : L) :
    haveI := (h.dim hn hσ ha).1
    reducedNorm₂ c K (ι l) = Algebra.norm K l := by
  have := (h.dim hn hσ ha).1
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu (reducedCharpoly_embedding hn hσ ha h l), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, hn]
  rfl
end
end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction

namespace BaseChangeAndInduction.LocalFieldAuxiliary

section
variable {L : Type} [Field L] (nL : L → ℝ) (nadd : ∀ a b, nL (a + b) ≤ max (nL a) (nL b))
include nadd

theorem n_add_eq (nneg : ∀ a, nL (-a) = nL a) (a b : L) (h : nL b < nL a) : nL (a + b) = nL a := by
  refine le_antisymm ((nadd a b).trans (max_le le_rfl h.le)) ?_
  have := nadd (a + b) (-b)
  rw [add_neg_cancel_right, nneg] at this
  rcases le_max_iff.1 this with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 h)

theorem n_sum_lt {ι : Type} (s : Finset ι) (t : ι → L) (v : ℝ) (hv : 0 < v) (hz : nL 0 = 0)
    (h : ∀ i ∈ s, nL (t i) < v) : nL (∑ i ∈ s, t i) < v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hz] using hv
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (nadd _ _).trans_lt (max_lt (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
end

theorem lead_unique {c : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {i i0 : ℕ} (hi : i < c) (hi0 : i0 < c)
    {m m0 : ℤ} (h : ρ ^ (c * m) * ρ ^ i = ρ ^ (c * m0) * ρ ^ i0) : i = i0 := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hρ0.ne', ← zpow_add₀ hρ0.ne'] at h
  have e := zpow_right_injective₀ hρ0 hρ1.ne h
  have h2 : ((i : ℤ) - i0) = c * (m0 - m) := by linarith
  have h3 := Int.eq_zero_of_abs_lt_dvd ⟨_, h2⟩ (by rw [abs_lt]; constructor <;> omega)
  omega

variable {K L D : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Ring D] [Algebra K D] [Nontrivial D] {c : ℕ} {σ : L ≃ₐ[K] L} {a : K} {ι : L →ₐ[K] D} {u : D}

theorem pres_div (hn : Module.finrank K L = c) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ha : a ≠ 0)
    (h : Pres c σ a ι u) (nL : L → ℝ) (n0 : ∀ l, nL l = 0 ↔ l = 0) (nn : ∀ l, 0 ≤ nL l)
    (nneg : ∀ l, nL (-l) = nL l) (n1 : nL 1 = 1) (nmul : ∀ x y, nL (x * y) = nL x * nL y)
    (nadd : ∀ x y, nL (x + y) ≤ max (nL x) (nL y)) (nσ : ∀ x, nL (σ x) = nL x)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha' : nL (algebraMap K L a) = ρ ^ c)
    (hdisc : ∀ l, l ≠ 0 → ∃ m : ℤ, nL l = ρ ^ (c * m)) : ∀ x : D, x ≠ 0 → IsUnit x := by
  classical
  have h0 : 0 < c := hn ▸ Module.finrank_pos
  have nσi : ∀ (i : ℕ) x, nL (σ^[i] x) = nL x := fun i => by
    induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; rw [Function.iterate_succ_apply', nσ, ih]
  have hz : nL 0 = 0 := (n0 0).2 rfl
  have lead : ∀ f : Fin c → L, f ≠ 0 → ∃ i0 : Fin c, 0 < nL (f i0) * ρ ^ (i0 : ℕ) ∧
      ∀ i, i ≠ i0 → nL (f i) * ρ ^ (i : ℕ) < nL (f i0) * ρ ^ (i0 : ℕ) := by
    intro f hf
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin c => nL (f i) * ρ ^ (i : ℕ))
      ⟨⟨0, h0⟩, Finset.mem_univ _⟩
    obtain ⟨i1, hi1⟩ := Function.ne_iff.1 hf
    have hpos : ∀ i, f i ≠ 0 → 0 < nL (f i) * ρ ^ (i : ℕ) := fun i hi =>
      mul_pos ((nn _).lt_of_ne (fun e => hi ((n0 _).1 e.symm))) (pow_pos hρ0 _)
    have hM := (hpos i1 hi1).trans_le (hmax i1 (Finset.mem_univ _))
    refine ⟨i0, hM, fun i hne => ?_⟩
    by_cases hfi : f i = 0
    · rw [hfi, hz, zero_mul]; exact hM
    refine (hmax i (Finset.mem_univ _)).lt_of_ne fun e => hne (Fin.ext ?_)
    have hfi0 : f i0 ≠ 0 := fun h' => by rw [h', hz, zero_mul] at hM; exact lt_irrefl _ hM
    obtain ⟨m, hm⟩ := hdisc _ hfi
    obtain ⟨m0, hm0⟩ := hdisc _ hfi0
    rw [hm, hm0] at e
    exact lead_unique hρ0 hρ1 i.2 i0.2 e
  have nodiv : ∀ x z : D, x ≠ 0 → z ≠ 0 → x * z ≠ 0 := by
    intro x z hx hz'
    obtain ⟨f, rfl⟩ := h.surj x
    obtain ⟨g, rfl⟩ := h.surj z
    have hf : f ≠ 0 := fun e => hx (by rw [e, map_zero])
    have hg : g ≠ 0 := fun e => hz' (by rw [e, map_zero])
    obtain ⟨i0, hM, hi0⟩ := lead f hf
    obtain ⟨k0, hN, hk0⟩ := lead g hg
    rw [Phi_mul h.hu h0 h.un f g]
    intro e
    have hinj := (h.bij hn hσ ha).1
    set P : Fin c → L := ∑ i : Fin c, ∑ k : Fin c, Pi.single ⟨(i + k) % c, Nat.mod_lt _ h0⟩
      (f i * σ^[i] (g k) * algebraMap K L a ^ ((i + k) / c)) with hP
    have hP0 : P = 0 := hinj (by rw [e, map_zero])
    let T : Fin c × Fin c → L := fun p => f p.1 * σ^[p.1] (g p.2) * algebraMap K L a ^ ((p.1 + p.2 : ℕ) / c)
    have npow : ∀ (t : L) (q : ℕ), nL (t ^ q) = nL t ^ q := fun t q => by
      induction q with
      | zero => simp [n1]
      | succ q ih => rw [pow_succ, nmul, ih, pow_succ]
    have hT : ∀ p : Fin c × Fin c, nL (T p) * ρ ^ (((p.1 : ℕ) + p.2) % c) =
        (nL (f p.1) * ρ ^ (p.1 : ℕ)) * (nL (g p.2) * ρ ^ (p.2 : ℕ)) := fun p => by
      have e3 : (ρ ^ c) ^ (((p.1 : ℕ) + p.2) / c) * ρ ^ (((p.1 : ℕ) + p.2) % c) =
          ρ ^ (p.1 : ℕ) * ρ ^ (p.2 : ℕ) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod, pow_add]
      simp only [T]
      rw [nmul, nmul, nσi, npow, ha']
      linear_combination (nL (f p.1) * nL (g p.2)) * e3
    let j0 : Fin c := ⟨((i0 : ℕ) + k0) % c, Nat.mod_lt _ h0⟩
    let Q : Fin c × Fin c → L := fun p => if j0 = ⟨((p.1 : ℕ) + p.2) % c, Nat.mod_lt _ h0⟩ then T p else 0
    have hPj : P j0 = ∑ p : Fin c × Fin c, Q p := by
      rw [hP, Fintype.sum_prod_type]
      simp only [Finset.sum_apply, Pi.single_apply, Q, T]
    have hv : 0 < nL (T (i0, k0)) :=
      lt_of_mul_lt_mul_right (by rw [zero_mul, hT]; exact mul_pos hM hN) (pow_pos hρ0 _).le
    have hrest : ∀ p ∈ Finset.univ.erase (i0, k0), nL (Q p) < nL (T (i0, k0)) := by
      intro p hp
      have hne : p ≠ (i0, k0) := Finset.ne_of_mem_erase hp
      simp only [Q]
      split_ifs with hj
      · have hmod : ((p.1 : ℕ) + p.2) % c = ((i0 : ℕ) + k0) % c := (congrArg Fin.val hj).symm
        refine lt_of_mul_lt_mul_right (a := ρ ^ (((p.1 : ℕ) + p.2) % c)) ?_ (pow_pos hρ0 _).le
        rw [hT, hmod]
        rw [show nL (T (i0, k0)) * ρ ^ (((i0 : ℕ) + k0) % c) = _ from hT (i0, k0)]
        by_cases h1 : p.1 = i0
        · exfalso
          have h2 : (p.2 : ℕ) ≡ k0 [MOD c] := Nat.ModEq.add_left_cancel' (i0 : ℕ) (h1 ▸ hmod)
          exact hne (Prod.ext h1 (Fin.ext (h2.eq_of_lt_of_lt p.2.2 k0.2)))
        · have htg : nL (g p.2) * ρ ^ (p.2 : ℕ) ≤ nL (g k0) * ρ ^ (k0 : ℕ) := by
            by_cases h2 : p.2 = k0
            · rw [h2]
            · exact (hk0 _ h2).le
          calc (nL (f p.1) * ρ ^ (p.1 : ℕ)) * (nL (g p.2) * ρ ^ (p.2 : ℕ))
              ≤ (nL (f p.1) * ρ ^ (p.1 : ℕ)) * (nL (g k0) * ρ ^ (k0 : ℕ)) :=
                mul_le_mul_of_nonneg_left htg (mul_nonneg (nn _) (pow_pos hρ0 _).le)
            _ < _ := mul_lt_mul_of_pos_right (hi0 _ h1) hN
      · rw [hz]; exact hv
    have key : nL (P j0) = nL (T (i0, k0)) := by
      rw [hPj, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i0, k0))]
      have hq : Q (i0, k0) = T (i0, k0) := if_pos rfl
      rw [hq]
      exact n_add_eq nL nadd nneg _ _ (n_sum_lt nL nadd _ _ _ hv hz hrest)
    rw [hP0, Pi.zero_apply, hz] at key
    exact lt_irrefl _ (key ▸ hv)
  intro x hx
  have := (h.dim hn hσ ha).1
  have hinj : Function.Injective (LinearMap.mulLeft K x) := fun z z' e => by
    by_contra hne
    exact nodiv x (z - z') hx (sub_ne_zero.2 hne) (by rw [mul_sub]; exact sub_eq_zero.2 e)
  obtain ⟨z, hzx⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
  change x * z = 1 at hzx
  have hzx' : z * x = 1 := by
    by_contra hne
    exact nodiv x (z * x - 1) hx (sub_ne_zero.2 hne) (by rw [mul_sub, ← mul_assoc, hzx, one_mul, mul_one, sub_self])
  exact ⟨⟨x, z, hzx, hzx'⟩, rfl⟩

end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open DefiniteUnitaryGroup

namespace BaseChangeAndInduction.LocalFieldAuxiliary

section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

theorem norm_sum_le_of_forall_le₃ {ι' : Type} (s : Finset ι') (t : ι' → D) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖t i‖ ≤ B) :
    ‖∑ i ∈ s, t i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_lt_of_forall_lt₂ {ι' : Type} (s : Finset ι') (t : ι' → D) (B : ℝ) (hB : 0 < B) (h : ∀ i ∈ s, ‖t i‖ < B) :
    ‖∑ i ∈ s, t i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
end

variable {k : Type} [NontriviallyNormedField k] {L D : Type} [Field L] [Algebra k L] [NormedDivisionRing D]
  [IsUltrametricDist D] [NormedAlgebra k D] {c : ℕ} {ι : L →ₐ[k] D} {y : D} {ρ : ℝ}
  (h0 : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy : ‖y‖ = ρ)
  (hdisc : ∀ l : L, l ≠ 0 → ∃ m : ℤ, ‖ι l‖ = ρ ^ (c * m))
include h0 hρ0 hρ1 hy hdisc

theorem coeff_le (f : Fin c → L) (i : Fin c) : ‖ι (f i)‖ * ρ ^ (i : ℕ) ≤ ‖∑ i, ι (f i) * y ^ (i : ℕ)‖ := by
  classical
  have ht : ∀ i : Fin c, ‖ι (f i) * y ^ (i : ℕ)‖ = ‖ι (f i)‖ * ρ ^ (i : ℕ) := fun i => by
    rw [norm_mul, norm_pow, hy]
  by_cases hf : f = 0
  · rw [hf]; simp
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin c => ‖ι (f i)‖ * ρ ^ (i : ℕ))
    ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  obtain ⟨i1, hi1⟩ := Function.ne_iff.1 hf
  have hιinj : Function.Injective ι := (ι : L →+* D).injective
  have hne0 : ∀ l : L, l ≠ 0 → 0 < ‖ι l‖ := fun l hl =>
    norm_pos_iff.2 (fun e => hl (hιinj (by rw [e, map_zero])))
  have hM : 0 < ‖ι (f i0)‖ * ρ ^ (i0 : ℕ) :=
    (mul_pos (hne0 _ hi1) (pow_pos hρ0 _)).trans_le (hmax i1 (Finset.mem_univ _))
  have hfi0 : f i0 ≠ 0 := fun e => by rw [e, map_zero, norm_zero, zero_mul] at hM; exact lt_irrefl _ hM
  have hlt : ∀ i, i ≠ i0 → ‖ι (f i)‖ * ρ ^ (i : ℕ) < ‖ι (f i0)‖ * ρ ^ (i0 : ℕ) := fun i hne => by
    by_cases hfi : f i = 0
    · rw [hfi, map_zero, norm_zero, zero_mul]; exact hM
    refine (hmax i (Finset.mem_univ _)).lt_of_ne fun e => hne (Fin.ext ?_)
    obtain ⟨m, hm⟩ := hdisc _ hfi
    obtain ⟨m0, hm0⟩ := hdisc _ hfi0
    rw [hm, hm0] at e
    exact lead_unique hρ0 hρ1 i.2 i0.2 e
  have hsum : ‖∑ i, ι (f i) * y ^ (i : ℕ)‖ = ‖ι (f i0)‖ * ρ ^ (i0 : ℕ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← ht]
    refine IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ?_ |>.trans (max_eq_left ?_)
    all_goals
      have := norm_sum_lt_of_forall_lt₂ (Finset.univ.erase i0) (fun i => ι (f i) * y ^ (i : ℕ)) _ hM
        (fun i hi => (ht i).trans_lt (hlt i (Finset.ne_of_mem_erase hi)))
      rw [ht]
    · exact this.ne'
    · exact this.le
  rw [hsum]; exact hmax i (Finset.mem_univ _)

theorem split (f : Fin c → L) (j : ℕ) (hx : ‖∑ i, ι (f i) * y ^ (i : ℕ)‖ ≤ ρ ^ j) :
    ‖ι (f ⟨j % c, Nat.mod_lt _ h0⟩) * y ^ (j % c)‖ ≤ ρ ^ j ∧
    ‖∑ i, ι (f i) * y ^ (i : ℕ) - ι (f ⟨j % c, Nat.mod_lt _ h0⟩) * y ^ (j % c)‖ ≤ ρ ^ (j + 1) := by
  classical
  set i₀ : Fin c := ⟨j % c, Nat.mod_lt _ h0⟩
  have ht : ∀ i : Fin c, ‖ι (f i) * y ^ (i : ℕ)‖ = ‖ι (f i)‖ * ρ ^ (i : ℕ) := fun i => by
    rw [norm_mul, norm_pow, hy]
  refine ⟨(ht i₀).trans_le ((coeff_le h0 hρ0 hρ1 hy hdisc f i₀).trans hx), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
  refine norm_sum_le_of_forall_le₃ _ _ _ (pow_pos hρ0 _).le fun i hi => ?_
  have hne := Finset.ne_of_mem_erase hi
  rw [ht]
  by_cases hfi : f i = 0
  · rw [hfi, map_zero, norm_zero, zero_mul]; exact (pow_pos hρ0 _).le
  obtain ⟨m, hm⟩ := hdisc _ hfi
  have hle := (coeff_le h0 hρ0 hρ1 hy hdisc f i).trans hx
  rw [hm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hρ0.ne'] at hle ⊢
  rw [zpow_le_zpow_iff_right_of_lt_one₀ hρ0 hρ1] at hle ⊢
  rcases (show (j : ℤ) ≤ c * m + i from hle).lt_or_eq with hl | he
  · push_cast; omega
  · exfalso; apply hne; apply Fin.ext
    have h1 : ((j : ℤ)) % c = i := by
      rw [he, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)]
    have h2 : ((j % c : ℕ) : ℤ) = (j : ℤ) % c := by push_cast; rfl
    simp only [i₀]; omega

end BaseChangeAndInduction.LocalFieldAuxiliary
end
