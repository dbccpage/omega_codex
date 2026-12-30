import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
              open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.MonogenicOrderConductor₂

theorem trace_int_of_dvd (x : Pt) {m : ℕ} (hm : x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k)) {q : x.k}
    (h1 : ∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k q ≤ 1)
    (h2 : x.v.valuation x.k q ≤ WithZero.exp (m : ℤ)) : ∃ n : ℤ, Algebra.trace ℚ x.k q = n := by
  have o0 : (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) ≠ 0 := one_ne_zero
  have hq : q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) := by
    have e := coeIdeal_differentIdeal ℤ ℚ x.k (𝓞 x.k)
    rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k)), ← e,
      FractionalIdeal.mem_inv_iff (by rw [e]; exact inv_ne_zero (FractionalIdeal.dual_ne_zero _ _ o0))]
    intro d hd
    obtain ⟨d, hd', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hd
    have dm : d ∈ x.v.asIdeal ^ m := Ideal.dvd_iff_le.1 hm hd'
    have dv : x.v.intValuation d ≤ WithZero.exp (-(m : ℤ)) := by
      have := (x.v.intValuation_le_pow_iff_mem d m).2 dm
      simpa using this
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one x.k (q * algebraMap _ _ d) fun w => by
      rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
      by_cases e : w = x.v
      · subst e
        calc x.v.valuation x.k q * x.v.intValuation d ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) :=
              mul_le_mul' h2 dv
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · exact mul_le_one' (h1 w e) (w.intValuation_le_one d)
    exact (FractionalIdeal.mem_one_iff _).2 ⟨a, ha⟩
  rw [FractionalIdeal.mem_dual o0] at hq
  obtain ⟨n, hn⟩ := hq 1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨1, map_one _⟩)
  exact ⟨n, by rw [Algebra.traceForm_apply, mul_one] at hn; rw [← hn]; simp⟩

theorem le_nPsi_of_pow_dvd_differentIdeal₃ (x : Pt) {m : ℕ} (hm : x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k)) :
    (m : ℤ) ≤ nPsi x (psi x) := by
  refine (F.trivial_iff_le_conductor x (F.psi_good x) m).1 fun y hy => ?_
  obtain ⟨q, hq⟩ := F.exists_ap (v := x.v) y
  rw [(F.psi_std x).eq hq]
  refine F.eT_eq_one.2 (trace_int_of_dvd x hm hq.2 ?_)
  rw [← F.val_alg]
  have e : algebraMap x.k (F.FinitePlaceCompletion x.v) q = y - (y - algebraMap x.k (F.FinitePlaceCompletion x.v) q) := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le hy (hq.1.trans ?_))
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact Int.natCast_nonneg m

theorem dvd_iff (x : Pt) (m : ℕ) :
    x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k) ↔ (m : ℤ) ≤ nPsi x (psi x) := by
  refine ⟨le_nPsi_of_pow_dvd_differentIdeal₃ x, fun h => (pow_dvd_pow _ ?_).trans (CyclicBaseChange.L.TraceIntegralityDifferent.dvd_diff x)⟩
  have := CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x
  unfold CyclicBaseChange.L.cψ; omega


section mono
variable {T L : Type} [Field T] [Field L] [NumberField T] [NumberField L] [Algebra T L]
variable (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal]

theorem val_map (c : T) :
    𝔓.valuation L (algebraMap T L c) = 𝔮.valuation T c ^ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal :=
  (HeightOneSpectrum.valuation_liesOver L 𝔮 𝔓 c).symm

theorem val_term {π : L} (hπ : 𝔓.valuation L π = WithZero.exp (-1)) {c : T} (hc : c ≠ 0) (m : ℕ) :
    𝔓.valuation L (algebraMap T L c * π ^ m) = WithZero.exp
      ((𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal : ℤ) * WithZero.log (𝔮.valuation T c) - m) := by
  have h0 : 𝔮.valuation T c ≠ 0 := by simpa using hc
  obtain ⟨k, hk⟩ : ∃ k, 𝔮.valuation T c = WithZero.exp k := ⟨_, (WithZero.exp_log h0).symm⟩
  rw [hk, WithZero.log_exp, map_mul, map_pow, hπ, val_map 𝔓 𝔮, hk, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  congr 1; simp; ring

theorem coeff_le (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) {π : L}
    (hπ : 𝔓.valuation L π = WithZero.exp (-1)) (pb : PowerBasis T L) (hg : pb.gen = π) {b : L}
    (hb : 𝔓.valuation L b ≤ 1) (i : Fin pb.dim) : 𝔮.valuation T (pb.basis.repr b i) ≤ 1 := by
  classical
  set e := 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal with he
  have hd : pb.dim ≤ e := pb.finrank ▸ hn
  set c := fun i => pb.basis.repr b i
  set t : Fin pb.dim → L := fun i => algebraMap T L (c i) * π ^ (i : ℕ) with ht
  have hsum : ∑ i, t i = b := by
    conv_rhs => rw [← pb.basis.sum_repr b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb.basis_eq_pow, hg, Algebra.smul_def]
  by_contra H
  push Not at H
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => 𝔓.valuation L (t i)) ⟨i, Finset.mem_univ i⟩
  have ci : c i ≠ 0 := fun e0 => by simp [c, e0] at H
  have ki : 0 < WithZero.log (𝔮.valuation T (c i)) := by
    have h0 : 𝔮.valuation T (c i) ≠ 0 := by simpa using ci
    have := WithZero.exp_log h0
    rw [← this, ← WithZero.exp_zero, WithZero.exp_lt_exp] at H
    exact H
  have big : 1 < 𝔓.valuation L (t j) := by
    refine lt_of_lt_of_le ?_ (hj i (Finset.mem_univ i))
    rw [ht, val_term 𝔓 𝔮 hπ ci, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := i.2
    nlinarith
  have cj : c j ≠ 0 := fun e0 => by simp [t, c, e0] at big
  have lt : ∀ i', i' ≠ j → 𝔓.valuation L (t i') < 𝔓.valuation L (t j) := fun i' hi' => by
    by_cases c0 : c i' = 0
    · simp only [t, c0, map_zero, zero_mul]; exact lt_of_le_of_lt zero_le (lt_trans zero_lt_one big)
    refine lt_of_le_of_ne (hj i' (Finset.mem_univ _)) fun eq => hi' ?_
    rw [ht, val_term 𝔓 𝔮 hπ c0, val_term 𝔓 𝔮 hπ cj, WithZero.exp_inj] at eq
    have dv : (e : ℤ) ∣ ((i' : ℕ) : ℤ) - (j : ℕ) :=
      ⟨WithZero.log (𝔮.valuation T (c i')) - WithZero.log (𝔮.valuation T (c j)), by linarith⟩
    have := Int.eq_zero_of_abs_lt_dvd dv (by
      rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have vb : 𝔓.valuation L b = 𝔓.valuation L (t j) := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    refine Valuation.map_add_eq_of_lt_left _ ?_
    exact Valuation.map_sum_lt _ (ne_of_gt (lt_trans zero_lt_one big)) fun i' hi' =>
      lt i' (Finset.ne_of_mem_erase hi')
  exact absurd (vb ▸ hb) (not_le.2 big)


theorem mul_mem_adjoin (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hx : Algebra.adjoin T {(π : L)} = ⊤) (b : 𝓞 L) :
    ∃ s ∈ 𝔮.asIdeal.primeCompl, algebraMap (𝓞 T) (𝓞 L) s * b ∈ Algebra.adjoin (𝓞 T) {π} := by
  classical
  have hKx : IsIntegral T (π : L) := Algebra.IsIntegral.isIntegral _
  let pb := (Algebra.adjoin.powerBasis' hKx).map ((Subalgebra.equivOfEq _ _ hx).trans Subalgebra.topEquiv)
  have pbgen : pb.gen = (π : L) := by simp [pb]
  set c := fun i => pb.basis.repr (algebraMap (𝓞 L) L b) i
  have hc : ∀ i, 𝔮.valuation T (c i) ≤ 1 := fun i =>
    coeff_le 𝔓 𝔮 hn hπ pb pbgen (𝔓.valuation_le_one b) i
  choose n d hnd using fun i => HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer 𝔮 _ (hc i)
  refine ⟨((∏ i, d i : 𝔮.asIdeal.primeCompl) : 𝓞 T), (∏ i, d i).2, ?_⟩
  have hT : ∀ i, algebraMap (𝓞 T) T ((∏ j, d j : 𝔮.asIdeal.primeCompl) : 𝓞 T) * c i =
      algebraMap (𝓞 T) T ((∏ j ∈ Finset.univ.erase i, (d j : 𝓞 T)) * n i) := fun i => by
    rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, ← hnd i]
    ring
  have hb : algebraMap (𝓞 L) L b = ∑ i, algebraMap T L (c i) * (π : L) ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr (algebraMap (𝓞 L) L b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb.basis_eq_pow, pbgen, Algebra.smul_def]
  have key : algebraMap (𝓞 T) (𝓞 L) ((∏ i, d i : 𝔮.asIdeal.primeCompl) : 𝓞 T) * b =
      ∑ i, algebraMap (𝓞 T) (𝓞 L) ((∏ j ∈ Finset.univ.erase i, (d j : 𝓞 T)) * n i) * π ^ (i : ℕ) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_mul, map_sum, map_pow]
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← IsScalarTower.algebraMap_apply (𝓞 T) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 T) T L]
    rw [← mul_assoc, ← map_mul, hT i, map_mul, map_mul]
  rw [key]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ ?_
  · exact Subalgebra.algebraMap_mem _ _
  · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton π)) _

theorem conductor_not_le (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hx : Algebra.adjoin T {(π : L)} = ⊤) :
    ¬ conductor (𝓞 T) π ≤ 𝔓.asIdeal := by
  classical
  let β := RingOfIntegers.basis L
  choose s hs hm using fun j => mul_mem_adjoin 𝔓 𝔮 hn π hπ hx (β j)
  let S : 𝔮.asIdeal.primeCompl := ∏ j, ⟨s j, hs j⟩
  have hS : ∀ j, algebraMap (𝓞 T) (𝓞 L) (S : 𝓞 T) * β j ∈ Algebra.adjoin (𝓞 T) {π} := fun j => by
    have : (S : 𝓞 T) = (∏ k ∈ Finset.univ.erase j, s k) * s j := by
      rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rw [this, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hm j)
  intro h
  have mem : algebraMap (𝓞 T) (𝓞 L) (S : 𝓞 T) ∈ conductor (𝓞 T) π := by
    rw [mem_conductor_iff]
    intro b
    rw [← β.sum_repr b, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.zsmul_mem _ (hS j) _
  have := h mem
  rw [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def 𝔓.asIdeal 𝔮.asIdeal] at this
  exact S.2 this

end mono
end WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.MonogenicOrderConductor₂
end
end
section
open scoped NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.InertiaFieldAtPrime

def inField (K L : Fld) (P : Ideal Zb) : Fld := L ⊓ IntermediateField.fixedField (LocalInertiaGroup K P)

variable {K L : Fld} {P : Ideal Zb}

theorem mem_inField {a : Qb} : a ∈ inField K L P ↔ a ∈ L ∧ ∀ g ∈ LocalInertiaGroup K P, g a = a := by
  rw [inField, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff]

theorem inField_le : inField K L P ≤ L := inf_le_left

theorem le_inField (h : K ≤ L) : K ≤ inField K L P := fun a ha =>
  mem_inField.2 ⟨h ha, fun g hg => mem_Gal.1 (Subgroup.mem_inf.1 hg).2 a ha⟩

theorem inertia_le_gal_inertiaField₂ : LocalInertiaGroup K P ≤ Gal (inField K L P) := fun g hg =>
  mem_Gal.2 fun a ha => (mem_inField.1 ha).2 g hg

theorem inertia_inertiaField (h : K ≤ L) : LocalInertiaGroup (inField K L P) P = LocalInertiaGroup K P :=
  le_antisymm (inf_le_inf_left _ (Gal_anti (le_inField h)))
    fun g hg => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, inertia_le_gal_inertiaField₂ hg⟩

theorem galOver_inField (h : GalOver K L) : GalOver (inField K L P) L :=
  ⟨inField_le, fun g hg n hn => h.2 g (Gal_anti (le_inField h.1) hg) n hn⟩

instance fd_inField [FiniteDimensional ℚ L] : FiniteDimensional ℚ (inField K L P) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion inField_le).toLinearMap
    fun _ _ e => (IntermediateField.inclusion inField_le).injective e

instance nf_inField [FiniteDimensional ℚ L] : NumberField (inField K L P) := NumberField.mk

theorem rho_ex [NumberField L] (h : GalOver K L) :
    letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    IsGalois (inField K L P) L ∧ ∃ ρ : LocalInertiaGroup K P →* (L ≃ₐ[inField K L P] L), Function.Surjective ρ ∧
      (∀ g (a : L), (ρ g a : Qb) = (g : G) a) ∧ ∀ g, ρ g = 1 ↔ (g : G) ∈ Gal L := by
  letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
  obtain ⟨hG, r, -, rv, rk⟩ := ClassFieldsTheory.I.gal_res (galOver_inField (P := P) h)
  have : FiniteDimensional (inField K L P) L := Module.Finite.of_restrictScalars_finite ℚ _ L
  let ρ : LocalInertiaGroup K P →* (L ≃ₐ[inField K L P] L) := r.comp (Subgroup.inclusion inertia_le_gal_inertiaField₂)
  refine ⟨hG, ρ, fun σ => ?_, fun g a => rv _ a, fun g => rk _⟩
  let H₀ := ρ.range
  have hb : IntermediateField.fixedField H₀ = ⊥ := by
    refine eq_bot_iff.2 fun y hy => ?_
    rw [IntermediateField.mem_fixedField_iff] at hy
    have m : (y : Qb) ∈ inField K L P := mem_inField.2 ⟨y.2, fun g hg => by
      have := hy (ρ ⟨g, hg⟩) ⟨_, rfl⟩
      have e : ((ρ ⟨g, hg⟩ y : L) : Qb) = g y := rv ⟨g, inertia_le_gal_inertiaField₂ hg⟩ y
      rw [this] at e; exact e.symm⟩
    exact IntermediateField.mem_bot.2 ⟨⟨y, m⟩, rfl⟩
  have : H₀ = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H₀, hb, IntermediateField.fixingSubgroup_bot]
  obtain ⟨g, hg⟩ := (this ▸ Subgroup.mem_top σ : σ ∈ H₀)
  exact ⟨g, hg⟩

theorem finrank_inField [NumberField L] (h : GalOver K L) :
    letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    Module.finrank (inField K L P) L = (Gal L).relIndex (LocalInertiaGroup K P) := by
  letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
  obtain ⟨hG, ρ, rs, -, rk⟩ := rho_ex (P := P) h
  have : FiniteDimensional (inField K L P) L := Module.Finite.of_restrictScalars_finite ℚ _ L
  rw [← IsGalois.card_aut_eq_finrank, Subgroup.relIndex]
  have hk : ρ.ker = (Gal L).subgroupOf (LocalInertiaGroup K P) := Subgroup.ext fun g => rk g
  rw [← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 rs, Subgroup.card_top]

theorem ram_inField [NumberField K] [NumberField L] [P.IsMaximal] (h : GalOver K L) :
    (letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P));
      (P.under (𝓞 L)).ramificationIdx (𝓞 (inField K L P)) = (Gal L).relIndex (LocalInertiaGroup K P)) ∧
    (letI := ClassFieldsTheory.I.alg (le_inField (K := K) (L := L) (P := P) h.1);
      (P.under (𝓞 (inField K L P))).ramificationIdx (𝓞 K) = 1) := by
  constructor
  · letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    have : IsScalarTower (inField K L P) L Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsGalois (inField K L P) L := (rho_ex (P := P) h).1
    have := (cards (inField K L P) L P).1
    rw [this, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, ← LocalInertiaGroup, inertia_inertiaField h.1]
  · letI := ClassFieldsTheory.I.alg (le_inField (K := K) (L := L) (P := P) h.1)
    have : IsScalarTower K (inField K L P) Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [(dict K (inField K L P) P).1, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact inertia_le_gal_inertiaField₂

end WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.InertiaFieldAtPrime
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.DifferentExponentTower₂
section galois
variable {T L : Type} [Field T] [Field L] [NumberField T] [NumberField L] [Algebra T L] [IsGalois T L]

theorem adjoin_top {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) : Algebra.adjoin T {π} = ⊤ := by
  have h1 : (IntermediateField.adjoin T {π}).fixingSubgroup = ⊥ := eq_bot_iff.2 fun σ hσ =>
    hfix σ (hσ ⟨π, IntermediateField.mem_adjoin_simple_self T π⟩)
  have h2 : IntermediateField.adjoin T {π} = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin T {π}), h1,
      IntermediateField.fixedField_bot]
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic π), h2,
    IntermediateField.top_toSubalgebra]

theorem map_minpoly {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) :
    (minpoly T π).map (algebraMap T L) = ∏ σ : L ≃ₐ[T] L, (X - C (σ π)) := by
  classical
  have hinj : Function.Injective fun σ : L ≃ₐ[T] L => σ π := fun σ τ e => by
    have := hfix (τ⁻¹ * σ) (by
      simp only at e
      rw [AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    exact (inv_mul_eq_one.1 this).symm
  have hg : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))).Monic := monic_prod_of_monic _ _ fun σ _ => monic_X_sub_C _
  have hdeg : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))).natDegree = Module.finrank T L := by
    rw [natDegree_prod_of_monic _ _ fun σ _ => monic_X_sub_C _]
    simp [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hdvd : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))) ∣ (minpoly T π).map (algebraMap T L) := by
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj).set_pairwise _) fun σ _ => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply (σ : L →ₐ[T] L) π (minpoly T π)
    rw [minpoly.aeval, map_zero] at this
    exact this
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg ((minpoly.monic
    (Algebra.IsIntegral.isIntegral π)).map _) hdvd ?_
  rw [hdeg, natDegree_map]
  exact minpoly.natDegree_le π

theorem deriv_eval {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) :
    aeval π (derivative (minpoly T π)) = ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), (π - σ π) := by
  classical
  rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, map_minpoly hfix, derivative_prod_finset, eval_finsetSum,
    Finset.sum_eq_single (1 : L ≃ₐ[T] L)]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := 1) (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩)
      (by simp), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal]

theorem emult_diff (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hfix : ∀ σ : L ≃ₐ[T] L, σ (π : L) = π → σ = 1) :
    emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) =
      ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), emultiplicity 𝔓.asIdeal (Ideal.span {σ • π - π}) := by
  classical
  have hx : Algebra.adjoin T {algebraMap (𝓞 L) L π} = ⊤ := adjoin_top hfix
  have hc := conductor_mul_differentIdeal (𝓞 T) T L π hx
  have hP : Prime 𝔓.asIdeal := 𝔓.prime
  have e1 : emultiplicity 𝔓.asIdeal (conductor (𝓞 T) π * differentIdeal (𝓞 T) (𝓞 L)) =
      emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) := by
    rw [emultiplicity_mul hP, emultiplicity_eq_zero.2 fun d =>
      MonogenicOrderConductor₂.conductor_not_le 𝔓 𝔮 hn π hπ hx (Ideal.le_of_dvd d), zero_add]
  have hAx : IsIntegral (𝓞 T) π := IsIntegralClosure.isIntegral (𝓞 T) L π
  have key : aeval π (derivative (minpoly (𝓞 T) π)) = ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), (π - σ • π) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap T, ← derivative_map,
      ← minpoly.isIntegrallyClosed_eq_field_fractions T L hAx, deriv_eval hfix, map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_sub, algebraMap.smul']
    rfl
  rw [← e1, hc, key, ← Ideal.prod_span_singleton, Finset.emultiplicity_prod hP]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← neg_sub, Ideal.span_singleton_neg]
end galois

section tower
variable {K T L : Type} [Field K] [Field T] [Field L] [NumberField K] [NumberField T] [NumberField L]
  [Algebra K T] [Algebra T L] [Algebra K L] [IsScalarTower K T L]

theorem emult_tower (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal] :
    emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 K) (𝓞 L)) = emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) +
      𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal * emultiplicity 𝔮.asIdeal (differentIdeal (𝓞 K) (𝓞 T)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (A := 𝓞 K) (B := 𝓞 T) (C := 𝓞 L),
    emultiplicity_mul 𝔓.prime, Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul differentIdeal_ne_bot 𝔮.irreducible
      𝔓.irreducible 𝔓.ne_bot]

theorem emult_tower_int (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal] :
    emultiplicity 𝔓.asIdeal (differentIdeal ℤ (𝓞 L)) = emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) +
      𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal * emultiplicity 𝔮.asIdeal (differentIdeal ℤ (𝓞 T)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (A := ℤ) (B := 𝓞 T) (C := 𝓞 L),
    emultiplicity_mul 𝔓.prime, Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul differentIdeal_ne_bot 𝔮.irreducible
      𝔓.irreducible 𝔓.ne_bot]

theorem emult_unram (𝔮 : HeightOneSpectrum (𝓞 T)) (h : 𝔮.asIdeal.ramificationIdx (𝓞 K) = 1) :
    emultiplicity 𝔮.asIdeal (differentIdeal (𝓞 K) (𝓞 T)) = 0 :=
  emultiplicity_eq_zero.2 (not_dvd_differentIdeal_iff.2 (Ideal.ramificationIdx_eq_one_iff.1 h))

end tower
end WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.DifferentExponentTower₂
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.HilbertDifferentFormula
open InertiaFieldAtPrime

theorem emultiplicity_differentIdeal_eq_nPsi₃ (x : Pt) :
    emultiplicity x.v.asIdeal (differentIdeal ℤ (𝓞 x.k)) = ((nPsi x (psi x)).toNat : ℕ∞) := by
  have h0 := CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x
  rw [emultiplicity_eq_coe]
  refine ⟨(MonogenicOrderConductor₂.dvd_iff x _).2 (by omega), fun d => ?_⟩
  have := (MonogenicOrderConductor₂.dvd_iff x _).1 d
  omega

theorem iOf_one {N : Fld} {P : Ideal Zb} {g : G} (hg : g ∈ Gal N) : iOf N P g = 0 := by
  have : {i : ℕ | InRam N P i g} = Set.univ := Set.eq_univ_of_forall fun i z =>
    ⟨0, zero_mem _, by simp [mem_Gal.1 hg _ (z : N).2]⟩
  rw [iOf, this, Nat.card_univ, Nat.card_eq_zero_of_infinite]

theorem iOf_eq (hR : RamificationGroupProperties₂) {x : Pt} {N : Fld} [NumberField N] (hN : Lev x N) {π : 𝓞 N} (h1 : π ∈ x.P.under (𝓞 N))
    (h2 : π ∉ (x.P.under (𝓞 N)) ^ 2) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) {δ : 𝓞 N}
    (hδ : ((δ : N) : Qb) = g ((π : N) : Qb) - ((π : N) : Qb)) (h0 : δ ≠ 0) (hP : Prime (x.P.under (𝓞 N))) :
    (iOf N x.P g : ℕ∞) = emultiplicity (x.P.under (𝓞 N)) (Ideal.span {δ}) := by
  have key : ∀ i, InRam N x.P i g ↔ δ ∈ (x.P.under (𝓞 N)) ^ (i + 1) := fun i => by
    rw [hR.unif x N i π hN h1 h2 g hg]
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨δ, h, hδ⟩⟩
    have : y = δ := RingOfIntegers.ext (Subtype.ext (e.trans hδ.symm))
    exact this ▸ hy
  have hsp : Ideal.span {δ} ≠ ⊥ := by simpa using h0
  have hfin := FiniteMultiplicity.of_prime_left hP hsp
  rw [hfin.emultiplicity_eq_multiplicity]
  suffices e : iOf N x.P g = multiplicity (x.P.under (𝓞 N)) (Ideal.span {δ}) by rw [e]
  have hset : {i : ℕ | InRam N x.P i g} = {i | i < multiplicity (x.P.under (𝓞 N)) (Ideal.span {δ})} := by
    ext i
    simp only [Set.mem_ofPred_eq, key]
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
      hfin.emultiplicity_eq_multiplicity, Nat.cast_le]
    omega
  rw [iOf, hset]
  exact (Nat.card_congr Fin.equivSubtype.symm).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin _))


theorem sum_reindex {Q A : Type} [Fintype A] (E : Q ≃ A) (f : Q → ℕ) : (∑ᶠ q, f q) = ∑ a, f (E.symm a) := by
  rw [← finsum_comp_equiv E.symm, finsum_eq_sum_of_fintype]

theorem main (hR : RamificationGroupProperties₂) (x z : Pt) (hle : x.IsLocalExtension z) (hg : GalOver x.k z.k) :
    nPsi z (psi z) = Nat.card (InertiaQuotient x z.k) * nPsi x (psi x) + dSum x z.k := by
  haveI := x.max
  have hN : Lev x z.k := ⟨z.fd, hg⟩
  have hov : x.P.under (𝓞 z.k) = z.v.asIdeal := by rw [hle.2]; exact z.ov
  letI iKL : Algebra x.k z.k := ClassFieldsTheory.I.alg hg.1
  letI iTL : Algebra (inField x.k z.k x.P) z.k := ClassFieldsTheory.I.alg inField_le
  letI iKT : Algebra x.k (inField x.k z.k x.P) := ClassFieldsTheory.I.alg (le_inField hg.1)
  haveI : IsScalarTower x.k (inField x.k z.k x.P) z.k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower x.k z.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (inField x.k z.k x.P) z.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower x.k (inField x.k z.k x.P) Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hGal, ρ, rs, rv, rk⟩ := rho_ex (P := x.P) hg
  have qmax : (x.P.under (𝓞 (inField x.k z.k x.P))).IsMaximal := Ideal.IsMaximal.under _ _
  let 𝔮 : HeightOneSpectrum (𝓞 (inField x.k z.k x.P)) := ⟨x.P.under _, qmax.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField qmax (RingOfIntegers.not_isField _)⟩
  haveI : z.v.asIdeal.LiesOver 𝔮.asIdeal := ⟨by rw [← hov]; exact (Ideal.under_under _).symm⟩
  haveI : 𝔮.asIdeal.LiesOver x.v.asIdeal := ⟨by rw [← x.ov]; exact (Ideal.under_under _).symm⟩
  haveI : z.v.asIdeal.LiesOver x.v.asIdeal := ⟨by rw [← hov, ← x.ov]; exact (Ideal.under_under _).symm⟩
  obtain ⟨π, hπ⟩ := z.v.intValuation_exists_uniformizer
  have hπv : z.v.valuation z.k (π : z.k) = WithZero.exp (-1) := by
    rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have h1 : π ∈ x.P.under (𝓞 z.k) := by
    rw [hov]
    simpa using (z.v.intValuation_le_pow_iff_mem π 1).1 (by rw [hπ]; simp)
  have h2 : π ∉ (x.P.under (𝓞 z.k)) ^ 2 := by
    rw [hov]
    intro m
    have := (z.v.intValuation_le_pow_iff_mem π 2).2 m
    rw [hπ, WithZero.exp_le_exp] at this
    omega
  have fixI : ∀ g : LocalInertiaGroup x.k x.P, (g : G) ((π : z.k) : Qb) = ((π : z.k) : Qb) → (g : G) ∈ Gal z.k := fun g hgp => by
    obtain ⟨b, hb⟩ := hR.fin x z.k hN
    exact hb g g.2 ((hR.unif x z.k b π hN h1 h2 g g.2).2 ⟨0, zero_mem _, by simp [hgp]⟩)
  have hfix : ∀ σ : z.k ≃ₐ[inField x.k z.k x.P] z.k, σ (π : z.k) = π → σ = 1 := fun σ hσ => by
    obtain ⟨g, rfl⟩ := rs σ
    refine (rk g).2 (fixI g ?_)
    rw [← rv g (π : z.k), hσ]
  have hn : Module.finrank (inField x.k z.k x.P) z.k ≤ 𝔮.asIdeal.ramificationIdx' z.v.asIdeal := by
    rw [finrank_inField hg, Ideal.ramificationIdx'_eq_ramificationIdx _ _ 𝔮.ne_bot, ← hov, (ram_inField hg).1]
  have A1 := DifferentExponentTower₂.emult_tower_int z.v x.v
  have A2 := DifferentExponentTower₂.emult_tower (K := x.k) z.v 𝔮
  have A3 := DifferentExponentTower₂.emult_unram (K := x.k) 𝔮 (ram_inField hg).2
  have A4 := DifferentExponentTower₂.emult_diff z.v 𝔮 hn π hπv hfix
  have A6 : x.v.asIdeal.ramificationIdx' z.v.asIdeal = Nat.card (InertiaQuotient x z.k) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ x.v.ne_bot, ← hov, WeilDeligneTheory.ram_eq x.k z.k x.P, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    rfl
  have hk : ρ.ker = (Gal z.k).subgroupOf (LocalInertiaGroup x.k x.P) := Subgroup.ext fun g => rk g
  haveI : ((Gal z.k).subgroupOf (LocalInertiaGroup x.k x.P)).Normal := hk ▸ ρ.normal_ker
  let E : InertiaQuotient x z.k ≃* (z.k ≃ₐ[inField x.k z.k x.P] z.k) :=
    (QuotientGroup.quotientMulEquivOfEq hk.symm).trans (QuotientGroup.quotientKerEquivOfSurjective ρ rs)
  have hE : ∀ q, E q = ρ q.out := fun q => by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hP : Prime (x.P.under (𝓞 z.k)) := hov ▸ z.v.prime
  have A5 : (dSum x z.k : ℕ∞) =
      emultiplicity z.v.asIdeal (differentIdeal (𝓞 (inField x.k z.k x.P)) (𝓞 z.k)) := by
    rw [A4, dSum, sum_reindex E.toEquiv (fun q : InertiaQuotient x z.k => iOf z.k x.P q.out), Nat.cast_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    have e1 : iOf z.k x.P (E.toEquiv.symm 1).out = 0 :=
      iOf_one ((rk _).1 (by rw [← hE]; exact E.toEquiv.apply_symm_apply 1))
    rw [e1, Nat.cast_zero, zero_add]
    refine Finset.sum_congr (by congr) fun σ hσ => ?_
    have hgσ : ρ (E.toEquiv.symm σ).out = σ := by rw [← hE]; exact E.toEquiv.apply_symm_apply σ
    have c1 : ((σ • π : 𝓞 z.k) : z.k) = σ (π : z.k) := by
      rw [RingOfIntegers.coe_eq_algebraMap, algebraMap.smul']; rfl
    refine (iOf_eq hR hN h1 h2 (E.toEquiv.symm σ).out.2 (δ := σ • π - π) ?_ ?_ hP).trans (by rw [hov])
    · have : ((σ • π - π : 𝓞 z.k) : z.k) = σ (π : z.k) - (π : z.k) := by
        rw [← c1]; rfl
      have rv' := rv (E.toEquiv.symm σ).out (π : z.k)
      rw [hgσ] at rv'
      rw [this]
      push_cast
      rw [rv']
    · intro h0
      refine (Finset.mem_erase.1 hσ).1 (hfix σ ?_)
      rw [← c1, sub_eq_zero.1 h0]
  have key : ((nPsi z (psi z)).toNat : ℕ∞) = dSum x z.k + Nat.card (InertiaQuotient x z.k) * (nPsi x (psi x)).toNat := by
    rw [← emultiplicity_differentIdeal_eq_nPsi₃ z, A1, A2, A3, mul_zero, add_zero, ← A5, A6, emultiplicity_differentIdeal_eq_nPsi₃ x]
  have key' : (nPsi z (psi z)).toNat = dSum x z.k + Nat.card (InertiaQuotient x z.k) * (nPsi x (psi x)).toNat := by
    exact_mod_cast key
  rw [← Int.toNat_of_nonneg (CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x), ← Int.toNat_of_nonneg (CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg z), key']
  push_cast
  ring

end WeilDeligneDictionary.EpsilonArtinConductor.HilbertDifferentFormula₂.HilbertDifferentFormula
end
end
section
namespace WeilDeligneDictionary.EpsilonArtinConductor

theorem hilbOf : HilbOf := fun hR x z hle hg => HilbertDifferentFormula₂.HilbertDifferentFormula.main hR x z hle hg

end WeilDeligneDictionary.EpsilonArtinConductor
end
