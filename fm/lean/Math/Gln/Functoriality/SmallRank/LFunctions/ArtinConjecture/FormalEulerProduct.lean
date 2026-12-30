import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open Finset Filter Topology
noncomputable section
namespace ArtinSatoTate.FormalEulerProduct
variable {P : Type*}

def gw (w : P → ℂ) (e : P →₀ ℕ) : ℂ := e.prod fun p k => w p ^ k

theorem finsuppWeightProd_single_add (w : P → ℂ) (v : P) (k : ℕ) (e : P →₀ ℕ) :
    gw w (Finsupp.single v k + e) = w v ^ k * gw w e := by
  classical
  unfold gw
  rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp)]

def insertExponentEquiv [DecidableEq P] (S : Finset P) (v : P) (hv : v ∉ S) :
    ℕ × {e : P →₀ ℕ // e.support ⊆ S} ≃ {e : P →₀ ℕ // e.support ⊆ insert v S} where
  toFun x := ⟨Finsupp.single v x.1 + x.2.1, fun p hp => by
    rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
    · exact Finset.mem_insert.2 (Or.inl (by simpa using Finsupp.support_single_subset h))
    · exact Finset.mem_insert_of_mem (x.2.2 h)⟩
  invFun e := (e.1 v, ⟨e.1.erase v, fun p hp => by
    rw [Finsupp.support_erase, Finset.mem_erase] at hp
    exact (Finset.mem_insert.1 (e.2 hp.2)).resolve_left hp.1⟩)
  left_inv x := by
    obtain ⟨k, e, he⟩ := x
    have h0 : e v = 0 := Finsupp.notMem_support_iff.1 fun h => hv (he h)
    refine Prod.ext (by simp [h0]) (Subtype.ext ?_)
    ext p
    by_cases hp : p = v
    · subst hp; simp [h0]
    · simp [hp]
  right_inv e := Subtype.ext (Finsupp.single_add_erase v e.1)

theorem hasSum_S (w : P → ℂ) (hw : ∀ p, ‖w p‖ < 1) (hg : Summable fun e => ‖gw w e‖)
    (S : Finset P) :
    HasSum (fun e : {e : P →₀ ℕ // e.support ⊆ S} => gw w e.1) (∏ p ∈ S, (1 - w p)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let _ : Unique {e : P →₀ ℕ // e.support ⊆ (∅ : Finset P)} :=
      { default := ⟨0, by simp⟩
        uniq := fun e => Subtype.ext (Finsupp.support_eq_empty.1 (Finset.subset_empty.1 e.2)) }
    have h := hasSum_unique (fun e : {e : P →₀ ℕ // e.support ⊆ (∅ : Finset P)} => gw w e.1)
    have h1 : gw w (default : {e : P →₀ ℕ // e.support ⊆ (∅ : Finset P)}).1 = 1 := by
      show gw w 0 = 1
      simp [gw]
    rw [h1] at h
    simpa using h
  | insert v S hv ih =>
    rw [Finset.prod_insert hv]
    have hgeo := hasSum_geometric_of_norm_lt_one (hw v)
    have hb : Summable fun e : {e : P →₀ ℕ // e.support ⊆ S} => ‖gw w e.1‖ :=
      hg.comp_injective Subtype.val_injective
    have hn : Summable fun n : ℕ => ‖w v ^ n‖ := hgeo.summable.norm
    have hm : Summable fun x : ℕ × {e : P →₀ ℕ // e.support ⊆ S} => w v ^ x.1 * gw w x.2.1 :=
      summable_mul_of_summable_norm (f := fun n : ℕ => w v ^ n)
        (g := fun e : {e : P →₀ ℕ // e.support ⊆ S} => gw w e.1) hn hb
    have := hgeo.mul ih hm
    refine (insertExponentEquiv S v hv).hasSum_iff.1 (this.congr_fun ?_)
    rintro ⟨k, e⟩
    exact finsuppWeightProd_single_add w v k e.1

theorem euler (w : P → ℂ) (hw : ∀ p, ‖w p‖ < 1) (hg : Summable fun e => ‖gw w e‖) :
    HasProd (fun p => (1 - w p)⁻¹) (∑' e, gw w e) := by
  have key : ∀ S : Finset P, ∏ p ∈ S, (1 - w p)⁻¹ =
      ∑' e, ({e : P →₀ ℕ | e.support ⊆ S} : Set (P →₀ ℕ)).indicator (gw w) e := fun S =>
    (hasSum_S w hw hg S).tsum_eq.symm.trans (tsum_subtype {e : P →₀ ℕ | e.support ⊆ S} (gw w))
  have : Tendsto (fun S : Finset P =>
      ∑' e, ({e : P →₀ ℕ | e.support ⊆ S} : Set (P →₀ ℕ)).indicator (gw w) e) atTop
      (𝓝 (∑' e, gw w e)) := by
    refine tendsto_tsum_of_dominated_convergence hg (fun e => ?_)
      (Eventually.of_forall fun S e => norm_indicator_le_norm_self _ _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop e.support] with S hS
    exact (Set.indicator_of_mem (show e ∈ {e : P →₀ ℕ | e.support ⊆ S} from hS) _).symm
  have h2 : Tendsto (fun S : Finset P => ∏ p ∈ S, (1 - w p)⁻¹) atTop (𝓝 (∑' e, gw w e)) := by
    simpa only [key] using this
  simpa [HasProd] using h2

end ArtinSatoTate.FormalEulerProduct
end
end
section
open Finset Filter Topology NumberField IsDedekindDomain UniqueFactorizationMonoid
noncomputable section
namespace ArtinSatoTate.FormalEulerProduct
variable (K : Type) [Field K] [NumberField K]

def ph (e : Pl K →₀ ℕ) : Ideal (𝓞 K) := e.prod fun v k => v.asIdeal ^ k

omit [NumberField K] in
theorem primeIdealProd_single_add (v : Pl K) (k : ℕ) (e : Pl K →₀ ℕ) :
    ph K (Finsupp.single v k + e) = v.asIdeal ^ k * ph K e := by
  classical
  unfold ph
  rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp)]

open Classical in
theorem ph_ne_zero_and_count_normalizedFactors (e : Pl K →₀ ℕ) : ph K e ≠ 0 ∧
    ∀ v : Pl K, (normalizedFactors (ph K e)).count v.asIdeal = e v := by
  induction e using Finsupp.induction with
  | zero =>
    have h : ph K 0 = 1 := by simp [ph]
    exact ⟨by rw [h]; exact one_ne_zero, fun v => by rw [h, normalizedFactors_one]; simp⟩
  | single_add a b f _ _ ih =>
    have ha : a.asIdeal ^ b ≠ 0 := pow_ne_zero _ a.ne_bot
    refine ⟨by rw [primeIdealProd_single_add]; exact mul_ne_zero ha ih.1, fun v => ?_⟩
    rw [primeIdealProd_single_add, normalizedFactors_mul ha ih.1, normalizedFactors_pow,
      normalizedFactors_irreducible a.irreducible, normalize_eq, Multiset.count_add,
      Multiset.count_nsmul, ih.2, Multiset.count_singleton, Finsupp.add_apply]
    by_cases h : v = a
    · subst h; simp
    · have : v.asIdeal ≠ a.asIdeal := fun h' => h (HeightOneSpectrum.ext h')
      simp [this, Ne.symm h]

theorem primeIdealProd_injective : Function.Injective (ph K) := by
  classical
  intro a b h
  ext v
  rw [← (ph_ne_zero_and_count_normalizedFactors K a).2 v, ← (ph_ne_zero_and_count_normalizedFactors K b).2 v, h]

theorem exists_primeIdealProd_eq (I : Ideal (𝓞 K)) (hI : I ≠ 0) : ∃ e, ph K e = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx => exact ⟨0, by simp [ph, Ideal.isUnit_iff.1 hx]⟩
  | h₃ a p ha hp ih =>
    obtain ⟨e, he⟩ := ih ha
    refine ⟨Finsupp.single ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ 1 + e, ?_⟩
    rw [primeIdealProd_single_add, he]; simp

def hI (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

theorem hI_summable {s : ℂ} (hs : 1 < s.re) : Summable fun I => ‖hI K s I‖ := by
  refine (DirichletSeriesPositivity.ideal_summable K hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun I => ?_
  by_cases h : Ideal.absNorm I = 0
  · have h0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
    have h1 : -s.re ≠ 0 := by linarith
    simp [hI, h, h0, Complex.zero_cpow, Real.zero_rpow h1]
  · rw [hI, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
    simp

theorem zeta_eq {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s = ∑' I, hI K s I := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hsum := (hI_summable K hs).of_norm
  have hs2 : Summable fun c : (n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
      hI K s ((Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I) c) :=
    (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff.2 hsum
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).tsum_eq (hI K s),
    hs2.tsum_sigma, dedekindZeta, LSeries]
  refine tsum_congr fun n => ?_
  have : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      hI K s ((Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I) ⟨n, y⟩)
        = (n : ℂ) ^ (-s) := fun y => by simp [hI, y.2]
  rw [tsum_congr this, tsum_const, nsmul_eq_mul]
  by_cases h : n = 0
  · simp [h, h0, Complex.zero_cpow]
  · rw [LSeries.term_of_ne_zero h, Complex.cpow_neg, div_eq_mul_inv]

theorem idealTerm_primeIdealProd {s : ℂ} (h0 : s ≠ 0) (e : Pl K →₀ ℕ) :
    hI K s (ph K e) = gw (fun v => (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) e := by
  classical
  induction e using Finsupp.induction with
  | zero => simp [hI, ph, gw]
  | single_add a b f _ _ ih =>
    have hp : ∀ n k : ℕ, ((n ^ k : ℕ) : ℂ) ^ (-s) = ((n : ℂ) ^ (-s)) ^ k := fun n k =>
      map_pow (riemannZetaSummandHom h0) n k
    rw [finsuppWeightProd_single_add, ← ih, primeIdealProd_single_add, hI, hI, map_mul, map_pow, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, hp]

theorem eulerZ : ArtinSatoTate.EulerZ := by
  intro K _ _ s hs
  have h0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hw : ∀ v : Pl K, ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := fun v => by
    have h2 := DirichletSeriesPositivity.two_le_norm K v
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2) (by simp; linarith)
  have hg : Summable fun e => ‖gw (fun v : Pl K => (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) e‖ := by
    simpa only [Function.comp_def, idealTerm_primeIdealProd K h0] using (hI_summable K hs).comp_injective (primeIdealProd_injective K)
  have := euler _ hw hg
  rwa [show (∑' e, gw (fun v : Pl K => (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) e) = dedekindZeta K s from ?_] at this
  rw [zeta_eq K hs, tsum_congr fun e => (idealTerm_primeIdealProd K h0 e).symm]
  refine (primeIdealProd_injective K).tsum_eq fun I hI' => ?_
  refine exists_primeIdealProd_eq K I fun h => hI' ?_
  have : s ≠ 0 := h0
  simp [h, hI, h0, Complex.zero_cpow]

end ArtinSatoTate.FormalEulerProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate

theorem eulerZ : EulerZ := FormalEulerProduct.eulerZ

namespace FormalEulerProduct
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

omit [NumberField F] in
theorem rep_one (g : Gal(L/F)) : rep (1 : Gal(L/F) →* GL (Fin 1) ℂ) g = 1 := by
  simp [rep]

omit [NumberField F] in
theorem det_aux {W : Type} [AddCommGroup W] [Module ℂ W] (h : Module.finrank ℂ W = 1) (x : ℂ) :
    LinearMap.det ((1 : W →ₗ[ℂ] W) - x • 1) = 1 - x := by
  rw [show (1 : W →ₗ[ℂ] W) - x • 1 = (1 - x) • (1 : W →ₗ[ℂ] W) by rw [sub_smul, one_smul],
    LinearMap.det_smul, map_one, mul_one, h, pow_one]

theorem euler_one {v : Pl F} (Φ : FrobAt L v) (x : ℂ) :
    Φ.euler (1 : Gal(L/F) →* GL (Fin 1) ℂ) x = 1 - x := by
  unfold FrobAt.euler
  have hA : Representation.toInvariants
      ((rep (1 : Gal(L/F) →* GL (Fin 1) ℂ)).comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype)
      (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)) Φ.σ = 1 := by
    ext y
    simp [rep_one]
  have hW : Representation.invariants
      (((rep (1 : Gal(L/F) →* GL (Fin 1) ℂ)).comp
        (MulAction.stabilizer Gal(L/F) Φ.P).subtype).comp
        (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)).subtype) = ⊤ := by
    ext y
    simp [Representation.mem_invariants, rep_one]
  rw [hA]
  exact det_aux (by rw [hW, finrank_top]; simp) x

end FormalEulerProduct

theorem sanOne : TrivialArtinLIsZeta := by
  intro F L _ _ _ _ Φ s hs
  simpa only [FormalEulerProduct.euler_one] using eulerZ F s hs

end ArtinSatoTate
end
end
