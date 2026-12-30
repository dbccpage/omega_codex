import Gln.AnabelianGeometry.Foundations.RepresentationTheory.DeterminantCongruence.TopTermIdentity
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TwistingFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.UniversalTopTerm
open HE HR Matrix
open BrauerInductionTensorProduct LocalFrobenius EulerProducts₂ DivisorPushforward₃ TwistingFormula TopTermIdentity
variable {K : Type} [Field K] {p : ℕ} {H : Subgroup (GK K)} {S Z : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
theorem gam (E : LocalFrobeniusFacts p K) (h : IsOpenGaloisSubgroup₂ H) {c : ClosureValuationSubring K → ℤ} (hc : IsInvariantDivisorOff H S c) : ∃ γ : H, ∀ (R : Type) [CommRing R] d (W : MatrixValuedFunction (GK K) R d), IsMultiplicativeOn₄ H W → ∀ m : ℕ,
    dv p H W (fun s => m * c s) = (W γ).det ^ m := by
  have hm : ∀ o : PlaceOrbitQuotient H, fr p H o.out ^ (-c o.out) ∈ H := fun o => by
    by_cases e : c o.out = 0
    · simp [e]
    · exact H.zpow_mem (E H h _ (hc.2.2 _ e).1).1 _
  let x : PlaceOrbitQuotient H → H := fun o => ⟨_, hm o⟩
  refine ⟨(hc.2.1.toFinset.toList.map x).prod, fun R _ d W hW m => ?_⟩
  obtain ⟨φ, hφ⟩ := hom hW
  rw [← hφ, map_list_prod, List.map_map, Finset.prod_map_toList, Units.coe_prod, ← Finset.prod_pow, dv,
    finprod_eq_prod_of_mulSupport_subset (s := hc.2.1.toFinset)]
  · refine Finset.prod_congr rfl fun o _ => ?_
    rw [Function.comp_apply, ← Units.val_pow_eq_pow_val, ← map_pow, hφ, Subgroup.coe_pow, ← _root_.zpow_natCast, ← _root_.zpow_mul]
    congr 3; ring
  · intro o ho
    rw [Set.Finite.coe_toFinset]
    intro e; apply ho; simp [e, hW.1]
variable {O : Subalgebra ℤ_[l] (PadicAlgClosureIntegers₅ l)}
def GivesAllTopTerms (p : ℕ) (Z : ValuationSubringSet K) (χ : GK K → PadicAlgClosureIntegers₅ l) (U : OpenNormalSubgroup H) (n : ℤ) (h : H) (u : H →₀ O) : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra (PadicAlgClosureIntegers₅ l) R] d (M : MatrixValuedFunction (GK K) R d), IsMultiplicativeOn₄ H M → (∀ g ∈ U, M g.1 = 1) →
      HasLFunctionTopTerm p H Z (k1 (sc (up R χ) M)) (d * n) ((u.sum fun g c => algebraMap (PadicAlgClosureIntegers₅ l) R c • M g.1) * M h.1).det
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra (PadicAlgClosureIntegers₅ l) R] {d d' : ℕ} {M : MatrixValuedFunction (GK K) R d} {W : MatrixValuedFunction (GK K) R d'} {χ χ' : GK K → PadicAlgClosureIntegers₅ l}
  {U : OpenNormalSubgroup H} {n n' : ℤ} {h k γ : H} {u v : H →₀ O}
theorem top (a : GivesAllTopTerms p Z (χ * χ') U n k v) (hM : IsMultiplicativeOn₄ H M) (hW : IsMultiplicativeOn₄ H W) (h1 : ∀ g ∈ U, M g.1 = 1) (h2 : ∀ g ∈ U, W g.1 = 1) :
    HasLFunctionTopTerm p H Z (k2 (sc (up R χ) M) (sc (up R χ') W)) (d' * (d * n)) ((∑ g ∈ v.support, algebraMap O R (v g) • M g ⊗ₖ W g).det * (M k ⊗ₖ W k).det) := by
  let r := reindexAlgEquiv R R (finProdFinEquiv (m := d) (n := d'))
  have := a R _ (fun g => r (M g ⊗ₖ W g)) ⟨by simp [hM.1, hW.1], fun x hx y hy => by
    simp only [hM.2 x hx y hy, hW.2 x hx y hy, mul_kronecker_mul, map_mul]⟩ fun g hg => by simp [h1 g hg, h2 g hg]
  convert this using 1
  · funext g
    rw [k2, k1, ← reverse_charpoly, ← reverse_charpoly, ← charpoly_reindex finProdFinEquiv]
    congr 2; ext i j; simp [r, sc, up, -algebraMap_smul]; ring
  · push_cast; ring
  · rw [← det_mul, ← det_reindexAlgEquiv R (R := R) (finProdFinEquiv (m := d) (n := d')), map_mul, map_sum]
    simp only [map_smul]; rfl
theorem of_topTermTwistingFormula (L : EulerProductFacts p K R) (o : IsOpenGaloisSubgroup₂ H) (a : GivesAllTopTerms p Z χ U n h u) (b : GivesAllTopTerms p Z (χ * χ') U n' k v) (hU : ∀ g : H, g.1 ∈ InertiaOff₂ Z → g ∈ U)
    (r : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ)) (r' : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ')) (hM : IsMultiplicativeOn₄ H M) (hW : IsMultiplicativeOn₄ H W) (h1 : ∀ g ∈ U, M g.1 = 1) (h2 : ∀ g ∈ U, W g.1 = 1) {z : O} {c : ClosureValuationSubring K → ℤ}
    (e : dv p H (sc (up R χ') W) c = (algebraMap O R z • W γ).det ^ d) (f : TopTermTwistingFormula p H Z (sc (up R χ) M) (sc (up R χ') W) c) :
    (d' * (d * n') : ℤ) = d' * (d * n) ∧ Eqn u v h k γ z (fun g => M g) fun g => W g := by
  have z1 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → sc (up R χ) M g = 1 := fun g a b => by simp [sc, up, o1_one.1 (r.2.2 g a b), h1 ⟨g, a⟩ (hU _ b)]
  have z2 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → sc (up R χ') W g = 1 := fun g a b => by simp [sc, up, o1_one.1 (r'.2.2 g a b), h2 ⟨g, a⟩ (hU _ b)]
  have c1 : IsNormalizedPolynomialClassFunction H Z (k1 (sc (up R χ) M)) := by
    have := cf_k2_of_trivial_on_iz (W := o1 1) (hm_sc_algebraMap r.1 hM) (isMultiplicativeOn_rankOne_iff.2 ⟨rfl, fun _ _ _ _ => by simp⟩) z1 fun _ _ _ => o1_one.2 rfl
    rwa [k2_o1, show ∀ σ : MatrixValuedFunction (GK K) R d, sc 1 σ = σ from fun _ => funext fun g => one_smul _ _] at this
  have c2 := cf_k2_of_trivial_on_iz (hm_sc_algebraMap r.1 hM) (hm_sc_algebraMap r'.1 hW) z1 z2
  obtain ⟨m, t, f1, f2⟩ := f
  obtain ⟨rfl, rfl⟩ := ((L H Z _ _ o).1 _ _ _ _ c1 c1 (a R d M hM h1)).1 f1
  rw [e] at f2
  exact ((L H Z _ _ o).1 _ _ _ _ c2 c2 f2).1 (top b hM hW h1 h2)
theorem topTermTwistingFormula_of (a : GivesAllTopTerms p Z χ U n h u) (b : GivesAllTopTerms p Z (χ * χ') U n k v) (hM : IsMultiplicativeOn₄ H M) (hW : IsMultiplicativeOn₄ H W) (h1 : ∀ g ∈ U, M g.1 = 1) (h2 : ∀ g ∈ U, W g.1 = 1)
    {z : O} {c : ClosureValuationSubring K → ℤ} (e : dv p H (sc (up R χ') W) c = (algebraMap O R z • W γ).det ^ d) (f : Eqn u v h k γ z (fun g => M g) fun g => W g) :
    TopTermTwistingFormula p H Z (sc (up R χ) M) (sc (up R χ') W) c := by
  refine ⟨_, _, a R d M hM h1, ?_⟩
  have := top b hM hW h1 h2
  rw [Eqn] at f
  rw [f, ← e] at this
  exact this
omit [Nontrivial R] [Algebra (PadicAlgClosureIntegers₅ l) R] in
theorem ext (o : IsOpenGaloisSubgroup₂ H) (σ : H →* Matrix (Fin d) (Fin d) R) (a : ∀ g ∈ U.toSubgroup, σ g = 1) : ∃ M : MatrixValuedFunction (GK K) R d, (fun g : H => M g) = σ ∧
    ∀ J, (∀ g : H, g.1 ∈ J → g ∈ U) → IsOpenKernelRepresentation H J M := by
  refine ⟨fun g => if h : g ∈ H then σ ⟨g, h⟩ else 1, funext fun g => dif_pos g.2, fun J hJ => ⟨⟨?_, fun x hx y hy => ?_⟩, ?_, fun g hg b => ?_⟩⟩
  · exact (dif_pos H.one_mem).trans (map_one σ)
  · simp only [dif_pos hx, dif_pos hy, dif_pos (H.mul_mem hx hy), ← map_mul]; rfl
  · convert IsOpen.isOpenMap_subtype_val o _ (Subgroup.isOpen_mono (H₂ := σ.ker) a U.isOpen) using 1
    ext g
    exact ⟨fun ⟨a, b⟩ => ⟨⟨g, a⟩, (dif_pos a).symm.trans b, rfl⟩, fun ⟨x, a, b⟩ => b ▸ ⟨x.2, (dif_pos x.2).trans a⟩⟩
  · exact (dif_pos hg).trans (a _ (hJ ⟨g, hg⟩ b))
theorem nd (hl : IsNilpotent (l : R)) {a : ℕ} (ha : IsUnit (a : R)) : ¬ l ∣ a := by
  rintro ⟨b, rfl⟩
  rw [Nat.cast_mul] at ha
  exact hl.not_isUnit (isUnit_of_mul_isUnit_left ha)
omit [Nontrivial R] in
theorem res {J : Set (GK K)} (r : IsOpenKernelRepresentation H J M) (b : Ba H χ M) (De : Subgroup H) : ∃ σ : H →* Matrix (Fin d) (Fin d) R, (fun g : H => M g) = σ ∧ IsOpen {g | σ g = 1} ∧
    ∀ N : Subgroup H, (∀ U : OpenNormalSubgroup H, (∀ g : H, g.1 ∈ J → g ∈ U) → IsPGroup l (De.map (QuotientGroup.mk' U.toSubgroup)) → N ≤ U.toSubgroup) → ∀ g ∈ N, σ g = 1 := by
  let σ : H →* Matrix (Fin d) (Fin d) R := ⟨⟨fun g => M g, r.1.1⟩, fun a b => r.1.2 _ a.2 _ b.2⟩
  have o : IsOpen {g | σ g = 1} := by
    convert r.2.1.preimage (continuous_subtype_val (p := (· ∈ H))) using 1
    ext g; exact ⟨fun a => ⟨g.2, a⟩, fun a => a.2⟩
  refine ⟨σ, rfl, o, fun N hN => hN ⟨⟨σ.ker, o⟩, σ.normal_ker⟩ (fun g hg => r.2.2 _ g.2 hg) ?_⟩
  obtain ⟨-, -, a, b, -, b0, b1, b2⟩ := b
  have e : b = l ^ b.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd b0 fun {q} hq hd => by
    by_contra hn
    have : IsUnit (q : ℤ_[l]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hq).2 (Ne.symm hn)))
    have := (this.map (algebraMap ℤ_[l] (PadicAlgClosureIntegers₅ l))).map (algebraMap (PadicAlgClosureIntegers₅ l) R)
    rw [map_natCast, map_natCast] at this
    exact b1 q hq hd this
  rintro ⟨_, g, hg, rfl⟩
  refine ⟨b.primeFactorsList.length, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, ← map_pow, ← e]
  exact (QuotientGroup.eq_one_iff _).2 ((map_pow σ g b).trans (b2 _ g.2).2)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.UniversalTopTerm
