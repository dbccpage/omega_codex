import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InducedSpace
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem decomp (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (W : Submodule ℂ (CompactInducedSubmodule L h))
    (hW : ∀ g, ∀ f ∈ W, pi L h g f ∈ W) (hF : ∀ a, CosetSupportedVector L h a ∈ W) (f : CompactInducedSubmodule L h) : f ∈ W := by
  suffices H : ∀ C : Finset (x.G n), ∀ f : CompactInducedSubmodule L h, (∀ g, f.1 g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → f ∈ W by
    obtain ⟨-, ⟨C, hC⟩, -⟩ := f.2
    exact H C f hC
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro f hf
    have : f = 0 := Subtype.ext (funext fun g => by
      by_contra hg
      obtain ⟨c, hc, -⟩ := hf g hg
      exact absurd hc (Finset.notMem_empty c))
    rw [this]; exact zero_mem _
  | insert c C hc ih =>
    intro f hf
    let f' : CompactInducedSubmodule L h := f - pi L h c⁻¹ (CosetSupportedVector L h (f.1 c))
    have hf' : f' ∈ W := ih f' (fun g hg => by
      have e1 : f'.1 g = f.1 g - CosetSupportedFunction L (f.1 c) (g * c⁻¹) := rfl
      rw [e1] at hg
      by_cases hgc : g * c⁻¹ ∈ CenterMulIntegralPoints x n
      · exfalso; apply hg
        unfold CosetSupportedFunction
        rw [if_pos hgc, ← f.2.1 _ hgc c, inv_mul_cancel_right, sub_self]
      · have e2 : CosetSupportedFunction L (f.1 c) (g * c⁻¹) = 0 := if_neg hgc
        rw [e2, sub_zero] at hg
        obtain ⟨c', hc', k, hk, rfl⟩ := hf g hg
        rcases Finset.mem_insert.1 hc' with rfl | hc''
        · exact absurd (by rw [mul_inv_cancel_right]; exact hk) hgc
        · exact ⟨c', hc'', k, hk, rfl⟩)
    have : f = f' + pi L h c⁻¹ (CosetSupportedVector L h (f.1 c)) := by simp [f']
    rw [this]
    exact add_mem hf' (hW _ _ (hF _))

theorem isCompact_integralGL₄ : IsCompact (RamanujanSelberg.KO x.v n : Set (x.G n)) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem fin_quot {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    ((QuotientGroup.mk : x.G n → x.G n ⧸ Kg h M hM) '' (LevelCongruenceSet₂ ϖ m : Set (x.G n))).Finite := by
  haveI := QuotientGroup.discreteTopology (N := Kg (n := n) h M hM) (isOpen_levelSubgroup (n := n) M)
  have hc := (isCompact_integralGL₄ (x := x) (n := n)).image (f := (QuotientGroup.mk : x.G n → x.G n ⧸ Kg h M hM))
    continuous_quotient_mk'
  refine hc.finite_of_discrete.subset (Set.image_mono ?_)
  rintro g ⟨X, hX⟩
  exact mem_integral_KO_of_inKm h hm hX

theorem smul_mk' (H : Subgroup (x.G n)) (u g : x.G n) :
    u • (QuotientGroup.mk g : x.G n ⧸ H) = QuotientGroup.mk (u * g) := MulAction.Quotient.smul_mk H u g

def UnnormalisedIsotypicProjector {V : Type} [AddCommGroup V] [Module ℂ V] (ϖ : x.Kˣ) (e : ℕ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) {N : Subgroup (x.G n)} (S : Finset (x.G n ⧸ N)) (φ : x.G n → V) :
    x.G n → V :=
  fun g => ∑ q ∈ S, (thG ϖ e ψ₀ β q.out)⁻¹ • φ (g * q.out)

theorem out_mem {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) (hmM : m ≤ M)
    {q : x.G n ⧸ Kg h M hM} (hq : q ∈ (QuotientGroup.mk : x.G n → x.G n ⧸ Kg h M hM) '' (LevelCongruenceSet₂ ϖ m : Set (x.G n))) :
    q.out ∈ (LevelCongruenceSet₂ ϖ m : Set (x.G n)) := by
  obtain ⟨g, hg, rfl⟩ := hq
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (Kg h M hM) g
  rw [hk]
  exact mul_mem (s := Kg h m hm) hg (levelCongruenceSet_subset h h hmM k.2)

theorem Pr_isotypic_of_mem_levelSubgroup {V : Type} [AddCommGroup V] [Module ℂ V] {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e M : ℕ} (he : 2 ≤ e)
    (heM : e ≤ M) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (φ : x.G n → V)
    (hφ : ∀ k ∈ (LevelCongruenceSet₂ ϖ M : Set (x.G n)), ∀ g, φ (g * k) = φ g) {u : x.G n} (hu : u ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)))
    (g : x.G n) :
    UnnormalisedIsotypicProjector ϖ e ψ₀ β (fin_quot h (n := n) (by omega : 1 ≤ e - 1) (by omega : 1 ≤ M)).toFinset φ (g * u) =
      thG ϖ e ψ₀ β u • UnnormalisedIsotypicProjector ϖ e ψ₀ β (fin_quot h (n := n) (by omega : 1 ≤ e - 1) (by omega : 1 ≤ M)).toFinset φ g := by
  set N := Kg (n := n) h M (by omega)
  set S := (fin_quot h (n := n) (by omega : 1 ≤ e - 1) (by omega : 1 ≤ M)).toFinset
  have hmem : ∀ q ∈ S, q.out ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) := fun q hq =>
    out_mem h (by omega) (by omega) (by omega) ((Set.Finite.mem_toFinset _).1 hq)
  let F : x.G n ⧸ N → V := fun q => (thG ϖ e ψ₀ β q.out)⁻¹ • φ (g * q.out)
  have hF : ∀ q ∈ S, F (u • q) = (thG ϖ e ψ₀ β u)⁻¹ • ((thG ϖ e ψ₀ β q.out)⁻¹ • φ (g * u * q.out)) := by
    intro q hq
    have e1 : u • q = (QuotientGroup.mk (u * q.out) : x.G n ⧸ N) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact smul_mk' _ _ _
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul N (u * q.out)
    have hk' : (k : x.G n) ∈ (LevelCongruenceSet₂ ϖ M : Set (x.G n)) := k.2
    have huq : u * q.out ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) :=
      mul_mem (s := Kg h (e - 1) (by omega)) hu (hmem q hq)
    have hkk : (k : x.G n) ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) := levelCongruenceSet_subset h h (by omega) hk'
    simp only [F]
    rw [e1, hk, levelCharacter_mul h he ψ₀ β huq hkk, levelCharacter_eq_one_of_deep h he heM ψ₀ β hk', mul_one, levelCharacter_mul h he ψ₀ β hu (hmem q hq),
      ← mul_assoc, ← mul_assoc, hφ _ hk', smul_smul, mul_inv]
  have hbij : ∑ q ∈ S, F q = ∑ q ∈ S, F (u • q) := by
    refine Finset.sum_nbij' (fun q => u⁻¹ • q) (fun q => u • q) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      rw [Set.Finite.mem_toFinset] at hq ⊢
      obtain ⟨g', hg', rfl⟩ := hq
      refine ⟨u⁻¹ * g', mul_mem (s := Kg h (e - 1) (by omega)) (inv_mem (s := Kg h (e - 1) (by omega)) hu) hg', ?_⟩
      exact (smul_mk' _ _ _).symm
    · intro q hq
      rw [Set.Finite.mem_toFinset] at hq ⊢
      obtain ⟨g', hg', rfl⟩ := hq
      refine ⟨u * g', mul_mem (s := Kg h (e - 1) (by omega)) hu hg', ?_⟩
      exact (smul_mk' _ _ _).symm
    · intro q _; simp [smul_smul]
    · intro q _; simp [smul_smul]
    · intro q _; simp [smul_smul]
  have hne := levelCharacter_ne_zero ϖ e ψ₀ β u
  show ∑ q ∈ S, (thG ϖ e ψ₀ β q.out)⁻¹ • φ (g * u * q.out) = thG ϖ e ψ₀ β u • ∑ q ∈ S, F q
  rw [hbij, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [hF q hq, smul_smul, mul_inv_cancel₀ hne, one_smul]

end ArtinGaloisProofs.a5_e1b
