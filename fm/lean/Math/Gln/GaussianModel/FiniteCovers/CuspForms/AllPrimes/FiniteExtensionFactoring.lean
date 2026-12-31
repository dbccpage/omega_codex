import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.FrobeniusInertia
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCuspForms
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField IsDedekindDomain Function Statement Topology
open RankTwoForms.Statement (Eigenform)
open AlgEquiv (restrictNormalHom)
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {f : Eigenform F} {v : HeightOneSpectrum (𝓞 F)}

local notation "Ω" => AlgebraicClosure F

def Fits (f : Eigenform F) (ρ : Gal(L/F) →* GL (Fin 2) ℂ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] g, (IsFrob Q 1 g → ρ g = 1) ∧
    (IsFrob Q v.asIdeal.absNorm g → (ρ g).1.trace = f.α v + f.β v ∧ (ρ g).1.det = f.α v * f.β v)

open Polynomial in
theorem charpoly_iff {A : Matrix (Fin 2) (Fin 2) ℂ} : A.charpoly = polynomial (satake f) 0 v ↔ A.trace = f.α v + f.β v ∧ A.det = f.α v * f.β v := by
  rw [A.charpoly_fin_two, show polynomial (satake f) 0 v = X ^ 2 - C (f.α v + f.β v) * X + C (f.α v * f.β v) by simp [polynomial, satake]; ring]
  generalize f.α v + f.β v = t, f.α v * f.β v = d
  exact ⟨fun e => ⟨by simpa using congr(coeff $e 1), by simpa using congr(coeff $e 0)⟩, by simp +contextual⟩

theorem fits_iff (r : GaloisGroup F →* GL (Fin 2) ℂ) : Fits f r v ↔ HasPolynomial r v (polynomial (satake f) 0 v) := by
  simp only [Fits, HasPolynomial, charpoly_iff, IsFrob, pow_one]

theorem exists_comp_eq {k : Type} [CommRing k] [IsDomain k] {H : Subgroup Gal(Ω/F)} (c : IsClosed (H : Set Gal(Ω/F))) {φ ψ : 𝓞 Ω →+* k}
    (hφ : Surjective φ) (hψ : Surjective ψ) (h : ∀ x, (∀ g ∈ H, g • x = x) → φ x = ψ x) : ∃ g ∈ H, ∀ x, φ (g • x) = ψ x := by
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have : ContinuousSMul Gal(Ω/F) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := F) (x : Ω) using 1; exact Set.ext fun _ => RingOfIntegers.ext_iff
  let A := FixedPoints.subring (𝓞 Ω) H
  have : SMulCommClass H A (𝓞 Ω) := ⟨fun g a x => (smul_mul' g a.1 x).trans (congrArg (· * _) (a.2 g))⟩
  have : Algebra.IsInvariant A (𝓞 Ω) H := ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩
  have e (a : A) : φ a = ψ a := h _ fun g m => a.2 ⟨g, m⟩
  have := RingHom.ker_isPrime φ
  have := RingHom.ker_isPrime ψ
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := H) (RingHom.ker φ) (RingHom.ker ψ)
    (Ideal.ext fun a => iff_of_eq (congrArg (· = 0) (e a)))
  let χ := ψ.comp (MulSemiringAction.toRingHom H _ g)
  have K : RingHom.ker φ = RingHom.ker χ := Ideal.ext fun x => by
    change _ ↔ g • x ∈ RingHom.ker ψ
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  let l := ((Ideal.quotEquivOfEq K).trans (χ.quotientKerEquivOfSurjective (hψ.comp (MulAction.surjective g)))).trans
    (φ.quotientKerEquivOfSurjective hφ).symm
  have hl (x y) : l (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y ↔ ψ (g • x) = φ y := (φ.quotientKerEquivOfSurjective hφ).symm_apply_eq
  obtain ⟨s, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) ((RingHom.ker φ).under A) (RingHom.ker φ)
    { l with commutes' := Quotient.ind fun a => (hl a a).2 (by rw [a.2 g, e]) }
  refine ⟨_, (s.1 * g⁻¹).2, fun x => ?_⟩
  have := (hl (g⁻¹ • x) (s.1 • g⁻¹ • x)).1 (DFunLike.congr_fun hs (Ideal.Quotient.mk _ (g⁻¹ • x))).symm
  rw [smul_inv_smul, ← mul_smul] at this
  exact this.symm

variable (K : IntermediateField F (AlgebraicClosure F)) [Normal F K]

theorem IsFrob.lift (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) {P : Ideal (𝓞 Ω)} [P.IsPrime] [P.LiesOver v.asIdeal] {g : Gal(K/F)}
    (h : IsFrob (P.under (𝓞 K)) (v.asIdeal.absNorm ^ k) g) : ∃ σ : Gal(Ω/F), restrictNormalHom K σ = g ∧ IsFrob P (v.asIdeal.absNorm ^ k) σ := by
  obtain ⟨p, j, prime, -, e⟩ := (isPrimePow_nat_iff _).1 (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v)
  have := Fact.mk prime
  have m : (p : 𝓞 Ω) ∈ P := Ideal.IsPrime.mem_of_pow_mem ‹_› j (by simpa [← e] using (P.mem_of_liesOver _ _).1 v.asIdeal.absNorm_mem)
  have : CharP (𝓞 Ω ⧸ P) p := (CharP.charP_iff_prime_eq_zero prime).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  rw [← e, ← pow_mul] at h ⊢
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω g
  obtain ⟨σ, fix, eq⟩ := exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed K) (φ := (Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom _ _ τ))
    (ψ := (iterateFrobenius _ p (j * k)).comp (Ideal.Quotient.mk P)) (Ideal.Quotient.mk_surjective.comp (MulAction.surjective τ))
    (Ideal.Quotient.mk_surjective.forall.2 fun x => by
      obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (x : Ω) (pow_pos prime.pos (j * k))
      let z : 𝓞 Ω := ⟨y, .of_pow (pow_pos prime.pos (j * k)) (e ▸ x.2)⟩
      exact ⟨z, congrArg (Ideal.Quotient.mk P) (RingOfIntegers.ext e : z ^ p ^ (j * k) = x)⟩) fun x fix => by
      have m : (x : Ω) ∈ K := (InfiniteGalois.fixedField_fixingSubgroup K).le fun g => congrArg Subtype.val (fix g g.2)
      obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, algebraMap _ _ y = x := ⟨⟨⟨x, m⟩, (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 x.2⟩, rfl⟩
      exact (Ideal.Quotient.eq (x := τ • algebraMap _ (𝓞 Ω) y) (y := algebraMap _ _ y ^ p ^ (j * k))).2 (by simpa [restrict_smul] using h y)
  exact ⟨τ * σ, by rw [map_mul, K.restrictNormalHom_ker.ge fix, mul_one], fun x => Ideal.Quotient.eq.1 (eq x)⟩

theorem fits_comp (ρ : Gal(K/F) →* GL (Fin 2) ℂ) : Fits (L := Ω) f (ρ.comp (restrictNormalHom K)) v ↔ Fits f ρ v := by
  refine ⟨fun h Q _ _ g => ?_, fun h P _ _ σ => (h (P.under _) _).imp (· ∘ .restrict K) (· ∘ .restrict K)⟩
  obtain ⟨P, _, o⟩ := Q.nonempty_primesOver (S := 𝓞 Ω)
  have := Ideal.LiesOver.trans P Q v.asIdeal
  obtain ⟨rfl⟩ := o
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨σ, rfl, k⟩ := IsFrob.lift K v 0 e; exact (h P σ).1 k
  · obtain ⟨σ, rfl, k⟩ := IsFrob.lift K v 1 (P := P) (g := g) (by simpa); exact (h P σ).2 (by simpa using k)

theorem exists_factor (r : GaloisGroup F →ₜ* GL (Fin 2) ℂ) (h : (Set.range r).Finite) (x : Ω) :
    ∃ (K : FiniteGaloisIntermediateField F Ω) (ρ : Gal(K/F) →* GL (Fin 2) ℂ), x ∈ K.1 ∧ ρ.comp (restrictNormalHom K) = r.toMonoidHom := by
  obtain ⟨M, le⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1
    (((h.sdiff (t := {1})).isClosed.preimage r.continuous).compl_mem_nhds (x := 1) (by simp))
  let K := M ⊔ .adjoin F {x}
  have k : (restrictNormalHom K).ker ≤ r.toMonoidHom.ker := fun σ m => by
    simpa using le (IntermediateField.fixingSubgroup_antitone (le_sup_left : M ≤ K) (K.1.restrictNormalHom_ker.le m))
  exact ⟨K, (restrictNormalHom K).liftOfSurjective (AlgEquiv.restrictNormalHom_surjective Ω) ⟨_, k⟩,
    FiniteGaloisIntermediateField.adjoin_simple_le_iff.1 le_sup_right, MonoidHom.liftOfRightInverse_comp ..⟩

end FiniteCoverTheory.Forms.AllPrimesCuspForms
