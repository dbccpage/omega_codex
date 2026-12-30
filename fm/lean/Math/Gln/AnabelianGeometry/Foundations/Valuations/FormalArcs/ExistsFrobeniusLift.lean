import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ResidueFieldAlgClosed

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.FrobeniusExistence

section
variable (K0 Ω : Type) [Field K0] [Field Ω] [IsAlgClosed Ω] [Algebra K0 Ω]
  [Algebra.IsAlgebraic K0 Ω]

instance alg' : Algebra.IsAlgebraic (perfectClosure K0 Ω) Ω :=
  Algebra.IsAlgebraic.tower_top (K := K0) (perfectClosure K0 Ω)

instance clos' : IsAlgClosure (perfectClosure K0 Ω) Ω := ⟨inferInstance, inferInstance⟩

instance gal' : IsGalois (perfectClosure K0 Ω) Ω where
  to_isSeparable := inferInstance
  to_normal := IsAlgClosure.normal (perfectClosure K0 Ω) Ω

end

theorem exists_frob (K0 Ω : Type) [Field K0] [Field Ω] [IsAlgClosed Ω] [Algebra K0 Ω]
    [Algebra.IsAlgebraic K0 Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] (m : ℕ)
    (B : ValuationSubring Ω) (hB : ∀ σ : Ω ≃ₐ[K0] Ω, ∀ w, σ w ∈ B ↔ w ∈ B)
    (hK : ∀ c : K0, ∀ h : algebraMap K0 Ω c ∈ B,
      (⟨_, h⟩ : B) ^ (p ^ m) - ⟨_, h⟩ ∈ IsLocalRing.maximalIdeal B) :
    ∃ τ : Ω ≃ₐ[K0] Ω, ∀ w (hw : w ∈ B),
      (⟨τ w, (hB τ w).2 hw⟩ : B) - (⟨w, hw⟩ : B) ^ (p ^ m) ∈ IsLocalRing.maximalIdeal B := by
  let G := Ω ≃ₐ[perfectClosure K0 Ω] Ω
  have hB' : ∀ g : G, ∀ w, g w ∈ B ↔ w ∈ B := fun g w => hB (g.restrictScalars K0) w
  letI act : MulSemiringAction G B :=
    { smul := fun g b => ⟨g b, (hB' g b).2 b.2⟩
      one_smul := fun b => Subtype.ext rfl
      mul_smul := fun g h b => Subtype.ext rfl
      smul_zero := fun g => Subtype.ext (show g ((0 : B) : Ω) = 0 by simp)
      smul_add := fun g a b => Subtype.ext (show g ((a + b : B) : Ω) = g a + g b by simp)
      smul_one := fun g => Subtype.ext (show g ((1 : B) : Ω) = 1 by simp)
      smul_mul := fun g a b => Subtype.ext (show g ((a * b : B) : Ω) = g a * g b by simp) }
  have smul_coe : ∀ (g : G) (b : B), ((g • b : B) : Ω) = g b := fun _ _ => rfl
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul G B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    have := stabilizer_isOpen_of_isIntegral (K := perfectClosure K0 Ω) (L := Ω) (b : Ω)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff, smul_coe]
    rfl
  let A := FixedPoints.subring B G
  haveI : Algebra.IsInvariant A B G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let Q := IsLocalRing.maximalIdeal B
  let P := Q.comap (algebraMap A B)
  haveI : Q.LiesOver P := ⟨rfl⟩
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  haveI : IsAlgClosed (B ⧸ Q) := PadicSections.G.FunctionFieldLanglands.AlgClosedResidueField₂.isAlgClosed_residue B
  haveI : CharP (B ⧸ Q) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out]
    have h0 : (p : B) = 0 := Subtype.ext (by
      rw [SubringClass.coe_natCast]; exact CharP.cast_eq_zero Ω p)
    rw [← map_natCast (Ideal.Quotient.mk Q), h0, map_zero]
  haveI : CharP K0 p := (Algebra.charP_iff K0 Ω p).2 inferInstance
  haveI : ExpChar K0 p := ExpChar.prime hp.out
  let σ0 : (B ⧸ Q) ≃+* (B ⧸ Q) := iterateFrobeniusEquiv (B ⧸ Q) p m
  have hfix : ∀ a : A, (Ideal.Quotient.mk Q (a : B)) ^ (p ^ m) = Ideal.Quotient.mk Q (a : B) := by
    intro a
    have ha : ∀ g : G, g (a : Ω) = a := fun g => congrArg Subtype.val (a.2 g)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (a : B).1).2 ha
    obtain ⟨k, hk⟩ := (mem_perfectClosure_iff_pow_mem p).1 y.2
    obtain ⟨c, hc⟩ := hk
    have hcB : algebraMap K0 Ω c ∈ B := by
      rw [hc, show (y : Ω) = ((a : B) : Ω) from hy]; exact B.pow_mem (a : B).2 _
    have h1 := hK c hcB
    have hce : (⟨_, hcB⟩ : B) = (a : B) ^ (p ^ k) := Subtype.ext (by
      simp only [SubmonoidClass.coe_pow]; rw [hc, show (y : Ω) = ((a : B) : Ω) from hy])
    rw [hce, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow, map_pow, ← pow_mul,
      mul_comm, pow_mul] at h1
    exact (iterateFrobeniusEquiv (B ⧸ Q) p k).injective (by
      rw [iterateFrobeniusEquiv_apply, iterateFrobeniusEquiv_apply]; exact h1)
  let σ : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q) :=
    { σ0 with
      commutes' := by
        intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        show σ0 (Ideal.Quotient.mk Q (a : B)) = Ideal.Quotient.mk Q (a : B)
        rw [show σ0 _ = _ from iterateFrobeniusEquiv_apply _ _ _ _]
        exact hfix a }
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q σ
  refine ⟨(g : G).restrictScalars K0, fun w hw => ?_⟩
  have h2 := congrArg (fun f : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q) => f (Ideal.Quotient.mk Q ⟨w, hw⟩)) hg
  simp only [Ideal.Quotient.stabilizerHom_apply] at h2
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  show Ideal.Quotient.mk Q (g • (⟨w, hw⟩ : B)) = Ideal.Quotient.mk Q ((⟨w, hw⟩ : B) ^ (p ^ m))
  rw [h2, map_pow]
  exact iterateFrobeniusEquiv_apply _ _ _ _

end PadicSections.G.FunctionFieldLanglands.FrobeniusExistence
