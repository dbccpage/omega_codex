import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FrobeniusOnKernelGalois : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∃ c : ℕ, ∀ (N : ℕ) (y : Fin (r + 1) → Fin N → B), (∀ j i, ‖y j i‖ < 1) →
    (∑ j, ∑ i, Pi.single (X.w j).1 (df (U.Q j (y j i)) (U.Q j 0)) : ∀ i, Pic B (U.L i)) = 0 →
    l ^ c • ∑ j, ∑ i, (U.C.toCe.cl (U.C.pt j (y j i ^ l ^ (2 * f))) - l ^ (2 * f) • U.C.toCe.cl (U.C.pt j (y j i))) = 0

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem y1k_of_sig (hW1 : W1) (hN : N1) (hW2 : W2) (hKs : FrobeniusOnKernelGalois) : Y1K := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq z hz
  obtain ⟨Fq, hFpt, hPsiUnipotentIntegral⟩ := tilt_class_frobenius_holds hN hW2 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  obtain ⟨c, hc⟩ := hKs l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq
  have hK : ∀ g : U.C.toCe.G 1, U.m g = 0 → l ^ c • (Fq g.1 - l ^ (2 * f) • g.1) = 0 := by
    intro g hg
    have hB : IsAlgClosed B := Y.tt.1.ul.2.1
    have htop : IsAlgClosed (⊤ : Subfield B) := IsAlgClosed.of_ringEquiv B _ Subfield.topEquiv.symm
    obtain ⟨hN1, -, hN3⟩ := hN U.K U.C.toCe
    have hunit : ∀ v : U.K, U1 v → IsUnit v := fun v hv => by
      obtain ⟨v', -, hvv, -⟩ := hN1 v hv
      exact (Units.mkOfMulEqOne _ _ hvv).isUnit
    obtain ⟨z, hzh, hz1, -, hzg⟩ := ((hN3 1 zero_le_one).1 _).1 g.2
    obtain ⟨Nn, hN0, hWN⟩ := hW1 r (IntegerSubring₃ k) S.D
    obtain ⟨y, hy, hprod⟩ := hWN B U.K U.C ⊤ z htop hzh hz1 (fun _ _ => Subfield.mem_top _)
    have hyl : ∀ j i, ‖y j i‖ < 1 := fun j i => by
      have h := lt_of_le_of_lt (hy j i).2 hz1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h
    have hmem : ∀ j i, U.C.toCe.cl (U.C.pt j (y j i)) ∈ U.C.toCe.G 1 := fun j i =>
      AddSubgroup.subset_closure ⟨_, ⟨principalUnit_pt U.C j (hyl j i), (principalUnit_pt U.C j (hyl j i)).le⟩, rfl⟩
    have hgs : g.1 = ∑ j, ∑ i, U.C.toCe.cl (U.C.pt j (y j i)) := by
      rw [hzg, hprod, cl_prod_eq_sum hN U.C.toCe _ _ (fun j => Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2)
        isUnit_one (fun i _ => hunit _ (principalUnit_pt U.C j (hyl j i))))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cl_prod_eq_sum hN U.C.toCe _ _ (fun i => hunit _ (principalUnit_pt U.C j (hyl j i)))]
    have hgs' : g = ∑ j, ∑ i, (⟨_, hmem j i⟩ : U.C.toCe.G 1) := by
      apply Subtype.ext; rw [hgs]; simp
    have hm : (∑ j, ∑ i, Pi.single (X.w j).1 (df (U.Q j (y j i)) (U.Q j 0)) : ∀ i, Pic B (U.L i)) = 0 := by
      rw [← hg, hgs', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(U.pt j (y j i) (hyl j i)).1 (hmem j i)]
    have h := hc Nn y hyl hm
    have hF : Fq g.1 = ∑ j, ∑ i, U.C.toCe.cl (U.C.pt j (y j i ^ l ^ (2 * f))) := by
      rw [hgs, map_sum Fq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum Fq]
      exact Finset.sum_congr rfl fun i _ => hFpt _ _ (hyl j i)
    rw [hF, hgs, ← h]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply U.xt.2.2.2.2.1
  rw [map_nsmul]
  apply Subtype.ext; funext n; apply Subtype.ext
  have hm : U.m ((U.ψ z).1 (n + c)) = 0 := by
    have := congrFun hz (n + c)
    simpa [TiltedModelCover.mu] using this
  have h1 := congrArg Subtype.val (eq_pow_smul_of_mem_system _ (U.ψ (S.V.π z)).2 n c)
  have h2 := congrArg Subtype.val (eq_pow_smul_of_mem_system _ (U.ψ z).2 n c)
  have h3 := hK _ hm
  rw [smul_sub, sub_eq_zero] at h3
  rw [AddSubgroup.coe_nsmul] at h1 h2
  rw [AddSubgroup.coe_nsmul, Pi.smul_apply, AddSubgroup.coe_nsmul, h1, h2, hPsiUnipotentIntegral, h3, smul_comm]
end PadicSections.G.LocalCurveModels
