import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def Y1S : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∃ s : ∀ i, ConstantPreservingAut₃ B (U.L i),
  (∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) (s i) ∧ ∀ x, (s i).σ (algebraMap _ _ (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x))) ∧
  ∀ z n i, U.mu (S.V.π z) n i = Pic.push (s i) (U.mu z n i)
def Y1K : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∀ z, U.mu z = 0 → S.V.π z = l ^ (2 * f) • z

section Y1A
variable {r : ℕ} {O B K : Type} [NormedCommRing O] [NormedField B] [NormedCommRing K] {D : PolarGapData r O}

theorem classes_le_closure_point_classes (hW1 : W1) (hN : N1) [IsAlgClosed B] (C : PolarGapLaurentChart D B K) :
    C.toCe.G 1 ≤ AddSubgroup.closure {x | ∃ j y, ‖y‖ < 1 ∧ x = C.toCe.cl (C.pt j y)} := by
  obtain ⟨hN1, hN2, hN3⟩ := hN K C.toCe
  have hunit : ∀ v : K, U1 v → IsUnit v := fun v hv => by
    obtain ⟨v', -, hvv, -⟩ := hN1 v hv
    exact (Units.mkOfMulEqOne _ _ hvv).isUnit
  obtain ⟨N, hN0, hWN⟩ := hW1 r O D
  have htop : IsAlgClosed (⊤ : Subfield B) := IsAlgClosed.of_ringEquiv B _ Subfield.topEquiv.symm
  refine (AddSubgroup.closure_le _).2 ?_
  rintro g ⟨u, ⟨hu, -⟩, rfl⟩
  have hmem : C.toCe.cl u ∈ C.toCe.G 1 := AddSubgroup.subset_closure ⟨u, ⟨hu, hu.le⟩, rfl⟩
  obtain ⟨z, hzh, hz1, -, hzg⟩ := ((hN3 1 zero_le_one).1 _).1 hmem
  obtain ⟨y, hy, hprod⟩ := hWN B K C ⊤ z htop hzh hz1 (fun _ _ => Subfield.mem_top _)
  have hyl : ∀ j i, ‖y j i‖ < 1 := fun j i => by
    have h := lt_of_le_of_lt (hy j i).2 hz1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h
  show C.toCe.cl u ∈ _
  rw [hzg, hprod, cl_prod_eq_sum hN C.toCe _ _ (fun j => Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2)
    isUnit_one (fun i _ => hunit _ (principalUnit_pt C j (hyl j i))))]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  rw [cl_prod_eq_sum hN C.toCe _ _ (fun i => hunit _ (principalUnit_pt C j (hyl j i)))]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  exact AddSubgroup.subset_closure ⟨j, y j i, hyl j i, rfl⟩
end Y1A

theorem mu_mem_degree_zero (hW1 : W1) (hN : N1) : ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), ∀ (U : TiltedModelCover X Y) z n i, U.mu z n i ∈ P0 B (U.L i) := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U z n i
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  let H : AddSubgroup (U.C.toCe.G 1) := (AddSubgroup.pi Set.univ (fun i => P0 B (U.L i))).comap U.m
  let T : AddSubgroup U.C.toCe.Q := H.map (U.C.toCe.G 1).subtype
  have hgen : AddSubgroup.closure {x | ∃ j y, ‖y‖ < 1 ∧ x = U.C.toCe.cl (U.C.pt j y)} ≤ T := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨j, y, hy, rfl⟩
    have hU : U1 (U.C.pt j y) := principalUnit_pt U.C j hy
    have hm : U.C.toCe.cl (U.C.pt j y) ∈ U.C.toCe.G 1 := AddSubgroup.subset_closure ⟨_, ⟨hU, hU.le⟩, rfl⟩
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    show U.m ⟨_, hm⟩ ∈ AddSubgroup.pi Set.univ (fun i => P0 B (U.L i))
    rw [(U.pt j y hy).1 hm]
    intro i' _
    by_cases hi : i' = (X.w j).1
    · subst hi; rw [Pi.single_eq_same]; exact AddSubgroup.subset_closure ⟨_, _, rfl⟩
    · rw [Pi.single_eq_of_ne hi]; exact (P0 B (U.L i')).zero_mem
  set g := (U.ψ z).1 n
  obtain ⟨g', hg', hgg⟩ := hgen (classes_le_closure_point_classes hW1 hN U.C g.2)
  have : g' = g := Subtype.ext hgg
  subst this
  exact hg' i (Set.mem_univ _)

theorem y1_of_parts (hW1 : W1) (hN : N1) (hS : Y1S) (hK : Y1K) : Y1 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq
  obtain ⟨s, hs1, hs2⟩ := hS l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq
  exact ⟨s, hs1, fun z => ⟨fun n i => ⟨mu_mem_degree_zero hW1 hN l f r k ρ R Ω κ F B P b a ε E Y M τ S X U z n i, hs2 z n i⟩,
    hK l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq z⟩⟩
end PadicSections.G.LocalCurveModels
