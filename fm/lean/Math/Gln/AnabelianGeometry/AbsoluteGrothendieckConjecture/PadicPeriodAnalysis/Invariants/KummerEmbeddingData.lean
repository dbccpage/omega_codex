import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerEmbedding

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AddMonoidAlgebra

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (n : ℕ)

abbrev smallSubgroupInLattice : AddSubgroup (S.lat n) := (AddSubgroup.closure S.T).addSubgroupOf (S.lat n)

instance fintypeLatQuotientSmallSubgroup : Fintype (S.lat n ⧸ smallSubgroupInLattice S n) :=
  have := finite_lat_quotient_closure_small S n
  Fintype.ofFinite _

theorem norm_gaussExpCharacter (t : smallSubgroupInLattice S n) :
    ‖((gaussExpCharacter S n (Multiplicative.ofAdd t) : (polydiscGaussField S)ˣ) : polydiscGaussField S)‖ = 1 := by
  rw [gaussExpCharacter_apply]
  exact norm_Φexp S (AddSubgroup.mem_addSubgroupOf.1 t.2)

theorem OP_le_rad : S.PolydiscTateAlgebra ⊤ ≤ polyradiusTateAlgebra Cp S.g S.rad := fun _ hf => (Subring.mem_inf.1 hf).1

def tateToGaussField : S.PolydiscTateAlgebra ⊤ →+* polydiscGaussField S := (restrictedToGaussField S).comp (Subring.inclusion (OP_le_rad S))

theorem norm_ψ (f : S.PolydiscTateAlgebra ⊤) : ‖tateToGaussField S f‖ = S.gauss (f : S.PS) := norm_Φr S _

theorem tateToGaussField_injective : Function.Injective (tateToGaussField S) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h := norm_ψ S f
  rw [hf, norm_zero] at h
  apply Subtype.ext
  exact ((AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_eq_zero_iff (fun i => rad_pos₂ S i)
    (OP_le_rad S f.2)).1 h.symm)

theorem expLin_lin_mem_OP_top (t : smallSubgroupInLattice S n) :
    S.expLin (S.lin ((t : S.lat n) : padicRationalSpace p S.h)) ∈ S.PolydiscTateAlgebra ⊤ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_mem _ (fun _ => Subfield.mem_top _)
    (small_of_closure S (AddSubgroup.mem_addSubgroupOf.1 t.2))

theorem kummer_unit_eq_psi_expInTateRing (t : smallSubgroupInLattice S n) :
    ((gaussExpCharacter S n (Multiplicative.ofAdd t) : (polydiscGaussField S)ˣ) : polydiscGaussField S) =
      tateToGaussField S (expInTateRing S ⊤ (smallSubgroupInLattice S n) (expLin_lin_mem_OP_top S n) t) := rfl

def kummerFieldEmbedding (hW : W4Norm S) :
    S.A n ⊤ →+* AddMonoidAlgebra (polydiscGaussField S) (S.lat n) ⧸ kummerRelationIdeal S (smallSubgroupInLattice S n) (gaussExpCharacter S n) :=
  kummerQuotientEmbedding S ⊤ n (smallSubgroupInLattice S n) (tateToGaussField S) (expLin_lin_mem_OP_top S n) (gaussExpCharacter S n) hW
    (hTg_closure S) (kummer_unit_eq_psi_expInTateRing S n)

theorem kummerFieldEmbedding_injective (hW : W4Norm S) : Function.Injective (kummerFieldEmbedding S n hW) :=
  kummerQuotientEmbedding_injective S ⊤ (smallSubgroupInLattice S n) (tateToGaussField S) (expLin_lin_mem_OP_top S n) (gaussExpCharacter S n) hW
    (tateToGaussField_injective S) (hTg_closure S) (kummer_unit_eq_psi_expInTateRing S n)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
