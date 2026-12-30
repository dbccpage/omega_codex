import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CuspForms
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.LocalOperatorsBadPlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.MaximalCompactElement
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {χ : Arith D}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

theorem p_rn_disj {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ D.P w) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := by
  rintro ⟨v, hv, hov⟩
  obtain ⟨u, hu, hou⟩ := h
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hou hov
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split at hv
  · exact hv
  · obtain ⟨i, rfl⟩ := hv; exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hu)

theorem not_mem_of_mem_tamePlaces {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : ¬ D.LiesAbovePlaceSet₂ D.P w ∧ ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := by
  obtain ⟨v, hv, hov⟩ := h
  refine ⟨fun ⟨u, hu, hou⟩ => hv.2 (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hou ▸ hu), fun ⟨u, hu, hou⟩ => ?_⟩
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hou
  unfold Datum.AuxiliaryPlaceSet₂ at hu
  split at hu
  · exact hu
  · obtain ⟨i, rfl⟩ := hu; exact D.qS i n hv.1

theorem bad_cases {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w ∨ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
  obtain ⟨v, hv, hov⟩ := h
  by_cases hP : v ∈ D.P
  · exact Or.inl ⟨v, hP, hov⟩
  · rcases hv with hv | hv
    · exact Or.inr (Or.inr ⟨v, ⟨hv, hP⟩, hov⟩)
    · exact Or.inr (Or.inl ⟨v, hv, hov⟩)

def fac (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (L : LocOps D n σw Uw πU)
    (hp : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, (B.p : 𝓞 D.K) ∈ w.1.asIdeal) (w : RamanujanSelberg.Pl D.K) : ℕ :=
  Module.finrank ℂ ↥(NebentypusEigenspace f cc w (σw w) (Uw w) ⊓ ⨅ k : ConditionIndex D n w, gp (L.T w k) (condSet πU hp w k))

variable (L : LocOps D n σw Uw πU) (hp : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, (B.p : 𝓞 D.K) ∈ w.1.asIdeal)

theorem fac_P {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ D.P w) : fac f cc σw Uw L hp w =
    Module.finrank ℂ ↥(NebentypusEigenspace f cc w (σw w) (Uw w) ⊓
      gE (L.TU ⟨w, h⟩) {a | ‖B.iC.symm a‖ = ‖lowestWeightEigenvalue (basic D) ⟨w, hp ⟨w, h⟩⟩ (πU ⟨w, h⟩)‖}) := by
  unfold fac
  suffices H : (⨅ k : ConditionIndex D n w, gp (L.T w k) (condSet πU hp w k)) =
      gp (L.T w (Sum.inl ⟨h⟩)) (condSet (n := n) πU hp w (Sum.inl ⟨h⟩)) by rw [H]; rfl
  refine le_antisymm (iInf_le _ _) (le_iInf fun k => ?_)
  rcases k with k | ⟨k, -⟩
  · exact le_rfl
  · exact absurd k.down (p_rn_disj h)

theorem fac_R {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : fac f cc σw Uw L hp w =
    Module.finrank ℂ ↥(NebentypusEigenspace f cc w (σw w) (Uw w) ⊓ gE (L.P ⟨w, h⟩ (B.b + 1)) {a | ‖B.iC.symm a‖ = 1} ⊓
      (⨅ j : Fin (B.b + 2), gE (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • L.P ⟨w, h⟩ j.val -
        B.iC ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1) {a | ‖B.iC.symm a‖ < 1}) ⊓
      (⨅ j : Fin (B.b + 1), gE (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • L.M ⟨w, h⟩ j.val -
        B.iC (Nat.choose B.b j.val : Ql B.p) • L.P ⟨w, h⟩ (B.b + 1)) {a | ‖B.iC.symm a‖ < 1})) := by
  unfold fac
  suffices H : (⨅ k : ConditionIndex D n w, gp (L.T w k) (condSet πU hp w k)) =
      gp (L.T w (Sum.inr (⟨h⟩, Sum.inl ()))) (condSet πU hp w (Sum.inr (⟨h⟩, Sum.inl ()))) ⊓
        ((⨅ j, gp (L.T w (Sum.inr (⟨h⟩, Sum.inr (Sum.inl j)))) (condSet πU hp w (Sum.inr (⟨h⟩, Sum.inr (Sum.inl j))))) ⊓
          ⨅ j, gp (L.T w (Sum.inr (⟨h⟩, Sum.inr (Sum.inr j)))) (condSet πU hp w (Sum.inr (⟨h⟩, Sum.inr (Sum.inr j))))) by
    rw [H, inf_assoc, inf_assoc]; rfl
  refine le_antisymm (le_inf (iInf_le_of_le (Sum.inr (⟨h⟩, Sum.inl ())) le_rfl)
    (le_inf (le_iInf fun j => iInf_le_of_le (Sum.inr (⟨h⟩, Sum.inr (Sum.inl j))) le_rfl)
      (le_iInf fun j => iInf_le_of_le (Sum.inr (⟨h⟩, Sum.inr (Sum.inr j))) le_rfl))) (le_iInf fun k => ?_)
  rcases k with k | ⟨k, u | j | j⟩
  · exact absurd h (p_rn_disj k.down)
  · exact inf_le_left
  · exact (inf_le_right.trans inf_le_left).trans (iInf_le _ j)
  · exact (inf_le_right.trans inf_le_right).trans (iInf_le _ j)

theorem fix_S2 {w : RamanujanSelberg.Pl D.K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (V : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (GL (Fin D.N) (w.adicCompletion D.K))) (h : (V : Set (GL (Fin D.N) (w.adicCompletion D.K))) = S) :
    Fix σ V = FixedVectorsOfSet σ S := by
  subst h
  rfl

section lev
variable (hcc : 1 ≤ cc) (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
  (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
include hcc hUw hm

theorem invNebentypusAtPoint_loc_eq_one {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    invNebentypusAtPoint f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := by
  refine (invNebentypusAtPoint_off _ fun v hv => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne ?_ _).trans (ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm)
  rintro rfl
  obtain ⟨h1, h2⟩ := not_mem_of_mem_tamePlaces (n := n) h
  exact hv.elim h1 h2

theorem localLevel_eq_Ucg_of_mem_sdiff {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) :
    (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = Ucg (D := D) w := by
  obtain ⟨h1, h2⟩ := not_mem_of_mem_tamePlaces (n := n) h
  ext g
  rw [hUw]
  refine ⟨fun hg => hg.1.1 h, fun hg => ⟨⟨fun _ => hg, fun e => absurd e h1, fun e => absurd e h2, fun e => ?_⟩,
    fun x hx => ?_⟩⟩
  · obtain ⟨v, hv, hov⟩ := h
    exact absurd ⟨v, Or.inl (Or.inl hv.1), hov⟩ e
  · rw [(ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g x).1 hx]
    exact invNebentypusAtPoint_loc_eq_one hcc hUw hm h g

theorem localFactor_eq_finrank_tamePlace {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) :
    fac f cc σw Uw L hp w = Module.finrank ℂ ↥(FixedVectorsOfSet (σw w) (Ucg (D := D) w)) := by
  obtain ⟨h1, h2⟩ := not_mem_of_mem_tamePlaces (n := n) h
  rw [← fix_S2 (σw w) (Uw w) _ (localLevel_eq_Ucg_of_mem_sdiff hcc hUw hm h)]
  unfold fac
  have hN : NebentypusEigenspace f cc w (σw w) (Uw w) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    simp only [NebentypusEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    intro u hu h1' g hg
    obtain rfl := eq_loc h1' hg
    have hgU : g ∈ Uw w := (mem_localLevel₂ hcc hUw hm g).2 ⟨hu, invNebentypusAtPoint_loc_eq_one hcc hUw hm h g⟩
    simp [inverseNebentypusValue, invNebentypusAtPoint_loc_eq_one hcc hUw hm h g, (ArtinGaloisProofs.LocalIrreducibility.memFix (σw w) (Uw w) v.1).1 v.2 g hgU]
  haveI : IsEmpty (ConditionIndex D n w) := ⟨fun k => by rcases k with k | ⟨k, -⟩ <;> [exact h1 k.down; exact h2 k.down]⟩
  rw [hN, iInf_of_empty, top_inf_eq]
  exact finrank_top ℂ _

end lev

theorem loc_back {ψ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : IsAlmostSphericalCuspForm φ) (hψ : IsAlmostSphericalCuspForm ψ) (hh : ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψ a) {w : RamanujanSelberg.Pl D.K}
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N} (h : ArtinGalois.Aut.Loc w φ σ) : ArtinGalois.Aut.Loc w ψ σ := by
  obtain ⟨-, T, hT, he, hy⟩ := h
  refine ⟨hψ.2, T, hT, he, fun y hy0 => ⟨(hy y hy0).1, ?_⟩⟩
  filter_upwards [(hy y hy0).2, sat_iff_ae hφ hψ hh] with u h1 h2 a ha
  exact h1 a ((h2 a).2 ha)

theorem common_fixed (hSm : ArtinGalois.Fam.F8B_lev.LocalComponentIsotypic) (hN : 0 < D.N) (hφ : IsAlmostSphericalCuspForm φ) (hl : ∀ w, ArtinGalois.Aut.Loc w φ (σw w))
    (T : Finset (RamanujanSelberg.Pl D.K))
    (h : ∀ w ∈ T, ∃ y : (σw w).V, y ≠ 0 ∧ ∀ k ∈ Ucg (D := D) w, (σw w).π k y = y) :
    ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ ∀ w ∈ T, ∀ k ∈ Ucg (D := D) w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g := by
  induction T using Finset.induction with
  | empty => exact ⟨φ, ArtinGaloisProofs.FamilyInductionBase.self_mem_space_of_spherical hφ.1 hφ.2, hφ.1.ne, by simp⟩
  | insert w T hw ih =>
    obtain ⟨ψ, hψ, hψ0, hψf⟩ := ih fun v hv => h v (Finset.mem_insert_of_mem hv)
    obtain ⟨j, hji, hje, hjy⟩ := (hSm D.K D.N φ ψ w (σw w) hN hφ (hl w) hψ hψ0).1
      (fun v => if v ∈ T then Ucg (D := D) v else ∅) (fun v => by
        split
        · exact fun k hk => (ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ v k).2 (ArtinGaloisProofs.BernsteinMaximalCompactElement.mem_GO_of_mem_Ucg hk)
        · exact Set.empty_subset _) (fun v _ k hk g => by
        by_cases hv : v ∈ T
        · exact hψf v hv k (by simpa [hv] using hk) g
        · simp [hv] at hk)
    obtain ⟨y, hy0, hyf⟩ := h w (Finset.mem_insert_self _ _)
    refine ⟨j y, (hjy y).1, fun e => hy0 (hji (e.trans (map_zero j).symm)), fun v hv k hk g => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [← hje, hyf k hk]
    · exact (hjy y).2 v (fun e => hw (e ▸ hv)) k (by simpa [hv] using hk) g

end ArtinGaloisProofs.GenEigenspaceTensorSums
