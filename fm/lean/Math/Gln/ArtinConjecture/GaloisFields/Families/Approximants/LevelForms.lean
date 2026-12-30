import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.Approximants
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InfinitesimalCharacter.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Induction
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.FiniteOrderExponents
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.SphericalForms
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField Filter
namespace ArtinGaloisProofs.ZApU_f
open ArtinGalois.Fam

variable {B : Base} {D : Datum B}

def stepWeights₂ (B : Base) : Finset ℤ := (ArtinGalois.Data.stepWeights B.b B.κ).toFinset

theorem n_pos : 0 < D.N := by show 0 < B.p; have := B.h7; omega

theorem n_odd : Odd D.N := by
  show Odd B.p
  exact ⟨B.b, B.hp⟩

theorem inf_of {χ : Arith D} (hm : ∀ τ, χ.m τ = 0) {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : HasWt (lamOf χ) φ)
    (cu : RamanujanSelberg.IsCuspForm φ) (sp : ArtinGalois.Aut.Sph φ) (σ : D.K →+* ℂ) :
    ∃ ψ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) ∧
      RamanujanSelberg.HasInfinitesimalCharacter σ ψ ((stepWeights₂ B).val.map fun k : ℤ => (k : ℂ) - ((0 : ℝ) : ℂ)) := by
  have par : ∀ τ, parOf (lamOf χ) τ = (ArtinGalois.Data.stepWeights B.b B.κ).map fun a => (2 * a, (0 : ℂ)) := fun τ => by
    have : D.N = _ := B.hp
    simp only [parOf, ArtinGalois.Data.stepWeights, Multiset.map_map]
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _) (fun a _ => (B.b - a.1 : ℤ))
      (by simp; omega) (by simp [Fin.ext_iff]) (fun a h => ?_) (by simp [RegularWeightTuple.a, lamOf, basic, hm, mul_comm])
    have := Finset.mem_Icc.1 (Finset.mem_def.2 h)
    exact ⟨⟨(B.b - a).toNat, by omega⟩, Finset.mem_univ_val _, by dsimp only; omega⟩
  have cx : (InfinitePlace.mk σ).IsComplex :=
    ⟨σ, fun r => IsTotallyComplex.complexEmbedding_not_isReal _ (r.comp (IntermediateField.inclusion D.hEK).toRingHom), rfl⟩
  obtain ⟨ψ, mem, ne, this⟩ := (ArtinGaloisProofs.InfinitesimalCharacterParameters.pos_case _ _ n_pos φ cu sp).2 _ cx
    ((ArtinGalois.Data.stepWeights B.b B.κ).map fun a => (2 * a, (0 : ℂ))) (by
      obtain ⟨τ, a | a⟩ := ArtinSoluble.Main.LayerFamilies.above (InfinitePlace.mk σ).embedding
      · exact par τ ▸ (h _ cx τ).1 a
      · rw [← ArtinSoluble.Main.LayerFamilies.step_neg]; simpa [par] using (h _ cx τ).2 a)
  have s1 := (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds D.K D.N φ n_pos ⟨cu, sp⟩ ψ mem ne).1.1
  refine ⟨ψ, s1, ArtinGaloisProofs.B3span.eventually_satake_of_mem_spanOfForm mem, ?_⟩
  rw [stepWeights₂, Multiset.toFinset_val, Multiset.Nodup.dedup (s := ArtinGalois.Data.stepWeights _ _)
    ((Finset.nodup _).map (mul_left_injective₀ (by have := B.hκ; omega)))]
  obtain e | e := InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk σ).mk_embedding
  · simpa [e, AutomorphicRepresentationsGL.pz] using this.1
  · rw [← ArtinSoluble.Main.LayerFamilies.step_neg]; simpa [e, AutomorphicRepresentationsGL.antiholomorphicExponents, neg_div] using this.2

theorem exists_isOf {n : ℕ} {χ : Arith D} (hμ : IsOfFinOrder χ.μ) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsForm n χ φ) :
    ∃ π : ArtinSoluble.Z.Form, ArtinGalois.ZW.IsOf π φ := by
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.F8t_cl.exists_off D n
  have sp : ArtinGalois.Aut.Sph φ := (hF.2.2.2.1 w hw).1
  have cu : RamanujanSelberg.IsCuspForm φ := hF.1
  have hm : ∀ τ, χ.m τ = 0 := ArtinGaloisProofs.IsobaricFromComparison.m_eq_zero χ hμ
  refine ⟨⟨D.K, ⟨D.N, n_pos (D := D), φ, cu⟩, 0, n_odd (D := D), sp, fun _ => stepWeights₂ B,
    fun σ => inf_of hm hF.2.2.1 cu sp σ⟩, ?_⟩
  unfold ArtinGalois.ZW.IsOf
  exact ⟨n_pos (D := D), cu, n_odd (D := D), sp, _, _, rfl⟩

end ArtinGaloisProofs.ZApU_f
