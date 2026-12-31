import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.DoublingEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnitaryGroupBlocks
open Matrix ArtinGalois.UnitaryWeilRepresentation ArtinGalois.TEis ArtinGalois.TEisG ArtinGalois.TEisA ArtinGalois.UGrp MeasureTheory Topology

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ}

instance scA : SecondCountableTopology (ArtinGalois.UGrp.A Kp) := GT.San.Xi.secondCountableTopology

def hQ {R : Type} [CommRing R] [TopologicalSpace R] {a : R} : Q R a ≃ₜ R × R where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

instance scQ {R : Type} [CommRing R] [TopologicalSpace R] [SecondCountableTopology R] {a : R} :
    SecondCountableTopology (Q R a) := (hQ (a := a)).secondCountableTopology

theorem cont_mk {R : Type} [CommRing R] [TopologicalSpace R] {a : R} {X : Type} [TopologicalSpace X] {f : X → Q R a}
    (h1 : Continuous fun x => (f x).re) (h2 : Continuous fun x => (f x).im) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

instance scH (D : Datum Kp (Fin N)) : SecondCountableTopology (ArtinGalois.UGrpF.ud D).H :=
  TopologicalSpace.secondCountableTopology_induced (ArtinGalois.UGrpF.ud D).H _ (ArtinGalois.UGrpF.coA D)

instance borelSpace_doublingGroup (D : Datum Kp (Fin N)) : BorelSpace (ArtinGalois.UGrpF.ud D).H := ⟨rfl⟩

theorem continuous_adelicCoordinates (D : Datum Kp (Fin N)) : Continuous fun g : (ArtinGalois.UGrpF.ud D).H => ArtinGalois.UGrpF.coA D g :=
  @continuous_induced_dom _ _ (ArtinGalois.UGrpF.coA D) _

theorem ent_cont (D : Datum Kp (Fin N)) (i j : Fin N) :
    Continuous fun g : (ArtinGalois.UGrpF.ud D).H => (g : UnitaryAdelicPoints₂ D).1.1 i j := by
  apply cont_mk
  · exact (continuous_fst.comp ((continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp (continuous_adelicCoordinates D)))))
  · exact (continuous_snd.comp ((continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp (continuous_adelicCoordinates D)))))

theorem entInv_cont (D : Datum Kp (Fin N)) (i j : Fin N) :
    Continuous fun g : (ArtinGalois.UGrpF.ud D).H => ((g : UnitaryAdelicPoints₂ D).1⁻¹).1 i j := by
  apply cont_mk
  · exact (continuous_fst.comp ((continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp (continuous_adelicCoordinates D)))))
  · exact (continuous_snd.comp ((continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp (continuous_adelicCoordinates D)))))

theorem val_cont (D : Datum Kp (Fin N)) :
    Continuous fun g : (ArtinGalois.UGrpF.ud D).H => (g : UnitaryAdelicPoints₂ D).1 := by
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i => continuous_pi fun j => ent_cont D i j,
    continuous_pi fun i => continuous_pi fun j => entInv_cont D i j⟩

theorem blk_cont (D : Datum Kp (Fin N)) :
    Continuous fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H => ArtinGalois.TDblG3.blk (p.1 : UnitaryAdelicPoints₂ D).1 (p.2 : UnitaryAdelicPoints₂ D).1 := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [ArtinGalois.TDblG3.blk, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · exact (ent_cont D i j).comp continuous_fst
    · exact continuous_const
    · exact continuous_const
    · exact (ent_cont D i j).comp continuous_snd
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [ArtinGalois.TDblG3.blk, Units.inv_mk, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact (entInv_cont D i j).comp continuous_fst
    · exact continuous_const
    · exact continuous_const
    · exact (entInv_cont D i j).comp continuous_snd

theorem iota_cont (D : Datum Kp (Fin N)) (M : GL (Fin N ⊕ Fin N) (QuadraticExtensionField D.d)) (y : GL (Fin N ⊕ Fin N) (QuadraticAdeleRing D.d)) :
    Continuous fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H => y * ArtinGalois.TDblG3.iota D M (p.1 : UnitaryAdelicPoints₂ D).1 (p.2 : UnitaryAdelicPoints₂ D).1 := by
  unfold ArtinGalois.TDblG3.iota
  exact continuous_const.mul ((continuous_const.mul (blk_cont D)).mul continuous_const)

theorem term_cont (D : Datum Kp (Fin N)) (M : GL (Fin N ⊕ Fin N) (QuadraticExtensionField D.d)) (ω : QuadraticExtensionField D.d)
    (hM : dag (cK D.d) M.1 * ArtinGalois.UnitaryWeilRepresentation.J N * M.1 = ω • fromBlocks D.H 0 0 (-D.H))
    {χ : (QuadraticAdeleRing D.d)ˣ →* ℂˣ} (F : HolFam D.d N χ) (s : ℂ) (y : GL (Fin N ⊕ Fin N) (QuadraticAdeleRing D.d)) (hy : y ∈ DoubledUnitaryGroup (cA D.d) N) :
    Continuous fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H =>
      F.f s (y * ArtinGalois.TDblG3.iota D M (p.1 : UnitaryAdelicPoints₂ D).1 (p.2 : UnitaryAdelicPoints₂ D).1) := by
  have h := (F.cont s).comp (Continuous.subtype_mk (iota_cont D M y)
    (fun p => (DoubledUnitaryGroup (cA D.d) N).mul_mem hy (iota_mem D M ω hM p.1 p.2)))
  exact h

instance ctQ (d : Kp) : Countable (QuadraticExtensionField d) :=
  Function.Injective.countable (f := fun z : QuadraticExtensionField d => (z.re, z.im)) (fun a b h => by
    simp only [Prod.mk.injEq] at h; exact QuadraticAlgebra.ext h.1 h.2)

instance countable_generalLinearGroup (d : Kp) : Countable (GL (Fin N ⊕ Fin N) (QuadraticExtensionField d)) := by
  haveI : Countable (Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (QuadraticExtensionField d)) :=
    inferInstanceAs (Countable (Fin N ⊕ Fin N → Fin N ⊕ Fin N → QuadraticExtensionField d))
  exact Function.Injective.countable (f := fun g : GL (Fin N ⊕ Fin N) (QuadraticExtensionField d) => g.1) (fun a b h => Units.ext h)

instance countableCosets (d : Kp) : Countable (Cosets d N) := by
  unfold Cosets; infer_instance

theorem continuous_matrix_mul_apply {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {n : Type} [Fintype n] {f g : X → Matrix n n R} (hf : ∀ i j, Continuous fun x => f x i j)
    (hg : ∀ i j, Continuous fun x => g x i j) (i j : n) : Continuous fun x => (f x * g x) i j := by
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ => (hf i k).mul (hg k j)

instance cmH (D : Datum Kp (Fin N)) : ContinuousMul (ArtinGalois.UGrpF.ud D).H := by
  refine ⟨?_⟩
  show @Continuous _ _ _ (ArtinGalois.UGrpF.topA D) fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H => (p.1 * p.2 : UnitaryAdelicPoints₂ D)
  refine continuous_induced_rng.2 ?_
  refine Continuous.prodMk (continuous_pi fun i => continuous_pi fun j => ?_) (continuous_pi fun i => continuous_pi fun j => ?_)
  · have h := continuous_matrix_mul_apply (f := fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H => (p.1 : UnitaryAdelicPoints₂ D).1.1)
      (g := fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H => (p.2 : UnitaryAdelicPoints₂ D).1.1)
      (fun i j => (ent_cont D i j).comp continuous_fst) (fun i j => (ent_cont D i j).comp continuous_snd) i j
    exact (continuous_re.comp h).prodMk (continuous_im.comp h)
  · have h := continuous_matrix_mul_apply (f := fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H => ((p.2 : UnitaryAdelicPoints₂ D).1⁻¹).1)
      (g := fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H => ((p.1 : UnitaryAdelicPoints₂ D).1⁻¹).1)
      (fun i j => (entInv_cont D i j).comp continuous_snd) (fun i j => (entInv_cont D i j).comp continuous_fst) i j
    exact (continuous_re.comp h).prodMk (continuous_im.comp h)

end ArtinGaloisProofs.UnitaryGroupBlocks
