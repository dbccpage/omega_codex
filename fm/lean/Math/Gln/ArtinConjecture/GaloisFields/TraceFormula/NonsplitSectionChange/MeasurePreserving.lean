import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.Continuity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
set_option autoImplicit false
set_option maxHeartbeats 1600000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem continuous_baseFieldCoordProdEquiv : Continuous (baseFieldCoordProdEquiv Q n r j) := by
  have he := cont_e Q
  refine continuous_prodMk.2 ⟨continuous_prodMk.2 ⟨?_, continuous_prodMk.2 ⟨?_, continuous_prodMk.2 ⟨?_, ?_⟩⟩⟩, ?_⟩
  · exact continuous_pi fun a => (continuous_apply _).congr fun b => (baseFieldCoordProdEquiv_fst_fst Q b a).symm
  · exact continuous_pi fun p => (continuous_apply _).congr fun b => (baseFieldCoordProdEquiv_fst_snd_fst Q b p).symm
  · refine continuous_pi fun p => ?_
    have : Continuous fun b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K =>
        Q.e.f (b (.inl (.inr (.inr (.inl (.inl p)))))) + Q.δv * Q.e.f (b (.inl (.inr (.inr (.inl (.inr p)))))) := by fun_prop
    exact this.congr fun b => (baseFieldCoordProdEquiv_fst_snd_snd_fst Q b p).symm
  · refine continuous_pi fun z => ?_
    have : Continuous fun b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K =>
        Q.e.f (b (.inl (.inr (.inr (.inr (.inl z)))))) + Q.δv * Q.e.f (b (.inl (.inr (.inr (.inr (.inr z)))))) := by fun_prop
    exact this.congr fun b => (baseFieldCoordProdEquiv_fst_snd_snd_snd Q b z).symm
  · refine continuous_pi fun t => ?_
    have : Continuous fun b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K =>
        Q.e.f (b (.inr (.inl t))) + Q.δv * Q.e.f (b (.inr (.inr t))) := by fun_prop
    exact this.congr fun b => (baseFieldCoordProdEquiv_snd Q b t).symm

theorem continuous_baseFieldCoordEquiv_symm (J : ℕ) : Continuous (baseFieldCoordEquiv Q n r J).symm := by
  refine continuous_pi fun i => ?_
  rcases i with a | p | ((p | p) | (z | z))
  · exact ((continuous_apply a).comp continuous_fst).congr fun P => (baseFieldCoordEquiv_symm_inl Q J P a).symm
  · exact ((continuous_apply p).comp (continuous_fst.comp continuous_snd)).congr fun P => (baseFieldCoordEquiv_symm_inr_inl Q J P p).symm
  · exact ((re_cont Q).comp ((continuous_apply p).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).congr
      fun P => (baseFieldCoordEquiv_symm_inr_inr_inl Q J P p).1.symm
  · exact ((im_cont Q).comp ((continuous_apply p).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).congr
      fun P => (baseFieldCoordEquiv_symm_inr_inr_inl Q J P p).2.symm
  · exact ((re_cont Q).comp ((continuous_apply z).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).congr
      fun P => (baseFieldCoordEquiv_symm_inr_inr_inr Q J P z).1.symm
  · exact ((im_cont Q).comp ((continuous_apply z).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).congr
      fun P => (baseFieldCoordEquiv_symm_inr_inr_inr Q J P z).2.symm

theorem Gm_cont (hrj : r < j) (x : Fin r → Q.x.K) : Continuous fun b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K => SectionChangeInCoords Q x b :=
  (continuous_baseFieldCoordEquiv_symm Q (j - 1)).comp ((Psi_cont Q (n := n) hrj x).comp (continuous_baseFieldCoordProdEquiv Q))

theorem Psi_mp (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) :
    MeasurePreserving (Psi Q x) ((Q.muJ n r j).prod (Measure.pi fun _ => Q.Dx.dx)) (Q.muJ n r (j - 1)) := by
  set e := eps hrj hjn
  let cf : (BaseFieldSectionIndex n r (j - 1) → Q.y.K) → BaseFieldSectionIndex n r (j - 1) → Q.y.K := fun a i => a i - SectionChangeInCoords Q x (fun s => a (e.symm s)) i
  have hc : Continuous cf := by
    refine continuous_pi fun i => (continuous_apply i).sub ((continuous_apply i).comp ((Gm_cont Q hrj x).comp ?_))
    exact continuous_pi fun s => continuous_apply _
  have hd : ∀ a a' : BaseFieldSectionIndex n r (j - 1) → Q.y.K, ∀ i, (∀ t, lev n r j t < lev n r j i → a t = a' t) → cf a i = cf a' i := by
    intro a a' i h
    have := sub_sectionChangeInCoords_congr Q h2r hrj hjn x (fun s => a (e.symm s)) (fun s => a' (e.symm s)) i
      (fun t ht => by show a (e.symm (e t)) = a' (e.symm (e t)); rw [Equiv.symm_apply_apply]; exact h t ht)
    rw [Equiv.symm_apply_apply] at this
    exact this
  have hsh := ArtinGaloisProofs.InertUnramifiedVector.shear Q.Dy.dx (lev n r j) cf hc hd
  have hR := MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) => Q.Dy.dx) e)
  have hall := (measurePreserving_baseFieldCoordEquiv Q n r (j - 1)).comp (hsh.comp (hR.comp (MeasurePreserving.symm _ (measurePreserving_baseFieldCoordProdEquiv Q n r j))))
  convert hall using 1
  funext q
  simp only [Function.comp]
  have e1 : ∀ b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K,
      (MeasurableEquiv.piCongrLeft (fun _ : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) => Q.y.K) e).symm b = fun i => b (e i) := by
    intro b; funext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [e1]
  simp only [cf, sub_sub_cancel, Equiv.apply_symm_apply]
  show Psi Q x q = baseFieldCoordEquiv Q n r (j - 1) (SectionChangeInCoords Q x (fun s => ((baseFieldCoordProdEquiv Q n r j).symm q) s))
  rw [SectionChangeInCoords, MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
