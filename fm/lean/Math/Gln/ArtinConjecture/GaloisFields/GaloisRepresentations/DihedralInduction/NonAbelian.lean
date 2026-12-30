import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.SeparatingElement

set_option autoImplicit false
open ArtinGalois.Fam ArtinGaloisProofs.F8E_8a Polynomial Filter Topology NumberField IsDedekindDomain
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Rep)

theorem ArtinGalois.Fam.dihedralInduction_nonAbelian : ArtinGalois.Fam.EisensteinLocusFourthImplication := by
  intro _ _ _ hN B D A η hη K1 _ hR H hH
  have := A.finiteDimensional_Mt
  obtain ⟨hK, σ, hσ, hc, hω⟩ := hR
  obtain ⟨h, hh, hne⟩ := exists_good A η hη hK hσ hc hω
  obtain ⟨w, P, f, hw, hf, ht⟩ := (hN B.p K1).2 σ hσ h ((mem_G0 A hK).1 hh).1
  have hg : σ * h * σ⁻¹ * h⁻¹ ∈ G0 A K1 := mul_mem (rot_mem A hK hσ hc hω hh) (inv_mem hh)
  have ho : IsOpen (G0 A K1 : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen (K1 ⊔ A.Mt)
  refine ⟨w, fun m => al A η (f m)⁻¹, hw, ?_, fun h0 => hne ?_⟩
  · have hev : ∀ᶠ m in atTop, ∀ Q g, Lies Q (w m) → DworkFamily.St.IsFrob K1 Q g →
        H (w m) = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g⁻¹).val.charpolyRev :=
      (hw.1.tendsto_cofinite.mono_left Nat.cofinite_eq_atTop.ge).eventually hH
    filter_upwards [hev, ht.eventually (ho.mem_nhds hg)] with m h1 h2
    rw [h1 _ _ (hf m).1 (hf m).2, ind_val A η hK h2, charpolyRev_diag]
  · have hc' : ContinuousOn (fun g => ProperSubsetEulerProduct (al A η g)) (G0 A K1 : Set AbsGaloisRat) :=
      continuousOn_finsetProd _ fun J _ =>
        continuousOn_const.sub (continuousOn_finsetProd _ fun a _ => continuousOn_inducedEntry A η hη hK a)
    exact tendsto_nhds_unique (((hc'.continuousAt (ho.mem_nhds hg)).tendsto).comp ht) h0
