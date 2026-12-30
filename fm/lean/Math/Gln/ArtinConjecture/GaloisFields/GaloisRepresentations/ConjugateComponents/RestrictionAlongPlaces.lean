import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.Completions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_conj
open LocalCorrespondence (lf WD)

section loc
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem q_eq (hL : LocalCorrespondence.LLC) (hG : IsGalois F K) {v : RamanujanSelberg.Pl F} {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w))
    (e' : LocalCorrespondence.Ext (lf v) (lf w')) (he : e.Over) (he' : e'.Over) : (lf w).q = (lf w').q := by
  have hD := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hL F K
  obtain ⟨⟨e0, he0⟩, h0⟩ := hD w
  obtain ⟨⟨e1, he1⟩, h1⟩ := hD w'
  have u0 := ArtinGaloisProofs.e_r1.under_of_over e he
  have u1 := ArtinGaloisProofs.e_r1.under_of_over e' he'
  rw [(h0 e0 he0).2, (h1 e1 he1).2, u0, u1]
  congr 1
  have := hG
  have : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← u0]; rfl⟩
  have : w'.asIdeal.LiesOver v.asIdeal := ⟨by rw [← u1]; rfl⟩
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal w.asIdeal w'.asIdeal (K ≃ₐ[F] K)

theorem hs_eq (hL : LocalCorrespondence.LLC) (hG : IsGalois F K) {v : RamanujanSelberg.Pl F} {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w))
    (e' : LocalCorrespondence.Ext (lf v) (lf w')) (he : e.Over) (he' : e'.Over) : WeilGroupImageSet e = WeilGroupImageSet e' := by
  have hq := q_eq hL hG e e' he he'
  exact Set.Subset.antisymm (hs_sub e e' hq (exists_algebraMap_eq_of_over hG e e' he he'))
    (hs_sub e' e hq.symm (exists_algebraMap_eq_of_over hG e' e he' he))

theorem clause1 (hL : LocalCorrespondence.LLC) (hG : IsGalois F K) {v : RamanujanSelberg.Pl F} {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w))
    (e' : LocalCorrespondence.Ext (lf v) (lf w')) (he : e.Over) (he' : e'.Over) {m : ℕ} {Z : WD (lf v) m} {Y : WD (lf w) m}
    {Y' : WD (lf w') m} (hY : WD.IsRes e Z Y) (hY' : WD.IsRes e' Z Y') {n : ℕ} {V : WD (lf v) n}
    {T : WD (lf w) n} {T' : WD (lf w') n} (hT : WD.IsRes e V T) (hT' : WD.IsRes e' V T') :
    ArtinGalois.EL.hom T Y = ArtinGalois.EL.hom T' Y' := by
  have hs : ∀ {y : LocalCorrespondence.LF} (f : LocalCorrespondence.Ext (lf v) y) (w' : y.W), ∃ w, f.Im w' w :=
    fun f w' => (hL.2.1.2.1 _ _ f w').exists
  rw [hom_res e (hs e) hT hY, hom_res e' (hs e') hT' hY', hs_eq hL hG e e' he he']

end loc
end ArtinGaloisProofs.e_conj
