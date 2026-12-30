import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGalois.Fam.F8f_ord
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)
open LocalCorrespondence (lf)

def EmbCount : Prop := LocalCorrespondence.LLC → ∀ (p : ℕ) [Fact p.Prime] (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K')
    (w : RamanujanSelberg.Pl K) (w' : RamanujanSelberg.Pl K') (e : LocalCorrespondence.Ext (lf w) (lf w')), PlaceLiesAbove w' w → EOv h e →
    Nat.card {ι : K' →+* Ql p // Ind ι w'} = e.deg * Nat.card {ι : K →+* Ql p // Ind ι w}

def N_join : Prop := EmbCount → ArtinGalois.Fam.F8T_form.BaseChangeOrdinary
end ArtinGalois.Fam.F8f_ord
