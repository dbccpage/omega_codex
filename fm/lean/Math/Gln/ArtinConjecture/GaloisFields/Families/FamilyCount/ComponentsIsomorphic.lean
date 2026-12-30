import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.SatakeComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem member_sph {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) : ArtinGalois.Aut.Sph f.φ :=
  hm.1.2.2.1

theorem member_n {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) : f.n = Tw.N :=
  hm.1.1

theorem comp_ex (tr : Tree) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (w : RamanujanSelberg.Pl k) :
    ∃ σ, ArtinGalois.Aut.Loc w f.φ σ := by
  obtain ⟨a, ε, r, hL⟩ := tr.llc.2.2.1
  obtain ⟨σ, hσ, -⟩ := ((tr.compF a ε r hL k f hs).1 w).1
  exact ⟨σ, hσ⟩

theorem comp_uniq (tr : Tree) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (w : RamanujanSelberg.Pl k) {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n}
    (h : ArtinGalois.Aut.Loc w f.φ σ) (h' : ArtinGalois.Aut.Loc w f.φ σ') : LocalCorrespondence.Irr.Iso σ σ' := by
  obtain ⟨a, ε, r, hL⟩ := tr.llc.2.2.1
  exact ((tr.compF a ε r hL k f hs).1 w).2 σ σ' h h'

theorem key_iso (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f1 f2 : RamanujanSelberg.Form k}
    (hm1 : Tw.Member e t f1) (hm2 : Tw.Member e t f2) (h1 : f1.n = Tw.N) (h2 : f2.n = Tw.N) (w : RamanujanSelberg.Pl k)
    (σ1 : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f1.n) (σ2 : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f2.n) (l1 : ArtinGalois.Aut.Loc w f1.φ σ1)
    (l2 : ArtinGalois.Aut.Loc w f2.φ σ2) :
    LocalCorrespondence.Irr.Iso (h1 ▸ σ1 : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (h2 ▸ σ2 : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) := by
  have hsat : ∀ u ∉ Tw.S, ∃ a, RamanujanSelberg.Sat u f1.φ a ∧ RamanujanSelberg.Sat u f2.φ a :=
    fun u hu => ⟨t ⟨u, hu⟩, hm1.2.2.1 ⟨u, hu⟩, hm2.2.2.1 ⟨u, hu⟩⟩
  have hs2 := member_sph hm2
  obtain ⟨n1, p1, φ1, c1⟩ := f1
  obtain ⟨n2, p2, φ2, c2⟩ := f2
  simp only at h1 h2 σ1 σ2 l1 l2 hsat hs2 ⊢
  subst h1
  subst h2
  have l1' := loc_of_sat c2.ne hs2 Tw.S hsat l1
  exact comp_uniq tr ⟨_, p2, φ2, c2⟩ hs2 w l1' l2

end ArtinGaloisProofs.FamilyCount
