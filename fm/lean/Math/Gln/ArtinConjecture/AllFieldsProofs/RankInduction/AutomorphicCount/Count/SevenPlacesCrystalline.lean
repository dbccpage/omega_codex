import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PlaceConventions
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CrystallineAtPlaces.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def CrystallineAtSignedPlaces : Prop := EmbeddingInducesPrime (p := p) → ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  IsGround C k → Good C k w ι Tw g₁ e t f → ∀ (h : f.n = C.N) (r : DworkFamily.St.Rep p C.N), ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r) →
    ∀ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 → ∃ (v : RamanujanSelberg.Pl k) (a : Multiset ℂ), IsPlaceInducedBy C k g v ∧ v ∉ Tw.S ∧ RamanujanSelberg.Sat v f.φ a ∧
      DworkFamily.St.IsCrystallineRep (localGaloisGroupAt C k g) (at' C r g) ∧ ∃ rW, PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g) (at' C r g) rW 0 ∧
        ∀ γ ∈ localGaloisGroupAt C k g, ∀ m : ℕ, PadicHodge.Deg γ 0 m → RamanujanSelberg.q v = (p : ℝ) ^ m →
          (rW γ).charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom

theorem seven_crys : CrystallineAtSignedPlaces (p := p) := by
  intro br C k _ _ w ι Tw g₁ e t f ground good h r bel g _ hs
  obtain ⟨P, hP, hp, hj, hpl, hloc, hat⟩ := br C k g
  let v : RamanujanSelberg.Pl k := ⟨P.under (𝓞 k), inferInstance, fun z => by
    have m : (p : 𝓞 k) ∈ P.under (𝓞 k) := by rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hp
    rw [z, Ideal.mem_bot] at m
    exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 m)⟩
  have hv : IsPlaceInducedBy C k g v := (hpl v).2 rfl
  have hS : v ∉ Tw.S := ArtinAllFieldsProofs.LocalCrystallineSign.notMem_S (fun x hx => (ground.le x hx).2.2) ground.real good.tw.sf good.tw.sd
    good.tw.v1.2.1 hs hv
  have ha : RamanujanSelberg.Sat v f.φ (t ⟨v, hS⟩) := good.mem.2.2.1 ⟨v, hS⟩
  obtain ⟨hc, hw⟩ := ArtinAllFieldsProofs.LocalCrystallineSign.crys_frob ι f h r P _ v _ bel hP hp hj rfl ha
  rw [hloc, show DworkFamily.St.pullbackToLocalGalois (C.B.j.comp (toAbsoluteGalois p g).toAlgHom.toRingHom) r = at' C r g from funext (hat C.N r)] at hc hw
  exact ⟨v, t ⟨v, hS⟩, hv, hS, ha, hc, hw⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
