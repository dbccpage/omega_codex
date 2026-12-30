import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.DeterminantChebotarev.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def DetIsProP : Prop := ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  IsGround C k → Good C k w ι Tw g₁ e t f → ∀ (h : f.n = C.N) (r : DworkFamily.St.Rep p C.N), ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r) →
    ∀ g ∈ DworkFamily.St.Gal k, ‖(↑(r g) : Matrix (Fin C.N) (Fin C.N) (DworkFamily.St.Ql p)).det - 1‖ < 1

theorem detIsProP_holds : DetIsProP (p := p) := by
  intro C k _ _ w ι Tw g₁ e t f _ hG h r hbel g hg
  have hdet : ∀ {m n : ℕ} (h : m = n) (r : DworkFamily.St.Rep p n) (g : DworkFamily.St.AbsGaloisRat),
      (ArtinGalois.BMid.castRepDimension h r g).val.det = (r g).val.det := by
    intro m n h r g; subst h; rfl
  rw [← hdet h r g]
  refine ArtinAllFieldsProofs.DeterminantChebotarev.det_pro_p k ι f _ hbel (↑Tw.S) (Finset.finite_toSet _) (fun v hv hsp hp => ?_) g hg
  have hs := hG.mem.2.2.1 ⟨v, fun hm => hv (Finset.mem_coe.2 hm)⟩
  refine ⟨_, hs, ?_⟩
  have h1 := hG.cong.split v (fun hm => hv (Finset.mem_coe.2 hm)) hsp hp _ hs C.N
  have ht : (triv C.b v).card = C.N := by simp [triv]
  have hc : (t ⟨v, fun hm => hv (Finset.mem_coe.2 hm)⟩).card = C.N := hs.1.trans h
  have ecard : ∀ s : Multiset ℂ, s.esymm s.card = s.prod := by
    intro s
    simp [Multiset.esymm]
  rw [show (triv C.b v).esymm C.N = 1 by
      rw [← ht, ecard]
      exact ArtinAllFieldsProofs.DeterminantChebotarev.triv_prod C.b _ (by simp [RamanujanSelberg.q, Ideal.absNorm_eq_zero_iff, v.ne_bot]),
    ← hc, ecard, map_sub, map_one] at h1
  exact h1

end ArtinAllFieldsProofs.EligibleFormCount.Count
