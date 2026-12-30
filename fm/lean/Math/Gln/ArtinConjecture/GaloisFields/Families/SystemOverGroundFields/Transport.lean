import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.FamiliesOfTransport
set_option autoImplicit false
open ArtinGalois.Fam (Base Datum F0 Lies DatumLiesOver Reach)
noncomputable section
namespace ArtinGaloisProofs.rk_sk

theorem reach_le {F F' : DworkFamily.St.Fld} (h : Reach F F') : F ≤ F' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨e, he⟩ := hs; exact ih.trans he.1

theorem ground_reach {F Ω F' : DworkFamily.St.Fld} (h : ArtinGalois.Data.Ground F Ω F') : Reach F F' := by
  obtain ⟨m, t, h0, hm, hs⟩ := h
  have key : ∀ k ≤ m, Reach (t 0) (t k) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).tail ((hs k hk).2)
  rw [← h0, ← hm]
  exact key m le_rfl

theorem nonempty_lies2_of_limitPrimesCompatible {B : Base} (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (hR : ReachK) (hP : PEx) (hN : NuEx) {D D' : Datum B}
    (hD : ArtinGalois.Fam.DatumOf Δ.d11 D) (hD' : ArtinGalois.Fam.DatumOf Δ.d11 D') (hre : Reach D.F D'.F) (hF : D.F ≤ D'.F)
    (ρ : Fin D'.r → Fin D.r) (hρ : LimitPrimesCompatible D D' hF ρ) : Nonempty (DatumLiesOver D D') := by
  obtain ⟨ν, hc, hW, hD2⟩ := hN B D D' hF ρ
  have hK : Reach D.K D'.K := by
    rw [hD.2.1, hD'.2.1]
    exact hR B Δ _ _ hre
  have hPP := hP B D D' hF (hD.2.2.1.trans hD'.2.2.1.symm) (hD.2.2.2.2.1.trans hD'.2.2.2.2.1.symm)
    ⟨_, hD.2.2.2.1, hD'.2.2.2.1⟩
  exact ⟨⟨hF, hK, hPP, ρ, hρ, ν, hc, hW, hD2⟩⟩

theorem transport (h1 : OneDatumEv) (h2 : PrimeReplacementOffUltrafilter) (hR : ReachK) (hP : PEx) (hRho : RhoEx) (hN : NuEx) : Transport := by
  intro B Δ D₀ A₀ hA₀ hD₀
  have one : ∀ F' : {F' // ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F'}, ∃ D : Datum B, D.F = F'.1 ∧ ArtinGalois.Fam.DatumOf Δ.d11 D ∧
      NnExt D₀ D ∧ (∃ (h : D₀.F ≤ D.F) (ρ : Fin D.r → Fin D₀.r), LimitPrimesCompatible D₀ D h ρ) ∧ HasOmegaNegOneDecomposition Δ D Set.univ := by
    intro F'
    obtain ⟨D, hF, hDo, hnn, hhr, hom⟩ := h1 B Δ D₀ A₀ hA₀ hD₀ F'.1 F'.2
    obtain ⟨D', hF', hDo', hnn', hhr', hom'⟩ := h2 B Δ D₀ A₀ hA₀ hD₀ D hDo hnn hhr hom
    exact ⟨D', hF'.trans hF, hDo', hnn', hhr', hom'⟩
  choose D hF hDo hnn hhr hom using one
  have hD₀o : ArtinGalois.Fam.DatumOf Δ.d11 D₀ := hA₀.1
  refine ⟨{F' // ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F'}, D, hDo, fun F' hg => ⟨⟨F', hg⟩, hF _⟩, ?_, ?_, hnn, ?_⟩
  · intro i
    obtain ⟨h, ρ, hρ⟩ := hhr i
    have hre : Reach D₀.F (D i).F := by
      rw [hD₀, hF i]
      exact ground_reach i.2
    exact nonempty_lies2_of_limitPrimesCompatible Δ hR hP hN hD₀o (hDo i) hre h ρ hρ
  · intro i i' hre
    obtain ⟨h, ρ, hρ⟩ := hhr i
    obtain ⟨h', ρ', hρ'⟩ := hhr i'
    have hle := reach_le hre
    obtain ⟨ρ'', hρ''⟩ := hRho B Δ D₀ (D i) (D i') h h' hle ρ ρ' hD₀o (hDo i) (hDo i') hρ hρ'
    exact nonempty_lies2_of_limitPrimesCompatible Δ hR hP hN (hDo i) (hDo i') hre hle ρ'' hρ''
  · intro i a n P hPl
    exact hom i a n (Set.mem_univ n) P hPl

theorem main (h1 : OneDatumEv) (h2 : PrimeReplacementOffUltrafilter) (hR : ReachK) (hP : PEx) (hRho : RhoEx) (hN : NuEx) : ArtinGalois.ReciprocityTheoremAssembly.N_K_sk := by
  intro _
  exact of_transport (transport h1 h2 hR hP hRho hN)

end ArtinGaloisProofs.rk_sk
