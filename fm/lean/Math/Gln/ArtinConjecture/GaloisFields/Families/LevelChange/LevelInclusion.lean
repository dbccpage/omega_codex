import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.UProductFactorisation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.levIncl_holds : ArtinGalois.Fam.LevIncl := by
  unfold ArtinGalois.Fam.LevIncl
  intro B D c W0 πU hπU n 𝔞 _ cc hop hop' ψT ψU ψP ψM hψ ψT' ψU' ψP' ψM' hψ'
  letI : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} :=
    (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  let l := (Finset.univ : Finset {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}).toList
  have hl : ∀ a, a ∈ l := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
  have nw := ArtinGalois.Fam.distinctPlacesCommuteAllBases_holds B D c W0 n 𝔞 (cc + 1)
  have opU : ∀ a, ArtinGalois.Fam.IsLocalOperatorOnDomain D c W0 n 𝔞 (cc + 1) a.1 (ψU' a) := fun a => Or.inr (Or.inl ⟨a.2, πU a, hψ'.2.1 a⟩)
  have hcU : ∀ a b, ψU' a ≫ ψU' b = ψU' b ≫ ψU' a := by
    intro a b
    by_cases hab : b = a
    · rw [hab]
    · exact nw (ψU' a) (ψU' b) a.1 hop' (opU a) (Or.inl ⟨b.1, fun h => hab (Subtype.ext h), opU b⟩)
  let Fd := l.foldr (fun w g => ψU' w ≫ g) (𝟙 _)
  let R : ArtinGaloisProofs.LevelInclusion.UProductDescentData hop hop' :=
    { πU := πU, hπU := hπU, ψU' := ψU', hψ := hψ'.2.1, Fd := Fd,
      hlast := fun a => ArtinGaloisProofs.LevelInclusion.fold_last ψU' hcU l a (hl a), l := l, hl := hl }
  have hUc : ∀ w, ψU w ≫ ArtinGaloisProofs.LevelInclusion.incl hop hop' = ArtinGaloisProofs.LevelInclusion.incl hop hop' ≫ ψU' w :=
    fun w => ArtinGaloisProofs.LevelInclusion.U_comm hop hop' w.2 (hψ.2.1 w) (hψ'.2.1 w)
  have hFd : ∀ X' : ArtinGalois.Fam.CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ ArtinGalois.Fam.CoefficientModuleCochains W0 n 𝔞 (cc + 1),
      (∀ a, X' ≫ ψU' a = ψU' a ≫ X') → X' ≫ Fd = Fd ≫ X' :=
    fun X' h => ArtinGaloisProofs.LevelInclusion.fold_comm ψU' X' l (fun a _ => h a)
  have offP : ∀ (w : RamanujanSelberg.Pl D.K), ¬ D.LiesAbovePlaceSet₂ D.P w → ∀ X', ArtinGalois.Fam.IsLocalOperatorOnDomain D c W0 n 𝔞 (cc + 1) w X' →
      ∀ a : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, X' ≫ ψU' a = ψU' a ≫ X' := by
    intro w hw X' hX a
    exact nw X' (ψU' a) w hop' hX (Or.inl ⟨a.1, fun h => hw (h ▸ a.2), opU a⟩)
  refine ⟨ArtinGaloisProofs.LevelInclusion.incl hop hop', ArtinGaloisProofs.LevelInclusion.uProductDescentHom R, l, l, ?_, ArtinGaloisProofs.LevelInclusion.rho_incl R, ?_, ?_, ?_, ?_⟩
  · apply ArtinGaloisProofs.LevelInclusion.incl_cancel hop hop'
    rw [Category.assoc, ArtinGaloisProofs.LevelInclusion.rho_incl]
    exact (ArtinGaloisProofs.LevelInclusion.fold_incl ψU ψU' _ hUc l).symm
  · intro w i
    have h1 := ArtinGaloisProofs.LevelInclusion.T_comm hop hop' w.2 (i.val + 1) (hψ.1 w i) (hψ'.1 w i)
    exact ⟨h1, ArtinGaloisProofs.LevelInclusion.rho_comm R h1
      (hFd _ (offP w.1 (ArtinGaloisProofs.LevelInclusion.notP_of_G w.2) _ (Or.inl ⟨w.2, Or.inl ⟨i.val + 1, Nat.succ_pos _, i.isLt, hψ'.1 w i⟩⟩)))⟩
  · intro w
    exact ⟨hUc w, ArtinGaloisProofs.LevelInclusion.rho_comm R (hUc w) (hFd _ (fun a => hcU w a))⟩
  · intro w i hi
    have h1 := ArtinGaloisProofs.LevelInclusion.K_comm hop hop' w.2 i (hψ.2.2.1 w i hi).2 (hψ'.2.2.1 w i hi).2
    exact ⟨h1, ArtinGaloisProofs.LevelInclusion.rho_comm R h1
      (hFd _ (offP w.1 (ArtinGaloisProofs.LevelInclusion.notP_of_R w.2) _ (Or.inr (Or.inr ⟨w.2, Or.inl ⟨i, hψ'.2.2.1 w i hi⟩⟩))))⟩
  · intro w i hi
    have h1 := ArtinGaloisProofs.LevelInclusion.K_comm hop hop' w.2 (B.b + 1 + i) (hψ.2.2.2 w i hi).2 (hψ'.2.2.2 w i hi).2
    exact ⟨h1, ArtinGaloisProofs.LevelInclusion.rho_comm R h1
      (hFd _ (offP w.1 (ArtinGaloisProofs.LevelInclusion.notP_of_R w.2) _
        (Or.inr (Or.inr ⟨w.2, Or.inr (Or.inl ⟨i, hψ'.2.2.2 w i hi⟩)⟩))))⟩
