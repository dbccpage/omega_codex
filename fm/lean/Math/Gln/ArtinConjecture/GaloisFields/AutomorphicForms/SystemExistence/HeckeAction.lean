import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.HeckeOperatorLists
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.Level
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem above_S_iff (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {v : (places k).V}
    {w : RamanujanSelberg.Pl k} (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) : w ∈ Tw.S ↔ v ∈ (W0 T Tw n gc).S := by
  have e : v ∈ (W0 T Tw n gc).S ↔ v.1 ∈ Tw.S := Finset.mem_subtype (p := Chosen)
  rw [e]
  rcases mem_above.mp hw with h | h
  · rw [h]
  · rw [h, ArtinGaloisProofs.g1true.conjOf_mem_iff]

theorem act_one (g : GlobalChoices k) {N : ℕ} (s : RamanujanSelberg.G k N) : g.act s 1 = s := by
  unfold GlobalChoices.act GlobalChoices.bar
  simp

def fac {Tw : Tower2 k} {n : ℕ} {g : GlobalChoices k} (Lf : LocFam Tw n g) (i : ArtinGalois.PW.Fam Tw) (s t : RamanujanSelberg.G k (2 * n + 1))
    (v : (places k).V) (x : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  Lf.loc i 0 v (g.act s (x * t⁻¹))

theorem fac_dep {Tw : Tower2 k} {n : ℕ} {g : GlobalChoices k} (Lf : LocFam Tw n g)
    (hval : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), Valued.v ((g.c x).2 (conjOf w)) = Valued.v (x.2 w))
    (i : ArtinGalois.PW.Fam Tw) (s t : RamanujanSelberg.G k (2 * n + 1)) (v : (places k).V) : DependsOnPlacesAbove [v] (fac Lf i s t v) := by
  intro x x' hxx
  have h1 : cpt v.1 x = cpt v.1 x' := hxx v (List.mem_singleton_self _) _ (mem_above.mpr (Or.inl rfl))
  have h2 : cpt (conjOf v.1) x = cpt (conjOf v.1) x' :=
    hxx v (List.mem_singleton_self _) _ (mem_above.mpr (Or.inr rfl))
  unfold fac
  apply loc_cpt
  set y := x * t⁻¹
  set y' := x' * t⁻¹
  have hz : cpt (conjOf v.1) (y'⁻¹ * y) = 1 := by
    simp only [y, y', map_mul, map_inv, h2]; group
  have hbz := bar_cpt_one g hval (y'⁻¹ * y) v.1 hz
  have hy : y = y' * (y'⁻¹ * y) := by group
  have e1 : cpt v.1 y = cpt v.1 y' := by simp only [y, y', map_mul, map_inv, h1]
  have e2 : cpt v.1 (g.bar y) = cpt v.1 (g.bar y') := by
    rw [hy, bar_mul, map_mul, hbz, mul_one]
  unfold GlobalChoices.act
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, e1, e2]

theorem productOfLocalHeckeIdentities_holds : ProductOfLocalHeckeIdentities := by
  intro hC k _ _ k' L K _ _ hS T gc hB g n O₁ O₂ Tw Lf hn hN hok
  obtain ⟨hinv, hval⟩ := hC k hB g.c g.hc
  obtain ⟨C, R, t, ht1, ht2, -, -, -, -, hm⟩ := hok.2.main
  have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  refine ⟨t, ht1, ht2, fun i => ⟨fun s hs w hw x hx => ?_, fun μ hμ => ?_⟩⟩
  · unfold LocFam.Φf
    rw [if_pos (act_mem_symmetricSpace_of_involutive₄ g hinv _ hs), if_pos hs]
    refine finprod_congr fun v => ?_
    by_cases hwv : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v
    · have hvS : v ∉ (W0 T Tw n gc).S := fun h => hw ((above_S_iff T Tw n gc hwv).mpr h)
      have hnot : ¬ IsSplitPlaceOfS T Tw n gc v := fun h => hvS h.1
      exact (hm i 0 h0 v hnot).2.2.2.2.1 s hs w hwv x hx
    · apply loc_cpt
      have hne1 : v.1 ≠ w := fun e => hwv (mem_above.mpr (Or.inl e.symm))
      have hne2 : conjOf v.1 ≠ w := fun e => hwv (mem_above.mpr (Or.inr e.symm))
      have hy1 : cpt v.1 (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = 1 := by
        rw [map_mul, map_mul, cpt_jFin_ne hne1, mul_one, map_inv, mul_inv_cancel]
      have hy2 : cpt (conjOf v.1) (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = 1 := by
        rw [map_mul, map_mul, cpt_jFin_ne hne2, mul_one, map_inv, mul_inv_cancel]
      exact act_cpt g s _ v.1 hy1 (bar_cpt_one g hval _ v.1 hy2)
  · let A : List (places k).V := (μ.support.image ArtinGalois.AW.Places.pl).toList
    have hA : A.Nodup := Finset.nodup_toList _
    have hAS : ∀ v ∈ A, v ∉ (W0 T Tw n gc).S := by
      intro v hv h'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hv)
      exact hμ p hp h'
    have hAI : ∀ v ∈ A, ¬ IsSplitPlaceOfS T Tw n gc v := fun v hv h' => hAS v hv h'.1
    have hdat : ∀ v, ∃ D : HeckeCombinationData k (2 * n + 1), v ∈ A → (∀ j, ∀ p ∈ D.l j, p.1 ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) ∧
        (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) →
          ∑ j, D.c j * ((D.l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
            ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v),
              ((∑ b, a (wOf p) b ^ ArtinGalois.AW.Places.deg p - ArtinGalois.AW.Places.mu p) /
                (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) ^ μ p) ∧
        ∀ s, g.InAdelicSymmetricSpace s → Lf.loc i μ v s = ∑ j, D.c j * hop (D.l j) (fac Lf i s t v) t := by
      intro v
      by_cases hv : v ∈ A
      · obtain ⟨J, c, l, hl, hsym, hid⟩ := (hm i μ hμ v (hAI v hv)).2.2.2.2.2
        exact ⟨⟨J, c, l⟩, fun _ => ⟨hl, hsym, fun s hs => hid s hs⟩⟩
      · exact ⟨HeckeCombinationData.one, fun h => absurd h hv⟩
    choose D hD using hdat
    have hloc0 : ∀ v, v ∉ A → Lf.loc i μ v = Lf.loc i 0 v := by
      intro v hv
      by_cases hI : IsSplitPlaceOfS T Tw n gc v
      · funext s
        unfold LocFam.loc
        rw [dif_pos hI.2, dif_pos hI.2, hok.1.indep i μ 0 v hI.2 hI.1]
      · exact (hm i μ hμ v hI).2.2.1 (lenAt_eq_one (fun h => hv (Finset.mem_toList.mpr h)))
    refine ⟨(heckeCombinationOfList D A).J, (heckeCombinationOfList D A).c, (heckeCombinationOfList D A).l, fun j p hp hpS => ?_, fun a ha => ?_, fun s hs => ?_⟩
    · obtain ⟨v, hv, hpv⟩ := heckeCombinationOfList_places D A (fun v hv => (hD v hv).1) j p hp
      exact hAS v hv ((above_S_iff T Tw n gc hpv).mp hpS)
    · rw [claimSym, List.map_congr_left (fun v hv => (hD v hv).2.1 a ha)]
      unfold ArtinGalois.AW.Places.mono Finsupp.prod
      refine (Finset.prod_map_toList _ _).trans (Finset.prod_fiberwise_of_maps_to (g := ArtinGalois.AW.Places.pl)
        (t := μ.support.image ArtinGalois.AW.Places.pl) (fun p hp => Finset.mem_image_of_mem _ hp)
        (fun p => ((∑ b, a (wOf p) b ^ ArtinGalois.AW.Places.deg p - ArtinGalois.AW.Places.mu p) /
          (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) ^ μ p))
    · have hsup := loc_support hok i μ hμ s hs
      let G : RamanujanSelberg.G k (2 * n + 1) → ℂ := fun x => ∏ᶠ v, (if v ∈ A then 1 else fac Lf i s t v x)
      have hF : (fun x => Lf.Φf i 0 (g.act s (x * t⁻¹))) =
          fun x => G x * (A.map fun v => fac Lf i s t v x).prod := by
        funext x
        unfold LocFam.Φf
        rw [if_pos (act_mem_symmetricSpace_of_involutive₄ g hinv _ hs)]
        rw [finprod_split A hA (loc_support hok i 0 h0 _ (act_mem_symmetricSpace_of_involutive₄ g hinv _ hs)), mul_comm]
        rfl
      have hG : ∀ v ∈ A, ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ∀ y z, G (y * RamanujanSelberg.finitePlaceEmbedding w z) = G y := by
        intro v hv w hw y z
        refine finprod_congr fun v' => ?_
        split_ifs with hv'
        · rfl
        · refine dependsOnPlacesAbove_mul_finiteInclusion (fac_dep Lf hval i s t v') w (fun v'' hv'' hw' => ?_) y z
          rw [List.mem_singleton] at hv''
          rw [hv''] at hw'
          exact hv' ((above_unique hw hw') ▸ hv)
      have hcl := claim A hA D (fun v hv => (hD v hv).1) (fac Lf i s t) (fun v _ => fac_dep Lf hval i s t v) G hG t
      have hGt : G t = ∏ᶠ v, (if v ∈ A then 1 else Lf.loc i μ v s) := by
        refine finprod_congr fun v => ?_
        split_ifs with hv
        · rfl
        · rw [hloc0 v hv]
          unfold fac
          rw [mul_inv_cancel, act_one]
      unfold LocFam.Φf
      rw [if_pos hs, finprod_split A hA hsup]
      show _ = ∑ j, (heckeCombinationOfList D A).c j * hop ((heckeCombinationOfList D A).l j) (fun x => Lf.Φf i 0 (g.act s (x * t⁻¹))) t
      rw [hF, hcl, hGt, mul_comm, List.map_congr_left (fun v hv => (hD v hv).2.2 s hs)]

end ArtinGaloisProofs.TestSystemExistence
