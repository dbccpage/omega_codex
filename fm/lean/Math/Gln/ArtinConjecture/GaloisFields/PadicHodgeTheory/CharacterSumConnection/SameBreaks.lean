import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterSumConnection.LabelledWeights

set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.ConnectingCharacterSums
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem breaks_agree_of_stepWeights (hB : ArtinGalois.Data.B1_1) {b κ : ℕ} (hκ : 0 < κ) {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb}
    {j : Qb →+* Qp p} (h : Ind j P) {χ χ' : Fin (2 * b + 1) → G → (Ql p)ˣ}
    (hR : ∀ a, ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a))
    (hR' : ∀ a, ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ' a)) {H1 : Subgroup (Γ p)}
    (oH1 : IsOpen (H1 : Set (Γ p))) (H1k : H1 ≤ localGaloisComap j k P)
    (cr : ∀ a, Crys H1 (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ a)))
    (cr' : ∀ a, Crys H1 (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ' a)))
    {A A' : Γ p → Fin (2 * b + 1) → ℤ} (hA : PhiModuleTheory.P.Chr H1 (fun a γ => χ a (res j γ)) A)
    (hA' : PhiModuleTheory.P.Chr H1 (fun a γ => χ' a (res j γ)) A')
    (wA : ∀ γ, Finset.univ.val.map (A γ) = ArtinGalois.Data.stepWeights b κ)
    (wA' : ∀ γ, Finset.univ.val.map (A' γ) = ArtinGalois.Data.stepWeights b κ)
    (hsb : ArtinGalois.BEnd.SameBreaks k P κ (TensorProductLifting.dg χ) (TensorProductLifting.dg χ')) (m : ℕ) : PhiModuleTheory.P.Brk A m ↔ PhiModuleTheory.P.Brk A' m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact iff_of_true (break_zero₂ A) (break_zero₂ A')
  rcases lt_trichotomy m (2 * b + 1) with hm | rfl | hm
  · exact (break_iff_break_pullback_diagonal hB hκ h hR oH1 H1k cr hA wA m hm0 hm).trans
      ((hsb j h _).trans (break_iff_break_pullback_diagonal hB hκ h hR' oH1 H1k cr' hA' wA' m hm0 hm).symm)
  · exact iff_of_true (isBreak_top₃ A) (isBreak_top₃ A')
  · exact iff_of_false (not_break_of_lt₂ A hm) (not_break_of_lt₂ A' hm)

theorem diag_hom {n : ℕ} {H : Subgroup (Γ p)} {ψ : Fin n → Γ p → (Qp p)ˣ} (c : IsRepL H (dgL ψ)) :
    (∀ a, ∀ x ∈ H, ∀ y ∈ H, ψ a (x * y) = ψ a x * ψ a y) ∧
      ∀ a, ContinuousOn (fun g => (ψ a g : Qp p)) H := by
  refine ⟨fun a x hx y hy => Units.ext ?_, fun a => ?_⟩
  · have := congrArg (fun M : GL (Fin n) (Qp p) => M.val a a) (c.2.1 x hx y hy)
    simpa [dgL, Matrix.diagonal_mul_diagonal] using this
  · refine ContinuousOn.congr (((continuous_apply a).comp (continuous_apply a)).comp_continuousOn c.2.2)
      fun g _ => ?_
    exact (Matrix.diagonal_apply_eq (fun l => (ψ l g : Qp p)) a).symm

theorem near_gen {n : ℕ} {j : Qb →+* Qp p} {σ : Rep n (Ol p)} {ψ : Fin n → Γ p → (Qp p)ˣ} {γ : Γ p}
    (e : gen σ (res j γ) = dgL ψ γ) (hn : ∀ a, ‖(ψ a γ : Qp p) - 1‖ < 1) : red σ (res j γ) = 1 := by
  refine red_of_near fun i i' => ?_
  rw [e]
  by_cases hi : i = i'
  · subst hi; simpa [dgL] using hn i
  · simp [dgL, hi]

theorem main (hB : ArtinGalois.Data.B1_1) {b κ : ℕ} {k : Fld} {P : Ideal Zb} {χ χ' : Fin (2 * b + 1) → G → (Ql p)ˣ}
    (hκ : 0 < κ) (hAt : ArtinGalois.Loc.IsPadicPlace p k P)
    (pc : ∀ a, ArtinGalois.Loc.IsPotentiallyCrystallineAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a))
    (pc' : ∀ a, ArtinGalois.Loc.IsPotentiallyCrystallineAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ' a))
    (hs : ArtinGalois.BEnd.StepAt k P b κ (TensorProductLifting.dg χ)) (hs' : ArtinGalois.BEnd.StepAt k P b κ (TensorProductLifting.dg χ'))
    (hsb : ArtinGalois.BEnd.SameBreaks k P κ (TensorProductLifting.dg χ) (TensorProductLifting.dg χ')) : ArtinGalois.Loc.Approx k P (TensorProductLifting.dg χ) (TensorProductLifting.dg χ') := by
  have : FiniteDimensional ℚ k := hAt.1
  obtain ⟨j, h⟩ := exists_ind hAt.2.1 hAt.2.2
  have L := local_admissibility_laws p
  choose K lK fK cK using fun a => (pc a).2
  choose K' lK' fK' cK' using fun a => (pc' a).2
  let H0 : Subgroup (Γ p) := localGaloisComap j k P ⊓ ⨅ a, (localGaloisComap j (K a) P ⊓ localGaloisComap j (K' a) P)
  have oH0 : IsOpen (H0 : Set (Γ p)) := by
    simp only [H0, Subgroup.coe_inf, Subgroup.coe_iInf]
    refine (isOpen_localGaloisSubgroup h k).inter (isOpen_iInter_of_finite fun a => ?_)
    have := fK a; have := fK' a
    exact (isOpen_localGaloisSubgroup h (K a)).inter (isOpen_localGaloisSubgroup h (K' a))
  obtain ⟨K1, lK1, fK1, sK1⟩ := sub_fld h k oH0
  have := fK1
  have oH1 := isOpen_localGaloisSubgroup h K1
  have H1k : localGaloisComap j K1 P ≤ localGaloisComap j k P := fun g hg => (sK1 hg).1
  have cr : ∀ a, Crys (localGaloisComap j K1 P) (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ a)) := fun a =>
    (local_properties_restrict_iso L oH1 (fun g hg => (Subgroup.mem_iInf.1 (sK1 hg).2 a).1) (X := 1) (fun g _ => by simp)).1 (cK a j h)
  have cr' : ∀ a, Crys (localGaloisComap j K1 P) (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ' a)) := fun a =>
    (local_properties_restrict_iso L oH1 (fun g hg => (Subgroup.mem_iInf.1 (sK1 hg).2 a).2) (X := 1) (fun g _ => by simp)).1 (cK' a j h)
  have crS : Crys (localGaloisComap j K1 P) (dgL fun a γ => χ a (res j γ)) := (L.diag _ _ _ oH1).1.2 cr
  have crS' : Crys (localGaloisComap j K1 P) (dgL fun a γ => χ' a (res j γ)) := (L.diag _ _ _ oH1).1.2 cr'
  have hR := fun a => (pc a).1
  have hR' := fun a => (pc' a).1
  obtain ⟨A, hA, wA⟩ := weights h (repAt_diagonal hR) hs oH1 H1k crS
  obtain ⟨A', hA', wA'⟩ := weights h (repAt_diagonal hR') hs' oH1 H1k crS'
  have key : ∀ (f : Fin (2 * b + 1) → ℤ) x, x ∈ Set.range f ↔ x ∈ Finset.univ.val.map f := fun f x => by
    rw [Multiset.mem_map]; simp only [Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range]
  have rel := PhiModuleTheory.P.crystalline_character_sums_potentially_connected p (2 * b + 1) _ _ _ A A' hA hA'
    (fun γ => by
      have nd := stepWeights_nodup (b := b) hκ
      rw [← wA γ] at nd
      exact fun x y hxy => (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 nd x (by simp) y (by simp) hxy)
    (fun γ => Set.ext fun x => by rw [key, key, wA γ, wA' γ])
    (breaks_agree_of_stepWeights hB hκ h hR hR' oH1 H1k cr cr' hA hA' wA wA' hsb)
  obtain ⟨hom, cont⟩ := diag_hom crS.1
  obtain ⟨hom', cont'⟩ := diag_hom crS'.1
  obtain ⟨U1, oU1, U1H, nU1⟩ := small_sub _ oH1 hom cont
  obtain ⟨U2, oU2, U2U1, nU2⟩ := small_sub _ oU1 (fun a x hx y hy => hom' a x (U1H hx) y (U1H hy))
    (fun a => (cont' a).mono U1H)
  have crU2 : Crys U2 (dgL fun a γ => χ a (res j γ)) := (local_properties_restrict_iso L oU2 (U2U1.trans U1H) (X := 1) (fun g _ => by simp)).1 crS
  have intU2 : IsIntegralRepOn U2 (dgL fun a γ => χ a (res j γ)) := fun g hg i i' => by
    by_cases e : i = i'
    · subst e; simp [dgL, nm1 (nU1 g (U2U1 hg) i)]
    · simp [dgL, e]
  obtain ⟨σ0, hσ0⟩ := push_ex j crU2.1 intU2
  obtain ⟨K0, lK0, fK0, sK0⟩ := sub_fld h K1 oU2
  have := fK0
  have crK0 : Crys (localGaloisComap j K0 P) (localPullbackRep j σ0) :=
    (local_properties_restrict_iso L (isOpen_localGaloisSubgroup h K0) sK0 (X := 1) (fun g hg => by simp [hσ0 g (sK0 hg)])).1 crU2
  have cK0 : cris (2 * b + 1) p K0 P σ0 := cris_one L h fK0 crK0
  have S := local_connectedness_laws (fun q _ => local_admissibility_laws q) BreuilKisin.kisin_potentially_crystalline_lifting_rings
  obtain ⟨k2, l2, f2, s2⟩ := S.latticesConnectOverExtension₂ (2 * b + 1) p K0 P σ0 σ0 cK0.1.at cK0.1.2.2.2 cK0.1.2.2.2
    (iso_of_eq fun _ _ => rfl) cK0
  have base : Reach j K0 P σ0 (dgL fun a γ => χ a (res j γ)) :=
    ⟨σ0, k2, l2, f2, fun g hg => hσ0 g (sK0 (Subgroup.comap_mono (loc_mono l2) hg)),
      cris_res L f2 (loc_mono l2) (iso_of_eq fun _ _ => rfl) cK0, s2⟩
  obtain ⟨τ, k3, l3, f3, e3, c3, s3⟩ := reach_rel h base rel
  have := f3
  have sub3 : localGaloisComap j k3 P ≤ U2 := fun g hg => sK0 (Subgroup.comap_mono (loc_mono l3) hg)
  have E0 : ∀ g ∈ loc k3 P, gen σ0 g = TensorProductLifting.dg χ g := loc_all h fun γ hγ => hσ0 γ (sub3 hγ)
  have E1 : ∀ g ∈ loc k3 P, gen τ g = TensorProductLifting.dg χ' g := loc_all h fun γ hγ => e3 γ hγ
  have r0 : ∀ g ∈ loc k3 P, red σ0 g = 1 := loc_all h fun γ hγ =>
    near_gen (hσ0 γ (sub3 hγ)) (nU1 γ (U2U1 (sub3 hγ)))
  have r1 : ∀ g ∈ loc k3 P, red τ g = 1 := loc_all h fun γ hγ => near_gen (e3 γ hγ) (nU2 γ (sub3 hγ))
  have cσ3 : cris (2 * b + 1) p k3 P σ0 := cris_res L f3 (loc_mono l3) (iso_of_eq fun _ _ => rfl) cK0

  have hreg : ∀ w, PadicHodge.D.dR (2 * b + 1) p k3 P σ0 w → LocalLiftingRing.Regular (2 * b + 1) P w := fun w hw j' hj' => by
    have htl : IsHodgeTateLocal (localGaloisComap j' k P) (DworkFamily.St.pullbackToLocalGalois j' (TensorProductLifting.dg χ)) :=
      ⟨isLocalRep_pullback₂ hj' (repAt_diagonal hR), fun γ => ⟨_, card_stepWeights₂ b κ, hs j' hj' γ⟩⟩
    have le3 : localGaloisComap j' k3 P ≤ localGaloisComap j' k P := Subgroup.comap_mono (loc_mono (lK1.trans (lK0.trans l3)))
    have t := ((local_properties_restrict_iso L (isOpen_localGaloisSubgroup hj' k3) le3 (ρ' := localPullbackRep j' σ0) (X := 1)
      (fun g hg => by simp only [localPullbackRep, DworkFamily.St.pullbackToLocalGalois, one_mul, inv_one, mul_one]; exact E0 _ hg)).2.2.2.1 htl).2
        1 (ArtinGalois.Data.stepWeights b κ)
    have ew := ht_uniq (hw.2 j' hj').2 (t.1 (hs j' hj' 1))
    rw [ew]
    exact ⟨stepWeights_nodup hκ, card_stepWeights₂ b κ⟩
  have conn := connect_of_similar_of_regular ⟨f3, hAt.2.1, hAt.2.2⟩ s3 cσ3 r0 r1 hreg
  exact ⟨k3, lK1.trans (lK0.trans l3), f3, σ0, τ, ⟨1, fun g hg => by rw [E0 g hg]; simp⟩,
    ⟨1, fun g hg => by rw [E1 g hg]; simp⟩, conn⟩

end
end ArtinGaloisProofs.ConnectingCharacterSums
