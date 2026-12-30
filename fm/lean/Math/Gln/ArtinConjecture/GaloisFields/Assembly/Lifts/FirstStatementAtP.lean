import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.Main
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology Matrix
noncomputable section
namespace ArtinGaloisProofs.B3pre2

theorem substepA1_of_slopesRes (hCl : Claims2) (hPi : PiLoc) (hSR : SlopesRes) (h53 : PropB5_3) : LiftsConnectedAboveP := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 E r₀ r₁ h6 h8 hc9 hL P hPm hpP hPE
  have hD := hCl.2.2.2.2
  unfold AllData at hD
  obtain ⟨h4c, -, -, -, -, -⟩ := hD p d1 d2 d3 d4 d5 d6 d7 d8
  rw [← k_sup (realSubfield_le_field d9)]
  have hFfd := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have hKfd : FiniteDimensional ℚ (d2.k ⊔ d9.F : Fld) := inferInstance
  have hOver : ArtinGalois.Data.Over p P := ⟨hPm, hpP⟩
  have hkk : d7.kk ≤ d2.k ⊔ d9.F := sup_le le_sup_left ((frakKPlus_le_F d9).trans le_sup_right)
  have hkK : d2.k ≤ d2.k ⊔ d9.F := le_sup_left
  obtain ⟨X₀, hX₀⟩ := hL.i0
  obtain ⟨h1, X₁, hX₁⟩ := hL.i1
  obtain ⟨hrep4, -, hstep4, hpcr4, -, -⟩ := hPi p d1 d2 d3 d4
  set ρπ : Rep p p := castRepDimension h1 d4.r with hρπ
  have hrepπ : IsRep d2.k ρπ := (isRep_cast h1 d4.r d2.k).2 hrep4
  have hstepπ : ∀ Q, ArtinGalois.Data.Over p Q → ∀ j : Qb →+* Ql p, Ind j Q →
      IsDeRhamLocalRep (localGaloisSubgroup j d2.k Q) (pullbackToLocalGalois j ρπ) ∧ ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j d2.k Q) (pullbackToLocalGalois j ρπ) γ (stepWeights d3.b d4.κ) := by
    intro Q hQ j hj
    obtain ⟨a, b⟩ := hstep4 Q hQ j hj
    exact ⟨(deRham_castRank_iff h1 d4.r _ j).2 a, fun γ => (ht_cast h1 d4.r _ j γ _).2 (b γ)⟩
  have hψ : IsRep d7.frakKCompositumM d8.ψ := d8.hψ.1
  have hrep0 : IsRep d7.kk d8.r0 :=
    ArtinGaloisProofs.InducedHodgeTateWeightStep.isRep_indRep (ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_compositum d7) hψ d8.cos
  have hstep0 := h8.2.2.1
  have hra0 : RepAt (d2.k ⊔ d9.F) P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₀) := repAt_of (gal_anti hkk) hrep0 X₀ hX₀ P
  have hra1 : RepAt (d2.k ⊔ d9.F) P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁) := repAt_of (gal_anti hkK) hrepπ X₁ hX₁ P
  have hloc : ∀ {k' : Fld} {j : Qb →+* Ql p} {γ : Γ p}, d2.k ⊔ d9.F ≤ k' → γ ∈ localGaloisSubgroup j k' P →
      res j γ ∈ Gal (d2.k ⊔ d9.F) := fun hk hγ => gal_anti hk (Subgroup.mem_comap.1 hγ).2
  have hcr0 : ∀ j : Qb →+* Ql p, Ind j P → IsCrystallineRep (localGaloisSubgroup j (d2.k ⊔ d9.F) P) (pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₀)) := by
    intro j hj
    exact (ArtinGaloisProofs.BreakOnComponent.res1 X₀ (ArtinGaloisProofs.BreakOnComponent.loc_open hKfd hj) le_rfl
      (fun γ hγ => hX₀ _ (hloc le_rfl hγ))).1 (seed_crys d9 hOver hj)
  obtain ⟨-, k'', hk'', fd'', hcr⟩ := hpcr4 P hOver
  have hcr1 : ∀ j : Qb →+* Ql p, Ind j P →
      IsCrystallineRep (localGaloisSubgroup j (k'' ⊔ (d2.k ⊔ d9.F)) P) (pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁)) := by
    intro j hj
    have : FiniteDimensional ℚ (k'' ⊔ (d2.k ⊔ d9.F) : Fld) := inferInstance
    exact (ArtinGaloisProofs.BreakOnComponent.res1 X₁ (ArtinGaloisProofs.BreakOnComponent.loc_open this hj) (ArtinGaloisProofs.BreakOnComponent.loc_le le_sup_left j P)
      (fun γ hγ => hX₁ _ (hloc le_sup_right hγ))).1 ((crys_cast h1 d4.r _ j).2 (hcr j hj))
  have hs0 : ∀ j : Qb →+* Ql p, Ind j P → ∀ γ,
      HasHodgeTateWeightMultiset (localGaloisSubgroup j (d2.k ⊔ d9.F) P) (pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₀)) γ (stepWeights d3.b d4.κ) := by
    intro j hj γ
    obtain ⟨hd, hh⟩ := hstep0 P hOver j hj
    exact ht_move X₀ (ArtinGaloisProofs.BreakOnComponent.loc_open hKfd hj) (ArtinGaloisProofs.BreakOnComponent.loc_le hkk j P)
      (fun g hg => hX₀ _ (hloc le_rfl hg)) hd (hh γ)
  have hs1 : ∀ j : Qb →+* Ql p, Ind j P → ∀ γ,
      HasHodgeTateWeightMultiset (localGaloisSubgroup j (d2.k ⊔ d9.F) P) (pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁)) γ (stepWeights d3.b d4.κ) := by
    intro j hj γ
    obtain ⟨hd, hh⟩ := hstepπ P hOver j hj
    exact ht_move X₁ (ArtinGaloisProofs.BreakOnComponent.loc_open hKfd hj) (ArtinGaloisProofs.BreakOnComponent.loc_le hkK j P)
      (fun g hg => hX₁ _ (hloc le_rfl hg)) hd (hh γ)
  have hb0 : ∀ j : Qb →+* Ql p, Ind j P → ∀ i, Break (localGaloisSubgroup j d7.kk P) (pullbackToLocalGalois j d8.r0) d4.κ i ↔
      Break (localGaloisSubgroup j (d2.k ⊔ d9.F) P) (pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₀)) d4.κ i := by
    intro j hj i
    obtain ⟨hd, hh⟩ := hstep0 P hOver j hj
    have o := ArtinGaloisProofs.BreakOnComponent.loc_open hKfd hj
    refine break_iff_of_conj_of_rank_eq hSR d3.hb d4.pos (ArtinGaloisProofs.BreakOnComponent.loc_le hkk j P) o hd.1 (ArtinGaloisProofs.BreakOnComponent.loc_le hkk j P)
      (seed_crys d9 hOver hj) (fun γ => ht_move 1 o (ArtinGaloisProofs.BreakOnComponent.loc_le hkk j P) (fun g _ => by group) hd (hh γ))
      X₀ (fun γ hγ => hX₀ _ (hloc le_rfl hγ)) i
  have hbπ : ∀ v : Ideal Zb, ArtinGalois.Data.Over p v → LieOverSamePlace d2.k P v → ∀ j : Qb →+* Ql p, Ind j P → ∀ i, ∃ j0 : Qb →+* Ql p,
      Ind j0 v ∧ (Break (localGaloisSubgroup j0 d2.k v) (pullbackToLocalGalois j0 ρπ) d4.κ i ↔
        Break (localGaloisSubgroup j (d2.k ⊔ d9.F) P) (pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁)) d4.κ i) := by
    intro v hv hs j hj i
    have := hv.1
    obtain ⟨τ, hτ, e⟩ := same_of_samePl (F := d2.k) (P := v) (P' := P) (by unfold LieOverSamePlace at hs ⊢; exact hs.symm)
    subst e
    refine ⟨j.comp (τ : Qb →+* Qb), ind_conj' hj, ?_⟩
    have hL' := localGaloisSubgroup_comp_conj (p := p) hτ j (P0 := v)
    obtain ⟨hd, hh⟩ := hstepπ v hv (j.comp (τ : Qb →+* Qb)) (ind_conj' hj)
    obtain ⟨-, kv, hkv, fdv, hcrv⟩ := hpcr4 v hv
    have hcv := (crys_cast h1 d4.r _ _).2 (hcrv (j.comp (τ : Qb →+* Qb)) (ind_conj' hj))
    have o := ArtinGaloisProofs.BreakOnComponent.loc_open hKfd hj
    have ov := ArtinGaloisProofs.BreakOnComponent.loc_open fdv (ind_conj' hj)
    have le1 : localGaloisSubgroup j (d2.k ⊔ d9.F) (τ • v) ≤ localGaloisSubgroup (j.comp (τ : Qb →+* Qb)) d2.k v := by
      rw [hL']; exact ArtinGaloisProofs.BreakOnComponent.loc_le hkK j _
    have lec : localGaloisSubgroup (j.comp (τ : Qb →+* Qb)) kv v ≤ localGaloisSubgroup (j.comp (τ : Qb →+* Qb)) d2.k v :=
      ArtinGaloisProofs.BreakOnComponent.loc_le hkv _ v
    refine break_iff_of_conj_of_rank_eq hSR d3.hb d4.pos le1 o hd.1 lec hcv
      (fun γ => ht_move 1 ov lec (fun g _ => by group) hd (hh γ)) (X₁ * ρπ τ) (fun γ hγ => ?_) i
    have hγ' : res (j.comp (τ : Qb →+* Qb)) γ ∈ Gal d2.k := (Subgroup.mem_comap.1 (le1 hγ)).2
    have e2 := localRestriction_conj hrepπ.1 hτ j hγ'
    have e3 : pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁) γ = X₁ * pullbackToLocalGalois j ρπ γ * X₁⁻¹ := hX₁ _ (hloc le_rfl hγ)
    rw [e3, e2]; group
  have hsb : ArtinGalois.BEnd.SameBreaks (d2.k ⊔ d9.F) P d4.κ (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₀) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁) := by
    intro j hj i
    rw [← hb0 j hj i]
    rcases ArtinGaloisProofs.InducedHodgeTateWeightStep.places d3 hOver hPE with hv | hv
    · obtain ⟨j0, hj0, e⟩ := hbπ d3.v0 d3.o0 hv j hj i
      rw [← e, h8.2.2.2.2.1 P hOver hv j hj i]
      have := d4.cm
      rw [break_castRank_iff h1 d4.r _ j0, d4.linked.break_iff_eq_one j0 hj0 i]
    · obtain ⟨j0, hj0, e⟩ := hbπ d3.v1 d3.o1 hv j hj i
      rw [← e]
      have a := h8.2.2.2.2.2 P hOver hv j hj i
      have b := h4c j0 hj0 i
      rw [break_castRank_iff h1 d4.r _ j0]
      exact iff_of_false a b
  refine ⟨approx_p h53 d3.hb ⟨hKfd, hPm, hpP⟩ d4.pos ⟨hra0, _, le_rfl, hKfd, hcr0⟩
    ⟨hra1, _, le_sup_right, inferInstance, hcr1⟩ hs0 hs1 hsb, hra0, hra1⟩

end ArtinGaloisProofs.B3pre2
