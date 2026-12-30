import Gln.ArtinConjecture.GaloisFields.NumberFields.FieldChains.LimitFields
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Ultra
open DworkFamily.St (Fld Gal AbsGaloisRat)
namespace ArtinGaloisProofs.CyclicChainLimitField

theorem chain {p : ℕ} [Fact p.Prime] {K L : LimitField p} (K₀ : Fld) [NumberField K₀]
    (hK : Z.IsFieldSeq K.toSubgroup fun _ => Gal K₀) (h : Relation.ReflTransGen Z.IsPrimeDegreeGaloisExt K L) :
    ∃ (m : ℕ) (F : ℕ → ℕ → Fld) (e : ℕ → ℕ), (∀ n, NumberField (F m n)) ∧
      Z.IsFieldSeq L.toSubgroup (fun n => Gal (F m n)) ∧ (∀ n, F 0 n = K₀) ∧
      ∀ᶠ n in NatHyperfilter, ∀ i < m, ArtinGalois.Data.CycExt (e i) (F i n) (F (i + 1) n) := by
  induction h with
  | refl => exact ⟨0, fun _ _ => K₀, fun _ => 1, fun _ => inferInstance, hK, fun _ => rfl,
      .of_forall fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail L₁ L₂ _ st ih =>
    obtain ⟨m, F, e, inst, hs, h0, hc⟩ := ih
    obtain ⟨F₂, inst₂, hs₂⟩ := exists_fields L₂
    haveI := inst
    haveI := inst₂
    refine ⟨m + 1, fun i => if i ≤ m then F i else F₂,
      fun i => if i < m then e i else L₂.toSubgroup.relIndex L₁, ?_, ?_, ?_, ?_⟩
    · intro n
      have e' : (if m + 1 ≤ m then F (m + 1) else F₂) n = F₂ n := by rw [if_neg (Nat.not_succ_le_self m)]
      show NumberField ((if m + 1 ≤ m then F (m + 1) else F₂) n : Fld)
      exact e' ▸ inst₂ n
    · simpa using hs₂
    · intro n
      simpa using h0 n
    · filter_upwards [hc, step_cyc st hs hs₂] with n hn hnew i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · simpa [hlt, hlt.le, Nat.succ_le_iff] using hn i hlt
      · simpa using hnew

end ArtinGaloisProofs.CyclicChainLimitField

theorem ArtinGalois.ReachedChainsBrauerSetting.reachedChainsCompare_holds : ArtinGalois.ReachedChainsBrauerSetting.ReachedChainsCompare := by
  unfold ArtinGalois.ReachedChainsBrauerSetting.ReachedChainsCompare
  intro B Bz Δ c G M L hL
  obtain ⟨hr, hK1⟩ := hL
  haveI := G.A.finiteDimensional_Mt
  have hK : Z.IsFieldSeq M.S.K.toSubgroup fun _ => Gal G.D.K := fun s =>
    (M.fits.K _).trans (Z.toGQ_ofSeq_mem_iff_eventually ⟨Gal G.D.K, ArtinGaloisProofs.CyclicChainLimitField.isOpen_gal _⟩ s)
  obtain ⟨m, F, e, inst, hs, h0, hc⟩ := ArtinGaloisProofs.CyclicChainLimitField.chain G.D.K hK hr
  have hne : ∀ᶠ n in NatHyperfilter, ¬ G.A.TildeCompositumField ≤ F m n := by
    refine Ultrafilter.eventually_not.2 fun hh => hK1 (LimitField.le_of_ofSeq fun s hm => ?_)
    have h1 : ∀ᶠ n in NatHyperfilter, s n ∈ Gal G.A.TildeCompositumField := ((hs s).1 hm).and hh |>.mono fun n hn =>
      IntermediateField.fixingSubgroup_le hn.2 hn.1
    have hK' : FiniteDimensional ℚ G.A.TildeCompositumField := by unfold ArtinGalois.Fam.F0.TildeCompositumField; infer_instance
    have h2 : toAbsoluteGalois B.p (ofSeq B.p s) ∈ Gal G.A.TildeCompositumField :=
      (Z.toGQ_ofSeq_mem_iff_eventually ⟨Gal G.A.TildeCompositumField, ArtinGaloisProofs.CyclicChainLimitField.isOpen_gal _⟩ s).2 h1
    have k1 : toAbsoluteGalois B.p (ofSeq B.p s) ∈ Gal G.D.K :=
      IntermediateField.fixingSubgroup_le (le_sup_left : G.D.K ≤ G.A.TildeCompositumField) h2
    have k2 : toAbsoluteGalois B.p (ofSeq B.p s) ∈ Gal G.A.Mt :=
      IntermediateField.fixingSubgroup_le (le_sup_right : G.A.Mt ≤ G.A.TildeCompositumField) h2
    obtain ⟨-, hcc, hω⟩ := (G.A.hMt _).1 k2
    have mK : ofSeq B.p s ∈ M.S.K := (M.fits.K _).2 k1
    refine M.S.mem_K1.2 ⟨M.S.mem_Kω.2 ⟨mK, Units.ext ?_⟩, ?_⟩
    · rw [M.fits.ω, hω, Units.val_one]
    · rw [M.fits.rot _ (M.S.K_le_F mK), hcc]
  exact ⟨{ L := L, m := m, F := F, e := e, inst := inst,
           lim := ArtinGaloisProofs.CyclicChainLimitField.limField L hs, seq := hs,
           chain := (hc.and hne).mono fun n hn => ⟨h0 n, hn.1, hn.2⟩ }, rfl⟩
