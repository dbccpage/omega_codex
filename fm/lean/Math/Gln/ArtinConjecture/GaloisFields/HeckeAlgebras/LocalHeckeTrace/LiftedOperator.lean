import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LocalOperator
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelLocalAction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
open DworkFamily.St (Ql)
open ArtinGaloisProofs.DoubleCosetLeftReps (loc localComponent_loc_self localComponent_loc_of_ne)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {M : Type} [AddCommGroup M] [Module ℂ M]
  {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {hS : S.Finite} {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

theorem sum_reps {G H X : Type} [Group G] [AddCommMonoid X] {K : Subgroup G} (P : H → Prop) (π : H → G)
    (Q : G → Prop) (C : Finset (G ⧸ K)) (hC : ∀ q, q ∈ C ↔ Q q.out) (hQ : ∀ g : G, Q (g : G ⧸ K).out ↔ Q g)
    (Rs : Finset H) (h1 : ∀ x ∈ Rs, P x) (hPQ : ∀ x, P x → Q (π x))
    (h2 : ∀ g, Q g → ∃! x, x ∈ Rs ∧ (π x)⁻¹ * g ∈ K) (val : H → X) (val' : G ⧸ K → X)
    (hv : ∀ x ∈ Rs, val x = val' (π x : G ⧸ K)) : ∑ x ∈ Rs, val x = ∑ q ∈ C, val' q := by
  refine Finset.sum_bij (fun x _ => ((π x : G) : G ⧸ K)) (fun x hx => ?_) (fun x hx x' hx' h => ?_) (fun q hq => ?_) hv
  · rw [hC, hQ]; exact hPQ x (h1 x hx)
  · refine (h2 (π x') (hPQ x' (h1 x' hx'))).unique ⟨hx, QuotientGroup.eq.1 h⟩ ⟨hx', ?_⟩
    rw [inv_mul_cancel]; exact one_mem _
  · obtain ⟨x, ⟨hx, hx'⟩, -⟩ := h2 q.out ((hC q).1 hq)
    exact ⟨x, hx, (QuotientGroup.eq.2 hx').trans (QuotientGroup.out_eq' q)⟩

theorem loc_op (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) (hL : Lev D U Uw S) (he : IntertwinesLocalHecke e) (w : hS.toFinset)
    (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w.1)
    (hU : ∀ w' : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' →
      (Uw w' : Set (GL (Fin D.N) (w'.adicCompletion D.K))) = Ucg (D := D) w')
    (h0 : GL (Fin D.N) (w.1.adicCompletion D.K) → c.O) (hh0 : IsLocalHeckeFunction D c w.1 h0) (hh : RamifiedHeckeFunction D c W0)
    (hlift : IsLift w.1 h0 hh) :
    ∃ (ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (T : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)),
      IsHeckeElementOperator D U σ (fun x : c.O => B.iC (x : Ql B.p)) hh ψ ∧
      (∀ Rs : Finset (GL (Fin D.N) (w.1.adicCompletion D.K)), (∀ x ∈ Rs, h0 x ≠ 0) →
        (∀ y, h0 y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ Ucg (D := D) w.1) →
        ∀ v, (T v : (σw w).V) = ∑ x ∈ Rs, B.iC ((h0 x : c.O) : Ql B.p) • (σw w).π x (v : (σw w).V)) ∧
      ∀ y : GeneralisedHeckeEigenspace₂ D U σ S A D.β, CohomologyEndomorphism₂ D U σ ψ D.β (y : HcV D U σ D.β) = (phi e w T y : HcV D U σ D.β) := by
  have hmem : ∀ w' : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → ∀ g, g ∈ Ucg (D := D) w' ↔ g ∈ Uw w' :=
    fun w' hw' g => (Set.ext_iff.1 (hU w' hw') g).symm
  obtain ⟨hinv, R0, hR0⟩ := hh0
  have hl : ∀ k ∈ Uw w.1, ∀ g, h0 (k * g) = h0 g := fun k hk g => by
    simpa using hinv g k 1 ((hmem _ hw _).2 hk) ((hmem _ hw _).2 (one_mem _))
  have hr : ∀ k ∈ Uw w.1, ∀ g, h0 (g * k) = h0 g := fun k hk g => by
    simpa using hinv g 1 k ((hmem _ hw _).2 (one_mem _)) ((hmem _ hw _).2 hk)
  have hout : ∀ g : GL (Fin D.N) (w.1.adicCompletion D.K), h0 (g : Cst Uw w.1).out = h0 g := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (Uw w.1) g
    rw [show (g : Cst Uw w.1).out = g * (k : GL (Fin D.N) _) from hk, hr _ k.2]
  have hsm : ∀ (k : Uw w.1) (q : Cst Uw w.1), h0 (k • q).out = h0 q.out := fun k q => by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    show h0 (((k : GL (Fin D.N) _) * q.out : GL (Fin D.N) _) : Cst Uw w.1).out = _
    rw [hout, hl _ k.2]
  have hfin : ({q : Cst Uw w.1 | h0 q.out ≠ 0}).Finite := by
    refine (Set.Finite.biUnion R0.finite_toSet fun x _ =>
      ArtinGaloisProofs.LocalIrreducibility.orb_fin (x := LocalCorrespondence.lf w.1) (Uw w.1) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2 (x : Cst Uw w.1)).subset ?_
    intro q hq
    obtain ⟨x, hx, u, hu, u', hu', hq'⟩ := hR0 _ hq
    refine Set.mem_biUnion (Finset.mem_coe.2 hx) ⟨⟨u, (hmem _ hw _).1 hu⟩, ?_⟩
    show ((u * x : GL (Fin D.N) _) : Cst Uw w.1) = q
    rw [← QuotientGroup.out_eq' q, hq', QuotientGroup.eq, inv_mul_cancel_left]
    exact (hmem _ hw _).1 hu'
  let a : Cst Uw w.1 → ℂ := fun q => B.iC ((h0 q.out : c.O) : Ql B.p)
  have hC : ∀ q, q ∈ hfin.toFinset ↔ h0 q.out ≠ 0 := fun q => hfin.mem_toFinset
  obtain ⟨ψ, T, h1, h2, h3⟩ := sum_op e hL he w a (fun k q => by simp only [a, hsm]) _ hfin.toFinset rfl
    fun k q hq => by rw [hC] at hq ⊢; rwa [hsm]
  refine ⟨ψ, T, fun Rs hRs hRs' F g => ?_, fun Rs hRs hRs' v => ?_, h3⟩
  · rw [h1]
    have hsupp : ∀ x, hh.h x ≠ 0 → (h0 (atW D w.1 x) ≠ 0 ∧ hh.h x = h0 (atW D w.1 x)) ∧ ∀ w', w' ≠ w.1 →
        (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' x ∈ Uw w') ∧ (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' x = 1) := by
      intro x hx
      rw [hlift] at hx ⊢
      split at hx
      · next h =>
          rw [if_pos h]
          exact ⟨⟨hx, rfl⟩, fun w' hne => ⟨fun hw' => (hmem _ hw' _).1 ((h w' hne).1 hw'), (h w' hne).2⟩⟩
      · exact absurd rfl hx
    refine (sum_reps (K := Uw w.1) (fun x => hh.h x ≠ 0) (atW D w.1) (fun g => h0 g ≠ 0) hfin.toFinset hC
      (fun g => by rw [hout]) Rs hRs (fun x hx => (hsupp x hx).1.1) (fun y hy => ?_)
      (fun x => B.iC ((hh.h x : c.O) : Ql B.p) • (F : FiniteAdelicGL₁₁ D → M) (g * x))
      (fun q => a q • (F : FiniteAdelicGL₁₁ D → M) (g * loc w.1 D.N q.out)) (fun x hx => ?_)).symm
    · have hy' : hh.h (loc w.1 D.N y) ≠ 0 := by
        rw [hlift, if_pos fun w' h => ⟨fun hw' => (hmem _ hw' _).2 (by rw [localComponent_loc_of_ne h]; exact one_mem _),
          fun _ => localComponent_loc_of_ne h _⟩, localComponent_loc_self]
        exact hy
      obtain ⟨x, ⟨hx, hx'⟩, huniq⟩ := hRs' _ hy'
      refine ⟨x, ⟨hx, ?_⟩, ?_⟩
      · have h := (hx' w.1).1 hw
        rw [map_mul, map_inv, localComponent_loc_self] at h
        exact (hmem _ hw _).1 h
      · rintro z ⟨hz, hz'⟩
        refine huniq z ⟨hz, fun w' => ?_⟩
        rw [map_mul, map_inv]
        rcases eq_or_ne w' w.1 with rfl | h
        · rw [localComponent_loc_self]
          exact ⟨fun _ => (hmem _ hw _).2 hz', fun hn => absurd hw hn⟩
        · rw [localComponent_loc_of_ne h, mul_one]
          exact ⟨fun hw' => (hmem _ hw' _).2 (inv_mem (((hsupp z (hRs z hz)).2 w' h).1 hw')),
            fun hw' => by rw [((hsupp z (hRs z hz)).2 w' h).2 hw', inv_one]⟩
    · obtain ⟨⟨h0x, hval⟩, hx'⟩ := hsupp x (hRs x hx)
      simp only [a, hout, hval]
      rw [Fv_out_of_isProd hL.1]
      congr 1
      have hd : (loc w.1 D.N (atW D w.1 x))⁻¹ * x ∈ U := by
        rw [ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1]
        intro w'
        rw [map_mul, map_inv]
        rcases eq_or_ne w' w.1 with rfl | h
        · rw [localComponent_loc_self, inv_mul_cancel]; exact one_mem _
        · rw [localComponent_loc_of_ne h, inv_one, one_mul]
          by_cases hw' : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w'
          · exact (hx' w' h).1 hw'
          · rw [(hx' w' h).2 hw']; exact one_mem _
      have := F.2 _ hd (g * loc w.1 D.N (atW D w.1 x))
      rwa [mul_assoc, mul_inv_cancel_left] at this
  · rw [h2]
    refine (sum_reps (K := Uw w.1) (fun x => h0 x ≠ 0) id (fun g => h0 g ≠ 0) hfin.toFinset hC
      (fun g => by rw [hout]) Rs hRs (fun x hx => hx) (fun y hy => ?_)
      (fun x => B.iC ((h0 x : c.O) : Ql B.p) • (σw w).π x (v : (σw w).V))
      (fun q => a q • (σw w).π q.out (v : (σw w).V)) (fun x _ => ?_)).symm
    · obtain ⟨x, ⟨hx, hx'⟩, huniq⟩ := hRs' y hy
      exact ⟨x, ⟨hx, (hmem _ hw _).1 hx'⟩, fun z hz => huniq z ⟨hz.1, (hmem _ hw _).2 hz.2⟩⟩
    · simp only [a, hout, id]
      congr 1
      exact (ArtinGaloisProofs.LocalIrreducibility.F_mk (σw w) (Uw w) v.2 x).symm

end ArtinGaloisProofs.ProductLevelLocalAction
