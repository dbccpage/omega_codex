import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.QuotientMatrices
set_option autoImplicit false
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice

namespace ArtinGaloisProofs.ContinuousLimitLiftTransfer

theorem main (U : At) (hFU : FieldsAt U) (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A₀.R)
    (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R) (hrep : r.IsRep A₀.R U.M.S.pR) (hread : ReadOn U r ρ₀)
    (hres : Resid U A₀ ρ₀) : IsContinuousLimitLift U.S U.Q ρ₀ := by
  have hval : ∀ s (h : s ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F)), (ρ₀ s).val = rd (r ⟨_, hFU s h⟩) :=
    fun s h => hread s (hFU s h)
  have hom : ∀ a ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ∀ b ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ρ₀ (a * b) = ρ₀ a * ρ₀ b := by
    intro a ha b hb
    apply Units.ext
    rw [Units.val_mul, hval _ (mul_mem ha hb), hval _ ha, hval _ hb, ← reindexZMod_mul, ← map_mul]
    congr 2
    exact Subtype.ext (map_mul (ArtinSoluble.ofSeq U.B.p) a b)
  have hone : ∀ s (h : s ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F)), r ⟨_, hFU s h⟩ = 1 → ρ₀ s = 1 := by
    intro s h e
    apply Units.ext
    rw [hval s h, e, reindexZMod_one, Units.val_one]
  refine ⟨hom, fun j => ?_⟩
  obtain ⟨M, hM⟩ := ker_seq r hrep.cont j
  set J : Ideal A₀.R := Ring.jacobson A₀.R ^ j with hJ
  let f : (ℕ → G) → GL (Fin U.B.p) (A₀.R ⧸ J) := fun s => Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) (ρ₀ s)
  have fhom : ∀ a ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ∀ b ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), f (a * b) = f a * f b := by
    intro a ha b hb
    simp only [f]; rw [hom a ha b hb, map_mul]
  have fker : ∀ u ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), u m ∈ M.U m) → f u = 1 := by
    intro u hu hm
    have hx := hM _ (hFU u hu) ((M.ofSeq_mem_field u).2 hm)
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    show Ideal.Quotient.mk J ((ρ₀ u).val a b) = ((1 : GL (Fin U.B.p) (A₀.R ⧸ J)) : Matrix _ _ _) a b
    rw [Units.val_one, one_mk, Ideal.Quotient.eq, hval u hu, ← reindexZMod_one (R := A₀.R)]
    exact hx _ _
  obtain ⟨σ, hσ⟩ := transfer (Gal (kF U.S.δ U.S.F)) M.U _
    (fun m => (M.U m).quotient_finite_of_isOpen (M.isOpen m)) M.bdd_index.choose_spec f
    (fun s t hs ht hst => by
      have hs' : s ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := hs
      have ht' : t ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := ht
      have hst' : s⁻¹ * t ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := mul_mem (inv_mem hs') ht'
      rw [← mul_inv_cancel_left s t, fhom s hs' _ hst', fker _ hst' hst, mul_one])
  have exists_whittaker_integrand_reduction : ∀ s ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F),
      Cong (Ring.jacobson (A₀.R ⧸ J)) (f s).val (sg U.B.p (A₀.R ⧸ J) (ultralimitQuadraticCharacter U.S.s s)) := by
    intro s hs a b
    show Ideal.Quotient.mk J ((ρ₀ s).val a b) - _ ∈ _
    rw [← map_sg_apply (Ideal.Quotient.mk J), ← map_sub]
    exact mk_jac J (hres s hs a b)
  have funr : ∀ u ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ∀ v : ℕ → ArtinSoluble.QPlace,
      (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ¬ (U.Q m).S U.B.p U.S.F (v m).ideal ∧ u m ∈ Ine (v m).ideal) →
      f u = 1 := by
    intro u hu v hv
    have hI : ArtinSoluble.ofSeq U.B.p u ∈ (ArtinSoluble.Place.ofSeq U.B.p v).I := by
      rw [ArtinSoluble.Place.I_ofSeq]
      exact ArtinSoluble.ofSeq_mem_limSub (hv.mono fun m h => h.2)
    have hw : ArtinSoluble.Place.ofSeq U.B.p v ∉ U.M.S.pR := by
      rintro (hP | hR)
      · have hP' : (ArtinSoluble.Place.ofSeq U.B.p v).char = Filter.Germ.const U.B.p := hP
        rw [ArtinSoluble.Place.char_ofSeq] at hP'
        have e := Filter.Germ.coe_eq.1 hP'
        obtain ⟨m, h1, h2⟩ := (e.and hv).exists
        exact h2.1 (Or.inl (char_mem h1))
      · obtain ⟨i, hi⟩ := (U.M.fits.R v).1 hR
        obtain ⟨-, -, -, -, -, -, -, -, g, hg, hev⟩ := U.Gr.datumOf
        obtain ⟨m, h1, h2, h3⟩ := (hi.and (hev.and hv)).exists
        obtain ⟨τ, hτ, e⟩ := h2.1 i _ h1
        refine h3.1 (Or.inr ⟨⟨g i, hg i⟩, τ, ?_, ?_⟩)
        · rw [U.hAt.F]; exact hτ
        · rw [U.hQP m ⟨g i, hg i⟩]; exact e
    have h1 : r ⟨_, hFU u hu⟩ = 1 := hrep.unr _ ⟨_, hw, hI⟩
    simp only [f]; rw [hone u hu h1, map_one]
  have Ecn : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ g : G, (g ∈ M.U m ∧ g ∈ Gal (kF U.S.δ U.S.F)) → σ m g = 1 :=
    eventually_forall_of_forall_seq_los fun s hs => by
      have h1 : s ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := hs.mono fun _ h => h.2
      filter_upwards [hσ s h1] with m hm
      rw [← hm]; exact fker s h1 (hs.mono fun _ h => h.1)
  have Ehm : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ x : G × G,
      (x.1 ∈ Gal (kF U.S.δ U.S.F) ∧ x.2 ∈ Gal (kF U.S.δ U.S.F)) → σ m (x.1 * x.2) = σ m x.1 * σ m x.2 :=
    eventually_forall_of_forall_seq_los fun s hs => by
      have ha : (fun m => (s m).1) ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := hs.mono fun _ h => h.1
      have hb : (fun m => (s m).2) ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := hs.mono fun _ h => h.2
      filter_upwards [hσ _ ha, hσ _ hb, hσ _ (mul_mem ha hb)] with m h1 h2 h3
      rw [← h1, ← h2]
      exact h3.symm.trans (fhom _ ha _ hb)
  have Erd : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ g : G, g ∈ Gal (kF U.S.δ U.S.F) →
      Cong (Ring.jacobson (A₀.R ⧸ J)) (σ m g).val (sg U.B.p (A₀.R ⧸ J) (chi U.S.s g)) :=
    eventually_forall_of_forall_seq_los fun s hs => by
      filter_upwards [hσ s hs, eventually_chiU_eq_chi U.S.s s] with m h1 h2
      rw [← h1, ← h2]; exact exists_whittaker_integrand_reduction s hs
  have : Nonempty ArtinSoluble.QPlace := ⟨⟨_, (Ideal.exists_maximal ArtinSoluble.AlgebraicIntegers₃).choose_spec⟩⟩
  have Eun : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ x : ArtinSoluble.QPlace × G,
      (¬ (U.Q m).S U.B.p U.S.F x.1.ideal ∧ x.2 ∈ Ine x.1.ideal ⊓ Gal (kF U.S.δ U.S.F)) → σ m x.2 = 1 :=
    eventually_forall_of_forall_seq_los fun s hs => by
      have hu : (fun m => (s m).2) ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := hs.mono fun _ h => (Subgroup.mem_inf.1 h.2).2
      filter_upwards [hσ _ hu] with m h1
      rw [← h1]
      exact funr _ hu (fun m => (s m).1) (hs.mono fun _ h => ⟨h.1, (Subgroup.mem_inf.1 h.2).1⟩)
  refine ⟨σ, ?_, fun g hg => hσ g hg⟩
  filter_upwards [Ecn, Ehm, Erd, Eun] with m hcn hhm hrd hun
  refine ⟨⟨fun a ha b hb => ?_, fun N => ?_, hrd⟩, fun P hP hS g hg => ⟨hun (⟨P, hP⟩, g) ⟨hS, hg⟩, fix_delta (Subgroup.mem_inf.1 hg).2⟩⟩
  · rw [chi_fix ha]; exact hhm (a, b) ⟨ha, hb⟩
  · refine ⟨(M.U m : Set G), (M.isOpen m).mem_nhds (M.U m).one_mem, fun g hg hgF i k => ?_⟩
    rw [hcn g ⟨hg, hgF⟩]; simp

end ArtinGaloisProofs.ContinuousLimitLiftTransfer
