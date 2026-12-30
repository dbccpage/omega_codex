import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BlocksAtLimitPrime
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Induction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F13_zero
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Fam

theorem reach {K : Fld} [NumberField K] : ∀ (N : ℕ) (K1 : Fld) [NumberField K1], (Gal K).relIndex (Gal K1) = N →
    K1 ≤ K → (∀ g ∈ Gal K1, ∀ x ∈ K, g x ∈ K) → Sol K1 K → Reach K1 K := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro K1 _ hN h hg hs
    by_cases e : K1 = K
    · subst e; exact Relation.ReflTransGen.refl
    · obtain ⟨l, K2, nf, -, h12, h2, hcyc, hs2, hlt⟩ := ArtinGaloisProofs.F13_join.exists_step K1 K h e hg hs
      exact Relation.ReflTransGen.head ⟨l, hcyc⟩
        (ih _ (hN ▸ hlt) K2 rfl h2 (fun g hgg => hg g (gal_le' h12 hgg)) hs2)

def trivialWeightCharacter {B : Base} {D : Datum B} (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (h' : K1 ≤ D.K)
    (χ : Arith (D.sub K1 h h')) : Arith (D.noR K1 h) where
  μ := χ.μ
  δ := 1
  cμ := χ.cμ
  cδ := by simpa using continuous_const
  fδ := IsOfFinOrder.one
  χ := χ.χ
  fχ := χ.fχ
  m := χ.m
  m0 := χ.m0
  eq := χ.eq

end ArtinGaloisProofs.F13_zero

open ArtinGalois.Fam ArtinGaloisProofs.F13_zero in
theorem ArtinGalois.Fam.descendedOldformExists_holds : ArtinGalois.Fam.N_F13_0 := by
  unfold ArtinGalois.Fam.N_F13_0
  intro _ hIns hWeightRingProperties hAT h10 hdesc hform hanc B D A c φ0 hseed K1 _ h h' hsol
  obtain ⟨hOK, hS0, -, hPi⟩ := hseed
  have hone : ∀ (G H : Type) [CommMonoid G] [CommGroup H], IsOfFinOrder (1 : G →* H) := fun G H _ _ =>
    IsOfFinOrder.one
  have h1 : IsOfFinOrder (1 : A.Wax →* (DworkFamily.St.Ql B.p)ˣ) := IsOfFinOrder.one
  obtain ⟨j, hj⟩ := (h10 B D A).1.exists
  obtain ⟨χD, hχD, -, -, -⟩ := (hWeightRingProperties B D c).2.2.2.1 1 1 (hone _ _) (hone _ _)
  have hAri : A.Ari 1 := ⟨by simpa using continuous_const, j, χD, hj, by rw [hχD]; rfl⟩
  obtain ⟨σ, hσ, hσc, hσω⟩ := A.onto 1 1 (Or.inl rfl)
  have hKt : D.K ≤ A.TildeCompositumField := le_sup_left
  have hmK : A.Mid D.K := ⟨⟨h.trans h', σ, hσ, hσc, hσω⟩, hKt⟩
  have hm1 : A.Mid K1 := ⟨⟨h, σ, gal_le' h' hσ, hσc, hσω⟩, h'.trans hKt⟩
  have hgal : ∀ g ∈ DworkFamily.St.Gal K1, ∀ x ∈ D.K, g x ∈ D.K := fun g hg =>
    A.gal g (gal_le' (le_sup_right.trans h) hg)
  have hr : Reach K1 D.K := reach _ K1 rfl h' hgal hsol
  obtain ⟨hd0, hanc'⟩ : A.IsDescE 1 D.K φ0 ∧
      ∀ j, A.IsWeightToAxisArtinMap j → ∃ χ : Arith D, χ.μ = (1 : A.Wax →* _).comp j ∧ Anchor χ φ0 := by
    have e := hanc B D A 1 φ0 hOK hS0 h1 hPi
    refine ⟨e.1, fun j hj => ?_⟩
    obtain ⟨χ, a, b, -⟩ := e.2.2 j hj
    exact ⟨χ, a, b⟩
  obtain ⟨χ0, -, -, hold, -, -, -, htor⟩ := hanc' j hj
  obtain ⟨⟨φd, hφd⟩, -, hbase, -⟩ := hdesc B D A 1 hAri K1 hm1
  obtain ⟨χ, hχμ, hχδ, -, -⟩ := (hWeightRingProperties B (D.sub K1 h h') c).2.2.2.1 1 1 (hone _ _) (hone _ _)
  refine ⟨?_, ⟨φd, hφd⟩, fun φ1 hφ1 => ?_⟩
  · exact (hform B D A 1 hAri hOK hS0 K1 hm1 φd hφd).1
  have hbc : IsCuspidalBaseChange₃ φ1 φ0 := hbase D.K φ1 φ0 hr hmK hφ1 hd0
  obtain ⟨-, ht1, -, hu, -, hform0⟩ := hform B D A 1 hAri hOK hS0 K1 hm1 φ1 hφ1
  obtain ⟨hc, -, hwt, hun, hfix, hord, -⟩ := hform0 j (trivialWeightCharacter K1 h h' χ) hj (by
    show χ.μ = _
    rw [hχμ]; rfl)
  have hlev : ∀ n, χ.Lev n := fun n x => by rw [hχδ]; rfl
  have hunr : ∀ (n : ℕ) (w : RamanujanSelberg.Pl K1), ¬ (D.sub K1 h h').LiesAbovePlaceSet₂ (↑D.S0 ∪ (D.sub K1 h h').AuxiliaryPlaceSet₂ n) w →
      ArtinGalois.Aut.Unr w φ1 := fun n w hw => hun w fun ⟨v, hv, ho⟩ => hw ⟨v, by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp [Datum.AuxiliaryPlaceSet₂] at hv, ho⟩
  refine ⟨hbc, χ, ⟨hχμ, hχδ⟩,
    ⟨hc, hlev 0, hwt, hunr 0, hfix, hord, fun i w hn => absurd rfl hn⟩, ?_⟩
  filter_upwards [hold.2] with n hn
  obtain ⟨-, -, -, -, -, -, hblk⟩ := hn
  exact ⟨hc, hlev n, hwt, hunr n, hfix, hord, fun i w hn0 hw =>
    blk hIns.smo hAT K1 h h' hr hbc (hu rfl) ht1 htor χ hχδ χ0 i n (fun w' hw' => hblk i w' hn0 hw') w hw⟩
