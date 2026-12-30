import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.Construction
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.RamifiedCharacter
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PrimeDegreeStep
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.PowerNonResidue
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.UnramifiedQuadratic
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.Cosets
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.PrescribedActions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Pointwise Classical
open IsDedekindDomain NumberField ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.CoboundaryFieldConstruction

lemma fix_prod {g : CharactersWithLocalConditions.G} {u v w : CharactersWithLocalConditions.Qb} (hw : w = u * v ∨ w = -(u * v)) (gu : g u = u) (gv : g v = v) :
    g w = w := by
  rcases hw with h | h <;> rw [h] <;> simp [map_mul, gu, gv]

lemma omega_one {d1 : I1} (d2 : I2 d1) : d2.ω 1 = 1 :=
  ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_one.2 rfl

lemma omega_ne {p : ℕ} [Fact p.Prime] {d1 : I1} (d2 : I2 d1) (g : CharactersWithLocalConditions.G) : ((d2.ω g : ℤ) : ZMod p) ≠ 0 := by
  rcases ArtinGaloisProofs.DihedralFieldConstruction.ω_val d2 g with h | h <;> rw [h] <;> simp

lemma exists_s {d1 : I1} (d2 : I2 d1) : ∃ s ∈ CharactersWithLocalConditions.Gal d2.kp, d2.ω s = -1 := by
  obtain ⟨pq1, pq2, pl1, pl2⟩ := d2.prime
  have m3 : (4 : ℤ) ∣ (d2.l1 : ℤ) - 1 := by
    have := ArtinGaloisProofs.DihedralFieldConstruction.mod4 d2.cong.2.2.1; omega
  obtain ⟨f3, -, f3m, -⟩ := ArtinGaloisProofs.b1_i9onto.exists_gal_neg_sqrt_fix_other_sqrt (d2 := d2) pl1 (by simp) (a := (d2.l1 : ℤ)) (Or.inl rfl) m3
  simp only [Int.cast_natCast] at f3m
  obtain ⟨s, -, e1, e2, e3, e4⟩ := ArtinGaloisProofs.b1_i9onto.signs (d2 := d2) 1 1 f3
  simp only [AlgEquiv.one_apply] at e1 e2 e4
  refine ⟨s, ?_, ?_⟩
  · show s ∈ CharactersWithLocalConditions.Gal (sqrtF ((d2.q1 : ℚ) * d2.q2) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2))
    rw [CharactersWithLocalConditions.Gal_sup]
    refine ⟨ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt.2 ?_, ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt.2 e4⟩
    have := ArtinGaloisProofs.DihedralFieldConstruction.sq_prod (-(d2.q1 : ℚ)) (-(d2.q2 : ℚ))
    rw [neg_mul_neg] at this
    exact fix_prod this e1 e2
  · exact (ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_neg (ArtinGaloisProofs.DihedralFieldConstruction.l1_ne0 d2)).2 (e3.trans f3m)

theorem main (hB : ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses) (hC : CharactersWithLocalConditions.Chebotarev) (p : ℕ) [hpf : Fact p.Prime] {d1 : I1} {d2 : I2 d1}
    {d3 : I3 p d1 d2} {d4 : I4 d3} (d5 : I5 d4) : Nonempty (I6 d5) := by
  have hp : p.Prime := hpf.out
  have h7 := d3.ge7
  have hωm : ∀ g h : CharactersWithLocalConditions.G, d2.ω (g * h) = d2.ω g * d2.ω h := ArtinGaloisProofs.DihedralFieldConstruction.ω_mul d2
  have hωv : ∀ g : CharactersWithLocalConditions.G, d2.ω g = 1 ∨ d2.ω g = -1 := ArtinGaloisProofs.DihedralFieldConstruction.ω_val d2
  haveI := d1.fdL
  haveI := ArtinGaloisProofs.b1_b21.fd_cyc p hp.pos
  obtain ⟨N0, fN0, hF0N, hn⟩ := CharactersWithLocalConditions.exists_normal ((d1.L ⊔ d2.k') ⊔ DworkFamily.St.cyc p)
  haveI := fN0
  haveI : NumberField (⊥ : CharactersWithLocalConditions.Fld) := CharactersWithLocalConditions.nf ⊥
  have hT : ∀ l ∈ d5.T ∪ d5.T', l.Prime := d5.prime
  have hB' : ∀ q ∈ insert p (d5.T ∪ d5.T'), q.Prime := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | h
    · exact hp
    · exact hT q h
  obtain ⟨P6, hP6, hP6B, hsplit, -⟩ := CharactersWithLocalConditions.exists_t hC (k := ⊥) (N := N0) bot_le _ hB' 0
  haveI := hP6
  obtain ⟨l6, hl6, hl6P⟩ := CharactersWithLocalConditions.exists_prime_under P6
  have hdec : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (l6 : CharactersWithLocalConditions.Zb) ∈ P → CharactersWithLocalConditions.Dec P ≤ CharactersWithLocalConditions.Gal N0 :=
    fun P hP h => dec_le hn hl6 hl6P hsplit hP h
  have hpP6 : (p : CharactersWithLocalConditions.Zb) ∉ P6 := hP6B p (Finset.mem_insert_self _ _)
  have hμ : ∀ z : CharactersWithLocalConditions.Qb, z ^ p = 1 → z ∈ N0 := fun z hz =>
    hF0N (le_sup_right (a := d1.L ⊔ d2.k') (IntermediateField.subset_adjoin ℚ _ hz))
  have hdvd : p ∣ l6 - 1 := by
    have := ArtinGaloisProofs.DihedralFieldConstruction.dvd_q (k := ⊥) (N := N0) (P := P6) hp hpP6 hsplit hμ
    simp only [ArtinGaloisProofs.DihedralFieldConstruction.qq] at this
    rwa [AutomorphyLiftingStatement.card_bot hl6 hP6 hl6P] at this
  haveI := hP6.isPrime
  obtain ⟨χ, hχadd, ⟨F1χ, fF1χ, hχc⟩, g0, hg0I, hg0⟩ := ArtinGaloisProofs.b1_b21.ram_char p l6 hp hl6 hdvd P6 hl6P
  have hk'N : d2.k' ≤ N0 := (le_sup_right.trans (le_sup_left (b := DworkFamily.St.cyc p))).trans hF0N
  have hkpN : d2.kp ≤ N0 := ArtinGaloisProofs.DihedralCocycleKernel.kp_le_k_prime.trans hk'N
  have hl1N : sqrtF (d2.l1 : ℚ) ≤ N0 := ArtinGaloisProofs.DihedralCocycleKernel.l1_le_k'.trans hk'N
  have hDN : CharactersWithLocalConditions.Dec P6 ≤ CharactersWithLocalConditions.Gal N0 := hdec P6 hP6 hl6P
  have hωD : ∀ g ∈ CharactersWithLocalConditions.Dec P6, d2.ω g = 1 := fun g hg =>
    ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_one.2 (ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt.1 (CharactersWithLocalConditions.Gal_anti hl1N (hDN hg)))
  have hkpD : ∀ g ∈ CharactersWithLocalConditions.Dec P6, g ∈ CharactersWithLocalConditions.Gal d2.kp := fun g hg => CharactersWithLocalConditions.Gal_anti hkpN (hDN hg)
  have hnew : New p d5.T d5.T' (d1.L ⊔ d2.k') l6 := by
    refine ⟨hl6, fun h => hP6B l6 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)) hl6P,
      fun h => hP6B l6 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)) hl6P, ?_⟩
    intro P hP hlP g hg σ x hx
    exact fix_conj hn hF0N (hdec P hP hlP (CharactersWithLocalConditions.Ine_le_Dec P hg)) σ hx
  have hspl : SplitIn (d2.k' ⊔ DworkFamily.St.cyc p) l6 := by
    intro P hP hlP g hg σ x hx
    exact fix_conj hn (sup_le hk'N ((le_sup_right (a := d1.L ⊔ d2.k')).trans hF0N)) (hdec P hP hlP hg) σ hx
  obtain ⟨s, hs, hs1⟩ := exists_s d2
  have := fF1χ
  exact build hB d5 P6 l6 hl6P
    (fun q hq => hP6B q (Finset.insert_subset_insert _ Finset.subset_union_left hq)) hnew hspl
    χ hχadd F1χ hχc g0 hg0I hg0 hωD hkpD s hs hs1

end ArtinGaloisProofs.CoboundaryFieldConstruction
