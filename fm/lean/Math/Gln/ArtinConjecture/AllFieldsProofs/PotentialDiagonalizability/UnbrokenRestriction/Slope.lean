import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.FrobeniusFlags
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineRestrictionSlopes
open Polynomial ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem crys_restr {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} (hH' : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H)
    (U : PadicHodge.LRep p n) (h : PadicHodge.Crys H U) : PadicHodge.Crys H' U :=
  ((PadicHodge.local_admissibility_laws p).res n H H' U U 1 1 hH' (fun g hg => by simpa using hle hg) (fun g _ => by simp)).1 h

theorem ht_restr {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} (hH' : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H)
    (U : PadicHodge.LRep p n) (hc : PadicHodge.Crys H U) (γ : PadicHodge.Γ p) (M : Multiset ℤ) (hM : PadicHodge.HasHT H U γ M) :
    PadicHodge.HasHT H' U γ M := by
  have L := PadicHodge.local_admissibility_laws p
  have hHTL : PadicHodge.IsHodgeTateLocal H U := L.hodgeTateOfDeRham n H U (L.cris_dR n H U hc)
  have hR := ((L.res n H H' U U 1 1 hH' (fun g hg => by simpa using hle hg) (fun g _ => by simp)).2.2.2.1 hHTL).2
  exact (hR γ M).1 (by simpa using hM)

theorem fix_anti {𝒦 𝒦' : PField p} (h : 𝒦 ≤ 𝒦') : 𝒦'.fixingSubgroup ≤ 𝒦.fixingSubgroup := by
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  exact fun x hx => hσ x (h hx)

theorem le_map_pull {α β : Type} [DecidableEq β] (g : α → β) :
    ∀ (M : Multiset α) (s : Multiset β), s ≤ M.map g → ∃ t ≤ M, t.map g = s := by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro s hs
    have e : s = 0 := by simpa using hs
    exact ⟨0, le_rfl, by simp [e]⟩
  | cons a M ih =>
    intro s hs
    rw [Multiset.map_cons] at hs
    by_cases ha : g a ∈ s
    · have h1 : s.erase (g a) ≤ M.map g := by
        have := Multiset.erase_le_erase (g a) hs
        rwa [Multiset.erase_cons_head] at this
      obtain ⟨t, ht, e⟩ := ih _ h1
      exact ⟨a ::ₘ t, Multiset.cons_le_cons a ht, by rw [Multiset.map_cons, e, Multiset.cons_erase ha]⟩
    · obtain ⟨t, ht, e⟩ := ih s ((Multiset.le_cons_of_notMem ha).1 hs)
      exact ⟨t, ht.trans (Multiset.le_cons_self _ _), e⟩

theorem roots_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (m : ℕ) :
    (A ^ m).charpoly.roots = A.charpoly.roots.map (· ^ m) := by
  have hc : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A)
      IsAlgClosed.card_roots_eq_natDegree).symm
  have e := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ (A := A) hc m
  rw [e, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, roots_multiset_prod_X_sub_C]

theorem slope_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) (PadicHodge.Qp p)) (f m : ℕ) (hm : 0 < m) (X : ℕ → ℤ)
    (h : ∀ s ≤ A.charpoly.roots, 0 < s.card → s.card < N → ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * X s.card)) :
    ∀ s ≤ (A ^ m).charpoly.roots, 0 < s.card → s.card < N →
      ‖s.prod‖ ^ 2 < (p : ℝ) ^ (((f * m : ℕ) : ℤ) * X s.card) := by
  classical
  intro s hs h0 h1
  rw [roots_pow] at hs
  obtain ⟨t, ht, rfl⟩ := le_map_pull _ _ _ hs
  rw [Multiset.card_map] at h0 h1 ⊢
  have key := h t ht h0 h1
  rw [Multiset.prod_map_pow, Multiset.map_id', norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  have e : (p : ℝ) ^ (((f * m : ℕ) : ℤ) * X t.card) = ((p : ℝ) ^ ((f : ℤ) * X t.card)) ^ m := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [e]
  exact pow_lt_pow_left₀ key (by positivity) hm.ne'

theorem map_iter {R : Type} [CommRing R] {n : ℕ} (φ : R →+* R) (W B : Matrix (Fin n) (Fin n) R)
    (hW : W.map φ = W * B) (hB : B.map φ = B) : ∀ k : ℕ, W.map (⇑φ)^[k] = W * B ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', ← Matrix.map_map, ih, Matrix.map_mul, hW, Matrix.map_pow, hB, pow_succ', mul_assoc]

theorem map_iter_mul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} (ψ : S →ₐ[R] S)
    (W : Matrix (Fin n) (Fin n) S) (A : Matrix (Fin n) (Fin n) R) (f : ℕ)
    (hW : W.map (⇑ψ)^[f] = W * A.map (algebraMap R S)) (m : ℕ) :
    W.map (⇑ψ)^[f * m] = W * (A ^ m).map (algebraMap R S) := by
  have e : (⇑ψ)^[f] = ⇑((ψ ^ f).toRingHom) := by
    funext x
    exact (congrFun (AlgHom.coe_pow ψ f) x).symm
  rw [Function.iterate_mul, e, Matrix.map_pow]
  rw [e] at hW
  refine map_iter _ W _ hW ?_ m
  ext i j
  simp only [Matrix.map_apply]
  exact (ψ ^ f).commutes (A i j)

theorem frobeniusMatrix_pow_of_le {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} (hle : H' ≤ H) (ρ : PadicHodge.LRep p n) (f : ℕ)
    (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (m : ℕ) : EichlerShimuraIwahori.HasFrobeniusMatrix H' ρ (f * m) (A ^ m) := by
  obtain ⟨W, hW, hφ⟩ := h
  exact ⟨W, fun g hg => hW g (hle hg), map_iter_mul _ W.val A f hφ m⟩

end ArtinAllFieldsProofs.CrystallineRestrictionSlopes
