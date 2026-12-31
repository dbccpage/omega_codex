import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.RankOneCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.Loc
open PadicHodge ArtinAllFieldsProofs.DeterminantTwistingCharacter.Char1
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H H' : Subgroup (Γ p)}

theorem crys_congr {ρ ρ' : LRep p n} (h : Crys H ρ) (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = ρ g) :
    Crys H' ρ' :=
  ((PadicHodge.local_admissibility_laws p).res n H H' ρ ρ' 1 1 o (fun g hg => by simpa using le hg) fun g hg => by simpa using e g hg).1 h

theorem wd_congr {ρ ρ' : LRep p n} {r N} (h : IsWeilDeligneRepOf H ρ r N) (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H)
    (e : ∀ g ∈ H', ρ' g = ρ g) : IsWeilDeligneRepOf H' ρ' r N := by
  simpa using ((PadicHodge.local_admissibility_laws p).res n H H' ρ ρ' 1 1 o (fun g hg => by simpa using le hg) fun g hg => by simpa using e g hg).2.2.2.2 r N h

def ker (H : Subgroup (Γ p)) (c : Γ p → (Qp p)ˣ) (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b) : Subgroup (Γ p) where
  carrier := {g | g ∈ H ∧ c g = 1}
  one_mem' := ⟨one_mem H, by
    have := hc 1 (one_mem H) 1 (one_mem H)
    rw [one_mul] at this
    exact left_eq_mul.1 this⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hc a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have h1 : c 1 = 1 := by
      have := hc 1 (one_mem H) 1 (one_mem H)
      rw [one_mul] at this
      exact left_eq_mul.1 this
    have := hc a ha.1 a⁻¹ (inv_mem ha.1)
    rwa [mul_inv_cancel, h1, ha.2, one_mul, eq_comm] at this⟩

theorem ker_le (c : Γ p → (Qp p)ˣ) (hc) : ker H c hc ≤ H := fun _ h => h.1

theorem ker_open (oH : IsOpen (H : Set (Γ p))) (c : Γ p → (Qp p)ˣ) (hc) (cc : ContinuousOn (fun g => (c g : Qp p)) H) {m : ℕ}
    (m0 : 0 < m) (hm : ∀ g ∈ H, c g ^ m = 1) : IsOpen (ker H c hc : Set (Γ p)) := by
  classical
  have fin : ((Polynomial.nthRootsFinset m (1 : Qp p)).erase 1 : Set (Qp p)).Finite := Finset.finite_toSet _
  have o := cc.isOpen_inter_preimage oH fin.isClosed.isOpen_compl
  refine (congrArg IsOpen (Set.ext fun g => ?_)).mpr o
  refine ⟨fun h => ⟨h.1, fun q => (Finset.mem_erase.1 q).1 (by simp [h.2])⟩, fun h => ⟨h.1, ?_⟩⟩
  by_contra ne
  exact h.2 (Finset.mem_erase.2 ⟨fun q => ne (Units.ext q), (Polynomial.mem_nthRootsFinset m0 1).2 (by
    rw [← Units.val_pow_eq_pow_val, hm g h.1, Units.val_one])⟩)

theorem wd_twist {ρ ρ' : LRep p n} {r} (h : IsWeilDeligneRepOf H ρ r 0) (c : Γ p → (Qp p)ˣ) (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b)
    (cc : ContinuousOn (fun g => (c g : Qp p)) H) {m : ℕ} (m0 : 0 < m) (hm : ∀ g ∈ H, c g ^ m = 1)
    (e : ∀ g ∈ H, (ρ' g).val = (c g : Qp p) • (ρ g).val) : IsWeilDeligneRepOf H ρ' (fun g => (c g : Qp p) • r g) 0 := by
  obtain ⟨⟨oH, mu, ct⟩, H₀, W, o₀, le, h1, h2, h3⟩ := h
  refine ⟨⟨oH, fun a ha b hb => Units.ext ?_, (cc.smul ct).congr e⟩, H₀ ⊓ ker H c hc, W, o₀.inter (ker_open oH c hc cc m0 hm),
    inf_le_left.trans le, fun g hg => ?_, h2, fun g hg a b hd => ?_⟩
  · rw [e _ (mul_mem ha hb), hc a ha b hb, mu a ha b hb, Units.val_mul, Units.val_mul, Units.val_mul, e a ha, e b hb,
      smul_mul_smul_comm]
  · refine Eq.trans ?_ (h1 g hg.1)
    rw [act, act, e g (le hg.1), hg.2.2, Units.val_one, one_smul]
  · have s := h3 g hg a b hd
    simp only [act] at s ⊢
    have sm : ∀ (x : Qp p) (M : Matrix (Fin n) (Fin n) (Qp p)), (x • M).map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) =
        algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) x • M.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) := fun x M =>
      Matrix.ext fun i j => by simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [e g hg, sm, sm,
      Matrix.smul_mul, Matrix.mul_smul, ← s]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← AlgHom.coe_pow, map_mul, AlgHom.commutes]

theorem det_unr {ρ : LRep p n} {r} (h : IsWeilDeligneRepOf H ρ r 0) {μ : Γ p → (Qp p)ˣ} (hμ : Crys H (d1 μ))
    (c : Γ p → (Qp p)ˣ) (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b)
    (cc : ContinuousOn (fun g => (c g : Qp p)) H) {m : ℕ} (m0 : 0 < m) (hm : ∀ g ∈ H, c g ^ m = 1)
    (ci : ∀ g ∈ H, Deg g 0 0 → c g = 1) (e : ∀ g ∈ H, dt ρ g = μ g * c g) :
    ∀ g ∈ H, Deg g 0 0 → (r g).det = 1 := by
  intro g hg hd
  have o := ker_open h.1.1 c hc cc m0 hm
  have w := wd_congr (wd_det h) o (ker_le c hc) fun _ _ => rfl
  have cr : Crys (ker H c hc) (d1 (dt ρ)) := crys_congr hμ o (ker_le c hc) fun x hx => by
    rw [d1, d1, e x hx.1, hx.2, mul_one]
  have q := congrFun (congrFun (PadicHodge.Z.isWD_eq_one_of_sSt_of_deg_zero w (PadicHodge.semistable_of_crystalline cr) ⟨hg, ci g hg hd⟩ hd) 0) 0
  simpa using q

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.Loc
