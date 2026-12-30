import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.BlockMatrices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Eigenbasis
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix TensorProduct
open PadicHodge Finset

noncomputable section
namespace ArtinGaloisProofs.SlopesInExtensions
open WeilDeligneTheory.S
variable {p : ℕ} [Fact p.Prime]

theorem linearIndependent_nu_hodgeTateSpace {m : ℕ} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p m} {δ : Γ p} {i : ℤ}
    {J : Type} [Fintype J] (x : J → HodgeTateSpace H ρ δ i) (hx : LinearIndependent (Qp p) x) :
    LinearIndependent ℂ_[p] fun j l => nu δ⁻¹ ((x j).1 l) := by
  obtain ⟨H', o', -, ey⟩ := nu_eig ho (fun _ : J => i) (fun j => (x j).1) fun j => (x j).2
  have e0 : ∀ (g : Γ p) (i : ℤ), io ((epsL g ^ i : (Qp p)ˣ) : Qp p) ≠ 0 := fun g i =>
    (map_ne_zero _).2 (Units.ne_zero _)
  refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (mr (fun j l => nu δ⁻¹ ((x j).1 l)) H'
    (fun g => AddMonoidHom.mk' (fun v => (ρ g).val.map (fun z => io (δ⁻¹ z)) *ᵥ fun l => σC g (v l)) fun v w => by
      rw [← Matrix.mulVec_add]; congr 1; ext; simp)
    (fun g _ c v => by
      simp only [AddMonoidHom.mk'_apply, ← Matrix.mulVec_smul]; congr 1; ext; simp)
    (fun g _ => (io ((epsL g ^ i : (Qp p)ˣ) : Qp p))⁻¹) (fun g _ => inv_ne_zero (e0 _ _))
    (fun g hg j => (eq_inv_smul_iff₀ (e0 _ _)).2 (ey g hg j)) ⊥ (fun c j₀ h1 h2 h3 => by
      obtain ⟨e, he⟩ := pure PadicHodge.tate o' (fun _ : J => i) c i h3
      have hs := mu_inj PadicHodge.tate ho (∑ j, δ (e j) • x j).2 fun l => by
        have := congrFun h2 l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fun j => (he j).1] at this
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, map_sum, nu_smul,
          AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, smul_eq_mul]
        exact this
      have := Fintype.linearIndependent_iff.1 hx (fun j => δ (e j)) (Subtype.ext hs) j₀
      rw [(he j₀).1, (map_eq_zero _).1 this] at h1
      simp at h1) c hc)

theorem fd_ht {m : ℕ} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (ρ : LRep p m) (δ : Γ p) (i : ℤ) :
    FiniteDimensional (Qp p) (HodgeTateSpace H ρ δ i) := by
  have hr : Module.rank (Qp p) (HodgeTateSpace H ρ δ i) ≤ m := by
    refine rank_le fun s hs => ?_
    have := (linearIndependent_nu_hodgeTateSpace ho (fun j : s => (j : HodgeTateSpace H ρ δ i)) hs).fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe] at this
    exact_mod_cast this
  haveI : Module.Free (Qp p) (HodgeTateSpace H ρ δ i) := Module.Free.of_divisionRing _ _
  exact Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0))

end ArtinGaloisProofs.SlopesInExtensions
