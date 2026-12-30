import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.CloseRoots
import Gln.AnabelianGeometry.Foundations.Valuations.RootTransport.Main

noncomputable section

namespace PadicSections
namespace G
namespace FixedRootReduction

open Polynomial RootReductionIntegrality ValuationTaylorExpansion NearbyMonicRoots

variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p] (W : ValuationSubring E)

open Classical in
def res (G : E[X]) (α : E) : E :=
  if h : ∃ r, IsFrobeniusPowerFixed p r ∧ G.eval r = 0 ∧ W.valuation (α - r) < 1 then h.choose else 0

theorem res_spec [IsAlgClosed E] (F G : E[X]) (hF : F.Monic) (hG : G.Monic)
    (hFc : ∀ k, F.coeff k ∈ W) (hGk : ∀ k, IsFrobeniusPowerFixed p (G.coeff k))
    (hFG : ∀ k, W.valuation (G.coeff k - F.coeff k) < 1) {α : E} (hα : F.eval α = 0) :
    IsFrobeniusPowerFixed p (res (p := p) W G α) ∧ G.eval (res (p := p) W G α) = 0 ∧
      W.valuation (α - res (p := p) W G α) < 1 := by
  have h := root_close W F G hF hG hFc hGk hFG hα
  unfold res
  rw [dif_pos h]
  exact h.choose_spec

theorem res_pow [IsAlgClosed E] (x : E ≃+* E) (N : ℕ)
    (hxv : ∀ a ∈ W, W.valuation (x a - a ^ (p ^ N)) < 1)
    (F G : E[X]) (hF : F.Monic) (hG : G.Monic)
    (hFc : ∀ k, F.coeff k ∈ W) (hGk : ∀ k, IsFrobeniusPowerFixed p (G.coeff k))
    (hFG : ∀ k, W.valuation (G.coeff k - F.coeff k) < 1) {α : E} (hα : F.eval α = 0)
    (hαx : x α = α) : (res (p := p) W G α) ^ (p ^ N) = res (p := p) W G α := by
  obtain ⟨hrk, -, har⟩ := res_spec W F G hF hG hFc hGk hFG hα
  have hαW := root_mem W F hF hFc hα
  have hrW := k_mem W hrk
  have h1 : W.valuation (α - α ^ (p ^ N)) < 1 := by
    have := hxv α hαW; rwa [hαx] at this
  have h2 := cl_pow W hαW hrW har (p ^ N)
  apply k_eq W (k_pow hrk _) hrk
  exact cl_trans W (cl_symm W h2) (cl_trans W (cl_symm W h1) har)

theorem bij [IsAlgClosed E] (x : E ≃+* E) (N : ℕ)
    (hxW : ∀ a, x a ∈ W ↔ a ∈ W) (hxv : ∀ a ∈ W, W.valuation (x a - a ^ (p ^ N)) < 1)
    (F G : E[X]) (hF : F.Monic) (hG : G.Monic)
    (hFc : ∀ k, F.coeff k ∈ W) (hGk : ∀ k, IsFrobeniusPowerFixed p (G.coeff k))
    (hFG : ∀ k, W.valuation (G.coeff k - F.coeff k) < 1) (hdeg : F.natDegree = G.natDegree)
    (hsim : ∀ r, IsFrobeniusPowerFixed p r → G.eval r = 0 → (derivative G).eval r ≠ 0)
    (hfix : F.map (x : E →+* E) = F) :
    Set.BijOn (res (p := p) W G) {α | F.eval α = 0 ∧ x α = α}
      {r | IsFrobeniusPowerFixed p r ∧ r ^ (p ^ N) = r ∧ G.eval r = 0} := by
  have hG0 : G ≠ 0 := hG.ne_zero
  have hmaps : Set.MapsTo (res (p := p) W G) {α | F.eval α = 0 ∧ x α = α}
      {r | IsFrobeniusPowerFixed p r ∧ r ^ (p ^ N) = r ∧ G.eval r = 0} := by
    rintro α ⟨hα, hαx⟩
    obtain ⟨hrk, hr0, -⟩ := res_spec W F G hF hG hFc hGk hFG hα
    exact ⟨hrk, res_pow W x N hxv F G hF hG hFc hGk hFG hα hαx, hr0⟩
  have hinj : Set.InjOn (res (p := p) W G) {α | F.eval α = 0 ∧ x α = α} := by
    rintro α ⟨hα, -⟩ β ⟨hβ, -⟩ he
    obtain ⟨hrk, hr0, har⟩ := res_spec W F G hF hG hFc hGk hFG hα
    obtain ⟨-, -, hbr⟩ := res_spec W F G hF hG hFc hGk hFG hβ
    rw [← he] at hbr
    exact inj_near W F G hF hFc hGk hFG hrk (hsim _ hrk hr0) hα hβ har hbr
  have hcnt := rootCountTransferAtPlace_holds p E E W id (Set.bijOn_id _) (fun _ _ _ _ => ⟨rfl, rfl⟩) F G G hF hG
    (sep_of G hG hGk hsim) hdeg hGk (fun _ => rfl) (fun k => cl_symm W (hFG k)) x N hxW hxv hfix
  have hT : {y : E | y ^ (p ^ N) = y ∧ G.eval y = 0} =
      {r | IsFrobeniusPowerFixed p r ∧ r ^ (p ^ N) = r ∧ G.eval r = 0} := by
    ext y; constructor
    · rintro ⟨h1, h2⟩; exact ⟨k_root G hG0 hGk h2, h1, h2⟩
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  rw [hT] at hcnt
  refine ⟨hmaps, hinj, ?_⟩
  have hfin : {r | IsFrobeniusPowerFixed p r ∧ r ^ (p ^ N) = r ∧ G.eval r = 0}.Finite :=
    (Polynomial.finite_setOf_isRoot hG0).subset fun r hr => hr.2.2
  have heq := Set.eq_of_subset_of_ncard_le hmaps.image_subset
    (by rw [Set.ncard_image_of_injOn hinj, hcnt]) hfin
  intro r hr; rw [← heq] at hr; exact hr

end FixedRootReduction
end G
end PadicSections

end
