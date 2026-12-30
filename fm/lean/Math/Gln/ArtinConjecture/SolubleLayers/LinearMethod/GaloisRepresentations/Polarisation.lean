import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.RepresentationDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Polarisation.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

theorem Polar.simple_root [IsDomain R] {P P' : Polynomial R} {n : ℕ} {a : R} (hn : P.natDegree ≤ n) (e : P.reflect n = C a * P')
    (root : P.eval 1 = 0) (simple : P.derivative.eval 1 ≠ 0) : P'.eval 1 = 0 ∧ P'.derivative.eval 1 ≠ 0 := by
  obtain ⟨U, rfl⟩ := dvd_iff_isRoot.2 root
  have hU : U.eval 1 ≠ 0 := by simpa using simple
  rw [natDegree_mul (X_sub_C_ne_zero _) (by rintro rfl; simp at hU), natDegree_X_sub_C] at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hn)
  rw [reflect_mul _ _ (natDegree_X_sub_C _).le (by omega)] at e
  let _ := invertibleOne (α := R)
  have r : (U.reflect m).eval 1 = U.eval 1 := by simpa using eval₂_reflect_mul_pow (.id R) 1 m U (by omega)
  have d : -U.eval 1 = a * P'.derivative.eval 1 := by simpa [r] using congrArg (·.derivative.eval 1) e
  obtain ⟨a0, h⟩ := mul_ne_zero_iff.1 (d ▸ neg_ne_zero.2 hU)
  exact ⟨by simpa [a0] using congrArg (eval 1) e, h⟩

theorem PreRep.Descends.trace_conjugate_eq_trace_inv {M : PreRep X} {θ ρ} (hM : M.Descends θ ρ) (h : Laws θ) (g : D.GK) :
    (M.ρ (D.cK g)).trace = (M.ρ g⁻¹).trace := by
  obtain ⟨S₀, g₀, fl⟩ := h.flips
  obtain ⟨S₁, le, g₁, c₁⟩ := g₀.exists_cStable
  obtain ⟨w, hw, good, deep, γ, frob, ell, -, root, simple⟩ := h.pivot S₁ g₁.toIsPrimeSet
  obtain ⟨S, k, _, x, le', hc, wide, hx⟩ := exists_wide (Λ := X.Λ) g₁ c₁ (fun a => hw (.inl a)) good deep frob ell
  have wR : w ∉ D.pR := fun a => a.elim good.1 fun a => hw (.inr a)
  have e := hM.isDet.frob w (fun a => wR (.inr a)) good deep γ frob ell
  have e' := hM.isDet.frob (D.c • w) (fun a => wR ((Polar.c_mem_iff D.conjStable_basePlaces D.isGoodModulus_basePlaces w).1 (.inr a)))
    ((D.good_smul D.c_mem_F).2 good) (deep.conj (Polar.e_mem Polar.coe_conjEquiv)) (D.cK γ) (frob.conj (Polar.e_mem Polar.coe_conjEquiv))
    ((Polar.ell_conj_eq_zero_iff γ).2 ell)
  have simple : (X.H w).derivative.eval 1 ≠ 0 := fun a => simple (a ▸ zero_mem _)
  rw [← Det.trace_of, ← Det.trace_of, ← hM.map_eq, Det.trace_map, Det.trace_map]
  exact congrArg _ <| Polar.trace_conjugate_eq_trace_inv wide hc
    (fun T a b c => (fl T (le.trans (le'.trans a)) b c).imp fun _ F => ⟨⟨F.2.1, F.2.2⟩, F.1.dvd⟩) (h.b_eq false)
    (by rw [h.H_eq]; exact hM.isDet) (hM.irr.imp fun _ a => ⟨a.1, fun b => a.2 (bot_le (a := X.𝔓) b)⟩) (hM.genericKuriharaRelation false)
    ⟨(D.good_iff good.1 frob).1 good, deep.2 ⟨frob.mem_D, γ.2⟩, ell, by rwa [e]⟩ (by rwa [e])
    (by rw [e']; exact Polar.simple_root (h.H_natDegree w wR) (h.H_c w wR) root simple) hx g

end ArtinSoluble.L.Rep
