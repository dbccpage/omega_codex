import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicStepsUnramified
open ArtinSoluble ArtinSoluble.C ArtinSoluble.C.Lev Module
variable {p : ℕ} [hp : Fact p.Prime] {K : LimitField p} {w : Place p}

theorem local_unram (f : ↥(w.D ⊓ K.toSubgroup) →ₜ* Multiplicative ℤ_[p]) (hw : w ∉ pPlaces p) (hd : ¬ w.IsDeep K)
    (x : ↥(w.D ⊓ K.toSubgroup)) (hx : (x : 𝔾 p) ∈ w.I) : f x = 1 := by
  obtain ⟨u, hI, hu⟩ := w.exists_unramChar K
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  obtain ⟨m, n, D, _, u', P, B, e⟩ := (isRep_one (K := K) (S := ∅)).exists_presents_local w
  let V := ((one K).res (inf_le_right : w.D ⊓ K.toSubgroup ≤ _)).cocycleFam ℤ_[p] ∅ ℚ_[p]
  have z : ∀ x ∈ localInv ((one K).tate ℤ_[p]).lin w, x = 0 := fun x hx => by_contra fun x0 =>
    hd ((hφ.isDeep_iff hw).2 (Units.ext (PadicInt.ext (smul_left_injective _ x0
      (((tate_lin ⟨φ, hφ.mem⟩ x).symm.trans (hx ⟨φ, hφ.mem⟩ hφ.mem_D)).trans (one_smul ℚ_[p] x).symm)))))
  have dim : finrank ℚ_[p] V = 1 := by
    have : D.rank + finrank ℚ_[p] V = n := Selmer.finrank_of_presents P
    rw [← D.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun y hy =>
      (B ℚ_[p]).injOn hy (Matrix.mulVec_zero _) ((z _ ((B ℚ_[p]).mapsTo hy)).trans (Matrix.mulVec_zero _).symm)),
      finrank_fin_fun] at this
    simp only [Fintype.card_unique, Dual.pDeg, if_neg hw] at e; omega
  let c (f : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p]) : V := ⟨fun g _ => ((f g).toAdd : ℤ_[p]), fun a b => by ext; simp [one],
    .pi fun _ => (IsCont.padic PadicInt.p_nonunit (.id _) (continuous_toAdd.comp f.continuous)).algebraMap ℚ_[p], by simp⟩
  have hc (f g) : (c f).1 g () = ((f g).toAdd : ℤ_[p]) := rfl
  lift φ to ↥(w.D ⊓ K.toSubgroup) using ⟨hφ.mem_D, hφ.mem⟩
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (c u) fun e => by simpa [hc, hu φ hφ] using congr(($e).1 φ ())).1 dim (c f)
  have := congr(($ht).1 x ())
  rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hc, hc, hI _ hx] at this
  exact Multiplicative.toAdd.injective (PadicInt.ext (this.symm.trans (mul_zero t)))

end ArtinAllFieldsProofs.CyclicStepsUnramified
