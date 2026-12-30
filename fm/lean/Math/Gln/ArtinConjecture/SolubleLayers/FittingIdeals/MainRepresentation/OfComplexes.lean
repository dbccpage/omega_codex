import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.BigCohenMacaulay
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds

namespace ArtinSoluble.R.Main

open Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A] {n : ℕ} {lam : ℤ_[p]ˣ}

theorem exists_input [D.Strict] {𝔫 : Ideal A} [IsAdicComplete 𝔫 A] (C : Pair (D.frame n lam) 𝔫) (hp : (p : A) ∈ 𝔫)
    (hk : ∀ a : A ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a) (hl : lam ≠ -1) (hne : 𝔫 ≠ ⊤) : ∃ V, Nonempty (Input C V) := by
  obtain ⟨V, hV, rep, -⟩ := C.exists_lift hp hk hl
  refine ⟨V, ⟨hV, (D.fullTower n).dir, fun _ _ h => h.elim, 
    (rep (D.fullTower n) _ ⟨rfl, fun _ => Setting.Tower.mem_dir (T := D.fullTower n)⟩).some,
    fun E _ _ ⟨_, k⟩ => Pair.acyclic (T := D.fullTower n) C hp hk E k, fun w hw L hL => ?_,
    fun t m => (Pair.exists_retractions (T := D.fullTower n) C hp hk hl hne t m).some⟩⟩
  let T : D.Tower := ⟨n, w.prime D.Kc, (w.isPrimeSet_prime _).mono D.setting_le_conjugationFixedField, (w.isPrimeSet_prime _).stable _ D.conjugation_mem_conjugationFixedField,
    by rintro _ ⟨g, hg, rfl⟩ H; exact hw (.inl (by simpa using H)),
    by rintro _ ⟨g, hg, rfl⟩ H; exact hw (.inr ((D.R_primeSet.stable.smul_mem_iff (D.basicData_Kc_le_F hg)).1 H))⟩
  refine ⟨T.dir, ?_, fun N hN => hN w (w.mem_prime_self _), fun E _ _ ⟨_, k⟩ => Pair.acyclic (T := T) C hp hk E k⟩
  rintro _ ⟨g, hg, rfl⟩ x hx
  have h1 : g⁻¹ * x * g ∈ L.L.U :=
    hL ⟨Place.mem_I_smul.1 hx.1, by simpa using D.conj_mem_K (inv_mem (D.basicData_Kc_le_F hg)) hx.2⟩
  simpa [mul_assoc] using L.L.conj_mem g hg _ h1

theorem mainRep_of_complexes {X : Slice D} (hX : X.Laws) [Algebra (Iwasawa X.Λ D.Γ) A]
    [CA.IsBigCM (Iwasawa X.Λ D.Γ) A] (C : Complexes (D.frame n lam) (nn (Iwasawa X.Λ D.Γ) A)) (hl : lam ≠ -1)
    (h : lam = 1 → ∀ t b S (hS : D.IsLarge S), D.CStable S → ∀ x, InFitt C t b S x →
      mapCoeff _ (algebraMap _ A) (thetaΓ X t b hS) ∣ x) : Nonempty (MainRep X) := by
  have := nn_complete (Iwasawa X.Λ D.Γ) A
  obtain ⟨V, ⟨I⟩⟩ := exists_input C.toPair (p_mem_nn _ A p) (nn_nilpotent _ A) hl (nn_ne_top _ A)
  exact mainRep_of_input hX I (h (C.toPair.lam_eq_one (p_mem_nn _ A p) (nn_nilpotent _ A) hl (nn_ne_top _ A)))

end ArtinSoluble.R.Main
