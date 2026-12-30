import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.PurelyInseparableDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.RamificationIndex
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace RamificationBound₂

open B V

theorem ram_bound {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) {k Z F : Type} [Field k] [Field Z]
    [Field F] [Algebra k Z] [Algebra k F] [IsAlgClosed k] [CharP k p] [Algebra Z F] [IsScalarTower k Z F]
    (hZ : IsFunField k Z) (hF : IsFunField k F) (b : ℕ) (hd : Field.finSepDegree Z F < l ^ (b + 1))
    (W : HPlace k F) (Vp : HPlace k Z) (hWV : PlaceLiesOver₅ W Vp) :
    ∃ e : ℕ, 0 < e ∧ LiesOverWithRamificationIndex W Vp e ∧ ¬ l ^ (b + 1) ∣ e := by
  obtain ⟨halg, hfd⟩ := SeparableDegreeFinrank.fd hZ hF
  have _ : IsScalarTower k (separableClosure Z F) F :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change algebraMap k F c = ((algebraMap k (separableClosure Z F) c : separableClosure Z F) : F); rfl)
  have hS := fundamentalIdentityRamification_holds k Z (separableClosure Z F) hZ inferInstance inferInstance
  have hB0S := PadicSections.V.CBaseT_base k (separableClosure Z F) hS.1
  have hB0F := PadicSections.V.CBaseT_base k F hF
  obtain ⟨WS, hWSdef⟩ : ∃ WS : HPlace k (separableClosure Z F), WS = PlaceRestriction₂.res (F := (separableClosure Z F)) (E := F) W := ⟨_, rfl⟩
  have hWSover : PlaceLiesOver₅ W WS := by rw [hWSdef]; exact PlaceRestriction₂.res_over W
  have hover : PlaceLiesOver₅ WS Vp := by
    rw [hWSdef]
    change (W.1.comap (algebraMap (separableClosure Z F) F)).comap (algebraMap Z (separableClosure Z F)) = Vp.1
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hWV
  obtain ⟨Sset, e₂, hmem, hram₂, hsum⟩ := hS.2 Vp
  have hWS : WS ∈ Sset := (hmem WS).2 hover
  obtain ⟨he₂0, he₂⟩ := hram₂ WS hWS
  have he₂d : e₂ WS ≤ Field.finSepDegree Z F := by
    rw [← SeparableDegreeFinrank.finrank_separableClosure_eq_finSepDegree, ← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hWS
  obtain ⟨e₁, he₁0, he₁⟩ := RamificationValuationTransfer.ram hB0S.2.1 hB0F.2.1 hB0F.2.2.1 W WS
    hWSover
  have hcS : CharP (separableClosure Z F) p := charP_of_injective_algebraMap (algebraMap k (separableClosure Z F)).injective p
  have hxS : ExpChar (separableClosure Z F) p := ExpChar.prime hp
  obtain ⟨u, hu⟩ := hB0F.2.1 W
  obtain ⟨n, σ, hσ⟩ := IsPurelyInseparable.pow_mem (separableClosure Z F) p u
  have hu0 : u ≠ 0 := fun h0 => Voc_unif_ne_zero W hu (by simp [h0])
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hσ
    exact pow_ne_zero _ hu0 hσ.symm
  obtain ⟨Dσ, hDσ⟩ := hB0S.2.2.1 σ hσ0
  obtain ⟨uS, huS⟩ := hB0S.2.1 WS
  have huS0 : uS ≠ 0 := fun h0 => Voc_unif_ne_zero WS huS (by simp [h0])
  have h1 : WS.1.valuation σ = WS.1.valuation (uS ^ (Dσ WS)) := by rw [map_zpow₀]; exact hDσ WS uS huS
  have h2 := RamificationValuationTransfer.val_transfer hWSover (zpow_ne_zero _ huS0) h1
  have h3 : W.1.valuation u ^ ((p ^ n : ℕ) : ℤ) = W.1.valuation u ^ ((e₁ : ℤ) * Dσ WS) := by
    calc W.1.valuation u ^ ((p ^ n : ℕ) : ℤ) = W.1.valuation (u ^ p ^ n) := by rw [zpow_natCast, map_pow]
      _ = W.1.valuation (algebraMap (separableClosure Z F) F σ) := by rw [hσ]
      _ = W.1.valuation (algebraMap (separableClosure Z F) F (uS ^ Dσ WS)) := h2
      _ = W.1.valuation (algebraMap (separableClosure Z F) F uS) ^ Dσ WS := by rw [map_zpow₀, map_zpow₀]
      _ = (W.1.valuation u ^ e₁) ^ Dσ WS := by rw [he₁.2 uS u huS hu]
      _ = W.1.valuation u ^ ((e₁ : ℤ) * Dσ WS) := by rw [zpow_mul, zpow_natCast]
  have h4 := PlaceRestriction₂.exp_inj hu h3
  have h5 : e₁ ∣ p ^ n := Int.natCast_dvd_natCast.1 ⟨_, h4⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h5
  refine ⟨e₁ * e₂ WS, Nat.mul_pos he₁0 he₂0, ⟨hWV, fun t t' ht ht' => ?_⟩, ?_⟩
  · have h6 := he₂.2 t uS ht huS
    have h7 : WS.1.valuation (algebraMap Z (separableClosure Z F) t) = WS.1.valuation (uS ^ (e₂ WS)) := by rw [map_pow]; exact h6
    have h8 := RamificationValuationTransfer.val_transfer hWSover (pow_ne_zero _ huS0) h7
    rw [← IsScalarTower.algebraMap_apply, map_pow, map_pow, he₁.2 uS t' huS ht', ← pow_mul] at h8
    exact h8
  · intro hdvd
    have hcop : Nat.Coprime (l ^ (b + 1)) e₁ := by
      rw [hj]; exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hl hp).2 hlp)
    have h9 := hcop.dvd_of_dvd_mul_left hdvd
    have h10 := Nat.le_of_dvd he₂0 h9
    omega

end RamificationBound₂

end PadicSections.G.Mv




