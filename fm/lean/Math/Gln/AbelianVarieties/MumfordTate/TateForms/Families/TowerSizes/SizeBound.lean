import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.TableAtPoint
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.FirstDerivativeBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.JetBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.LinearRecursion
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.HeatEquation.Main

noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem exists_thetaJet_towerSize_bound (h : Std Φ K l) : ∃ C, ∀ ν ≠ 0, ∀ (X : Tow Φ K (l ^ ν)) m i α,
    X.HasIntegralSize (C * ν * (α.degree + 1) * Nat.log 2 (α.degree + 2)) ⟨_, X.fibreDerivative_mem m i α⟩ := by
  obtain ⟨c, hc⟩ := tow_val h
  obtain ⟨u, hu, e⟩ := inv_reg (K := K) h.fam 1
  obtain ⟨s, hs⟩ := sz_fin h (fun b : Bool => u * cond b (2 : ℕ) (l : ℕ))
    fun b => mul_mem hu (by cases b <;> exact natCast_mem _ _)
  obtain ⟨C₁, h₁⟩ := exists_table_firstDeriv_bound Φ.ι g (c + s)
  obtain ⟨C₂, h₂⟩ := exists_valuation_jet_bound Φ.ι g
  have l0 : l ≠ 0 := h.fam.b_dvd.1.pos.ne'
  refine ⟨C₂ * ((C₁ + 1) * (c + s + l)), fun ν hν X m i α => X.towerSize_of_valuation_bound h _ _ fun F _ _ φ γ hγ => ?_⟩
  obtain ⟨cf, hr, ha⟩ := hc _ (pow_ne_zero ν l0) X F φ γ hγ
  let u' : X.S := ⟨u, X.le hu⟩
  have e' : φ u' * (2 * l) = 1 := by
    have : u' * ((2 * l ^ 1 : ℕ) : X.S) = 1 := Subtype.ext e
    simpa [map_ofNat] using congrArg φ this
  have b2 : γ.Bd (c + s) (2 : F)⁻¹ := by
    have := hγ _ _ (hs (c + s) (by omega) false _ X (u' * l) rfl)
    rwa [map_mul, map_natCast, eq_inv_of_mul_eq_one_left (a := φ u' * l) (b := 2) (by linear_combination e')] at this
  have bl : γ.Bd ((c + s + l) * ν) ((l ^ ν : ℕ) : F)⁻¹ := by
    have := hγ _ _ (hs (c + s + l) (by omega) true _ X (u' * (2 : ℕ)) rfl)
    rw [map_mul, map_natCast, eq_inv_of_mul_eq_one_left (a := φ u' * (2 : ℕ)) (b := l) (by push_cast; linear_combination e')] at this
    simpa using γ.isSz.pow this ν
  have t1 : c + s + l ≤ (c + s + l) * ν := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hν)
  have t2 : l ^ ν ≤ 2 ^ ((c + s + l) * ν) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))) _
  have o := h₁ F γ _ _ _ cf _ (pow_ne_zero ν l0) t2 (by omega) bl b2 (ha _ (by omega)).1 hr (ha _ (by omega)).2
  have t3 : (C₁ + 1) * (c + s + l) * ν = C₁ * ((c + s + l) * ν) + (c + s + l) * ν := by ring
  have := h₂ F γ _ _ ((C₁ + 1) * (c + s + l) * ν) cf _ (by omega) (ha _ (by omega)).1 hr (ha _ (by omega)).2
    (fun m i k => γ.isSz.mono (o m i k) (by omega)) m i α
  rwa [← mul_assoc C₂] at this

theorem coe_foldr_towerDeriv {N : ℕ} (X : Tow Φ K N) (L : List (Fin n)) (f : X.S) :
    (L.foldr (fun ν => X.D (Finsupp.single ν 1)) f).1 = L.foldr (fun ν => dy Φ (Finsupp.single ν 1)) f.1 := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (dy Φ _) ih

theorem torsionTowerSize_holds : TorsionTowerSizeStatement := by
  intro K₀ n g l _ Φ K hf le fin _
  have h : Std Φ K l := ⟨hf, le, fin⟩
  obtain ⟨c, hc⟩ := exists_thetaJet_towerSize_bound h
  obtain ⟨c₀, c₁, c₂, c₃, r₀, r₁, r₂, r₃, hh⟩ := exists_thetaJet_heat_equation h
  obtain ⟨M, w, P, hw, hR, hP⟩ := reg_sys h (J := (Fin n × Φ.ι ⊕ Fin n × Φ.ι × Fin g × Fin g) ⊕ Fin n × Fin g × Fin g ⊕ Fin n × Fin g × Fin g)
    (Sum.elim (Sum.elim (fun x => c₀ x.1 x.2) fun x => c₁ x.1 x.2.1 x.2.2) (Sum.elim (fun x => c₂ x.1 x.2) fun x => c₃ x.1 x.2))
    (by rintro ((x | x) | x | x) <;> simp [r₀, r₁, r₂, r₃])
  obtain ⟨s, hs⟩ := sz_fin h w hR
  obtain ⟨C, hC⟩ := lin_rec g P
  refine ⟨C * (c + s + 1), fun ν hν X m i α β => ?_⟩
  have t1 : c + s + 1 ≤ (c + s + 1) * ν := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hν)
  have := hC X.S X.HasIntegralSize (fun ν => X.D (Finsupp.single ν 1)) (fun v => ⟨w v, X.le (hR v)⟩) (fun α => ⟨_, X.fibreDerivative_mem m i α⟩) ((c + s + 1) * ν)
    (fun k => .inl (.inl (.inl (k, i)))) (fun k x => .inl (.inl (.inr (k, i, x)))) (fun k x => .inl (.inr (.inl (k, x))))
    (fun k x => .inl (.inr (.inr (k, x)))) (X.isSz h) (by omega) (fun v => hs _ (by omega) v _ X _ rfl)
    (fun k f f' => ⟨X.D_add hf _ _ _, Subtype.ext (coordDeriv_single_mul hf k (X.an' hf f.2) (X.an' hf f'.2))⟩)
    (fun k v => Subtype.ext ((hP k v).trans (MvPolynomial.comp_aeval_apply (fun v => (⟨w v, X.le (hR v)⟩ : X.S))
      X.S.subtype.toIntAlgHom (P k v)).symm))
    (fun k α => Subtype.ext ((hh _ k m i α).trans (by simp [hw, sh])))
    (fun α => (X.isSz h).mono (hc ν hν X m i α) (by gcongr; omega)) α β.toMultiset.toList
  have e : β.toMultiset.toList.length = β.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]; rfl
  rw [e, ← mul_assoc C] at this
  convert this using 1
  exact Subtype.ext ((coordDeriv_eq_foldr_single hf β (X.an' hf (X.fibreDerivative_mem m i α))).trans (coe_foldr_towerDeriv X _ ⟨_, X.fibreDerivative_mem m i α⟩).symm)

end MumfordTateTateForms.LG
