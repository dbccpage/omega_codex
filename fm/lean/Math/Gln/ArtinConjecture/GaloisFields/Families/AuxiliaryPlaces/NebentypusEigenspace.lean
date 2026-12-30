import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.OperatorsCutSpan
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.ResidualCharacter
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam ArtinGaloisProofs.NebentypusDeterminant ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

theorem map_finsum_mem_equiv {α V W : Type} [AddCommGroup V] [AddCommGroup W] (e : V ≃+ W) (s : Set α) (f : α → V) :
    e (∑ᶠ a ∈ s, f a) = ∑ᶠ a ∈ s, e (f a) := by
  rw [finsum_mem_def, finsum_mem_def, AddEquiv.map_finsum]
  refine finsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> simp [ha]

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
variable {cc : ℕ} (hE : EvF n χ φ f) (hcc : 1 ≤ cc)
  (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
  {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} (hn : n ≠ 0) (hv : PlaceLiesAbove w (D.q i n)) {π : (w.adicCompletion D.K)ˣ}
  (hπ : Valued.v (π : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ))

include hn hv in
theorem in_Rn : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := ⟨D.q i n, by simp [Datum.AuxiliaryPlaceSet₂, hn], hv⟩

include hv in
theorem not_in {Z : Set (RamanujanSelberg.Pl D.F)} (hZ : D.q i n ∉ Z) : ¬ D.LiesAbovePlaceSet₂ Z w := fun ⟨v, hv', hov⟩ =>
  hZ (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hv ▸ hv')

theorem lev_iff (hn : n ≠ 0) (hv : PlaceLiesAbove w (D.q i n))
    (g : GL (Fin D.N) (w.adicCompletion D.K)) : InLocalLevelSubgroup D n cc w g ↔ g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := by
  have h1 : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := not_in hv fun h => D.qS i n h.1
  have h2 : ¬ D.LiesAbovePlaceSet₂ D.P w := fun h => p_not_mem hv (ArtinGaloisProofs.LevelGaloisStability.p_mem h)
  have h3 : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w := by
    obtain ⟨v, h, h'⟩ := in_Rn hn hv
    exact ⟨v, Or.inr h, h'⟩
  simp [InLocalLevelSubgroup, h1, h2, h3, in_Rn hn hv]

include hE hcc hm hn hv hπ in
set_option maxHeartbeats 800000 in
theorem eps_eq {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) :
    inverseNebentypusValue f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) =
      residualNebentypusCharacter f hv hπ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet (x := LocalCorrespondence.lf w) (B.b + 1) (th w g)) := by
  have hg' : g⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := by
    rw [mem_parahoric_iff_theta_mem hπ, map_inv]; exact inv_mem ((mem_parahoric_iff_theta_mem hπ g).1 hg)
  set x := ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g with hxdef
  have hx0 : ∀ w', w' ≠ w → atW D w' x = atW D w' 1 := fun w' h => by
    rw [map_one]; exact ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h g
  have h1 := ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm
  have hlog1 : logLowerBlockDet D n (1 : FiniteAdelicGL₁₁ D) = 1 := (ArtinGalois.Fam.logDetIsHomomorphism_holds B D n cc hcc).1
  have hW : χ.μ (normDetCharacter D x)⁻¹ = 1 := by
    have : normDetCharacter D x = normDetCharacter D (1 : FiniteAdelicGL₁₁ D) := by
      unfold normDetCharacter
      refine finprod_congr fun w' => finprod_congr fun hw => ?_
      rw [hx0 w' (fun e => p_not_mem hv (ArtinGaloisProofs.LevelGaloisStability.p_mem (e ▸ hw)))]
    rw [ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_eq hE, hlog1, inv_one, map_one, mul_one] at h1
    rw [this, h1]
  have hL : logLowerBlockDet D n x = fac n w x := by
    rw [logDet_eq_finprod_local_factors, finprod_mem_def, finprod_eq_single _ w]
    · exact Set.mulIndicator_of_mem (show w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} from in_Rn hn hv) (fun w => fac n w x)
    · intro w' h'
      by_cases hw' : w' ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}
      · rw [Set.mulIndicator_of_mem hw']
        have e : fac n w' x = fac n w' (1 : FiniteAdelicGL₁₁ D) := by
          unfold fac; rw [hx0 w' h']
        have hu : atW D w' (1 : FiniteAdelicGL₁₁ D) ∈ BlockCongruenceSubgroup D w' (B.b + 1) 1 := by
          have := ((ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem (n := n) (cc := cc)).1 (LevelSubgroup D n cc).one_mem w').2.2.1 hw'
          exact this
        have hu1 : Valued.v (lowerBlockDet D (B.b + 1) (atW D w' (1 : FiniteAdelicGL₁₁ D))) = 1 := by rw [map_one, lowerBlockDet_one, map_one]
        rw [e]
        have hf := fac_mul n w' hu hu hu1 hu1
        rw [mul_one] at hf
        exact left_eq_mul.1 hf
      · exact Set.mulIndicator_of_notMem hw' _
  have hex : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) := ⟨i, hv⟩
  obtain ⟨r, hr⟩ := exists_isResidueClassOf i n hv (valuation_lowerBlockDet_eq_one hg hg')
  have hfac : fac n w x = (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd (D.lg i n r)))) ^
      (if Str D w then (1 : ℤ) else -1) := by
    rw [fac_eq n w x hex]
    have key : ∀ (j : Fin D.r) (hj : PlaceLiesAbove w (D.q j n)),
        (Multiplicative.ofAdd (Pi.single j (Multiplicative.toAdd (D.lg j n
          (Classical.epsilon (IsResidueClassOf w (D.q j n) (lowerBlockDet D (B.b + 1) (atW D w x))))))) : DiamondGroupModPow D n) =
        Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd (D.lg i n r))) := by
      intro j hj
      obtain rfl := i_unique hv hj
      rw [hxdef, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, isResidueClassOf_unique hv (Classical.epsilon_spec ⟨r, hr⟩) hr]
    rw [key _ hex.choose_spec]
  have he : inverseNebentypusValue f x = ((psi f i r : ℂˣ) : ℂ) ^ (if Str D w then (1 : ℤ) else -1) := by
    rw [inverseNebentypusValue, ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_eq hE, hW, one_mul, hL, hfac, ← map_inv, inv_inv, map_zpow, Units.val_zpow_eq_zpow_val,
      map_zpow₀]
    rfl
  rw [he]
  unfold th
  split_ifs with hs
  · rw [zpow_one]
    exact (chiR_eq_psi_of_wit hv hπ (valuation_lowerBlockDet_eq_one hg hg') hr).symm
  · obtain ⟨r', hr'⟩ := exists_isResidueClassOf i n hv (valuation_lowerBlockDet_eq_one hg' (by simpa using hg))
    have e1 : r * r' = 1 := by
      have hp : Valued.v (lowerBlockDet D (B.b + 1) g * lowerBlockDet D (B.b + 1) g⁻¹) = 1 := by
        rw [map_mul, valuation_lowerBlockDet_eq_one hg hg', valuation_lowerBlockDet_eq_one hg' (by simpa using hg), one_mul]
      have h2 := lowerBlockDet_mul_congr hg hg'
      rw [mul_inv_cancel, lowerBlockDet_one] at h2
      have h3 := residualNebentypusCharacter_eq_one (f := f) hv hπ (u := lowerBlockDet D (B.b + 1) g * lowerBlockDet D (B.b + 1) g⁻¹)
        (by rw [Valuation.map_sub_swap]; exact h2)
      have hone : IsResidueClassOf w (D.q i n) (1 : w.adicCompletion D.K) 1 := ⟨1, by simp, by
        rw [show baseToCompletion (D := D) w ((1 : 𝓞 D.F) : D.F) = 1 by rw [toCompletion_integer_eq]; simp, sub_self, map_zero]; exact zero_lt_one⟩
      exact isResidueClassOf_unique hv (isResidueClassOf_congr (isResidueClassOf_mul hr hr' (valuation_lowerBlockDet_eq_one hg' (by simpa using hg)).le) h2) hone
    have : ArtinGalois.CyclicBaseChangeInputs.secondBlockDet (x := LocalCorrespondence.lf w) (B.b + 1) (inverseTransposeHom₄ g) = lowerBlockDet D (B.b + 1) g⁻¹ := Matrix.det_transpose _
    rw [this, chiR_eq_psi_of_wit hv hπ (valuation_lowerBlockDet_eq_one hg' (by simpa using hg)) hr', ← mul_eq_one_iff_inv_eq.1 e1, map_inv,
      zpow_neg_one, Units.val_inv_eq_inv_val]

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
