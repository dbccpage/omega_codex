import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
open PadicSections.B PadicSections.V

variable {κ K F : Type} [Field κ] [Field K] [Field F] [Algebra κ K]

abbrev ord (V : HPlace κ K) (a : K) : ℤ := PlaceOrder₂ V a

section
variable [Algebra κ F] [Algebra K F] [IsScalarTower κ K F] [Algebra.IsIntegral K F]

variable (K) in
abbrev below (W : HPlace κ F) : HPlace κ K := PadicSections.H.LNormA_res W

theorem below_eq_iff {W W' : HPlace κ F} :
    below K W = below K W' ↔ ∀ a : K, algebraMap K F a ∈ W.1 ↔ algebraMap K F a ∈ W'.1 :=
  ⟨fun h => SetLike.ext_iff.1 (congrArg Subtype.val h), fun h => Subtype.ext (SetLike.ext h)⟩

variable (F) in
theorem exists_above (V : HPlace κ K) : ∃ W : HPlace κ F, below K W = V := PadicSections.H.LNormA_exists_above V

theorem below_isEquiv (W : HPlace κ F) :
    (below K W).1.valuation.IsEquiv (W.1.valuation.comap (algebraMap K F)) :=
  Valuation.isEquiv_of_val_le_one fun _ =>
    (ValuationSubring.valuation_le_one_iff _ _).trans (W.1.valuation_le_one_iff _).symm

theorem valuation_below_eq {W : HPlace κ F} {a b : K} :
    (below K W).1.valuation a = (below K W).1.valuation b ↔
      W.1.valuation (algebraMap K F a) = W.1.valuation (algebraMap K F b) := (below_isEquiv W).eq_iff

theorem valuation_below_lt_one {W : HPlace κ F} {a : K} :
    (below K W).1.valuation a < 1 ↔ W.1.valuation (algebraMap K F a) < 1 :=
  (below_isEquiv W).lt_one_iff_lt_one

end

theorem valuation_constant (V : HPlace κ K) {c : κ} (hc : c ≠ 0) :
    V.1.valuation (algebraMap κ K c) = 1 := by
  refine le_antisymm ((V.1.valuation_le_one_iff _).2 (V.2.1 c)) ?_
  have := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using hc)] at this

variable [IsAlgClosed κ] (hK : IsFunField κ K) {a b : K}
include hK

theorem exists_isGenus : ∃ γ : ℕ, IsGenus κ K γ := (CBaseT_base κ K hK).1

theorem exists_isUnif (V : HPlace κ K) : ∃ t, IsUnif V t := (CBaseT_base κ K hK).2.1 V

theorem exists_isDivOf (a : K) (ha : a ≠ 0) : ∃ E, IsDivOf κ K a E := (CBaseT_base κ K hK).2.2.1 a ha

theorem deg_eq_one (V : HPlace κ K) : V.deg = 1 := (CBaseT_base κ K hK).2.2.2.2.2.1 V

theorem deg_eq_sum {E : HDiv κ K} {T : Finset (HPlace κ K)} (h : E.support ⊆ T) :
    E.deg = ∑ V ∈ T, E V := by
  rw [HDiv.deg, Finsupp.sum_of_support_subset _ h _ (by simp)]
  simp [deg_eq_one hK]

theorem deg_principal {E : HDiv κ K} (ha : a ≠ 0) (h : IsDivOf κ K a E) : E.deg = 0 :=
  PadicSections.K.deg_principal_eq_zero κ K hK E ⟨a, ha, h⟩

theorem ord_eq {E : HDiv κ K} (h : IsDivOf κ K a E) (V : HPlace κ K) : ord V a = E V :=
  placeOrder_eq_of_isDivOf (exists_isUnif hK) h V

theorem valuation_eq_zpow (ha : a ≠ 0) {V : HPlace κ K} {t : K} (ht : IsUnif V t) :
    V.1.valuation a = V.1.valuation t ^ ord V a :=
  valuation_eq_zpow_placeOrder₂ (exists_isUnif hK) (exists_isDivOf hK) ha V ht

theorem isDivOf_of_ord (ha : a ≠ 0) {E : HDiv κ K} (h : ∀ V, ord V a = E V) : IsDivOf κ K a E :=
  fun V _ ht => h V ▸ valuation_eq_zpow hK ha ht

theorem ord_mul (ha : a ≠ 0) (hb : b ≠ 0) (V : HPlace κ K) : ord V (a * b) = ord V a + ord V b :=
  placeOrder_mul₂ (exists_isUnif hK) (exists_isDivOf hK) ha hb V

theorem ord_pow (ha : a ≠ 0) (n : ℕ) (V : HPlace κ K) : ord V (a ^ n) = n * ord V a :=
  placeOrder_pow (exists_isUnif hK) (exists_isDivOf hK) ha n V

theorem ord_div (ha : a ≠ 0) (hb : b ≠ 0) (V : HPlace κ K) : ord V (a / b) = ord V a - ord V b := by
  rw [eq_sub_iff_add_eq, ← ord_mul hK (div_ne_zero ha hb) hb, div_mul_cancel₀ _ hb]

theorem ord_isUnif {V : HPlace κ K} {t : K} (ht : IsUnif V t) : ord V t = 1 :=
  placeOrder_of_isUnif (exists_isUnif hK) (exists_isDivOf hK) ht

theorem ord_congr (ha : a ≠ 0) (hb : b ≠ 0) {V : HPlace κ K} (h : V.1.valuation a = V.1.valuation b) :
    ord V a = ord V b := by
  obtain ⟨t, ht⟩ := exists_isUnif hK V
  rw [valuation_eq_zpow hK ha ht, valuation_eq_zpow hK hb ht] at h
  exact zpow_right_injective₀ (isUnif_valuation_pos₃ ht) ht.1.ne h

theorem dvd_ord_iff (ha : a ≠ 0) {m : ℕ} (hm : m ≠ 0) {V : HPlace κ K} :
    (m : ℤ) ∣ ord V a ↔ ∃ b, V.1.valuation a = V.1.valuation (b ^ m) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := exists_isUnif hK V
    exact ⟨t ^ k, by rw [valuation_eq_zpow hK ha ht, hk, zpow_mul']; simp⟩
  · rintro ⟨b, h⟩
    have hb : b ≠ 0 := by rintro rfl; simp [hm, ha] at h
    exact ⟨_, (ord_congr hK ha (pow_ne_zero _ hb) h).trans (ord_pow hK hb m V)⟩

theorem dvd_ord_of_forall_ne (ha : a ≠ 0) {m : ℤ} {P : HPlace κ K} (h : ∀ V ≠ P, m ∣ ord V a) :
    m ∣ ord P a := by
  classical
  obtain ⟨E, hE⟩ := exists_isDivOf hK a ha
  have h0 := deg_principal hK ha hE
  rw [deg_eq_sum hK (Finset.insert_erase_subset P _), Finset.sum_insert (by simp)] at h0
  rw [ord_eq hK hE, eq_neg_of_add_eq_zero_left h0, dvd_neg]
  exact Finset.dvd_sum fun V hV => ord_eq hK hE V ▸ h V (Finset.ne_of_mem_erase hV)

variable (F) [Algebra κ F] [Algebra K F] [IsScalarTower κ K F] [FiniteDimensional K F]
  [Algebra.IsSeparable K F]

theorem isFunField_extension : IsFunField κ F := (PadicSections.G.fundamentalIdentityRamification_holds κ K F hK ‹_› ‹_›).1

theorem exists_fibre (V : HPlace κ K) : ∃ (T : Finset (HPlace κ F)) (e : HPlace κ F → ℕ),
    (∀ W, W ∈ T ↔ below K W = V) ∧ (∀ W ∈ T, LiesOverWithRamificationIndex W V (e W)) ∧
      ∑ W ∈ T, e W = Module.finrank K F := by
  obtain ⟨T, e, hT, he, h⟩ := (PadicSections.G.fundamentalIdentityRamification_holds κ K F hK ‹_› ‹_›).2 V
  exact ⟨T, e, fun W => (hT W).trans ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩,
    fun W hW => (he W hW).2, h⟩

theorem finite_preimage_below {S : Set (HPlace κ K)} (hS : S.Finite) :
    (below K ⁻¹' S : Set (HPlace κ F)).Finite :=
  hS.preimage' fun V _ =>
    let ⟨T, _, hT, _⟩ := exists_fibre F hK V
    T.finite_toSet.subset fun W => (hT W).2

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
