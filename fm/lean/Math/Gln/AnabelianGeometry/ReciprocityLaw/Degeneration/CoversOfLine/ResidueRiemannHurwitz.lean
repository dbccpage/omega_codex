import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.PositiveCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ResidueOrders

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
open PadicSections.B PadicSections.V PadicSections.G PadicSections.O

variable {q : ℕ} {κ K L : Type} [Field κ] [IsAlgClosed κ] [CharP κ q] [Field K] [Field L] [Algebra κ K]

theorem exists_canonical (hK : IsFunField κ K) {γ : ℕ} (hγ : IsGenus κ K γ) :
    ∃ (Z : HDiv κ K) (ω : Ω[K⁄κ]), ω ≠ 0 ∧ FormDivIs ω Z ∧ Z.deg = 2 * γ - 2 :=
  let ⟨Z, ω, h0, hZ, hdeg, _⟩ := riemannRoch_form_divisor κ K hK γ hγ
  ⟨Z, ω, h0, fun E => (hZ E).trans neg_le_iff_add_nonneg', hdeg⟩

theorem exists_coefficient (hq : q.Prime) (hK : IsFunField κ K) {ω : Ω[K⁄κ]} {Z : HDiv κ K} (h0 : ω ≠ 0)
    (hZ : FormDivIs ω Z) {V : HPlace κ K} {t : K} (ht : IsUnif V t) :
    ∃ u : K, u ≠ 0 ∧ ω = u • dd (k := κ) t ∧ ord V u = Z V := by
  obtain ⟨u, hu⟩ := PadicSections.Z.formsSpannedByDUniformizerImplication_holds.{0} q (PadicSections.K.frobenius_uniformizerPowersSpan_holds q) κ K hq hK V t ht ω
  have u0 : u ≠ 0 := left_ne_zero_of_smul (hu ▸ h0)
  exact ⟨u, u0, hu, BOrdRegOutB_ord (exists_isUnif hK) (exists_isDivOf hK)
    (PadicSections.Y.derivIntegralOfIntegral_holds q κ K hq hK) (PadicSections.Y.uniformizer_differential_ne_zero_universe_zero q κ K hq hK) hZ ht hu u0⟩

variable [Algebra κ L] [Algebra K L] [IsScalarTower κ K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

theorem ord_algebraMap (hK : IsFunField κ K) {W : HPlace κ L} {V : HPlace κ K} {e : ℕ}
    (he : LiesOverWithRamificationIndex W V e) {a : K} (ha : a ≠ 0) : ord W (algebraMap K L a) = e * ord V a :=
  have hL := isFunField_extension L hK
  ord_algebraMap_eq_ramificationIndex_mul (exists_isUnif hK) (exists_isDivOf hK) (exists_isUnif hL) (exists_isDivOf hL) he ha

theorem ord_pull (hq : q.Prime) (hK : IsFunField κ K) {ω : Ω[K⁄κ]} {ω' : Ω[L⁄κ]} {Z : HDiv κ K}
    {Z' : HDiv κ L} (h0 : ω ≠ 0) (h0' : ω' ≠ 0) (hZ : FormDivIs ω Z) (hZ' : FormDivIs ω' Z') {c : L}
    (hc : pull L ω = c • ω') {W : HPlace κ L} {V : HPlace κ K} {e : ℕ} (he : LiesOverWithRamificationIndex W V e)
    (tame : (e : κ) ≠ 0) : c ≠ 0 ∧ ord W c + Z' W + 1 = e * (Z V + 1) := by
  have hL := isFunField_extension L hK
  obtain ⟨t, ht⟩ := exists_isUnif hK V
  obtain ⟨s, hs⟩ := exists_isUnif hL W
  obtain ⟨u, u0, rfl, hu⟩ := exists_coefficient hq hK h0 hZ ht
  obtain ⟨w, w0, rfl, hw⟩ := exists_coefficient hq hL h0' hZ' hs
  obtain ⟨d, d0, hdt, hd : ord W d = _⟩ := exists_differential_eq_smul_ord_eq (exists_isUnif hL) (exists_isDivOf hL)
    (PadicSections.Y.derivIntegralOfIntegral_holds q κ L hq hL) hs ((map_ne_zero (algebraMap K L)).2 (ne_zero_of_isUnif₁₄ ht))
    (e := e) (Nat.pos_of_ne_zero fun e0 => by simp [e0] at tame)
    ((ord_algebraMap hK he (ne_zero_of_isUnif₁₄ ht)).trans (by rw [ord_isUnif hK ht, mul_one])) tame
  have eq : c * w = algebraMap K L u * d := by
    refine BOrdRegOutA_coef (right_ne_zero_of_smul h0') (hc.trans (smul_smul _ _ _)) ?_
    rw [LinearMap.map_smul, mul_smul, ← hdt, algebraMap_smul]
    exact congrArg _ (KaehlerDifferential.map_D κ κ K L t)
  have u0' := (map_ne_zero (algebraMap K L)).2 u0
  have c0 : c ≠ 0 := left_ne_zero_of_mul (eq ▸ mul_ne_zero u0' d0)
  have := congrArg (ord W) eq
  rw [ord_mul hL c0 w0, ord_mul hL u0' d0, ord_algebraMap hK he u0, hu, hw, hd] at this
  exact ⟨c0, by linear_combination this⟩

theorem riemannHurwitz (hq : q.Prime) (hK : IsFunField κ K) (S : Finset (HPlace κ K)) {γ γ' : ℕ}
    (hγ : IsGenus κ K γ) (hγ' : IsGenus κ L γ')
    (tame : ∀ (W : HPlace κ L) (s : L), ∃ n : ℕ, (n : κ) ≠ 0 ∧ (below K W ∉ S → n = 1) ∧
      ∃ a : K, W.1.valuation (algebraMap K L a) = W.1.valuation (s ^ n)) :
    (2 * γ' - 2 + (below K ⁻¹' S : Set (HPlace κ L)).ncard : ℤ) =
      Module.finrank K L * (2 * γ - 2 + S.card) := by
  classical
  have hL := isFunField_extension L hK
  choose fibre e mem ram sum using exists_fibre L hK
  have index (V W) (hW : W ∈ fibre V) : (e V W : κ) ≠ 0 ∧ (V ∉ S → e V W = 1) := by
    obtain ⟨s, hs⟩ := exists_isUnif hL W
    obtain ⟨n, hn, one, a, ha⟩ := tame W s
    have s0 := ne_zero_of_isUnif₁₄ hs
    have a0 : a ≠ 0 := by rintro rfl; simp [s0, eq_comm (a := (0 : W.1.ValueGroup))] at ha
    have := ord_congr hL ((map_ne_zero _).2 a0) (pow_ne_zero n s0) ha
    rw [ord_algebraMap hK (ram V W hW) a0, ord_pow hL s0, ord_isUnif hL hs, mul_one] at this
    have dvd : e V W ∣ n := Int.natCast_dvd_natCast.1 ⟨_, this.symm⟩
    exact ⟨ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast dvd),
      fun hV => Nat.dvd_one.1 (one (by rwa [(mem V W).1 hW]) ▸ dvd)⟩
  obtain ⟨Z, ω, h0, hZ, deg⟩ := exists_canonical hK hγ
  obtain ⟨Z', ω', h0', hZ', deg'⟩ := exists_canonical hL hγ'
  obtain ⟨c, hc⟩ := formsOneDimensional_holds q κ L hq hL ω' h0' (pull L ω)
  have key (V W) (hW : W ∈ fibre V) := ord_pull hq hK h0 h0' hZ hZ' hc (ram V W hW) (index V W hW).1
  have c0 : c ≠ 0 :=
    let ⟨W⟩ := (CBaseT_base κ L hL).2.2.2.2.1.nonempty
    (key _ W ((mem _ _).2 rfl)).1
  obtain ⟨E, hE⟩ := exists_isDivOf hL c c0
  have disjoint (T : Finset (HPlace κ K)) : (T : Set (HPlace κ K)).PairwiseDisjoint fibre :=
    fun V _ V' _ ne => Finset.disjoint_left.2 fun W h h' => ne (((mem _ _).1 h).symm.trans ((mem _ _).1 h'))
  obtain ⟨T, hS, hT, hT'⟩ : ∃ T, S ⊆ T ∧ Z.support ⊆ T ∧ (E + Z').support.image (below K) ⊆ T :=
    ⟨S ∪ Z.support ∪ (E + Z').support.image (below K), by grind, by grind, Finset.subset_union_right⟩
  have total : (E + Z').deg = ∑ V ∈ T, ∑ W ∈ fibre V, (E + Z') W := by
    rw [← Finset.sum_biUnion (disjoint T)]
    exact deg_eq_sum hL fun W hW =>
      Finset.mem_biUnion.2 ⟨_, hT' (Finset.mem_image_of_mem _ hW), (mem _ _).2 rfl⟩
  rw [show (E + Z').deg = E.deg + Z'.deg from (degHom κ L).map_add E Z', deg_principal hL c0 hE,
    zero_add] at total
  have : ∑ V ∈ T, ∑ W ∈ fibre V, ((E + Z') W + if V ∈ S then 1 else 0) =
      Module.finrank K L * ∑ V ∈ T, (Z V + if V ∈ S then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [← sum V, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun W hW => ?_
    have := (key V W hW).2
    rw [ord_eq hL hE] at this
    split_ifs with hV
    · exact this
    · simpa [(index V W hW).2 hV] using this
  rw [show (below K ⁻¹' S : Set (HPlace κ L)) = S.biUnion fibre by ext; simp [mem],
    Set.ncard_coe_finset, Finset.card_biUnion (disjoint S), ← deg, ← deg', total, deg_eq_sum hK hT]
  simpa [Finset.sum_add_distrib, Finset.inter_eq_right.2 hS] using this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
