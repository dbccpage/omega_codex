import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.EisensteinLocus
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.GaloisActionPlaces
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.HeckePolynomial
set_option autoImplicit false
open Filter Topology NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql Qb Zb Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem ev_s0 : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w := by
  have h : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0) w}.Finite := ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite D.S0.finite_toSet
  exact h.compl_mem_cofinite

theorem gn0 {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := by
  simpa [Datum.AuxiliaryPlaceSet₂] using hw

theorem satR_of_sat {φ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) {w : RamanujanSelberg.Pl D.K}
    {a : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a) : HasSatakeParameters₂ w φ a :=
  ⟨φ, ArtinGaloisProofs.DescentRationality.self_mem_span_of_cuspidal ⟨hφ, hs⟩, hφ.ne, ha⟩

theorem sat_sum_card (S : RamanujanSelberg.RealIsobaricSum D.K) {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) : a.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => (Multiset.card_map _ _).trans (hb i).1

theorem exists_form (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (hL : L7s) (Z : Cmp D c) (x : Z.A →+* Ql B.p) (χ : Arith D)
    (hδ : χ.δ = 1) (hμ : IsOfFinOrder χ.μ) (hint : ∀ a, ‖x a‖ ≤ 1) (hNA : NonAbS D.N (Z.sys x))
    (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (hf0 : EvS χ 0 f0) (i : ℕ) (hocc : C.OccursAtLevelZero f0 (eigensystemAtPoint (x.comp Z.π)) i) :
    ∃ (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p), IsForm 0 χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF 0 χ φ f ∧
      ∃ E0 : Set (RamanujanSelberg.Pl D.K), E0.Finite ∧ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → f (T D c 0 w j) = x (Z.π (heckeOperatorFamily w.1 j)) := by
  obtain ⟨S, hr, hA, hS, h1⟩ := hC.iso0 χ f0 _ i hδ hμ hf0 hocc
  have hN : D.N = 2 * B.b + 1 := B.hp
  rcases Nat.lt_trichotomy S.r 1 with h0 | h0 | h0
  · exfalso
    have e : S.rank = 0 := Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)
    omega
  · exact h1 h0
  · exfalso
    refine hL B D S (Z.sys x) h0 hr hA ?_ hNA
    filter_upwards [hS, ev_s0] with w ⟨a, ha, hs⟩ hw
    refine ⟨⟨a, ha, sys_eq_hp Z x hw a ((sat_sum_card S ha).trans hr) hs⟩, fun k => ?_⟩
    rw [Cmp.sys, Polynomial.coeff_map]
    exact hint _

theorem sysY_eq_esymm_satake {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} (h : IsForm 0 χ φ)
    (hs : ArtinGalois.Aut.Sph φ) (hf : EvF 0 χ φ f) (y : bT D c →+* Ql B.p) {E0 : Set (RamanujanSelberg.Pl D.K)} (hE : E0.Finite)
    (he : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → f (T D c 0 w j) = y (heckeOperatorFamily w.1 j)) :
    ∀ᶠ w in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w ∧ ∃ a, RamanujanSelberg.Sat w φ a ∧ ∀ j, 0 < j → j ≤ D.N →
      eigensystemAtPoint y w j = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a.esymm j) := by
  filter_upwards [hs, ev_s0, hE.compl_mem_cofinite] with w ⟨a, ha⟩ hw hwE
  refine ⟨hw, a, ha, fun j h0 h1 => ?_⟩
  rw [eigensystemAtPoint, ← he ⟨w, gn0 hw⟩ j hwE]
  exact hf.2 ⟨w, gn0 hw⟩ j a h0 h1 (satR_of_sat h.1 hs ha)

theorem esymm_zero' (s : Multiset ℂ) : s.esymm 0 = 1 := by simp [Multiset.esymm]

theorem esymm_high (s : Multiset ℂ) {i : ℕ} (h : s.card < i) : s.esymm i = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem esymm_cons' (z : ℂ) (s : Multiset ℂ) (i : ℕ) :
    (z ::ₘ s).esymm (i + 1) = s.esymm (i + 1) + z * s.esymm i := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.sum_map_mul_left]

theorem esymm_card (s : Multiset ℂ) : s.esymm s.card = s.prod := by
  induction s using Multiset.induction with
  | empty => simp [esymm_zero']
  | cons z s ih => rw [Multiset.card_cons, esymm_cons', esymm_high s (Nat.lt_succ_self _), ih, zero_add, Multiset.prod_cons]

theorem esymm_inv (s : Multiset ℂ) (h : (0 : ℂ) ∉ s) :
    ∀ j ≤ s.card, (s.map (·⁻¹)).esymm j * s.prod = s.esymm (s.card - j) := by
  induction s using Multiset.induction with
  | empty => intro j hj; simp at hj; subst hj; simp [esymm_zero']
  | cons z s ih =>
    intro j hj
    simp only [Multiset.mem_cons, not_or] at h
    have hz : z ≠ 0 := fun e => h.1 e.symm
    rw [Multiset.card_cons] at hj ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    rcases j with _ | j
    · rw [esymm_zero', one_mul, Nat.sub_zero, ← Multiset.card_cons z, esymm_card, Multiset.prod_cons]
    have hj' : j ≤ s.card := by omega
    rw [esymm_cons', Nat.add_sub_add_right]
    rcases eq_or_lt_of_le hj' with e | hlt
    · rw [esymm_high _ (by simp [e]), zero_add, e, Nat.sub_self, esymm_zero']
      have := ih h.2 s.card le_rfl
      rw [Nat.sub_self, esymm_zero'] at this
      calc _ = z⁻¹ * z * ((s.map (·⁻¹)).esymm s.card * s.prod) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hz, this, one_mul]
    · obtain ⟨k, hk⟩ : ∃ k, s.card - j = k + 1 := ⟨s.card - j - 1, by omega⟩
      rw [hk, esymm_cons']
      have a1 := ih h.2 (j + 1) hlt
      have a2 := ih h.2 j hj'
      rw [show s.card - (j + 1) = k by omega] at a1
      rw [hk] at a2
      calc _ = z * ((s.map (·⁻¹)).esymm (j + 1) * s.prod) + z⁻¹ * z * ((s.map (·⁻¹)).esymm j * s.prod) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hz, a1, a2]; ring

theorem mk_heckeGenerator (n : ℕ) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (i : ℕ) :
    AbstractLevelHeckeAlgebra.mk D c (HeckeGenerator n w i) = (heckeOperatorFamily (c := c) w i).at n := by
  show _ = (if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then T D c n ⟨w, h⟩ i else 0)
  rw [HeckeGenerator, dif_pos hw, dif_pos hw, T]
  split_ifs <;> first | rfl | exact map_one _ | exact map_zero _

theorem mk_XI (n : ℕ) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    (heckeOperatorFamily (c := c) w D.N).at n * AbstractLevelHeckeAlgebra.mk D c (InverseCentralHeckeGenerator n w) = 1 := by
  have hN : D.N = 2 * B.b + 1 := B.hp
  rw [← mk_heckeGenerator n hw, HeckeGenerator, InverseCentralHeckeGenerator, dif_pos hw, dif_pos hw, dif_pos ⟨by omega, le_rfl⟩, AbstractLevelHeckeAlgebra.mk, AbstractLevelHeckeAlgebra.mk]
  erw [← map_mul, ← map_one (Ideal.Quotient.mk (heckeRelationIdeal D c n))]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨⟨w, hw⟩, rfl⟩)

def centralHeckeOperatorInv (D : Datum B) (c : Coef B) (w : RamanujanSelberg.Pl D.K) : bT D c :=
  show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n => AbstractLevelHeckeAlgebra.mk D c (InverseCentralHeckeGenerator n w)

theorem pi_sysT_mul_centralHeckeOperatorInv (Z : Cmp D c) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) :
    Z.π (heckeOperatorFamily w D.N) * Z.π (centralHeckeOperatorInv D c w) = 1 := by
  rw [← map_mul, ← map_one Z.π]
  refine pi_congr Z ?_
  filter_upwards [ev_good hw] with n hn
  exact mk_XI n hn

theorem move_pi (Z : Cmp D c) {g : DworkFamily.St.AbsGaloisRat} (hg : GalK D g) (hπ : ∀ t t', ActRel g t t' → Z.π t' = Z.π t)
    {w w' : RamanujanSelberg.Pl D.K} (hm : MapsPlaceTo₅ D g w w') (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) (hw' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w')
    {j : ℕ} (hj : 0 < j) (hjN : j ≤ D.N) :
    Z.π (heckeOperatorFamily w j) = if g ∈ Gal B.E then Z.π (heckeOperatorFamily w' j) else Z.π (heckeOperatorFamily w' (D.N - j)) * Z.π (centralHeckeOperatorInv D c w') := by
  have e0 : mvF (D := D) g w = w' := mvF_eq_of_mv hg hm
  let P : ∀ n, MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) := fun n =>
    if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then MvPolynomial.X (Sum.inl (⟨w, h⟩, ⟨j - 1, by omega⟩)) else 0
  let t' : bT D c := show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n => AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g (P n))
  have hA : ActRel g (heckeOperatorFamily w j) t' := fun n => ⟨P n, by
    show AbstractLevelHeckeAlgebra.mk D c (P n) = (if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then T D c n ⟨w, h⟩ j else 0)
    by_cases h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w
    · simp only [P, dif_pos h, T, dif_pos (And.intro hj hjN)]
    · simp only [P, dif_neg h]; exact map_zero _, rfl⟩
  rw [← hπ _ _ hA]
  split_ifs with hgE
  · refine pi_congr Z ?_
    filter_upwards [ev_good hw, ev_good hw'] with n hn hn'
    show AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g (P n)) = _
    simp only [P, dif_pos hn, galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X, if_pos hgE, e0, Nat.sub_add_cancel hj]
    exact mk_heckeGenerator n hn' j
  · rw [← map_mul]
    refine pi_congr Z ?_
    filter_upwards [ev_good hw, ev_good hw'] with n hn hn'
    show AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g (P n)) = (heckeOperatorFamily (c := c) w' (D.N - j)).at n * AbstractLevelHeckeAlgebra.mk D c (InverseCentralHeckeGenerator n w')
    simp only [P, dif_pos hn, galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X, if_neg hgE, e0, Nat.sub_add_cancel hj]
    rw [← mk_heckeGenerator n hn']
    exact map_mul _ _ _

theorem isInv_form (Z : Cmp D c) (hπ : ∀ g, GalK D g → ∀ t t', ActRel g t t' → Z.π t' = Z.π t)
    (x : Z.A →+* Ql B.p) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) {E0 : Set (RamanujanSelberg.Pl D.K)}
    (hE : E0.Finite) (χ : Arith D) {f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} (hf : EvF 0 χ φ f)
    (he : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → f (T D c 0 w j) = x (Z.π (heckeOperatorFamily w.1 j))) : IsInv φ := by
  intro g hg
  have G : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w ∧ w ∉ E0 ∧ ∃ a, RamanujanSelberg.Sat w φ a := by
    filter_upwards [ev_s0, hE.compl_mem_cofinite, hs] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [G, (tendsto_mvF hg).eventually G] with w ⟨hw, hwE, _⟩ hw2
  intro w' a hm ha
  rw [mvF_eq_of_mv hg hm] at hw2
  obtain ⟨hw', hwE', a', ha'⟩ := hw2
  have hR := satR_of_sat hφ hs ha'
  have hca : a.card = D.N := by obtain ⟨ψ, -, -, h⟩ := ha; exact h.1
  have hq : RamanujanSelberg.q w' = RamanujanSelberg.q w := by simp only [RamanujanSelberg.q, mv_absNorm hg hm]
  have key : ∀ (v : RamanujanSelberg.Pl D.K) (b : Multiset ℂ) (hv : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) v), v ∉ E0 → HasSatakeParameters₂ v φ b → ∀ j, 0 < j → j ≤ D.N →
      B.iC (x (Z.π (heckeOperatorFamily v j))) = (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (j * (D.N - j)) * b.esymm j := by
    intro v b hv hvE hb j h0 h1
    rw [← he ⟨v, gn0 hv⟩ j hvE, hf.2 ⟨v, gn0 hv⟩ j b h0 h1 hb, RingEquiv.apply_symm_apply]
  have hsq : ∀ m : ℕ, (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ m ≠ 0 := by
    intro m
    refine pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [Ideal.absNorm_eq_zero_iff] at h; exact w.ne_bot h)
  suffices h : a' = if g ∈ Gal B.E then a else a.map (·⁻¹) by rw [← h]; exact hR
  split_ifs with hgE
  · refine ArtinGaloisProofs.DescentRationality.eq_of_esymm (ha'.1.trans hca.symm) fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp [esymm_zero']
    have hjN : j ≤ D.N := ha'.1 ▸ hj
    have e := move_pi Z hg (hπ g hg) hm hw hw' h0 hjN
    rw [if_pos hgE] at e
    have e' := key w a hw hwE ha j h0 hjN
    rw [e, key w' a' hw' hwE' hR j h0 hjN, hq] at e'
    exact mul_left_cancel₀ (hsq _) e'
  · have hN : 0 < D.N := by have : D.N = 2 * B.b + 1 := B.hp; omega
    have hu := congrArg (fun z => B.iC (x z)) (pi_sysT_mul_centralHeckeOperatorInv Z hw')
    simp only [map_mul, map_one] at hu
    rw [key w' a' hw' hwE' hR D.N hN le_rfl, Nat.sub_self, mul_zero, pow_zero, one_mul, ← ha'.1, esymm_card] at hu
    have h0' : (0 : ℂ) ∉ a' := fun h => by simp [Multiset.prod_eq_zero h] at hu
    suffices h : a = a'.map (·⁻¹) by rw [h, Multiset.map_map]; simp
    refine ArtinGaloisProofs.DescentRationality.eq_of_esymm (by rw [Multiset.card_map, hca, ha'.1]) fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp [esymm_zero']
    have hjN : j ≤ D.N := hca ▸ hj
    have e := move_pi Z hg (hπ g hg) hm hw hw' h0 hjN
    rw [if_neg hgE] at e
    have e' := key w a hw hwE ha j h0 hjN
    rw [e, map_mul, map_mul] at e'
    have e2 : B.iC (x (Z.π (heckeOperatorFamily w' (D.N - j)))) =
        (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a'.esymm (D.N - j) := by
      rcases Nat.eq_zero_or_pos (D.N - j) with h2 | h2
      · rw [h2, pi_sysT_zero Z hw']; simp [esymm_zero']
      · rw [key w' a' hw' hwE' hR _ h2 (Nat.sub_le _ _), hq, Nat.sub_sub_self hjN, mul_comm (D.N - j) j]
    have hne : a'.prod ≠ 0 := left_ne_zero_of_mul (hu.trans_ne one_ne_zero)
    have a3 := esymm_inv a' h0' j (ha'.1 ▸ hjN)
    rw [ha'.1] at a3
    rw [e2, ← a3, eq_inv_of_mul_eq_one_right hu] at e'
    apply mul_left_cancel₀ (hsq (j * (D.N - j)))
    rw [← e']
    field_simp

end ArtinGaloisProofs.f2_22
