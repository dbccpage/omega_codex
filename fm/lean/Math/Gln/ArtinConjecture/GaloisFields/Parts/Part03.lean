import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.FinerLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FixedTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringPointIntegrality
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.LimitPoint
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.LimitBase

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedAnchorFamily
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

def vl (B : Base) {K : DworkFamily.St.Fld} [NumberField K] (w : RamanujanSelberg.Pl K) (N i : ℕ) (a : Multiset ℂ) : Ql B.p :=
  B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (N - i)) * a.esymm i)

theorem not_in_union_Rn_zero {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ ↑D.S0 w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w :=
  fun ⟨v, hv, ho⟩ => h ⟨v, by simpa [Datum.AuxiliaryPlaceSet₂] using hv, ho⟩

theorem good_mem {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p}
    (h : LimOf χ y fun _ => φ) (hy : ∀ t, y t ∈ Oof B c.Ep) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ ↑D.S0 w)
    {a : Multiset ℂ} (ha : HasSatakeParameters₂ w φ a) {i : ℕ} (h0 : 0 < i) (hi : i ≤ D.N) : vl B w D.N i a ∈ Oof B c.Ep := by
  obtain ⟨f', hf', hl⟩ := h
  let t : bT D c := fun m => if hm : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m) w then T D c m ⟨w, hm⟩ i else 0
  have hev : ∀ᶠ m in NatHyperfilter₂, f' m (t m) = vl B w D.N i a := by
    filter_upwards [hf', ArtinGaloisProofs.AnchorFamilyExistence.off_const (D := D) (n := 0) ⟨w, not_in_union_Rn_zero hw⟩] with m hm hmw
    show f' m (dite _ _ _) = _
    rw [dif_pos hmw]
    exact hm.2.2 ⟨w, hmw⟩ i a h0 hi ha
  rw [← tendsto_nhds_unique (hl t) (Tendsto.congr' (hev.mono fun m hm => hm.symm) tendsto_const_nhds)]
  exact hy t

theorem sr_mem (hS : WeightRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p} (hμ : IsOfFinOrder χ.μ)
    (h : LimOf χ y fun _ => φ) (hy : ∀ t, y t ∈ Oof B c.Ep) {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hg : EvSr χ g) (a : WeightDiamondIwasawaAlgebra D c) :
    g a ∈ Oof B c.Ep := by
  obtain ⟨-, ⟨l, lsurj, hls⟩, -⟩ := hS B D c
  obtain ⟨s, rfl⟩ := lsurj a
  rw [← ArtinGaloisProofs.AnchorFamilyExistence.limit_levelwiseAlgebraMap hS hμ h hg ((hls s _).2 rfl)]
  exact hy _

theorem mem_Oof_iff_mem_and_norm_le_one {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} {x : Ql B.p} :
    x ∈ Oof B Ep ↔ x ∈ Ep ∧ ‖x‖ ≤ 1 := by
  show x ∈ Ep ∧ Valued.v x ≤ 1 ↔ _
  rw [PadicAlgCl.valuation_def]
  exact Iff.rfl

theorem even_exp {b i N : ℕ} (hN : N = 2 * b + 1) (hi : i ≤ N) : ∃ k, i * (N - i) = 2 * k := by
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (N - i), by rw [hk]; ring⟩
  · exact ⟨i * (b - k), by rw [show N - i = 2 * (b - k) by omega]; ring⟩

theorem rat_all (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hC : IsAlmostSphericalCuspForm φ) {lam : RegularWeightTuple D} (hwt : HasWt lam φ)
    (Ep : IntermediateField ℚ_[B.p] (Ql B.p))
    (hgood : ∀ᶠ u in cofinite, ∀ a, HasSatakeParameters₂ u φ a → ∀ i, 0 < i → i ≤ D.N → vl B u D.N i a ∈ Ep)
    {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (ha : HasSatakeParameters₂ w φ a) {i : ℕ} (hi : i ≤ D.N) : vl B w D.N i a ∈ Ep := by
  refine ArtinGaloisProofs.DescentRationality.mem_of_fixed Ep.toSubfield fun σ hσ => ?_
  set τ : ℂ ≃+* ℂ := (B.iC.symm.trans σ).trans B.iC with hτ
  have hN : 0 < D.N := by show 0 < B.p; have := B.h7; omega
  have hv : ∀ (u : RamanujanSelberg.Pl D.K) (b : Multiset ℂ) (j : ℕ), j ≤ D.N →
      σ (vl B u D.N j b) = B.iC.symm ((Real.sqrt (RamanujanSelberg.q u) : ℂ) ^ (j * (D.N - j)) * τ (b.esymm j)) := by
    intro u b j hj
    obtain ⟨k, hk⟩ := even_exp (show D.N = 2 * B.b + 1 from B.hp) hj
    have hq : (Real.sqrt (RamanujanSelberg.q u) : ℂ) ^ (j * (D.N - j)) = ((Ideal.absNorm u.asIdeal ^ k : ℕ) : ℂ) := by
      rw [hk, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ RamanujanSelberg.q u from Nat.cast_nonneg _)]
      simp [RamanujanSelberg.q]
    simp only [vl, hq, map_mul, map_natCast, hτ, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  obtain ⟨φ', hφ', hsat'⟩ := hI.rat B D φ hC (ArtinGaloisProofs.DescentRationality.exists_regular_parameter_of_weight hwt) τ
  obtain ⟨ψ, -, hψ, hψsat⟩ := (hI.smo D.K D.N φ' hN hφ').2.2
  obtain ⟨ψ0, -, hψ0, hψ0sat⟩ := (hI.smo D.K D.N φ hN hC).2.2
  have conj : ∀ u b, SatAt u φ b → RamanujanSelberg.Sat u ψ (b.map τ) := fun u b hb => by
    obtain ⟨b', hb', he⟩ := hsat' u b hb
    have hcard : b'.card = (b.map τ).card := by
      obtain ⟨x, -, -, hx⟩ := hb
      obtain ⟨y, -, -, hy⟩ := hb'
      rw [Multiset.card_map, ArtinGaloisProofs.DescentRationality.sat_card hx, ArtinGaloisProofs.DescentRationality.sat_card hy]
    have : b' = b.map τ := ArtinGaloisProofs.DescentRationality.eq_of_esymm hcard fun k _ => by rw [ArtinGaloisProofs.DescentRationality.esymm_map, he k]
    exact this ▸ hψsat u b' hb'
  have heqv : ArtinGaloisProofs.InvariantCyclicDescent.Eqv ψ φ := by
    filter_upwards [ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr hC, hgood] with u hu hg
    have hb := ArtinGaloisProofs.DescentRationality.satAt_of_sat hC hu
    rw [ArtinGaloisProofs.InvariantCyclicDescent.satakeParameter_eq hψ (conj u _ hb)]
    refine ArtinGaloisProofs.DescentRationality.eq_of_esymm (by simp) fun j hj => ?_
    rw [Multiset.card_map, ArtinGaloisProofs.DescentRationality.sat_card hu] at hj
    rw [ArtinGaloisProofs.DescentRationality.esymm_map]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · have h := hσ _ (hg _ hb j hj0 hj)
      rw [hv u _ j hj] at h
      refine mul_left_cancel₀ ?_ (B.iC.symm.injective h)
      exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2
        (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)))))
  have h1 : SatAt w φ (a.map τ) :=
    ⟨ψ, ArtinGaloisProofs.InvariantCyclicDescent.span_eq_of_eqv hψ hC heqv ▸ ArtinGaloisProofs.DescentRationality.self_mem_span_of_cuspidal hψ, hψ.1.ne, conj w a ha⟩
  have h2 : a.map τ = a := ArtinGaloisProofs.DescentRationality.sat_unique hψ0.1.ne (hψ0sat w _ h1) (hψ0sat w a ha)
  rw [hv w a i hi, ← ArtinGaloisProofs.DescentRationality.esymm_map, h2]
  rfl

theorem integers_contain_values_of_occurrence [CanP] {H : Type} (hI : AutomorphicInputs) (hS : WeightRingProperties) {C : Cx D c H} (hC : C.FamilyComplexHypotheses) {χ : Arith D}
    (hμ : IsOfFinOrder χ.μ) (hlev : ∀ n, χ.Lev n) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hCu : IsAlmostSphericalCuspForm φ) (hold : IsOld χ φ)
    (hg : ∀ g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, EvSr χ g → ∀ a, g a ∈ Oof B c.Ep)
    (hgood : ∀ᶠ u in cofinite, ∀ a, HasSatakeParameters₂ u φ a → ∀ i, 0 < i → i ≤ D.N → vl B u D.N i a ∈ c.Ep) :
    ContainsEigenvalues c χ φ := by
  obtain ⟨-, -, hev, -⟩ := hS B D c
  obtain ⟨g, hgv, -⟩ := (hev χ).1
  refine ⟨fun n f hf t => ?_, fun w => ?_⟩
  swap
  · have := hgv.2.1 (w, 1)
    rw [map_one, Units.val_one, mul_one] at this
    rw [← this]; exact hg g hgv _
  induction t using ArtinGaloisProofs.AnchorFamilyExistence.mk_ind with
  | hs s => rw [show f (algebraMap _ _ s) = _ from ((hev χ).2 n (hlev n)).2 g _ hgv hf.1 s]; exact hg g hgv _
  | ha a b ha hb => rw [map_add]; exact add_mem ha hb
  | hm a x ha =>
    rw [map_mul]
    refine mul_mem ha ?_
    obtain ⟨w, hw⟩ : ∃ w : PlaceOutsideLevel D n, (∃ j, x = Sum.inl (w, j)) ∨ x = Sum.inr w := by
      rcases x with ⟨w, j⟩ | w
      · exact ⟨w, Or.inl ⟨j, rfl⟩⟩
      · exact ⟨w, Or.inr rfl⟩
    obtain ⟨m, hmw, hmF⟩ := ((ArtinGaloisProofs.AnchorFamilyExistence.off_const w).and hold.2).exists
    obtain ⟨a0, ha0⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hmF ⟨w.1, hmw⟩
    obtain ⟨fm, hfm⟩ := ArtinGaloisProofs.f2_21pt.exists_evF (c := c) hI.smo hS hmF hCu.2
    have hint : ∀ t, ‖fm t‖ ≤ 1 :=
      ArtinGaloisProofs.F8E_7c.norm_le_one_of_occurs_of_integral fm C D.β (hC.form m χ φ fm _ hμ hmF hCu.2 hfm rfl).2.1 fun s =>
        (mem_Oof_iff_mem_and_norm_le_one.1 (((hev χ).2 m (hlev m)).2 g _ hgv hfm.1 s ▸ hg g hgv _)).2
    have key : ∀ j : Fin D.N, f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) ∈ Oof B c.Ep ∧
        fm (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (⟨w.1, hmw⟩, j)))) =
          f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) := fun j => by
      have e1 : f (T D c n w (j.val + 1)) = vl B w.1 D.N (j.val + 1) a0 := hf.2 w _ a0 (Nat.succ_pos _) j.2 ha0
      have e2 : fm (T D c m ⟨w.1, hmw⟩ (j.val + 1)) = vl B w.1 D.N (j.val + 1) a0 :=
        hfm.2 ⟨w.1, hmw⟩ _ a0 (Nat.succ_pos _) j.2 ha0
      rw [← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, ← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, e1, e2]
      refine ⟨mem_Oof_iff_mem_and_norm_le_one.2 ⟨rat_all hI hCu hmF.2.2.1 c.Ep hgood ha0 j.2, ?_⟩, rfl⟩
      rw [← e2]; exact hint _
    rcases hw with ⟨j, rfl⟩ | rfl
    · exact (key j).1
    · have e1 := congrArg fm (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) (⟨w.1, hmw⟩ : PlaceOutsideLevel D m))
      have e2 := congrArg f (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) w)
      rw [map_mul, map_one] at e1 e2
      rw [(key _).2] at e1
      have e3 := eq_inv_of_mul_eq_one_right e2
      refine mem_Oof_iff_mem_and_norm_le_one.2 ⟨?_, ?_⟩
      · rw [e3]; exact inv_mem (mem_Oof_iff_mem_and_norm_le_one.1 (key _).1).1
      · rw [e3, ← eq_inv_of_mul_eq_one_right e1]; exact hint _

end ArtinGaloisProofs.UnramifiedAnchorFamily
