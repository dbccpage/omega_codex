import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.LocalComponents

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Filter Topology NumberField Main.LayerFamilies
open ArtinGalois.Fam (SatAt UnrAt Datum Arith WeightDiamondIwasawaAlgebra SrW AbstractLevelHeckeAlgebra EvF IsForm)
open PadicHodge (Qp)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {χ : Arith D}
variable {e n : ℕ} {π : Z.Form}
open IsDedekindDomain.HeightOneSpectrum Polynomial

theorem mem_O {p : ℕ} [Fact p.Prime] (C : Coef p) {a} : a ∈ C.O ↔ a ∈ C.1 ∧ ‖a‖ ≤ 1 := by first | exact .rfl | exact and_comm

theorem approx_unit {k : Type} [Field k] [NumberField k] {v : RamanujanSelberg.Pl k} {z : v.adicCompletion k} (h : Valued.v z = 1) :
    ∃ y : 𝓞 k, IsUnit (Ideal.Quotient.mk v.asIdeal y) ∧ Valued.v (z - algebraMap k _ y) < 1 := by
  obtain ⟨a, d⟩ := (denseRange_algebraMap k v).exists_dist_lt z one_pos
  rw [dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at d
  have val (a : k) : Valued.v (algebraMap k (v.adicCompletion k) a) = v.valuation k a := valuedAdicCompletion_eq_valuation' v a
  have one {a : k} (d : Valued.v (z - algebraMap k _ a) < 1) : v.valuation k a = 1 := by
    rw [← val, ← h]; exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, h])
  obtain ⟨y, hy⟩ := exists_valuation_sub_lt_of_integer v (one d).le 1
  have := Valuation.map_sub_lt _ d ((val _).trans_lt hy)
  rw [RingHom.map_sub, sub_sub_sub_cancel_right] at this
  exact ⟨y, isUnit_iff_exists_inv.2 (Ideal.Quotient.exists_inv fun z =>
    ((valuation_lt_one_iff_mem (K := k) v y).2 (Ideal.Quotient.eq_zero_iff_mem.1 z)).ne (one this)), this⟩

theorem exp_blk {i w} (ov : ArtinGalois.Fam.PlaceLiesAbove w (D.q i n)) (h : ArtinGalois.Fam.Blk χ i n w φ) (pw : ∀ x, (χ.δ x).1 ^ e = 1) : HasParameterExponent w φ e := fun a ε r L V par => by
  suffices ∀ V', (ArtinGalois.Fam.PlaceLiesAbove w (D.qt i n) → V' = V) → (¬ ArtinGalois.Fam.PlaceLiesAbove w (D.qt i n) → V.IsDual V') → Exp V' e by
    by_cases c : ArtinGalois.Fam.PlaceLiesAbove w (D.qt i n)
    · exact this V (fun _ => rfl) (absurd c)
    · exact (ArtinGaloisProofs.LocalParameterResInd.dual_ex V).elim fun U d => (this U (absurd · c) fun _ => d).dual d
  intro V' h1 h2
  obtain ⟨U, s, k⟩ := h a ε r L V V' par h1 h2
  obtain ⟨V₁, iso, -, dg⟩ := Z.Weil.exists_diagonal s
  refine Exp.iso (fun u d => ?_) (Z.Form.FC.iso_symm iso)
  rw [dg, Matrix.diagonal_pow, Matrix.diagonal_eq_one]
  ext j
  obtain ⟨x, hx⟩ : ∃ x : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), x.Over := by
    obtain ⟨P, -, e1, e2⟩ := ov
    rw [← show w.under (𝓞 D.F) = D.q i n from IsDedekindDomain.HeightOneSpectrum.ext ((congrArg (Ideal.under (𝓞 D.F)) e1).symm.trans e2)]
    exact WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext w
  obtain lt | le := lt_or_ge j.1 (J.b + 1)
  · simp [exp_unr ((k x hx j).1 lt).1 u d]
  have one : ‖(a _ u).1‖ = 1 := ((L.1 _).2.1 u).trans (by rw [d, zpow_zero])
  obtain ⟨y, ⟨t, et⟩, near⟩ := approx_unit ((ArtinGaloisProofs.F8R_T.norm_iff (D.q i n) _).1 (ArtinGaloisProofs.DegreeOneTowerBaseChange.norm_extension_norm_eq_one x one))
  rw [Pi.pow_apply, ((k x hx j).2 le).1 (a _ u) y t ((ArtinGaloisProofs.F8R_T.norm_iff w _).1 one) et near u rfl, ← map_pow, Arith.dl, pw, map_one]; rfl

theorem p_order {η : Multiplicative (Fin n → ℤ_[J.p]) →* (Qp J.p)ˣ} (h : IsOfFinOrder η) : ∀ᶠ e : ℕ in atTop, ∀ g, (η g).1 ^ J.p ^ e = 1 := by
  obtain ⟨N, N0, h⟩ := h.exists_pow_eq_one
  obtain ⟨k, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (N : ℤ_[J.p])) (by simp [N0.ne']) PadicInt.irreducible_p
  refine (eventually_ge_atTop k).mono fun e le g => ?_
  obtain ⟨b, eb⟩ := a.dvd.trans (pow_dvd_pow _ le)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, show g ^ J.p ^ e = .ofAdd (b • g.toAdd) ^ N from
    Multiplicative.toAdd.injective (_root_.funext (by simp [eb, mul_assoc])), map_pow]
  exact congrArg Units.val (DFunLike.congr_fun h _)

theorem coeff_roots (a : Multiset ℂ) (i) : (Z.ofRoots a).coeff i = (-1) ^ i * a.esymm i := by
  induction a using Multiset.induction generalizing i with
  | empty => cases i <;> simp [Z.ofRoots, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons x a ih =>
    cases i <;> simp [Z.ofRoots_cons, sub_mul, mul_assoc, ih, Multiset.esymm, Multiset.sum_map_mul_left]
    ring

variable (D n) in
theorem ae_off : ∀ᶠ v in Z.almostAll, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (pl _ v) := by
  have fin : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n).Finite := D.S0.finite_toSet.union (by unfold Datum.AuxiliaryPlaceSet₂; split_ifs; exacts [Set.finite_empty, Set.finite_range _])
  filter_upwards [tendsto_place_cofinite _ fin.compl_mem_cofinite] with v h using mt in_place_iff_place_mem.1 h

variable (hM : AuxiliaryFamilyStatements)
include hM

theorem exp_form (fin : IsOfFinOrder χ.μ) : ∀ᶠ e : ℕ in atTop, ∀ n φ w, IsForm n χ φ → ArtinGalois.Aut.Sph φ →
    (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) → HasParameterExponent w φ (J.p ^ e) := by
  obtain ⟨⟨d, ⟨b⟩⟩, -, -, ex, uq, -⟩ := hM.weights J D ⟨⊥, inferInstance⟩
  filter_upwards [p_order χ.fδ, p_order (η := χ.μ.comp b.symm.toMonoidHom) ((MonoidHom.compHom' b.symm.toMonoidHom).isOfFinOrder fin)] with e pδ pμ n φ w h sp unr
  obtain ⟨u, hu, ov⟩ | nP := em (D.LiesAbovePlaceSet₂ D.P w)
  · obtain ⟨χ', e1, e2, m, -⟩ := ex _ _ fin χ.fδ
    rw [uq χ' χ e1 e2] at m
    refine exp_ord ov (h.2.2.2.2.2.1 ⟨u, hu⟩ _ ov) fun x => ?_
    have := χ.eq ⟨u, hu⟩ x
    simp only [m, Nat.cast_zero, neg_zero, zpow_zero, finprod_one, mul_one] at this
    rw [← this]; exact (b.symm.surjective.forall (p := fun g => (χ.μ g).1 ^ J.p ^ e = 1)).2 pμ _
  obtain ⟨u, s | r, ov⟩ | off := em (D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
  · exact exp_of_unr hM J.fp.out.pos h.1 sp (unr ⟨u, ⟨s, fun k => nP ⟨u, k, ov⟩⟩, ov⟩ nP)
  · rw [Datum.AuxiliaryPlaceSet₂, Set.mem_ite_empty_left] at r
    obtain ⟨n0, i, rfl⟩ := r
    exact exp_blk ov (h.2.2.2.2.2.2 i w n0 ov) pδ
  · obtain ⟨-, ψ, m, ne, a, s⟩ := h.2.2.2.1 w off
    exact exp_of_unr hM J.fp.out.pos h.1 sp ⟨a, ψ, m, ne, s⟩

variable {B : Base J.p} (hB : B.toZ.Fits) (is : π.IsUnitaryFormOf φ) (h : IsForm n χ φ) {f : AbstractLevelHeckeAlgebra D c n →+* Qp J.p} (ev : EvF n χ φ f)
include hB is h

theorem coeff_H {v} (off : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (pl _ v)) : ∃ a, SatAt (pl _ v) φ a ∧ a.card = D.N ∧
    ∀ i, (π.H B.ι v).coeff i = (-1) ^ i * algebraMap (Qp J.p) _ (J.iC.symm (a.esymm i)) := by
  obtain ⟨-, ψ, m, ne, a, s⟩ := h.2.2.2.1 _ off
  refine ⟨a, ⟨ψ, m, ne, s⟩, s.1, fun i => ?_⟩
  rw [Z.Form.H, (euler_satAt hM is).2.2 v a ⟨ψ, m, ne, s⟩, coeff_map, coeff_roots, map_mul, map_pow, map_neg, map_one]
  exact congrArg _ ((congrArg B.ι (J.iC.apply_symm_apply _)).symm.trans (hB.ι _))

include ev

theorem form_rat {C : Coef J.p} (m : ∀ t, f t ∈ C.O) {v : QPlace} (np : v.char ≠ J.p) (off : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (pl _ v)) (i) :
    (π.H B.ι v).coeff i ∈ C.IntegersInComplexPadic := by
  obtain ⟨a, s, card, e⟩ := coeff_H hM hB is h off
  rw [e]
  refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (Subring.mem_map.2 ⟨_, ?_, rfl⟩)
  obtain rfl | i0 := i.eq_zero_or_pos
  · simp [Multiset.esymm]
  obtain lt | le := lt_or_ge D.N i
  · simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ (card.trans_lt lt)]
  obtain ⟨k, ek⟩ : 2 ∣ i * (D.N - i) := by
    have : ¬ Even D.N := Nat.not_even_iff_odd.2 is.2.2.1
    rw [← even_iff_two_dvd, Nat.even_mul, Nat.even_sub le]; tauto
  obtain ⟨d, eq⟩ : ∃ d, (RamanujanSelberg.q (pl D.K v) : ℝ) = (v.char ^ d : ℕ) := ⟨_, congrArg Nat.cast (absNorm_place ..)⟩
  have m := (mem_O C).1 (m (ArtinGalois.Fam.T D c n ⟨_, off⟩ i))
  rw [ev.2 ⟨_, off⟩ i a i0 le s, ek, pow_mul, eq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, map_mul, map_pow, map_natCast] at m
  have one : ‖(v.char : Qp J.p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[J.p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]; exact (Nat.coprime_primes J.fp.1 v.char_prime).2 np.symm
  refine (mem_O C).2 ⟨?_, by simpa [one] using m.2⟩
  simpa [v.char_prime.ne_zero] using div_mem m.1 (pow_mem (natCast_mem _ (v.char ^ d)) k)

theorem form_cc {χ₀ φ₀ f₀} (ev₀ : EvF n χ₀ φ₀ f₀) (near : ∀ w i, ‖f (ArtinGalois.Fam.T D c n w i) - f₀ (ArtinGalois.Fam.T D c n w i)‖ < 1) {ω} (cc : IsCC B π ω) :
    Z.IsChar D.K.fixingSubgroup .univ ω ∧ ∀ᶠ v in Z.almostAll, ∀ a, SatAt (pl _ v) φ₀ a → ∀ g, Z.IsFrob D.K.fixingSubgroup v g →
      dist (ω g) (algebraMap (Qp J.p) _ (J.iC.symm (a.esymm D.N))) < 1 := by
  rw [IsCC, (euler_satAt hM is).1, show π.N = D.N by obtain ⟨_, _, _, _, _, _, rfl⟩ := is; rfl] at cc
  refine ⟨cc.1, ?_⟩
  filter_upwards [cc.2, ae_off D n] with v cc off a₀ s₀ g fr
  obtain ⟨a, s, -, e⟩ := coeff_H hM hB is h off
  have := near ⟨_, off⟩ D.N
  rw [ev.2 ⟨_, off⟩ _ a is.1 le_rfl s, ev₀.2 ⟨_, off⟩ _ a₀ is.1 le_rfl s₀] at this
  rw [cc g fr, e, Odd.neg_one_pow (n := D.N) is.2.2.1, neg_one_mul, neg_neg, dist_eq_norm, ← map_sub, norm_algebraMap']
  simpa using this

end ArtinSoluble.L.Fam.Tr
