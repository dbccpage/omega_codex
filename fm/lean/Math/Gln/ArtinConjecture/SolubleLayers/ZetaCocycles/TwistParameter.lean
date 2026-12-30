import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
noncomputable section
namespace ArtinSoluble.Z.Form
open Filter FC Polynomial
namespace TwistParameter
variable {K : IntermediateField ℚ Qb} [NumberField K] {n m : ℕ} (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (w : RamanujanSelberg.Pl K)

def irr : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n := LocalCorrespondence.GenericIrreducibleCharacters.mk (x := LocalCorrespondence.lf w) (P.loc w) (LocalCoefficients.locF_holds _ _ P w).1.1

theorem roots_eq {a : Multiset ℂ} (h : 0 ∉ a) : (ofRoots a).roots = a.map (·⁻¹) := by
  induction a using Multiset.induction with
  | empty => simp [ofRoots]
  | cons x a ih =>
    rw [Multiset.mem_cons, not_or] at h
    rw [show ofRoots (x ::ₘ a) = (.C (-x) * X + .C 1) * ofRoots a by simp only [ofRoots, Multiset.map_cons, Multiset.prod_cons, C_neg, C_1]; ring,
      roots_mul fun e => by simpa [ofRoots, eval_multiset_prod] using congrArg (eval 0) e, roots_C_mul_X_add_C _ (neg_ne_zero.2 (Ne.symm h.1)), ih h.2]
    simp

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
include L

theorem par_iff {π : Form} {P} (h : π.IsCusp P) {w V} : π.IsPar w V ↔ (r _ _ (irr P w)).Iso V := by
  obtain ⟨σ, ⟨e, q⟩, par⟩ := h.par L w
  have := (L.2.2.inj _ _ σ (irr P w)).1 ⟨e, fun g y => by first | exact q g y | exact (q g y).symm | exact (q g y).symm.trans (one_smul ℂ _).symm⟩
  exact (par V).trans ⟨iso_trans (iso_symm this), iso_trans this⟩

theorem tw (μ : AutomorphicRepresentationsGL.Hecke K) : ∃ X : GL (Fin n) ℂ, (r _ _ (irr (P.tw μ) w)).N * X.val = X.val * (r _ _ (irr P w)).N ∧
    ∀ u, (r _ _ (irr (P.tw μ) w)).ρ u * X.val = (μ.loc w (a (LocalCorrespondence.lf w) u) : ℂ) • (X.val * (r _ _ (irr P w)).ρ u) := by
  obtain ⟨f, h⟩ := (LocalCoefficients.locF_holds _ _ _ w).2.2.1 _ ((LocalCoefficients.locF_holds _ _ P w).2.2.2.1 μ)
  exact L.2.2.tw _ _ (irr P w) (irr (P.tw μ) w) (μ.loc w) (μ.loc_cont w) ⟨f, fun g b => (h g b).symm.trans (f.map_smul _ _)⟩

theorem linv {Φ} (d : LocalCorrespondence.LF.deg Φ = -1) (s) : (r _ _ (irr P w)).WeilDeligneLFactorInv Φ s = SymmetricPowerDeduction.Loc.ParameterLFactorInv (P.par (WeilDeligneTheory.ptV K w)) s := by
  obtain ⟨M, e, c⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf w) (WeilDeligneTheory.ptV K w) (.refl _) ⟨fun _ => rfl, rfl⟩
  rw [WeilDeligneDictionary.Fin1.pLE _ M _ _ _ _ d, (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ M).2.2]
  obtain ⟨x, c'⟩ := M
  change x = _ at e; subst e
  obtain rfl : c' = .refl _ := c
  rfl

theorem ae_sat : ∀ᶠ w in cofinite, 0 ∉ RamanujanSelberg.satR P w ∧ (RamanujanSelberg.satR P w).card = n ∧
    ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ∀ t ≠ (0 : ℂ), LinearMap.det (1 - t • frob (r _ _ (irr P w)) Φ) = (ofRoots (RamanujanSelberg.satR P w)).eval t := by
  filter_upwards [(LocalHarmonicAnalysis.flathAll K n P).unr] with w h
  obtain ⟨α, h⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds _ _ P w).2.2.1.1 (h _ (LocalCoefficients.locF_holds K n P w).1)
  obtain ⟨u, e⟩ := AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := WeilDeligneTheory.ptV K w) (LocalCoefficients.locF_holds _ _ P w).1.1 h
  rw [(RamanujanSelberg.satakeLocalComponentProperties_holds _ _ P w).2.2.2 _ h]
  obtain ⟨-, z, -, q⟩ := h
  refine ⟨by simp [q, (SymplecticTransfer.residueCard_pos₃ w).ne'], by simp, fun Φ d t t0 => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, ((LocalCorrespondence.lf w).q : ℂ) ^ (-s) = t := ⟨-(t.log / Complex.log (LocalCorrespondence.lf w).q), by
    rw [Complex.cpow_def_of_ne_zero (q_ne _), neg_neg, mul_div_cancel₀, Complex.exp_log t0]
    rw [← Complex.natCast_log]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 (one_lt_q _))).ne'⟩
  rw [← linv_eq_det_one_sub_frobenius, linv P w L d, ← e, ofRoots, eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  exact LocalCoefficients.SymplecticLocalCoefficients.L_unr u s

theorem eq_of_eulerFactor_eventually_eq (Q : AutomorphicRepresentationsGL.Cusp K (Fin m)) (pos : 0 < n) (h : ∀ᶠ w in cofinite, ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ∀ t : ℂ,
    LinearMap.det (1 - t • frob (r _ _ (irr P w)) Φ) = LinearMap.det (1 - t • frob (r _ _ (irr Q w)) Φ)) : n = m ∧ HEq P Q := by
  have : ∀ᶠ w in cofinite, n = m ∧ RamanujanSelberg.satR P w = RamanujanSelberg.satR Q w := by
    filter_upwards [h, ae_sat P L, ae_sat Q L] with w h a b
    obtain ⟨Φ, d⟩ := exists_frob (LocalCorrespondence.lf w)
    suffices e : _ from ⟨a.2.1.symm.trans ((congrArg _ e).trans b.2.1), e⟩
    refine Multiset.map_injective inv_injective ((roots_eq a.1).symm.trans ((congrArg _ ?_).trans (roots_eq b.1)))
    exact eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t n =>
      (a.2.2 Φ d t n).symm.trans ((h Φ d t).trans (b.2.2 Φ d t n)))
  have _ : Infinite (RamanujanSelberg.Pl K) := inferInstance
  obtain ⟨-, rfl, -⟩ := this.exists
  exact ⟨rfl, heq_of_eq (FC.cusp_eq_of_satake_eventually_eq₂ pos (this.mono fun _ => And.right))⟩

end TwistParameter

set_option maxHeartbeats 400000 in
theorem IsTwist.cusp {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {f : Form} {χ η P} (hP : f.IsCusp P) (av : IsPadicAvatar₂ ι η χ) {φ x o s k i}
    (t : f.IsTwist ι χ ⟨f.K, φ, x, o, s, k, i⟩) {Q} (hQ : IsCusp ⟨f.K, φ, x, o, s, k, i⟩ Q) : f.f.n = φ.n ∧ HEq (P.tw (unit η (x - f.x))) Q := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  refine TwistParameter.eq_of_eulerFactor_eventually_eq _ L Q f.f.pos ?_
  obtain ⟨n, h⟩ := PartialLFunctionIdentity.ae_iff.1 ((PartialLFunctionIdentity.ae_euler t).and ((eventually_ne_atTop p).comap QPlace.char))
  filter_upwards [(C.Zeta.finite_place_image f.K ((Set.finite_Iio n).subset (Set.image_preimage_subset ..))).compl_mem_cofinite, BaseChangeAndInduction.eta_unr_ae η]
    with w big u Φ d y
  obtain ⟨v, rfl⟩ : ∃ v, f.pl v = w := C.Zeta.place_surjective_of_field f.K w
  obtain ⟨e, ne⟩ := h v (not_lt.1 fun l => big ⟨v, l, rfl⟩)
  obtain ⟨g, fr⟩ := PartialLFunctionIdentity.exists_frob f v
  have nΦ := (L.1 _).2.1 Φ
  rw [d, zpow_neg_one] at nΦ
  obtain ⟨y, rfl⟩ := mul_right_surjective₀ (a := ((LocalCorrespondence.lf (f.pl v)).q : ℂ) ^ (-x : ℂ)) (Complex.cpow_ne_zero_iff.2 (.inl (q_ne _))) y
  replace e := congrArg (eval y) (e g (η.loc (f.pl v) (a (LocalCorrespondence.lf (f.pl v)) Φ)) fr (av.frob ne u fr nΦ))
  rw [eval_comp, eval_mul, eval_C, eval_X] at e
  obtain ⟨X, hN, hX⟩ := TwistParameter.tw P (f.pl v) L (unit η (x - f.x))
  have A := ((TwistParameter.par_iff L hP (w := f.pl v)).2 (iso_refl _)).eval_euler d
  have B := ((TwistParameter.par_iff L hQ (w := f.pl v)).2 (iso_refl _)).eval_euler d y
  rw [A] at e
  refine Eq.trans ?_ (e.symm.trans B)
  rw [det_tw X hN hX (fun z hz => ?_) rfl, ← unit_frob u (x - f.x) L.1 d nΦ]
  · have {q : ℂ} (n : q ≠ 0) (b : ℂ) : q ^ (-(x - f.x : ℝ) : ℂ) * b * y * q ^ (-f.x : ℂ) = y * q ^ (-x : ℂ) * b := by
      rw [show (-x : ℂ) = -(x - f.x : ℝ) + -f.x by push_cast; ring, Complex.cpow_add _ _ n]; ring
    rw [this (q_ne _)]
  have := (L.1 _).2.1 z
  rw [hz, zpow_zero] at this
  rw [unit_loc, u _ this, this]; simp

theorem TwistParameter.exists_iso {x n} {U T V : LocalCorrespondence.WD x n} (c : x.W →* ℂˣ) (i : V.Iso T) (X : GL (Fin n) ℂ) (hN : U.N * X.val = X.val * T.N)
    (hX : ∀ u, U.ρ u * X.val = (c u : ℂ) • (X.val * T.ρ u)) : ∃ W, U.Iso W ∧ W.N = V.N ∧ ∀ u, W.ρ u = (c u : ℂ) • V.ρ u := by
  obtain ⟨Y, a, b⟩ := i
  have e (u) : U.ρ u * (X * Y).val = (X * Y).val * ((c u : ℂ) • V.ρ u) := by
    rw [Units.val_mul, ← mul_assoc, hX]; simp [mul_assoc, b]
  refine ⟨⟨⟨⟨fun u => (c u : ℂ) • V.ρ u, by rw [c.map_one, V.ρ.map_one, Units.val_one, one_smul]⟩,
    fun u v => by simp only [c.map_mul, V.ρ.map_mul, Units.val_mul, smul_mul_smul_comm]⟩, V.N, (congrArg IsOpen (Set.ext fun u => ?_)).mp U.smooth, V.nil,
    fun u => by simp [V.rel, smul_smul, mul_comm], fun u => ?_⟩, iso_symm ⟨X * Y, ?_, e⟩, rfl, fun _ => rfl⟩
  · show U.ρ u = 1 ↔ (c u : ℂ) • V.ρ u = 1
    rw [← (X * Y).isUnit.mul_eq_right, e, (X * Y).isUnit.mul_eq_left]
  · have (t : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : (t • A).mulVecLin = t • A.mulVecLin := Matrix.toLin'.map_smul t A
    exact (congrArg Module.End.IsSemisimple (this (c u) (V.ρ u))).mpr (Module.End.IsSemisimple_smul (c u : ℂ) (V.ss u))
  · show U.N * (X.val * Y.val) = X.val * Y.val * V.N
    rw [← mul_assoc, hN, mul_assoc, a, mul_assoc]

end ArtinSoluble.Z.Form
