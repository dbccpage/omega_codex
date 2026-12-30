import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonSize
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
noncomputable section
namespace ArtinSoluble.X.A12.TwistingCharacter
open Z (ofRoots)
open Filter Z.Form Z.Form.FC ArtinGalois.AutomorphicAnalyticInputs Polynomial ArtinGaloisProofs.EpsilonGammaBounds
variable {K : IntermediateField ℚ Qb} [NumberField K] {n : ℕ} {f g : RamanujanSelberg.Form K} {P : AutomorphicRepresentationsGL.Cusp K (Fin n)}
  {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem prod_roots {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : Module.End ℂ V) {t : ℂ} (h : t ≠ 0) :
    (F.charpoly.roots.map (1 - · * t)).prod = LinearMap.det (1 - t • F) := by
  have e (x : ℂ) : 1 - x * t = t * (t⁻¹ - x) := by field_simp
  have s := IsAlgClosed.splits F.charpoly
  simp only [e, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  rw [← s.eval_eq_prod_roots_of_monic F.charpoly_monic, ← s.natDegree_eq_card_roots, F.charpoly_natDegree, F.eval_charpoly,
    ← LinearMap.det_smul, smul_sub, Algebra.algebraMap_eq_smul_one, smul_inv_smul₀ h]

theorem prod_roots_iso {x} {V U : LocalCorrespondence.WD x n} (i : V.Iso U) {Φ' Φ} (d : LocalCorrespondence.LF.deg Φ' = LocalCorrespondence.LF.deg Φ) {t : ℂ} (h : t ≠ 0)
    (s : ∀ y ∈ U.inertiaInvariantsKerMonodromy, (U.ρ Φ').mulVecLin y ∈ U.inertiaInvariantsKerMonodromy) :
    (((U.ρ Φ').mulVecLin.restrict s).charpoly.roots.map (1 - · * t)).prod = LinearMap.det (1 - t • frob V Φ) := by
  obtain ⟨X, a, b⟩ := i
  have := det_tw (c := fun _ => 1) X a (fun w => (b w).trans (one_smul _ _).symm) (fun _ _ => rfl) d t
  rw [mul_one] at this
  exact (prod_roots _ h).trans this

open Matrix in
theorem artinConductor_twist_le (ct : TensorConductorInequality) (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {x} {V U : LocalCorrespondence.WD x n} {V' : LocalCorrespondence.WD x 1} (X : GL (Fin n) ℂ) (c : x.W → ℂ)
    (hN : U.N * X.val = X.val * V.N) (hX : ∀ w, U.ρ w * X.val = c w • (X.val * V.ρ w)) (cc : ∀ w, (V'.ρ w).det = c w) :
    weilDeligneArtinConductor ε U ≤ weilDeligneArtinConductor ε V + weilDeligneArtinConductor ε V' * n := by
  refine (aW_le_of_isTen ct L (V := V) (V' := V') ⟨(mul_one _).symm, ((LinearMap.proj 0).smulRight X.val.mulVecLin).flip,
    eq_top_iff.2 fun y _ => Submodule.subset_span ⟨X⁻¹.val *ᵥ y, 1, by simp [-coe_units_inv]⟩, fun x y => ⟨?_, fun u => ?_⟩⟩).trans_eq (by ring)
  · simp [nil_one rfl V'.nil, mulVec_smul, hN]
  · rw [scalar_one rfl (V'.ρ u), cc]
    simp [mulVec_smul, hX, smul_mulVec, smul_smul, mul_comm]

theorem det_one (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (Q : AutomorphicRepresentationsGL.Cusp K (Fin 1)) (w : RamanujanSelberg.Pl K) (χ : (LocalCorrespondence.lf w).Kˣ →* ℂˣ)
    (h : ∀ (z : (AdelicSymplecticBasics.Fv K w)ˣ) y, (Q.loc w).π (RamanujanSelberg.blockScalarDiagonal 1 z) y = (χ z : ℂ) • y) (u) : ((r _ _ (TwistParameter.irr Q w)).ρ u).det = χ (a _ u) :=
  L.2.2.cc _ _ (TwistParameter.irr Q w) χ h u

theorem ps_eq {a b : Multiset ℂ} (h : ∀ t ≠ (0 : ℂ), (a.map (1 - · * t)).prod = (b.map (1 - · * t)).prod) {m : ℕ} (hm : m ≠ 0) :
    (a.map (· ^ m)).sum = (b.map (· ^ m)).sum := by
  classical
  have key (a : Multiset ℂ) : (a.map (· ^ m)).sum = ((ofRoots a).roots.map (·⁻¹ ^ m)).sum := by
    have : ofRoots a = ofRoots (a.filter (· ≠ 0)) ∧ (a.map (· ^ m)).sum = ((a.filter (· ≠ 0)).map (· ^ m)).sum := by
      unfold ofRoots
      induction a using Multiset.induction with
      | empty => simp
      | cons x a ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih.1, ih.2]; by_cases e : x = 0 <;> simp [e, hm]
    rw [this.1, this.2, TwistParameter.roots_eq (by simp)]; simp
  rw [key a, key b, eq_of_infinite_eval_eq (ofRoots a) (ofRoots b) ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t n => ?_)]
  simpa [ofRoots, eval_multiset_prod] using h t n

variable (P) in
theorem card_inf' (τ) : (P.inf τ).card = n := by
  have W := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) K n P).1 τ
  rw [W.1, AutomorphicRepresentationsGL.pz, Multiset.card_map, W.2.1]

variable (f P) in
structure IsRepresentationOf : Prop where
  rank : f.n = n
  sat : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (RamanujanSelberg.satR P v)

theorem exists_cusp (h : ArtinGalois.Aut.Sph f.φ) : ∃ P : AutomorphicRepresentationsGL.Cusp K (Fin f.n), P.Unitary ∧ IsRepresentationOf f P := by
  obtain ⟨P, u, l⟩ := RamanujanSelberg.down K f
  exact ⟨P, u, rfl, h.mono fun v ⟨a, s⟩ => ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P v l).1 _ s).2 ▸ s⟩

theorem exists_form (u : P.Unitary) (h : 0 < n) : ∃ f, IsRepresentationOf f P := let ⟨φ, c, s, _⟩ := up P u h; ⟨⟨n, h, φ, c⟩, rfl, s⟩

theorem localParameter_iso {P : AutomorphicRepresentationsGL.Cusp K (Fin f.n)} (h : IsRepresentationOf f P) (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {a' ε' r'} (L' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {w V}
    (p : ArtinGalois.Aut.HasFiniteLocalParameter r' w f.φ V) : (r _ _ (TwistParameter.irr P w)).Iso V := by
  obtain ⟨σ, l, i⟩ := p
  obtain ⟨e, q⟩ := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds f.pos l.1 (σ := σ) l.2 P (link f.pos f.cusp h.sat)
  have := (L.2.2.inj _ _ σ (TwistParameter.irr P w)).1 ⟨e, fun g y => by
    first | exact q g y | exact (q g y).symm | exact (q g y).symm.trans (one_smul ℂ _).symm⟩
  exact FC.iso_trans (FC.iso_symm this) (FC.iso_trans (llc.2.2.2.2.2.1 _ _ _ _ _ _ L L' _ _ _) i)

namespace IsRepresentationOf
variable (h : IsRepresentationOf f P)
include h
theorem sph : ArtinGalois.Aut.Sph f.φ := h.sat.mono fun _ s => ⟨_, s⟩

open ArtinGaloisProofs.WeakTransferDataEquality in
theorem near (s : ArtinGalois.Aut.Sph g.φ) (e : ArtinGalois.Pair.Near g f) : IsRepresentationOf g P := by
  have : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v g.φ (RamanujanSelberg.satR P v) := by
    filter_upwards [h.sat, s, e] with v a ⟨b, hb⟩ e
    refine eq_of_ps (sat_zero g.cusp.ne hb) (sat_zero f.cusp.ne a) (fun m hm => ?_) ▸ hb
    simpa only [ArtinGalois.Pair.cuspFormDatum, sat_eq f a, sat_eq g hb] using e m hm
  have _ : Infinite (RamanujanSelberg.Pl K) := inferInstance
  obtain ⟨v, a, b⟩ := (this.and h.sat).exists
  exact ⟨a.1.symm.trans (b.1.trans h.rank), this⟩

theorem inf (c : ConductorInfCharCompat) (u : P.Unitary) (τ) : formInfinitesimalCharacter f τ = P.inf τ := by
  obtain rfl := h.rank
  obtain ⟨φ, cu, s, i⟩ := up P u f.pos
  have : HasFormInfinitesimalCharacter f τ (P.inf τ) := ⟨φ, Submodule.subset_span ⟨h.sph, cu, by
    filter_upwards [h.sat, s] with v a b x c using ArtinGaloisProofs.WeakTransferDataEquality.sat_unique f.cusp.ne a c ▸ b⟩, cu.ne, i τ⟩
  rw [formInfinitesimalCharacter, dif_pos ⟨_, this⟩]
  exact ((c K f h.sph).2.1 τ).unique (Exists.choose_spec _) this

theorem exp (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (w) : aExp f w = weilDeligneArtinConductor ε (r _ _ (TwistParameter.irr P w)) := by
  obtain rfl := h.rank
  obtain ⟨σ, l⟩ := ((RegularReciprocity.LocalGlobal₂.locSan.2 K w).1 f h.sph).1
  have p : ArtinGalois.Aut.HasFiniteLocalParameter r w f.φ _ := ⟨σ, ⟨h.sph, l⟩, FC.iso_refl _⟩
  exact IsLeast.csInf_eq ⟨fun _ _ _ L' V p => (aW_eq_of_isL llc L' L V).trans (aW_eq_of_iso (localParameter_iso h L L' p)).symm,
    fun c m => ((aW_eq_of_iso (localParameter_iso h L L p)).trans (m _ _ _ L _ p)).le⟩

theorem euler (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (w) {Φ} (d : LocalCorrespondence.LF.deg Φ = -1) {t : ℂ} (t0 : t ≠ 0) :
    ((ArtinGalois.PW.roots f w).map (1 - · * t)).prod = LinearMap.det (1 - t • frob (r _ _ (TwistParameter.irr P w)) Φ) := by
  obtain rfl := h.rank
  unfold ArtinGalois.PW.roots
  split_ifs with s e
  · obtain ⟨sp, e⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P w (link f.pos f.cusp h.sat)).1 _ s.choose_spec
    obtain ⟨α, h⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds _ _ P w).2.2.1.1 sp
    rw [← e, (RamanujanSelberg.satakeLocalComponentProperties_holds _ _ P w).2.2.2 _ h]
    obtain ⟨u, e⟩ := AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := WeilDeligneTheory.ptV K w) (LocalCoefficients.locF_holds _ _ P w).1.1 h
    obtain ⟨s, rfl⟩ : ∃ s : ℂ, ((LocalCorrespondence.lf w).q : ℂ) ^ (-s) = t := ⟨-(t.log / Complex.log (LocalCorrespondence.lf w).q), by
      rw [Complex.cpow_def_of_ne_zero (FC.q_ne _), neg_neg, mul_div_cancel₀, Complex.exp_log t0]
      rw [← Complex.natCast_log]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 (one_lt_q _))).ne'⟩
    rw [← linv_eq_det_one_sub_frobenius, TwistParameter.linv P w L d, ← e]
    exact (LocalCoefficients.SymplecticLocalCoefficients.L_unr u s).symm
  · obtain ⟨d', ⟨_, _, _, L', p⟩, -⟩ := e.choose_spec.choose_spec
    exact prod_roots_iso (localParameter_iso h L L' p) (d'.trans d.symm) t0 _
  · obtain ⟨σ, l⟩ := ((RegularReciprocity.LocalGlobal₂.locSan.2 K w).1 f h.sph).1
    exact (e ⟨_, Φ, d, ⟨_, _, _, L, σ, ⟨h.sph, l⟩, FC.iso_refl _⟩, fun _ => stable Φ⟩).elim

variable {ξ : AutomorphicRepresentationsGL.Hecke K} (h' : IsRepresentationOf g (P.tw ξ))
include h'
theorem roots_tw {w} (u : ξ.Unr w) {m : ℕ} (hm : m ≠ 0) :
    ((ArtinGalois.PW.roots g w).map (· ^ m)).sum = (ξ.loc w (SymplecticTransfer.unif w) : ℂ) ^ m * ((ArtinGalois.PW.roots f w).map (· ^ m)).sum := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨Φ, d⟩ := FC.exists_frob (LocalCorrespondence.lf w)
  obtain ⟨X, hN, hX⟩ := TwistParameter.tw P w L ξ
  have nΦ := (L.1 _).2.1 Φ
  rw [d, zpow_neg_one] at nΦ
  rw [loc_congr u (b := a (LocalCorrespondence.lf w) Φ) ((SymplecticTransfer.norm_unif w).trans nΦ.symm)]
  refine (ps_eq (b := (ArtinGalois.PW.roots f w).map ((ξ.loc w (a (LocalCorrespondence.lf w) Φ) : ℂ) * ·)) (fun t t0 => ?_) hm).trans
    (by simp [mul_pow, Multiset.sum_map_mul_left])
  rw [h'.euler L w d t0, det_tw X hN hX (fun z hz => ?_) rfl, ← h.euler L w d (mul_ne_zero t0 (Units.ne_zero _)), Multiset.map_map]
  · exact congrArg _ (Multiset.map_congr rfl fun _ _ => by simp only [Function.comp]; ring)
  have := (L.1 _).2.1 z
  rw [hz, zpow_zero] at this
  rw [u _ this]; rfl

theorem exp_tw (ct : TensorConductorInequality) {χ} (c : IsRepresentationOf χ ξ.cusp) (w) : aExp g w ≤ aExp f w + aExp χ w * n := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨X, hN, hX⟩ := TwistParameter.tw P w L ξ
  have cc := det_one L ξ.cusp w (ξ.loc w) (act_one rfl ξ w)
  rw [h.exp L, h'.exp L, c.exp L]
  exact artinConductor_twist_le ct L X _ hN hX cc

theorem cond_tw (cd : ConductorInfCharCompat) (ct : TensorConductorInequality) {χ} (c : IsRepresentationOf χ ξ.cusp) (u : P.Unitary) (v : ξ.cusp.Unitary) :
    ArtinGalois.AutomorphicAnalyticInputs.cond g ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f * ArtinGalois.AutomorphicAnalyticInputs.cond χ ^ n := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  rw [mul_pow, mul_mul_mul_comm]
  have nn (s : Multiset ℂ) : 0 ≤ (s.map fun z => 1 + ‖z‖).prod := Multiset.prod_map_nonneg fun _ _ => by positivity
  refine mul_le_mul_of_nonneg ?_ ?_ (zero_le_one.trans (one_le_cF g))
    (mul_nonneg (Finset.prod_nonneg fun _ _ => nn _) (pow_nonneg (Finset.prod_nonneg fun _ _ => nn _) _))
  · have fin {f : RamanujanSelberg.Form K} (s : ArtinGalois.Aut.Sph f.φ) : Function.HasFiniteMulSupport fun v => RamanujanSelberg.q v ^ aExp f v :=
      eventually_cofinite.1 ((unr_ev f s).mono fun v a => by simp [((cd K f s).1 v).2 a])
    rw [finprod_pow (fin c.sph), ← finprod_mul_distrib (fin h.sph) ((fin c.sph).fun_pow n)]
    refine finprod_le_finprod₀ (fin h'.sph) (fun v => pow_nonneg (zero_le_one.trans (q_one v)) _)
      ((fin h.sph).fun_mul ((fin c.sph).fun_pow n)) fun w => ?_
    simpa only [pow_add, pow_mul] using pow_le_pow_right₀ (q_one w) (h.exp_tw h' ct c w)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => nn _) fun τ _ => ?_
  obtain ⟨z, a, b⟩ := exists_shift ξ τ
  rw [h.inf cd u, h'.inf cd (u.tw v), c.inf cd v, a, b, Multiset.map_map]
  refine (Multiset.prod_map_le_prod_map₀ _ (fun x : ℂ => (1 + ‖x‖) * (1 + ‖z‖)) (fun _ _ => by simp only [Function.comp]; positivity)
    fun x _ => ?_).trans_eq (by simp [card_inf' P])
  simp only [Function.comp]
  nlinarith [norm_add_le x z, norm_nonneg x, norm_nonneg z]

end IsRepresentationOf
end ArtinSoluble.X.A12.TwistingCharacter
