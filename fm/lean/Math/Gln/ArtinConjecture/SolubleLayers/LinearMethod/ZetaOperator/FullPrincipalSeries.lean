import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinSoluble.Z.Form
open Matrix Filter Topology
variable {n : ℕ}

structure InSeries {F : Type} [NormedField F] (χ : Fin n → Fˣ →* ℂˣ) (f : GL (Fin n) F → ℂ) : Prop where
  smooth : IsOpen {y | ∀ g, f (g * y) = f g}
  left : ∀ (b : GL (Fin n) F) (d : Fin n → Fˣ), b.1.BlockTriangular id → (∀ k, b.1 k k = d k) → ∀ g,
    f (b * g) = (∏ k, (‖(d k : F)‖ : ℂ) ^ ((n - 1) / 2 - k : ℂ) * χ k (d k)) * f g

namespace FullPrincipalSeries
open AutomorphicRepresentationsGL AutomorphicComparison LocalCoefficients SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open scoped TensorProduct
variable {x : WeilDeligneTheory.Pt} {χ : Fin n → x.Kˣ →* ℂˣ}

theorem mem_ind (E : (⨂[ℂ] i, (borelBlockCharacter x χ i).Y) ≃ₗ[ℂ] ℂ) (f) : f ∈ ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (borelBlockCharacter x χ) 0 ↔ InSeries χ fun g => E (f g) := by
  let u (i) : Unique ((AutomorphicRepresentationsGL.borel n).B i) := ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
  have dt (i) (l : GL ((AutomorphicRepresentationsGL.borel n).B i) x.K) : l.1.det = l.1 ⟨i, rfl⟩ ⟨i, rfl⟩ := det_eq_elem_of_subsingleton _ _
  have key (l : ∀ i, GL ((AutomorphicRepresentationsGL.borel n).B i) x.K) (y) :
      E ((∏ i, (‖(l i).1.det‖ : ℂ) ^ ((0 : Fin _ → ℂ) i + (AutomorphicRepresentationsGL.borel n).rho i)) • PiTensorProduct.map (fun i => (borelBlockCharacter x χ i).π (l i)) y) =
      (∏ k : Fin n, (‖((l k).det : x.K)‖ : ℂ) ^ ((n - 1) / 2 - k : ℂ) * χ k (l k).det) * E y := by
    have : PiTensorProduct.map (fun i => (borelBlockCharacter x χ i).π (l i)) = (∏ k : Fin n, (χ k (l k).det : ℂ)) • LinearMap.id := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)
      exact (PiTensorProduct.map_tprod _ z).trans ((PiTensorProduct.tprod ℂ).map_smul_univ (fun k => (χ k (l k).det : ℂ)) z)
    rw [this, LinearMap.smul_apply, smul_smul, map_smul, Finset.prod_mul_distrib]
    refine congrArg (fun c => c * _ * E y) (Finset.prod_congr rfl fun k _ => ?_)
    rw [Pi.zero_apply, zero_add, Lc.rho_borel]; rfl
  have sm : SymplecticTransfer.FSmooth f ↔ IsOpen {y | ∀ g, E (f (g * y)) = E (f g)} := by simp only [E.injective.eq_iff, SymplecticTransfer.FSmooth, funext_iff]; rfl
  rw [AutomorphicComparison.mem_parabolicInducedSpace]
  refine ⟨fun h => ⟨sm.1 h.1, fun b d t e g => ?_⟩, fun h => ⟨sm.2 h.1, fun l b g q => E.injective ?_⟩⟩
  · have D (k) : (GeneralLinearGroup.scalar ((AutomorphicRepresentationsGL.borel n).B k) (d k)).det = d k := Units.ext ((dt _ _).trans (diagonal_apply_eq _ _))
    rw [h.2 (fun i => GeneralLinearGroup.scalar _ (d i)) b g ⟨fun _ _ l => t l, fun i a a' => ?_⟩]
    · exact (key _ _).trans (by simp only [D])
    · rw [Subsingleton.elim a ⟨i, rfl⟩, Subsingleton.elim a' ⟨i, rfl⟩]
      exact (e i).trans (diagonal_apply_eq (fun _ => (d i).1) _).symm
  · exact (h.2 b (fun k => (l k).det) (fun _ _ => q.1 _ _) (fun k => (q.2 k ⟨k, rfl⟩ ⟨k, rfl⟩).trans (dt _ _).symm) g).trans (key _ _).symm

theorem sup_eq {φ : WeilDeligneTheory.Par x} (h : ∀ a ∈ φ, a.1.2 = 0) : sup φ = φ := by
  refine (Multiset.bind_congr fun a ha => ?_).trans ((Multiset.bind_singleton _ id).trans (Multiset.map_id _))
  obtain ⟨⟨a, j⟩, t⟩ := a
  obtain rfl : j = 0 := h _ ha
  simp [WeilDeligneTheory.locOf]

theorem fullPrincipalSeries_iso (c : ∀ i, Continuous (χ i)) (n0 : 0 < n) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {ψ} (G : WeilDeligneTheory.GoodPsi x ψ) (w : Generic ρ ψ)
    (gp : LocalHarmonicAnalysis.LinkedSegments.IsGenericClass ψ (cl ρ)) (sm : SymmetricPowerDeduction.Loc.Small (rec' x _ ρ)) (N : ∀ a ∈ rec' x _ ρ, a.1.2 = 0)
    (tr : WeilDeligneTheory.chP x (rec' x _ ρ) = ∑ i, WeilDeligneTheory.chQ x (χ i)) : IsIsomorphicRep (parabolicProduct (AutomorphicRepresentationsGL.borel n) (borelBlockCharacter x χ)) ρ := by
  have : Fact WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
  have Z := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have RS := LocalLanglandsCorrespondence.recS LocalLanglandsCorrespondence.galA Z x
  choose b t e using fun i => ZelevinskyClassification.exists_parQ_eq_singleton LocalCoefficients.wlf (c i)
  have par : rec' x _ ρ = ∑ i, WeilDeligneTheory.parameterOfQuasicharacter x (χ i) := by
    refine (sup_eq N).symm.trans (((RS.2 _ _).1.1 ?_).trans (sup_eq fun a h => ?_))
    · refine tr.trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum (AddMonoidHom.mk' (WeilDeligneTheory.chP x) fun a b => (RS.2 a b).2.2.1) _ _).symm)
      ext g
      rw [AddMonoidHom.mk'_apply, WeilDeligneTheory.parameterCharacter_eq_invariant WeilDeligneTheory.weil, WeilDeligneTheory.parameterOfQuasicharacter, WeilDeligneTheory.invariant_parameterOfCharacter WeilDeligneTheory.weil x (WeilDeligneTheory.isWeilCharacter_iff.1 ((LocalCoefficients.wlf.rc.ch1 x _).2 ⟨_, c i, rfl⟩))]
    · obtain ⟨i, -, h⟩ := Multiset.mem_sum.1 h
      rw [e] at h
      rw [Multiset.mem_singleton.1 h]
  let l := List.ofFn fun i => (BaseChangeAndInduction.ch (χ i), 0)
  have S : AutomorphicTensorProduct.Sm (.ofList l) := List.forall_mem_ofFn_iff.2 fun i => ⟨BaseChangeAndInduction.cuspidal_charClass (c i), t i,
    fun u => by simpa [BaseChangeAndInduction.centralChar_charClass (c i), BaseChangeAndInduction.dim_charClass (c i)] using PrincipalSeriesSegments.par_norm (c i) (e i) u,
    sm ((b i, 0), t i) (par ▸ Multiset.mem_sum.2 ⟨i, by simp, e i ▸ Multiset.mem_singleton_self _⟩)⟩
  have d : LocalHarmonicAnalysis.LinkedSegments.Dat (AutomorphicRepresentationsGL.borel n) (borelBlockCharacter x χ) (l.map AutomorphicTensorProduct.qs) := by
    refine ⟨fun j => ZelevinskyClassification.good_charTwist (x := x) (Lc.good_triv (x := x)) (c j), (congrArg List.ofFn (funext fun j => ?_)).trans List.map_ofFn.symm⟩
    exact ((AutomorphicTensorProduct.segmentClass_zero (BaseChangeAndInduction.cuspidal_charClass (c j))).trans
      (LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨Fintype.equivFinOfCardEq (Lc.card_borel j), ZelevinskyClassification.reidx_charTwist_iso (x := x) _ (AutomorphicRepresentationsGL.triv _) (χ j)⟩)).symm
  have su : supp (cl ρ) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (χ i) := by
    refine CMBaseChange.cuspidal_support_eq_of_Wc_eq LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA) Z ?_ (Multiset.forall_mem_map_iff.2 fun i _ => BaseChangeAndInduction.cuspidal_charClass (c i)) ?_
    · unfold supp; split_ifs with h
      exacts [h.choose_spec.1, nofun]
    · obtain ⟨s, h⟩ := Z x
      rw [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, ← RS.1 n ρ ψ n0 G g w, tr, LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map]
      exact Finset.sum_congr rfl fun i _ => (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z h (c i)).symm
  refine LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sq_iso ⟨Red.smooth_induced_rep, AutomorphicTensorProduct.ir_map_qs_of_unlinked S.cu S.unl _ _ _ d⟩ g
    ((Red.sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 (LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.any g d (AutomorphicTensorProduct.sq_of_supp G gp S.cu ?_)))
  rw [su, ← Fin.univ_val_map, Multiset.bind_map, ← Multiset.bind_singleton]
  exact Multiset.bind_congr fun i _ => by simp [AutomorphicTensorProduct.str, AutomorphicTensorProduct.tw_nu_zero]

end FullPrincipalSeries
open FC Polynomial

theorem exists_chars {x : LocalCorrespondence.LF} {a} (ha : LocalCorrespondence.IsArt a) {V : LocalCorrespondence.WD x n} (d : ∀ u, (V.ρ u).IsDiag) :
    ∃ χ : Fin n → x.Kˣ →* ℂˣ, (∀ i, Continuous (χ i)) ∧ ∀ u, V.ρ u = diagonal fun i => (χ i (a x u) : ℂ) := by
  obtain ⟨a', ε, r, L⟩ := llc.2.2.1
  obtain rfl := llc.2.2.2.1 a a' ha L.1
  have this i : ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ ∀ u, V.ρ u i i = χ (a x u) := by
    let ρ : x.W →* LocalCorrespondence.Mat 1 := ⟨⟨fun u => V.ρ u i i • 1, by simp⟩, fun u v => by
      dsimp only; rw [map_mul, smul_mul_smul_comm, one_mul, ← (d u).diagonal_diag, diagonal_mul, diagonal_apply_eq]⟩
    obtain ⟨σ, X, -, e⟩ := L.2.2.surj x 1 ⟨ρ, 0, Subgroup.isOpen_mono (H₁ := V.ρ.ker) (H₂ := ρ.ker)
      (fun u (h : _ = _) => by simp [ρ, h]) V.smooth, .zero, by simp, fun u => by
        rw [show (ρ u).mulVecLin = V.ρ u i i • LinearMap.id from LinearMap.ext fun y => (smul_mulVec (V.ρ u i i) (1 : LocalCorrespondence.Mat 1) y).trans (by simp)]
        exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id⟩
    obtain ⟨χ, c, h⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x 1 σ
    refine ⟨χ, c, fun u => mul_right_cancel₀ X.det_ne_zero ?_⟩
    rw [← L.2.2.cc x 1 σ χ h, mul_comm (det _), ← det_mul, ← e, det_mul]
    simp [ρ]
  choose χ c h using this
  exact ⟨χ, c, fun u => (d u).diagonal_diag.symm.trans (congrArg _ (funext fun i => h i u))⟩

variable {π : Form} {w : RamanujanSelberg.Pl π.K} {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n} {a : LocalCorrespondence.ArtinMapFamily} {χ : Fin π.f.n → (w.adicCompletion π.K)ˣ →* ℂˣ}

theorem exists_locOf (π : Form) (w : RamanujanSelberg.Pl π.K) : ∃ σ, RegularReciprocity.St.LocOf w π.f.φ σ := ((RegularReciprocity.LocalGlobal₂.locSan.2 π.K w).1 π.f π.sph).1

theorem IsPar.full (h : π.IsPar w V) (N : V.N = 0) (ha : LocalCorrespondence.IsArt a) (c : ∀ i, Continuous (χ i))
    (tr : ∀ u, V.tr u = ∑ i, (χ i (a (LocalCorrespondence.lf w) u) : ℂ)) {σ} (l : RegularReciprocity.St.LocOf w π.f.φ σ) :
    ∃ T : σ.V →ₗ[ℂ] GL (Fin π.f.n) (w.adicCompletion π.K) → ℂ, Function.Injective T ∧ (∀ g y z, T (σ.π g y) z = T y (z * g)) ∧
      ∀ f, InSeries χ f ↔ ∃ y, T y = f := by
  obtain ⟨a', ε, r, L⟩ := llc.2.2.1
  obtain rfl := llc.2.2.2.1 a a' ha L.1
  obtain ⟨P, hP⟩ := π.exists_isCusp
  have I := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds π.f.pos π.sph l P (link π.f.pos π.f.cusp hP.sat)
  obtain ⟨X, XN, Xρ⟩ := h.unique ⟨a, ε, r, σ, L, l, iso_refl _⟩
  have R : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct (AutomorphicRepresentationsGL.borel π.f.n) (LocalCoefficients.borelBlockCharacter (WeilDeligneTheory.ptV π.K w) χ)) (P.loc w) := by
    obtain ⟨⟨pt, c', tp, ι, alg, ind, θ, eq, deg, q, sm⟩, e, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf w) (WeilDeligneTheory.ptV π.K w) (.refl _) ⟨fun _ => rfl, rfl⟩
    dsimp only at e; subst e; dsimp only at hc; subst hc
    let M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf w) := ⟨_, _, tp, ι, alg, ind, θ, eq, deg, q, sm⟩
    obtain ⟨m1, -, m3⟩ := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ M
    have e : AutomorphicRepresentationsGL.rec' (WeilDeligneTheory.ptV π.K w) _ (P.loc w) = M.par (r _ _ σ) :=
      (RegularReciprocity.WeilDeligneComparison₂.recI (WeilDeligneTheory.ptV π.K w) _ P _ (RegularReciprocity.WeilDeligneComparison₂.riso_pull_adicCompletionEquivOfEq (rfl : w = w) P.loc _ I)).trans (m3 _ σ).symm
    obtain ⟨g, gn, G, -, gp, -⟩ := BaseChangeAndInduction.Main.glob π.K _ P w π.f.pos
    refine FullPrincipalSeries.fullPrincipalSeries_iso (x := WeilDeligneTheory.ptV π.K w) c π.f.pos g G gn gp
      (LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalHarmonicAnalysis.locAll.1 (WeilDeligneTheory.ptV π.K w) _ P π.f.pos hP.unitary) ?_ ?_ <;> rw [e]
    · exact RegularReciprocity.WeilDeligneComparison₂.noMonodromy_of_N_eq_zero RegularReciprocity.WeilDeligneComparison₂.decompositionOfZeroCharacterEmpty_holds (M.fl _) (X.mul_left_eq_zero.1 (XN.trans (by rw [N, mul_zero])))
    · refine (((WeilDeligneDictionary.flat _ M).2 _).1 _).2.2.1.trans (funext fun u => ?_)
      by_cases m : u ∈ (WeilDeligneTheory.ptV π.K w).W
      · have : a _ (θ.symm ⟨u, m⟩) = WeilDeligneTheory.weilReciprocityMap _ ⟨u, m⟩ := Units.ext ((m1 _).trans (congrArg (fun u => (WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.ptV π.K w) u).1) (θ.apply_symm_apply _)))
        refine (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ m).trans ?_
        rw [LocalCorrespondence.WD.tr, X.eq_mul_inv_iff_mul_eq.2 (Xρ _), trace_units_conj, Finset.sum_apply]
        exact (tr _).trans (Finset.sum_congr rfl fun i _ => by rw [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ m, ← this]; rfl)
      · rw [Finset.sum_apply]
        exact (dif_neg m).trans (Finset.sum_eq_zero fun i _ => dif_neg m).symm
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.tr I (AutomorphicRepresentationsGL.ZelevinskyClassification.sy R)
  obtain ⟨E⟩ : Nonempty (PiTensorProduct ℂ (fun i => (LocalCoefficients.borelBlockCharacter (WeilDeligneTheory.ptV π.K w) χ i).Y) ≃ₗ[ℂ] ℂ) :=
    ⟨(PiTensorProduct.constantBaseRingEquiv (Fin π.f.n) ℂ).toLinearEquiv⟩
  refine ⟨E.toLinearMap.compLeft _ ∘ₗ Submodule.subtype _ ∘ₗ e.toLinearMap, E.injective.comp_left.comp (Subtype.val_injective.comp e.injective),
    fun g y z => congrArg (fun f => E (f.1 z)) (he g y), fun f => ⟨fun k => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := e.surjective ⟨fun g => E.symm (f g), (FullPrincipalSeries.mem_ind E _).2 (by simp only [E.apply_symm_apply]; exact k)⟩
    exact ⟨y, funext fun z => (congrArg (fun f => E (f.1 z)) hy).trans (E.apply_symm_apply _)⟩
  · rintro ⟨y, rfl⟩
    exact (FullPrincipalSeries.mem_ind E _).1 (e y).2

open Classical in
theorem IsPar.euler_chars (h : π.IsPar w V) (N : V.N = 0) (ha : LocalCorrespondence.IsArt a) (d : ∀ u, V.ρ u = diagonal fun i => (χ i (a (LocalCorrespondence.lf w) u) : ℂ))
    {ϖ : (w.adicCompletion π.K)ˣ} (hϖ : ‖ϖ.1‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹) :
    π.euler w = ∏ i with ∀ u, ‖u.1‖ = 1 → χ i u = 1, (1 - C (((‖ϖ.1‖ ^ π.x : ℝ) : ℂ) * χ i ϖ) * X) := by
  obtain ⟨su, nm, -⟩ := ha (LocalCorrespondence.lf w)
  have q1 : (1 : ℝ) < (LocalCorrespondence.lf w).q := mod_cast one_lt_q _
  have dg (u) (k : ℤ) : LocalCorrespondence.LF.deg u = k ↔ ‖(a (LocalCorrespondence.lf w) u).1‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ k := by rw [nm, zpow_right_inj₀ (one_pos.trans q1) q1.ne']
  obtain ⟨Φ, rfl⟩ := su ϖ
  set S : Finset (Fin π.f.n) := {i | ∀ u, ‖u.1‖ = 1 → χ i u = 1} with hS
  have mem (y) : y ∈ V.inertiaInvariantsKerMonodromy ↔ ∀ i ∉ S, y i = 0 := by
    simp only [mem_inertiaInvariants_ker_monodromy₂, N, zero_mulVec, and_true]
    simp only [d, funext_iff, mulVec_diagonal, dg, zpow_zero, hS, Finset.mem_filter_univ]
    refine ⟨fun h i => not_imp_comm.1 fun ne => su.forall.2 fun u e => (mul_eq_right₀ ne).1 (h u e i) |> Units.val_eq_one.1, fun h u e i => ?_⟩
    by_cases z : y i = 0
    · simp [z]
    · simp [not_imp_comm.1 (h i) z _ e]
  let e : V.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] (S → ℂ) := .ofBijective (LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ V.inertiaInvariantsKerMonodromy.subtype)
    ⟨fun y z h => Subtype.ext (funext fun i => if m : i ∈ S then congrFun h ⟨i, m⟩ else ((mem _).1 y.2 i m).trans ((mem _).1 z.2 i m).symm),
      fun y => ⟨⟨fun i => if m : i ∈ S then y ⟨i, m⟩ else 0, (mem _).2 fun i m => dif_neg m⟩, funext fun i => dif_pos i.2⟩⟩
  have he (y i) : e y i = y.1 i := rfl
  refine Polynomial.funext fun t => ?_
  rw [h.eval_euler ((dg Φ _).2 (hϖ.trans (_root_.zpow_neg_one _).symm)), eval_prod, ← Finset.prod_coe_sort S, ← det_diagonal, ← LinearMap.det_toLin',
    ← LinearMap.det_conj _ e]
  refine congrArg _ (LinearMap.ext (e.surjective.forall.2 fun y => _root_.funext fun i => ?_))
  rw [hϖ, ← Real.rpow_neg_eq_inv_rpow, Complex.ofReal_cpow (by positivity)]
  simp [he, frob_val, d, mulVec_diagonal]
  ring

end ArtinSoluble.Z.Form
