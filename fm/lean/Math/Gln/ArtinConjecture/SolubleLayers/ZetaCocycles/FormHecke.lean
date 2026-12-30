import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
noncomputable section
namespace ArtinSoluble.Z.Form
open Polynomial Filter FC
open AutomorphicRepresentationsGL (Hecke)
variable {K : IntermediateField ℚ Qb} [NumberField K]

namespace FC
def unit (η : Hecke K) (r : ℝ) : Hecke K := η.mul (.abs K (-r))
theorem unit_val (η : Hecke K) (r : ℝ) (z) : ((unit η r).χ z : ℂ) = η.χ z * (AutomorphicRepresentationsGL.abI z : ℂ) ^ (-r : ℂ) := rfl
theorem unit_loc (η : Hecke K) (r : ℝ) (w z) : ((unit η r).loc w z : ℂ) = η.loc w z * (‖z.val‖ : ℂ) ^ (-r : ℂ) := by
  rw [Hecke.loc_apply, Hecke.loc_apply, unit_val, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
theorem unit_unit (η : Hecke K) (r : ℝ) : unit (unit η (-r)) r = η := Hecke.ext' fun z => by
  rw [unit_val, unit_val, mul_assoc, ← Complex.cpow_add _ _ (by simpa using (AutomorphicRepresentationsGL.ideleNorm_pos₂ z).ne')]; simp
theorem unitary_iff (η : Hecke K) (r : ℝ) : (unit η r).cusp.Unitary ↔ ∀ z, ‖(η.χ z : ℂ)‖ = AutomorphicRepresentationsGL.abI z ^ r := by
  rw [Hecke.unitary_iff]
  refine forall_congr' fun z => ?_
  have := AutomorphicRepresentationsGL.ideleNorm_pos₂ z
  rw [unit_val, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos this, Complex.neg_re, Complex.ofReal_re,
    Real.rpow_neg this.le, mul_inv_eq_one₀ (by positivity)]
theorem alg_iff {η : Hecke K} {k : (K →+* ℂ) → ℤ} : LocalCoefficients.Alg η (-k) ↔ ∀ σ, η.cusp.inf σ = {(k σ : ℂ)} :=
  ⟨fun h σ => by simpa [AutomorphicRepresentationsGL.rhoB] using (LocalCoefficients.Lift.wt_of h σ).2,
    fun h => LocalCoefficients.alg_of_wt (a := fun σ _ => -k σ) fun σ => ⟨antitone_const, by simpa [AutomorphicRepresentationsGL.rhoB] using h σ⟩⟩
theorem one_inf (σ) : (Hecke.one K).cusp.inf σ = {0} := by
  simpa using (alg_iff (η := .one K) (k := 0)).1 (fun _ _ _ => by simp [Hecke.one]) σ
open AutomorphicRepresentationsGL in
theorem exists_shift (η : Hecke K) (σ) : ∃ z, η.cusp.inf σ = {z} ∧
    ∀ n (P : Cusp K (Fin n)), (P.tw η).inf σ = (P.inf σ).map (· + z) := by
  suffices ∃ z, ∀ n (P : Cusp K (Fin n)), (P.tw η).inf σ = (P.inf σ).map (· + z) from
    this.imp fun z h => ⟨by rw [← η.one_cusp_twist, h, one_inf]; simp, h⟩
  by_cases h : (NumberField.InfinitePlace.mk σ).IsReal
  · obtain ⟨e, t, x, he⟩ := char_real _ (η.re_cont ⟨_, h⟩)
    refine ⟨x + t * .I, fun n P => ?_⟩
    rw [Cusp.inf, Cusp.inf, dif_pos h, dif_pos h,
      ((LocalCoefficients.locInf K n P).1 _).2.2.2.1 η e t x (fun y => by rw [hecke_det_realInclusion, he])]
    refine (congrArg pz (GaloisRepresentationBasics.restrict_tensor_param ..)).trans ?_
    simp only [pz, Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ => by simp; ring
  obtain ⟨k, u, -, he⟩ := η.exists_complexParam_cusp LocalCoefficients.locInf ⟨_, NumberField.InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  simp only [Cusp.inf, dif_neg h, fun n P => ((LocalCoefficients.locInf K n P).2 _).2.2.1 η k u
    (fun y => (congrArg Units.val (hecke_det_complexInclusion η _ y)).trans (he y)), pz, antiholomorphicExponents]
  split_ifs
  · exact ⟨u + k / 2, fun n P => by simp only [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ => by simp; ring⟩
  · exact ⟨u - k / 2, fun n P => by simp only [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ => by simp; ring⟩
theorem card_inf (η : Hecke K) (σ) : (η.cusp.inf σ).card = 1 := by
  obtain ⟨z, h, -⟩ := exists_shift η σ
  simp [h]
theorem inf_tw {n} (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) {η : Hecke K} {σ z} (e : η.cusp.inf σ = {z}) :
    (P.tw η).inf σ = (P.inf σ).map (· + z) := by
  obtain ⟨y, h, k⟩ := exists_shift η σ
  rw [k, Multiset.singleton_inj.1 (h.symm.trans e)]
theorem unit_inf (η : Hecke K) (r : ℝ) (σ) : (unit η r).cusp.inf σ = (η.cusp.inf σ).map (· - (r : ℂ)) := by
  have W := fun P => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) K 1 P).1 σ
  rw [show (unit η r).cusp = η.cusp.twAbs (-r) by rw [AutomorphicRepresentationsGL.Cusp.twAbs_eq, Hecke.cusp_tw]; rfl, (W _).1, (W _).1, (W _).2.2.2.2.1]
  simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun _ _ => by ring
theorem loc_congr {η : Hecke K} {w} (u : η.Unr w) {a b : (AdelicSymplecticBasics.Fv K w)ˣ} (h : ‖a.val‖ = ‖b.val‖) :
    η.loc w a = η.loc w b := by
  rw [← div_eq_one, ← _root_.map_div]; exact u _ (by simp [h])
theorem unit_frob {η : Hecke K} {w} (u : η.Unr w) (r : ℝ) {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {Φ : (LocalCorrespondence.lf w).W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) {ϖ : (LocalCorrespondence.lf w).Kˣ} (hϖ : ‖ϖ.val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹) :
    ((LocalCorrespondence.lf w).q : ℂ) ^ (-r : ℂ) * (unit η r).loc w (a (LocalCorrespondence.lf w) Φ) = η.loc w ϖ := by
  have := (ha _).2.1 Φ
  rw [hΦ, zpow_neg_one] at this
  rw [unit_loc, loc_congr u (this.trans hϖ.symm), this, mul_left_comm, ← Complex.ofReal_natCast,
    ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  simp [mul_inv_cancel₀ (q_ne _)]
theorem scalar_one {n} (h : n = 1) (A : LocalCorrespondence.Mat n) : A = A.det • 1 := by subst h; ext i j; simp [Fin.fin_one_eq_zero]
theorem nil_one {n} (h : n = 1) {A : LocalCorrespondence.Mat n} : IsNilpotent A → A = 0 := by
  subst h
  rintro ⟨m, hm⟩
  rw [scalar_one rfl A, IsNilpotent.eq_zero (x := A.det) ⟨m, by rw [← Matrix.det_pow, hm]; simp⟩, zero_smul]
theorem act_one {n} (h : n = 1) (η : Hecke K) (w z y) :
    ((h ▸ η.cusp : AutomorphicRepresentationsGL.Cusp K (Fin n)).loc w).π (RamanujanSelberg.blockScalarDiagonal n z) y = (η.loc w z : ℂ) • y := by
  subst h; exact (LocalCoefficients.Lift.loc_act η w _ _).trans (by rw [RamanujanSelberg.CuspFormWellDefinedness.det_blockScalarDiagonal_rankOne])
end FC

structure IsHecke (π : Form) (η : Hecke π.K) (k : (π.K →+* ℂ) → ℤ) : Prop where
  rank : π.f.n = 1
  norm : ∀ z, ‖(η.χ z : ℂ)‖ = AutomorphicRepresentationsGL.abI z ^ π.x
  weights : ∀ σ, π.weights σ = {k σ}
  alg : LocalCoefficients.Alg η (-k)
  cusp : π.IsCusp (rank ▸ (unit η π.x).cusp)

theorem exists_isHecke (π : Form) (h : π.N = 1) : ∃ η k, π.IsHecke η k := by
  obtain ⟨P, hP⟩ := π.exists_isCusp
  have hi := hP.inf
  obtain ⟨K, ⟨n, _, φ, _⟩, x, _, _, wts, _⟩ := π
  obtain rfl : n = 1 := h
  obtain ⟨η, rfl⟩ : ∃ η : Hecke K, P = (unit η x).cusp := by
    obtain ⟨η, e⟩ := AutomorphicRepresentationsGL.exists_hecke P
    exact ⟨unit η (-x), by rwa [unit_unit]⟩
  have : ∀ σ, ∃ k, wts σ = {k} := fun σ => Finset.card_eq_one.1 (by
    simpa using (congrArg Multiset.card (hi σ)).symm.trans (card_inf _ σ))
  choose k hk using this
  refine ⟨η, k, rfl, (unitary_iff _ _).1 hP.unitary, hk, alg_iff.2 fun σ => ?_, hP⟩
  refine Multiset.map_injective (sub_left_injective (b := (x : ℂ))) ?_
  rw [← unit_inf]; simpa [hk] using hi σ

@[reducible] def ofHecke {η : Hecke K} {k : (K →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η (-k)) : Form :=
  ofCusp _ ((unitary_iff η _).2 ((AutomorphicRepresentationsGL.heckeAbs K).2 η).1.choose_spec) odd_one ((AutomorphicRepresentationsGL.heckeAbs K).2 η).1.choose
    (fun σ => {k σ}) fun σ => by simp [unit_inf, alg_iff.1 h]

theorem isHecke_ofHecke {η : Hecke K} {k : (K →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η (-k)) : (ofHecke h).IsHecke η k :=
  ⟨rfl, ((AutomorphicRepresentationsGL.heckeAbs K).2 η).1.choose_spec, fun _ => rfl, h, isCusp_ofCusp ..⟩

namespace IsHecke
variable {π : Form} {η : Hecke π.K} {k : (π.K →+* ℂ) → ℤ} (h : π.IsHecke η k) {w : RamanujanSelberg.Pl π.K} {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n}
include h

theorem par {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (hV : π.IsPar w V) :
    V.N = 0 ∧ ∀ u, V.ρ u = ((unit η π.x).loc w (a (LocalCorrespondence.lf w) u) : ℂ) • 1 := by
  obtain ⟨a', ε, r, L⟩ := llc.2.2.1
  obtain rfl := llc.2.2.2.1 a a' ha L.1
  obtain ⟨σ, ⟨e, he⟩, hσ⟩ := h.cusp.par L w
  obtain ⟨X, -, hX⟩ := (hσ V).1 hV
  refine ⟨nil_one h.rank V.nil, fun u => (scalar_one h.rank _).trans (congrArg (· • _) ?_)⟩
  refine Eq.trans ?_ (L.2.2.cc _ _ σ ((unit η π.x).loc w) (fun z y => e.injective ?_) u)
  · rw [← Matrix.det_units_conj X ((r _ _ σ).ρ u), ← hX, Units.mul_inv_cancel_right]
  exact (he _ _).trans ((act_one h.rank _ w z _).trans (e.map_smul _ _).symm)

theorem inv_eq (hV : π.IsPar w V) : (η.Unr w → V.inv = ⊤) ∧ (¬ η.Unr w → V.inv = ⊥) := by
  obtain ⟨a, ε, r, ha, -⟩ := llc.2.2.1
  have e := (h.par ha hV).2
  obtain ⟨su, nm, -⟩ := ha (LocalCorrespondence.lf w)
  refine ⟨fun U => eq_top_iff.2 fun y _ => mem_inv.2 fun u hu => ?_, fun U => eq_bot_iff.2 fun y hy => ?_⟩
  · have := nm u
    rw [hu, zpow_zero] at this
    rw [e, unit_loc, U _ this, this]; simp
  by_contra y0
  refine U fun z hz => ?_
  obtain ⟨u, rfl⟩ := su z
  have := mem_inv.1 hy u ((zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast (one_lt_q _).ne')).1
    ((nm u).symm.trans hz))
  rw [e, unit_loc, hz] at this
  exact Units.ext (smul_left_injective ℂ (y0 : y ≠ 0) (by simpa [Matrix.smul_mulVec] using this))

theorem unr_iff (v : QPlace) : π.Unr v ↔ η.Unr (π.pl v) := by
  obtain ⟨a, ε, r, ha, -⟩ := llc.2.2.1
  have : Nonempty (Fin π.f.n) := ⟨⟨0, π.f.pos⟩⟩
  refine ⟨fun ⟨V, hV, u⟩ => by_contra fun n => top_ne_bot (u.2.symm.trans ((h.inv_eq hV).2 n)), fun u => ?_⟩
  obtain ⟨V, hV⟩ := π.exists_isPar (π.pl v)
  exact ⟨V, hV, (h.par ha hV).1, (h.inv_eq hV).1 u⟩

theorem euler_ram (u : ¬ η.Unr w) : π.euler w = 1 := Polynomial.funext fun t => by
  obtain ⟨V, hV⟩ := π.exists_isPar w
  obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf w)
  have : Subsingleton V.inertiaInvariantsKerMonodromy := by rw [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, (h.inv_eq hV).2 u, bot_inf_eq]; infer_instance
  rw [hV.eval_euler hΦ, LinearMap.det_eq_one_of_subsingleton, eval_one]

theorem euler_unr (u : η.Unr w) {ϖ : (LocalCorrespondence.lf w).Kˣ} (hϖ : ‖ϖ.val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹) :
    π.euler w = 1 - C (η.loc w ϖ : ℂ) * X := Polynomial.funext fun t => by
  obtain ⟨V, hV⟩ := π.exists_isPar w
  obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf w)
  obtain ⟨a, ε, r, ha, -⟩ := llc.2.2.1
  obtain ⟨N, e⟩ := h.par ha hV
  have d : Module.finrank ℂ V.inertiaInvariantsKerMonodromy = 1 := by
    rw [show V.inertiaInvariantsKerMonodromy = ⊤ by simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, (h.inv_eq hV).1 u, N]]; simp [h.rank]
  have f : frob V Φ = ((unit η π.x).loc w (a _ Φ) : ℂ) • 1 := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    simp [frob_val, e, Matrix.smul_mulVec]
  have s : ∀ c : ℂ, (1 - c • 1 : Module.End ℂ V.inertiaInvariantsKerMonodromy) = (1 - c) • 1 := fun c => by module
  rw [hV.eval_euler hΦ, f, smul_smul, s, LinearMap.det_smul, d, mul_assoc, unit_frob u _ ha hΦ hϖ]
  simp [mul_comm t]

end IsHecke

theorem exists_tw (π : Form) {η : Hecke π.K} {k : (π.K →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η (-k)) :
    ∃ π' : Form, π'.K = π.K ∧ π'.N = π.N ∧
      (∀ g : GQ, π'.wt g = (π.wt g).image (· + k (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π.K Qb))))) ∧
      ∀ v, η.Unr (π.pl v) → ∀ ϖ : (LocalCorrespondence.lf (π.pl v)).Kˣ, ‖ϖ.val‖ = ((LocalCorrespondence.lf (π.pl v)).q : ℝ)⁻¹ →
        π'.euler (π'.pl v) = (π.euler (π.pl v)).comp (C (η.loc _ ϖ : ℂ) * X) := by
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨y, hy⟩ := ((AutomorphicRepresentationsGL.heckeAbs π.K).2 η).1
  let π' := ofCusp (P.tw (unit η y)) (hP.unitary.tw ((unitary_iff _ _).2 hy)) π.odd (π.x + y)
    (fun σ => (π.weights σ).image (· + k σ)) fun σ => by
      rw [inf_tw P (z := k σ - y) (by simp [unit_inf, alg_iff.1 h]), hP.inf,
        Finset.image_val_of_injOn (add_left_injective _).injOn, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun _ _ => by simp; ring
  have hP' : π'.IsCusp (P.tw (unit η y)) := isCusp_ofCusp ..
  refine ⟨π', rfl, rfl, fun _ => rfl, fun v u ϖ hϖ => Polynomial.funext fun t => ?_⟩
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf (π.pl v))
  obtain ⟨σ, ⟨e, he⟩, hσ⟩ := hP.par L (π.pl v)
  obtain ⟨τ, i, hτ⟩ := hP'.par L (π.pl v)
  obtain ⟨f, hf⟩ := RegularReciprocity.WeilDeligneComparison₂.repIso_trans ((LocalCoefficients.locF_holds _ _ _ (π.pl v)).2.2.1 _ ((LocalCoefficients.locF_holds _ _ P _).2.2.2.1 (unit η y)))
    (RegularReciprocity.WeilDeligneComparison₂.repIso_symm i)
  obtain ⟨X, hN, hX⟩ := L.2.2.tw _ _ σ τ ((unit η y).loc _) (Hecke.loc_cont _ _) ⟨e.trans f, fun g b =>
    (hf g (e b)).symm.trans ((f.map_smul _ _).trans (congrArg (_ • f ·) (he g b).symm))⟩
  refine (((hτ _).2 (iso_refl _)).eval_euler hΦ t).trans ((det_tw X hN hX (fun z hz => ?_) rfl _).trans ?_)
  · have := (L.1 _).2.1 z
    rw [hz, zpow_zero] at this
    rw [unit_loc, u _ this, this]; simp
  rw [eval_comp, ((hσ _).2 (iso_refl _)).eval_euler hΦ, eval_mul, eval_C, eval_X, ← unit_frob u y L.1 hΦ hϖ]
  congr 3
  change t * ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-((π.x + y : ℝ) : ℂ)) * _ = _
  rw [Complex.ofReal_add, neg_add, Complex.cpow_add _ _ (q_ne _)]; ring

end ArtinSoluble.Z.Form
