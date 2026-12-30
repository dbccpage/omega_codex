import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Comparison
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Lift
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.HolomorphicVanishing
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscHolomorphic

noncomputable section
namespace ArtinSoluble.D.BoundaryPointRing
open Lines Filter Topology
open PadicHodge (Qp)
open P (Chars ev coord)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {C σ ι : Type} [NormedField C] [NormedAlgebra (Qp p) C]
  [Fintype σ] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ} {T : Set (Place p)} {F : L.G → ℤ_[p]}
  {J : Finset (Marked p)} {W : Finset ι} {K : ι → Finset (Marked p)}

theorem twistFunction_mem_ring (G : Big Y Z.bd) (r : 𝒯.Λ) : (fun y => twistDatum₃ Z (res G y) r) ∈ G.ring (Fin 𝒯.k) := by
  convert tw_mem (O := G.toOver) (Pi.single 𝒯.ell 1) ((ser r).map (algebraMap _ _)) using 1
  exact funext₂ fun y χ => takes_unique (takes_twistFunction Z _ r χ) (mem_takes le_rfl (takes_tw _ _ y χ)) fun n =>
    congrArg (ev · _) (MvPowerSeries.ext fun m => (res_apply G y _).symm)

theorem rep_coeff [CompleteSpace C] (A : Y.Jet) {ξ : Chars p (Fin 𝒯.k)} {f} (hf : 𝒯.IsPoint f A.x fun g => algebraMap (Qp p) _ (ξ g)) (r) :
    Rep A.x (fun x : Y.Pt => ev ((ser r).map (ptC C x)) ξ) (f r ⊗ₜ 1) := by
  have e (a) : f (algebraMap _ _ a) = A.x a := RingHom.congr_fun hf.x a
  exact ⟨_, ((ser r).coeff ·), P.Disc.mon C ξ, 1, fun _ ε h =>
    ((P.Disc.summable_wt ξ).tendsto_cofinite_zero.eventually_le_const h).mono fun m h => .inr (by simpa using h),
    by simp [P.Disc.wt_le_one], fun x => P.Disc.hasSum_ev (a := (ser r).map (ptC C x)) ⟨1, fun _ => norm_point_le_one x _⟩ ξ, fun l => by
      simpa only [e, pair_tmul, mul_one] using hasSum_jet (O := Y.O) A.r f (fun o => (e _).trans (A.x_O o)) hf.ξ l r⟩

theorem onTame_up (h : L.OnTame T F) : L.OnTame T (up F) := ⟨(adm_tame h).cont, fun a b e => congrArg zq (h.2 a b e)⟩

variable (I : Imports Z)
include I

theorem θ_bound {τ ξ} (hξ : ξ ∈ 𝒯.X τ) (hη : L.IsReal η) (hT : IsLevel L.K T) (le : 𝒯.S ∪ L.ram η ⊆ T) : ∃ M : ℝ, ∀ w : L.G → Qp p,
    L.OnTame T w → (∀ g, ‖w g‖ ≤ 1) → ∀ i, ‖Z.θ L τ T i fun g => ((𝒯.twist ξ * η) g).1 * w g‖ ≤ M := by
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  obtain ⟨r, lt, r1⟩ := exists_between ((pi_norm_lt_iff one_pos).2 (P.norm_coord_lt ξ))
  have hr (j) := (norm_le_pi_norm _ j).trans lt.le
  obtain ⟨M, h⟩ := I.hol L 𝒯 τ η hη T hT le r ((norm_nonneg _).trans_lt lt) r1
  refine ⟨M, fun w w1 w2 i => ?_⟩
  obtain ⟨a, -, a1, a2⟩ := h i w w1 w2
  rw [a2 ξ hξ hr, P.Disc.ev_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m => (norm_mul_le_of_le le_rfl ?_).trans (a1 m)
  rw [P.Disc.norm_mon, P.Disc.wt, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr
  exact hr _

theorem hasSum_val {τ ξ} (hξ : ξ ∈ 𝒯.X τ) (hη : L.IsReal η) (hT : IsLevel L.K T) (le : 𝒯.S ∪ L.ram η ⊆ T) {w : L.G → Qp p}
    (w1 : L.OnTame T w) (w2 : ∀ g, ‖w g‖ ≤ 1) {y : Y.𝕋 → Qp p} (hy : Lin p Y.O fun a => algebraMap _ C (y a)) :
    HasSum (fun i => algebraMap _ C (y (Z.e L i)) * Z.θ L τ T i fun g => ((𝒯.twist ξ * η) g).1 * w g) (Z.val L τ y (𝒯.twist ξ * η) T w) := by
  have := Z.bd.complete
  obtain ⟨M, h⟩ := θ_bound I hξ hη hT le
  have s := hy.summable (null_e L Z) (h w w1 w2)
  simp only [val_apply, Algebra.smul_def]
  rw [lsum_eq s]
  exact s.hasSum

theorem val_bound (x : Y.Pt) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) (hη : L.IsReal η) (hT : IsLevel L.K T) (le : 𝒯.S ∪ L.ram η ⊆ T) :
    ∃ M : ℝ, ∀ w : L.G → Qp p, L.OnTame T w → ∀ r, (∀ g, ‖w g‖ ≤ r) → ‖Z.val L τ x (𝒯.twist ξ * η) T w‖ ≤ M * r := by
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  obtain ⟨M, h⟩ := θ_bound I hξ hη hT le
  have one (w w1 w2) := P.Disc.norm_hasSum_le (hasSum_val I hξ hη hT le (w := w) w1 w2 (lin_pt C x)) (abs_nonneg _)
    fun i => (norm_mul_le_of_le (norm_point_le_one x _) (h w w1 w2 i)).trans (le_abs_self _)
  generalize Z.val L τ x (𝒯.twist ξ * η) T = μ at one ⊢
  refine ⟨|1 * M| * p, fun w hw r hr => ?_⟩
  rcases ((norm_nonneg _).trans (hr 1)).eq_or_lt with rfl | r0
  · simp [show w = 0 from funext fun g => norm_le_zero_iff.1 (hr g)]
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨u, u1, u2⟩ : ∃ u : Qp p, r ≤ ‖u‖ ∧ ‖u‖ ≤ p * r := by
    obtain ⟨n, a, b⟩ := exists_mem_Ioc_zpow r0 p1
    refine ⟨(p : Qp p)⁻¹ ^ (n + 1), ?_⟩
    rw [norm_zpow, norm_inv, P.Disc.norm_p, inv_inv]
    exact ⟨b, by rw [zpow_add_one₀ (by positivity)]; nlinarith⟩
  have := one (u⁻¹ • w) ⟨continuous_const.mul hw.1, fun a b e => congrArg (u⁻¹ * ·) (hw.2 a b e)⟩ fun g => by
    simpa using inv_mul_le_one_of_le₀ ((hr g).trans u1) (norm_nonneg _)
  rw [map_smul, norm_smul, norm_inv, inv_mul_le_iff₀' (r0.trans_le u1)] at this
  grw [this, u2, mul_assoc]

variable (full : 𝒯.Full)
include full

theorem rawB_res_mem_ring (G : Big Y Z.bd) (hJ : Y.Probes L J) : (fun y => boundaryCoefficientWithFactors Z 𝒯 1 𝒯.S J (res G y)) ∈ G.ring (Fin 𝒯.k) := by
  have hT := isLevel_lev 𝒯.modulus.level J
  have hF := adm_tame (onTame_dual full hJ)
  convert measure_mem (O := G.toOver) (e := fun i => algebraMap _ _ (Z.e L i)) (fun n => (Z.e_null L n).mono fun i h =>
      Ideal.le_comap_pow (algebraMap Y.𝕋 Y.𝕋W) n (Ideal.pow_right_mono (fun _ => map_nonunit _ _) n h))
    (isMeasure_meas I hT subset_lev ((adm_twist hT subset_lev L.isCyc_one 1).mul hF)) fun i m =>
      O_mono _ (Set.range_subset_iff.2 fun o => let ⟨w, e, _⟩ := G.consts o; Subring.subset_closure (.inr (Set.mem_of_eq_of_mem e.symm w.2)))
        (meas_mem I hT subset_lev hF i m) using 1
  refine funext₂ fun y χ => ?_
  simp only [res_apply, algebraMap_smul]
  rw [← boundaryMoment_eq_tsum, one_mul, boundaryCoefficientWithFactors]

theorem exists_generic_valuation_raw_le (hJ : Y.Probes L J) {s : Seq Y} (hs : s.Monomial) : ∃ s' : Seq Y, s'.Generic ∧
    (Val p C).valuation ((Z.flat 𝒯 s 1).raw 𝒯.S J) ≤ (Val p C).valuation ((Z.flat 𝒯 s' 1).raw 𝒯.S J) := by
  obtain ⟨G⟩ := I.big
  obtain ⟨s', h1, h2⟩ := exists_seq G (rawB_res_mem_ring I full G hJ) hs
  exact ⟨s', h1, cst_le (((sz_cst_mul_flat_raw I s subset_rfl full L.isCyc_one hJ).le_iff (sz_cst_mul_flat_raw I s' subset_rfl full L.isCyc_one hJ)).2 h2)⟩

theorem cst_mul_flat_raw_mem_valuationSubring (hJ : Y.Probes L J) (s) : cst Z 𝒯 1 * (Z.flat 𝒯 s 1).raw 𝒯.S J ∈ Val p C :=
  (Val p C).mem_of_valuation_le_one _ (((sz_cst_mul_flat_raw I s subset_rfl full L.isCyc_one hJ).le (sz_const p fun _ => 1) (fun _ => gauss_nonneg _)
    fun _ => (boundarySubring_gauss_spec (rawB_mem_ringA I subset_rfl full L.isCyc_one hJ _) (base_steep 𝒯 Z.bd.toRoots)).1.trans norm_one.ge).trans_eq
      (Val p C).valuation.map_one)

theorem holOn_sys_raw (hJ : Y.Probes L J) (τ x) : P.HolOn (𝒯.X τ) fun χ => (Z.sys L τ x (𝒯.twist χ * 1)).raw 𝒯.S J := by
  have := Z.bd.complete
  have hT := isLevel_lev 𝒯.modulus.level J
  have hF := onTame_dual full hJ
  have le : 𝒯.S ∪ L.ram 1 ⊆ lev L.K 𝒯.S J := (L.isCyc_one.union 𝒯).le.trans subset_lev
  refine P.Disc.holOn_congr (P.Disc.holOn_tsum (c := fun i => algebraMap _ C (x (Z.e L i)))
    (y := fun i χ => Z.θ L τ (lev L.K 𝒯.S J) i fun g => ((𝒯.twist χ * 1 : L.G →* (Qp p)ˣ) g).1 * up (dualFn L.K 𝒯.S J) g)
    (fun _ => norm_point_le_one x _) ((lin_pt C x).tendsto (null_e L Z)) fun r r0 r1 => ?_)
    fun χ hχ => (hasSum_val I hχ L.isReal_one hT le (onTame_up hF) (adm_tame hF).le (lin_pt C x)).tsum_eq.symm
  exact (I.hol L 𝒯 τ 1 L.isReal_one _ hT le r r0 r1).imp fun M h i => (h i _ (onTame_up hF) (adm_tame hF).le).imp fun _ h => h.2

theorem rep_sys_raw_jet_raw (hJ : Y.Probes L J) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) (A : Y.Jet) :
    Rep A.x (fun x => (Z.sys L τ x (𝒯.twist ξ * 1)).raw 𝒯.S J) ((Z.jet L τ A (𝒯.twist ξ * 1)).raw 𝒯.S J) := by
  have hT := isLevel_lev 𝒯.modulus.level J
  have hF := onTame_dual full hJ
  have le : 𝒯.S ∪ L.ram 1 ⊆ lev L.K 𝒯.S J := (L.isCyc_one.union 𝒯).le.trans subset_lev
  obtain ⟨M, h⟩ := θ_bound I hξ L.isReal_one hT le
  have H (y) := hasSum_val I hξ L.isReal_one hT le (onTame_up hF) (adm_tame hF).le (y := y)
  refine ⟨ℕ, Z.e L, _, M, fun n _ _ => (null_e L Z n).mono fun _ => .inl, h _ (onTame_up hF) (adm_tame hF).le,
    fun x => H _ (lin_pt C x), fun l => ?_⟩
  simp only [Sys.raw, Zeta.jet, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, TensorProduct.mk_apply, pair_tmul]
  generalize Module.finBasis (Qp p) A.A = b
  refine (hasSum_sum fun k _ => (H (fun a => b.repr (A.x a) k)
    (lin_jet A.r A.x A.x_O (Algebra.linearMap _ C ∘ₗ b.coord k))).mul_left (l (b k))).congr_fun fun i => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, ← Algebra.commutes]
  simp only [← Algebra.smul_def, ← map_smul, ← map_sum, b.sum_repr]

theorem Φτ_eq_zero (hS : 𝒯.Spans) (hK : ∀ i ∈ W, Y.Probes L (K i)) {b}
    (h : ∀ m : ℕ, ∃ (s : Seq Y) (f : _), s.Generic ∧ Z.IsBd 𝒯 s f ∧ (Val p C).valuation (Φ Z 𝒯 𝒯.S W K b s f) ≤ (Val p C).valuation (p ^ m))
    {τ ξ} (hξ : ξ ∈ 𝒯.X τ) {x} (hx : x ∈ finPts Y) : Φτ Z 𝒯 𝒯.S W K b τ x ξ = 0 := by
  have := Z.bd.complete
  obtain ⟨G⟩ := I.big
  have z : ΦB Z 𝒯 𝒯.S W K b x = 0 := by
    refine eq_zero_of_small G ?_ (fun ε hε => ?_) hx
    · have := sum_mem (t := W) fun i hi => mul_mem (twistFunction_mem_ring G (b i)) (pow_mem (rawB_res_mem_ring I full G (hK i hi)) 2)
      rwa [Finset.sum_fn] at this
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (norm_p_lt' p C)
    obtain ⟨s, f, hs, hf, h⟩ := h m
    rw [← map_natCast Lim.mk, ← map_pow] at h
    exact ⟨s, hs, (((sz_Φ I s subset_rfl full hK b hf).le_iff (sz_const p fun _ => (p : C) ^ m)).1 h 2 one_lt_two).mono fun j h => by
      rw [norm_pow] at h; linarith⟩
  refine hS.hol_zero I.P92 ?_ (fun χ hχ => ?_) ξ hξ
  · have := (P.Disc.hol C (𝒯.X τ)).sum_mem (t := W) fun i hi => Subalgebra.mul_mem _
      (P.Disc.holOn_ev (a := (ser (b i)).map (ptC C x)) ⟨1, fun _ => norm_point_le_one x _⟩) (Subalgebra.pow_mem _ (holOn_sys_raw I full (hK i hi) τ x) 2)
    rwa [Finset.sum_fn] at this
  obtain ⟨n, hn⟩ := (takes_ΦB I subset_rfl full hK b x hχ).2.exists
  rw [z, Pi.zero_apply, ← map_zero (algebraMap C _), Z.bd.ι_algebraMap] at hn
  exact ⟨𝒯.θ Z.bd.toRoots n, P.Roots.isOfFinOrder_θ _ _ _, (mul_eq_zero.1 hn.symm).resolve_left
    (pow_ne_zero _ (norm_pos_iff.1 (by rw [norm_fac L.isReal_one]; exact Units.norm_pos _)))⟩

theorem eq_zero_of_Φ (hS : 𝒯.Spans) (hK : ∀ i ∈ W, Y.Probes L (K i)) {b}
    (h : ∀ m : ℕ, ∃ (s : Seq Y) (f : _), s.Generic ∧ Z.IsBd 𝒯 s f ∧ (Val p C).valuation (Φ Z 𝒯 𝒯.S W K b s f) ≤ (Val p C).valuation (p ^ m))
    (A : Y.Jet) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) {f} (hf : 𝒯.IsPoint f A.x fun g => algebraMap (Qp p) _ (ξ g)) :
    ∑ i ∈ W, f (b i) • (Z.jet L τ A (𝒯.twist ξ)).raw 𝒯.S (K i) ^ 2 = 0 := by
  have := Z.bd.complete
  obtain ⟨G⟩ := I.big
  have l := lin_jet (C := C) A.r A.x A.x_O
  have r (i hi) := rep_sys_raw_jet_raw I full (hK i hi) hξ A
  have := ((Rep.sum (s := W) fun i hi => (rep_coeff A hf (b i)).mul l ((r i hi).mul l (r i hi))).eq_zero l (isDense_finPts G) fun x hx => by
    simpa only [Finset.sum_apply, Pi.mul_apply, Φτ, sq] using Φτ_eq_zero I full hS hK h hξ hx).2
  simp only [mul_one, sq, Algebra.smul_def] at this ⊢
  exact this

theorem generic_odd {s : Seq Y} (hs : s.Generic) (hJ : Y.Probes L J) (ho : Odd J.card) : (Z.flat 𝒯 s 1).raw 𝒯.S J = 0 := by
  obtain ⟨f, hf⟩ := Z.exists_bd 𝒯 s
  let _ := f.toAlgebra
  obtain ⟨n, Q, rfl⟩ : ∃ (n : ℕ) (Q : Fin n ↪ Marked p), Finset.univ.map Q = J :=
    ⟨_, J.equivFin.symm.toEmbedding.trans (.subtype _), by rw [← Finset.map_map]; simp [Finset.attach_map_val]⟩
  choose ℓ hℓ using fun i => ((Z.isTwist 𝒯 L.isReal_one).line s.extends (𝒯.testPrime_mem_lines (hJ.1 (Q i) (by simp)))).2.1
  obtain ⟨e, d, hd, _, _, R, t, h⟩ := I.GaloisNumberTheorem L 𝒯 s 1 full hs one_pos (fun g hg => by
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [D.eps_K g hg.1]) hf _ Q hJ ℓ hℓ
  have := (h .univ).2.2.symm
  rw [t.sysF _ (by simpa using ho), zero_pow two_ne_zero, (IsUnit.prod_univ_iff.2 fun i => (e i).isUnit).smul_eq_zero] at this
  simp [hd, this]

theorem kuriharaNumber_eq_zero_of_odd (hS : 𝒯.Spans) (hJ : Y.Probes L J) (ho : Odd J.card) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) :
    (∀ x, (Z.sys L τ x (𝒯.twist ξ)).raw 𝒯.S J = 0) ∧ ∀ A, (Z.jet L τ A (𝒯.twist ξ)).raw 𝒯.S J = 0 := by
  obtain ⟨G⟩ := I.big
  obtain ⟨s, hs, -⟩ := exists_generic_valuation_raw_le I full hJ (Seq.exists_monomial Y).choose_spec
  obtain ⟨f, hf⟩ := Z.exists_bd 𝒯 s
  have H (A : Y.Jet) := (rep_sys_raw_jet_raw I full hJ hξ A).eq_zero (lin_jet A.r A.x A.x_O) (isDense_finPts G) fun x hx => by
    simpa [Φτ] using Φτ_eq_zero I full hS (W := {()}) (K := fun _ => J) (b := 1) (fun _ _ => hJ)
      (fun m => ⟨s, f, hs, hf, by simp [Φ, generic_odd I full hs hJ ho]⟩) hξ hx
  rw [mul_one] at H
  exact ⟨congr_fun (H ⟨Qp p, .id _ _, Y.x₀.toRingHom, Y.x₀.commutes, fun _ => rfl⟩).1, fun A => (H A).2⟩

end ArtinSoluble.D.BoundaryPointRing
