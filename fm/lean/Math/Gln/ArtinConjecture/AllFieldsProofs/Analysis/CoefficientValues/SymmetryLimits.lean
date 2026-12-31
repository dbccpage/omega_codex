import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.SymmetryUniversalSite
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymAux
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K] {P : Par N}

def coeffAt (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) : Iwasawa Λ G →ₗ[Λ] Λ where
  toFun z := (Iwasawa.proj U z).coeff q
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def cut (U : OpenSubgroup G) : Iwasawa Λ G →ₗ[Λ] Iwasawa Λ G :=
  letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  ∑ q : G ⧸ U.toSubgroup, (coeffAt U q).smulRight (Iwasawa.of Λ q.out)

theorem ev_cut (hι : IsPoint ι) (U : OpenSubgroup G) [ft : Fintype (G ⧸ U.toSubgroup)] (z : Iwasawa Λ G) (χ : Chars G C) :
    ev ι (cut U z) χ = ∑ q : G ⧸ U.toSubgroup, (χ q.out : C) • ι (coeffAt U q z) := by
  show hι.evHom χ (cut U z) = _
  rw [cut, LinearMap.sum_apply, map_sum]
  obtain rfl : ft = Fintype.ofFinite _ := Subsingleton.elim _ _
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.smulRight_apply, Algebra.smul_def, map_mul, hι.evHom_apply, hι.evHom_apply, ev_algebraMap, ev_of, Algebra.smul_def, mul_comm]

theorem cut_tendsto (hι : IsPoint ι) (z : Iwasawa Λ G) (χ : Chars G C) : Tendsto (fun U => ev ι (cut U z) χ) atBot (𝓝 (ev ι z χ)) := by
  rw [ev_eq_integ]
  refine (Integ.tendsto_riemannSum_integral hι.bdd.choose_spec (Chars.continuous_val χ) z).congr fun U => ?_
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [ev_cut hι, Integ.riemannSum₃, Integ.S_mapDomain]
  simp only [Integ.S, coeffAt]
  exact Finsupp.sum_fintype _ (fun (g : G ⧸ U.toSubgroup) a => (χ g.out : C) • ι a) fun _ => by simp

omit [PComplete p Λ] in
theorem isCoef_map [Algebra (NormalClosureIntegers K)[X] Λ] {R R' : Type} [CommRing R] [Algebra Λ R] [Algebra (NormalClosureIntegers K)[X] R] [IsScalarTower (NormalClosureIntegers K)[X] Λ R]
    [CommRing R'] [Algebra Λ R'] [Algebra (NormalClosureIntegers K)[X] R'] [IsScalarTower (NormalClosureIntegers K)[X] Λ R'] (L : R →ₗ[Λ] R') {φ : GL (Fin N) K → R}
    (h : P.IsCoef φ) : P.IsCoef fun x => L (φ x) := fun d e H => by
  obtain ⟨r, hr⟩ := h d e H
  refine ⟨L r, ?_⟩
  rw [← Nat.cast_pow, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow, ← hr, map_finsuppSum]
  exact Finsupp.sum_congr fun x _ => (LinearMap.map_smul_of_tower L _ _).symm

section tt
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [CompleteSpace V]

theorem tt_sum {h : ℕ} {J : Type} [Fintype J] {f : J → GL (Fin N) K → V} {g : GL (Fin N) K → V} {c : J → ℝ} {c' : ℝ} (L : J → V →L[ℂ_[p]] V)
    (hf : ∀ j, Under (doms N K s h) (c j) (f j)) (hg : Under (doms N K s h) c' g) (e : ∀ x, g x = ∑ j, L j (f j x)) (α : Pole p (F.Idx N)) :
    tt F s g α = ∑ j, L j (tt F s (f j) α) := by
  refine tendsto_nhds_unique (tt_lim F hg α) ((tendsto_finsetSum _ fun j _ => ((L j).continuous.tendsto _).comp (tt_lim F (hf j) α)).congr fun n => ?_)
  simp only [Function.comp, e, Finsupp.sum, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_comm

end tt

section coef
variable [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ]

theorem dominated_twisted_coefficient (hι : IsPointWithWeightVariable K ι) (x : Vec.Pt K) (alg : IsAlg x.χ)
    (big : ∀ σ ∈ cmType K P.s, P.big ≤ integerWeights x.χ σ) (χ : Chars G C) : ∃ h c, ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ →
      Under (doms N K P.s h) c fun g => (x.χ (Matrix.GeneralLinearGroup.det g) : ℂ_[p])⁻¹ • ev ι (φ g) χ := by
  obtain ⟨h, c, H⟩ := Par.coef_dom (p := p) K P (R := Iwasawa Λ G) (hι.point.evHom χ) ⟨_, fun a => norm_ev_le hι.point.bdd.choose_spec a χ⟩
    (fun a => by rw [hι.point.evHom_apply, Iwasawa.algebraMap_apply, ev_algebraMap, hι.ok]) big
  let ρ : GL (Fin N) K → ℂ_[p] := fun g => (sm x.χ (Matrix.GeneralLinearGroup.det g) : ℂ_[p])⁻¹
  have sm' : IsLocallyConstant ρ :=
    (alg.smooth.comp fun u : ℂ_[p]ˣ => (u : ℂ_[p])⁻¹).comp_continuous (by fun_prop)
  have cc := LocalModelProperties.isCc_extendByZeroFromUnits (Vec.GroupRingFactorisation.cc_ind sm')
  obtain ⟨B, hB⟩ := cc.2.exists_bound_of_continuous cc.1.continuous
  obtain ⟨h', k, le⟩ := ((under_cc (s := P.s) cc hB).and (eventually_ge_atTop h)).exists
  refine ⟨h', _, fun φ hφ => BoundedFunctionSets.of_eq (BoundedFunctionSets.under_doms_smul k ((H φ hφ).under_doms_mono le)) fun g => ?_⟩
  simp only [LocalModelProperties.extendByZeroFromUnits_val, hι.point.evHom_apply]
  by_cases m : g ∈ Vec.cpt K N
  · rw [Set.indicator_of_mem m, smul_smul]
    congr 1
    simp only [ρ, sm, ← mul_inv]
    rw [← Units.val_mul]
    simp
  · rw [Function.notMem_support.1 fun n => m (coef_support hφ n)]
    simp [show ev ι (0 : Iwasawa Λ G) χ = 0 from (hι.point.evHom χ).map_zero]

theorem twistedCoefficient_cut (hι : IsPointWithWeightVariable K ι)
    {x : Vec.Pt K} (alg : IsAlg x.χ) (big : ∀ σ ∈ cmType K P.s, P.big ≤ integerWeights x.χ σ) (χ : Chars G C)
    {φ : GL (Fin N) K → Iwasawa Λ G} (hφ : P.IsCoef φ) (α : Pole p (F.Idx N)) :
    Tendsto (fun U : OpenSubgroup G => letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
      ∑ q : G ⧸ U.toSubgroup, (χ q.out : C) • tn F P.s (fun g => ι (coeffAt U q (φ g))) x α) atBot
      (𝓝 (tn F P.s (fun g => ev ι (φ g) χ) x α)) := by
  obtain ⟨h, c, H⟩ := dominated_twisted_coefficient hι x alg big χ
  refine (((tt_tendsto F (l := atBot) (φ := fun U g => (x.χ (Matrix.GeneralLinearGroup.det g) : ℂ_[p])⁻¹ • ev ι (cut U (φ g)) χ)
    (.of_forall fun U => H _ (isCoef_map (cut U) hφ)) fun g => (cut_tendsto hι.point (φ g) χ).const_smul _).tendsto_at
      (scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) α)).congr fun U => ?_)
  letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  refine tt_sum (c := fun _ => c) (f := fun (q : G ⧸ U.toSubgroup) g => (x.χ (Matrix.GeneralLinearGroup.det g) : ℂ_[p])⁻¹ • ι (coeffAt U q (φ g))) (fun q : G ⧸ U.toSubgroup => ContinuousLinearMap.mul ℂ_[p] A (algebraMap C A (χ q.out : C))) (fun q => ?_) (H _ (isCoef_map (cut U) hφ)) (fun g => ?_) _ |>.trans ?_
  · exact BoundedFunctionSets.of_eq (H _ (isCoef_map ((Algebra.linearMap Λ (Iwasawa Λ G)).comp (coeffAt U q)) hφ)) fun g => congrArg _ (ev_algebraMap ι _ χ)
  · simp only [ev_cut hι.point, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [ContinuousLinearMap.mul_apply', mul_smul_comm, ← Algebra.smul_def, smul_comm]
  · exact Finset.sum_congr rfl fun q _ => by rw [ContinuousLinearMap.mul_apply', Algebra.smul_def]; rfl

end coef

theorem mu₂_prod {f g : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (hg : IsCont (E.𝕀 Λ) g) (α β : Pole p (F.Idx N)) :
    mu₂ F S s (fun k => f k.1 * g k.2) α β = mu F (!s) S Λ g β * mu F s S Λ f α := by
  have e (k) : mu F (!s) S Λ (fun k' => f k * g k') β = (mu F (!s) S Λ g β • f) k := by
    rw [show (fun k' => f k * g k') = f k • g from rfl, mu_smul hg]
    simp [mul_comm]
  simp only [mu₂, e]
  rw [show (fun k => (mu F (!s) S Λ g β • f) k) = mu F (!s) S Λ g β • f from rfl, mu_smul hf]
  rfl

variable (E) in
theorem val_near (hι : IsPoint ι) {χ : Chars G C} {r : ℕ} (hc : E.Conv ι r χ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ e (x y : E.𝔸 Λ), x.Over r r → y.Over r r → (p : E.𝔸 Λ) ^ e ∣ x - y →
      ‖E.val ι x χ - E.val ι y χ‖ ≤ ε e := by
  have hc : Bdry.Conv (E.I Λ) (E.T Λ) r (fun a => ev ι a χ) (E.t χ) := hc
  obtain ⟨M, q, q0, q1, H⟩ := hc.norm_tsum
  refine ⟨fun e => M * (‖E.t χ‖ ^ r)⁻¹ * q ^ e, by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul (M * (‖E.t χ‖ ^ r)⁻¹), fun e x y hx hy d => ?_⟩
  obtain ⟨b, hb⟩ := hx.sub hy
  rw [show E.val ι x χ - E.val ι y χ = _ from (hc.val_sub hx hy).symm]
  rw [← (hc.hasSum hb).tsum_eq]
  exact H r e _ b hb (Ideal.mem_of_dvd _ d (Ideal.pow_mem_pow Overconvergence.p_mem e))

variable [IsAddTorsionFree Λ]

theorem val_expand (hι : IsPoint ι) {χ : Chars G C} {r h a : ℕ} (hc : E.Conv ι r χ)
    (hr : ∀ Ω : GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G, IsHolder F h a Ω → ∀ α β, (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ Ω) α β).Over r r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ (e : ℕ) (J : Finset ℕ) (Ω : GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G)
      (g : ℕ → GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G) (z : ℕ → Iwasawa Λ G), IsHolder F h a Ω → (∀ i, IsHolder F h a (g i)) →
      (∀ x, (p : Iwasawa Λ G) ^ e ∣ Ω x - ∑ i ∈ J, g i x * z i) → ∀ α β,
      ‖E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ Ω) α β) χ -
        ∑ i ∈ J, E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ g i) α β) χ * ev ι (z i) χ‖ ≤ ε e := by
  obtain ⟨ε, e0, k⟩ := val_near E hι hc
  refine ⟨ε, e0, fun e J Ω g z hΩ hg d α β => ?_⟩
  have hc : Bdry.Conv (E.I Λ) (E.T Λ) r (fun a => ev ι a χ) (E.t χ) := hc
  obtain ⟨hh, hm⟩ := Overconvergence.mu₂_sum (S := S) (s := s) (fun i => Overconvergence.hol_map (hg i) (algebraMap _ (E.𝔸 Λ))) (fun i => algebraMap _ _ (z i)) J α β
  have o i := (hr _ (hg i) α β).smul (z i)
  have := k e _ _ (hr _ hΩ α β) (Bdry.Over.sum J fun i _ => o i) (hm ▸ Overconvergence.mu₂_dvd (Overconvergence.hol_map hΩ _) hh (fun x => ?_) α β)
  · refine le_of_eq_of_le (congrArg (‖_ - ·‖) ?_) this
    refine ((hc.val_sum J fun i _ => o i).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
    rw [hc.val_mul (Bdry.over_algebraMap (m := r) (z i)) (hr _ (hg i) α β), hc.val_algebraMap, mul_comm]
    rfl
  · simpa only [map_sub, map_sum, map_mul, mul_comm, Finset.sum_apply, smul_eq_mul, Pi.smul_apply, Function.comp_apply, map_pow, map_natCast] using map_dvd (algebraMap _ (E.𝔸 Λ)) (d x)

theorem val_cut (hι : IsPoint ι) {χ : Chars G C} {r h a : ℕ} (hc : E.Conv ι r χ)
    (hr : ∀ Ω : GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G, IsHolder F h a Ω → ∀ α β, (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ Ω) α β).Over r r)
    {Ω : GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G} (hΩ : IsHolder F h a Ω) (α β : Pole p (F.Idx N)) :
    Tendsto (fun U : OpenSubgroup G => letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
      ∑ q : G ⧸ U.toSubgroup, (χ q.out : C) • E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ fun x => algebraMap Λ (Iwasawa Λ G) (coeffAt U q (Ω x))) α β) χ)
      atBot (𝓝 (E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ Ω) α β) χ)) := by
  obtain ⟨ε, e0, k⟩ := val_expand hι hc hr
  refine Metric.tendsto_nhds.2 fun η η0 => ?_
  obtain ⟨e, he⟩ := (e0.eventually_lt_const η0).exists
  have := Overconvergence.torsionFree G Λ
  obtain ⟨n, g, z, hg, d⟩ := letI := ((algebraMap Λ (Iwasawa Λ G)).comp (algebraMap (Z2 p) Λ)).toAlgebra; hΩ.expand e
  let g' : ℕ → GL (Fin N) K × GL (Fin N) K → Λ := fun i x => if l : i < n then algebraMap (Z2 p) Λ (g ⟨i, l⟩ x) else 0
  let z' : ℕ → Iwasawa Λ G := fun i => if l : i < n then z ⟨i, l⟩ else 0
  have d' (x) : (p : Iwasawa Λ G) ^ e ∣ Ω x - ∑ i ∈ Finset.range n, algebraMap Λ _ (g' i x) * z' i := by
    rw [← Fin.sum_univ_eq_sum_range fun i => algebraMap Λ (Iwasawa Λ G) (g' i x) * z' i]
    simp only [g', z', Fin.is_lt, dif_pos, Fin.eta]
    exact d x
  have hg' (i) : IsHolder F h a fun x => algebraMap Λ (Iwasawa Λ G) (g' i x) := by
    by_cases l : i < n
    · simpa [g', l, Function.comp_def] using Overconvergence.hol_map (hg ⟨i, l⟩) ((algebraMap Λ (Iwasawa Λ G)).comp (algebraMap (Z2 p) Λ))
    · intro D b _; simp [g', l]
  have lim := tendsto_finsetSum (Finset.range n) fun i _ =>
    (cut_tendsto hι (z' i) χ).const_mul (E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ fun x => algebraMap Λ (Iwasawa Λ G) (g' i x)) α β) χ)
  filter_upwards [Metric.tendsto_nhds.1 lim η η0] with U hU
  letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have e1 := (k e _ Ω _ _ hΩ hg' d' α β).trans_lt he
  have e2 : ‖∑ q : G ⧸ U.toSubgroup, (χ q.out : C) • E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ fun x => algebraMap Λ (Iwasawa Λ G) (coeffAt U q (Ω x))) α β) χ
      - ∑ i ∈ Finset.range n, E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ fun x => algebraMap Λ (Iwasawa Λ G) (g' i x)) α β) χ * ev ι (cut U (z' i)) χ‖ < η := by
    simp only [ev_cut hι, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (k e _ Ω _ _ hΩ hg' d' α β)) fun q _ => ?_) he
    simp only [mul_smul_comm, ← Finset.smul_sum, ← smul_sub]
    rw [norm_smul, Chars.norm_eq_one, one_mul]
    refine le_of_eq_of_le ?_ (k e (Finset.range n) (fun x => algebraMap Λ _ (coeffAt U q (Ω x))) (fun i x => algebraMap Λ _ (g' i x)) (fun i => algebraMap Λ _ (coeffAt U q (z' i))) (Overconvergence.hol_map (fun D b hD => ?_) (algebraMap Λ (Iwasawa Λ G))) hg' (fun x => ?_) α β)
    · simp only [Function.comp_def]
      exact congrArg (fun t => ‖_ - t‖) (Finset.sum_congr rfl fun i _ => congrArg _ (ev_algebraMap ι _ χ).symm)
    · obtain ⟨w, hw⟩ := hΩ D b hD
      refine ⟨coeffAt U q w, ?_⟩
      rw [← Nat.cast_pow, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow, ← hw, map_finsuppSum]
      simp [← zsmul_eq_mul]
    · obtain ⟨w, hw⟩ := d' x
      refine ⟨algebraMap Λ _ (coeffAt U q w), ?_⟩
      have := congrArg (coeffAt U q) hw
      rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, map_sub, map_sum, nsmul_eq_mul, Nat.cast_pow] at this
      simp only [← Algebra.smul_def, map_smul, smul_eq_mul] at this
      simpa using congrArg (algebraMap Λ (Iwasawa Λ G)) this
  refine lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (∑ i ∈ Finset.range n, E.val ι (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ fun x => algebraMap Λ (Iwasawa Λ G) (g' i x)) α β) χ * ev ι (cut U (z' i)) χ) _)
    (max_lt ((dist_eq_norm _ _).trans_lt e2) (lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ _ _) (max_lt hU ((dist_eq_norm _ _).trans_lt ((norm_sub_rev _ _).trans_lt e1)))))

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymAux
