import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries TrivSqZeroExt
open scoped MvPowerSeries.WithPiTopology
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R]
def klOn (ψ ψ' : V →* R) (k : V → V) (A : TwistedFirstCohomology ψ →ₗ[R] TwistedFirstCohomology ψ') : Prop :=
  ∀ c : ContinuousTwistedCocycles ψ, ∃ c' : ContinuousTwistedCocycles ψ', c'.1 = c.1 ∘ k ∧ A (Submodule.Quotient.mk c) = Submodule.Quotient.mk c'
variable {ψ ψ' ψ'' : V →* R} {k k' : V → V}
theorem induced_cohomology_map_unique {A B : TwistedFirstCohomology ψ →ₗ[R] TwistedFirstCohomology ψ'} (a : klOn ψ ψ' k A) (b : klOn ψ ψ' k B) : A = B := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨u, u1, u2⟩ := a c
  obtain ⟨v, v1, v2⟩ := b c
  rw [u2, v2, Subtype.ext (u1.trans v1.symm)]
theorem induced_cohomology_map_comp {A : TwistedFirstCohomology ψ →ₗ[R] TwistedFirstCohomology ψ'} {B : TwistedFirstCohomology ψ' →ₗ[R] TwistedFirstCohomology ψ''} (a : klOn ψ ψ' k A) (b : klOn ψ' ψ'' k' B) :
    klOn ψ ψ'' (k ∘ k') (B ∘ₗ A) := fun c => by
  obtain ⟨u, u1, u2⟩ := a c
  obtain ⟨v, v1, v2⟩ := b u
  exact ⟨v, by rw [v1, u1]; rfl, by rw [LinearMap.comp_apply, u2, v2]⟩
theorem kl_id : klOn ψ ψ id LinearMap.id := fun c => ⟨c, rfl, rfl⟩
theorem kl_ex (σ : V →* V) (hσ : Continuous σ) (e : ∀ v, ψ' v = ψ (σ v)) : ∃ A, klOn ψ ψ' σ A := by
  let T : (V → R) →ₗ[R] (V → R) := LinearMap.funLeft R R σ
  have z : ContinuousTwistedCocycles ψ ≤ (ContinuousTwistedCocycles ψ').comap T := Submodule.span_le.2 fun c hc => Submodule.subset_span
    ⟨hc.1.comp hσ, fun u v => by simp [T, LinearMap.funLeft_apply, hc.2, e]⟩
  have b : TwistedCoboundaries ψ ≤ (TwistedCoboundaries ψ').comap T := Submodule.span_le.2 fun c hc => Submodule.subset_span (by
    rw [Set.mem_singleton_iff.1 hc]; funext v; simp [T, LinearMap.funLeft_apply, e])
  exact ⟨Submodule.mapQ _ _ (T.restrict z) fun c hc => b hc, fun c => ⟨T.restrict z c, rfl, rfl⟩⟩
theorem exists_cohomology_equiv_conj_transport (σ : V ≃* V) (hσ : Continuous σ) (hσ' : Continuous σ.symm) (e : ∀ v, ψ' v = ψ (σ.symm v)) {A : Module.End R (TwistedFirstCohomology ψ)}
    (a : IsActionOnCohomology ψ k A) : ∃ E : TwistedFirstCohomology ψ ≃ₗ[R] TwistedFirstCohomology ψ', IsActionOnCohomology ψ' (σ ∘ k ∘ σ.symm) (E.conj A) := by
  obtain ⟨P, hP⟩ := kl_ex (ψ := ψ) (ψ' := ψ') σ.symm.toMonoidHom hσ' e
  obtain ⟨S, hS⟩ := kl_ex (ψ := ψ') (ψ' := ψ) σ.toMonoidHom hσ fun v => by simp [e]
  refine ⟨LinearEquiv.ofLinearMap P S (induced_cohomology_map_unique (k := id) ?_ kl_id) (induced_cohomology_map_unique (k := id) ?_ kl_id), induced_cohomology_map_comp hS (induced_cohomology_map_comp a hP)⟩
  · convert induced_cohomology_map_comp hS hP
    funext v; simp
  · convert induced_cohomology_map_comp hP hS
    funext v; simp
theorem kl_cj' (σ : V ≃* V) (hσ : Continuous σ) (hσ' : Continuous σ.symm) (e : ∀ v, ψ' v = ψ (σ.symm v)) {A : Module.End R (TwistedFirstCohomology ψ)}
    (a : IsActionOnCohomology ψ k A) : ∃ A', IsActionOnCohomology ψ' (σ ∘ k ∘ σ.symm) A' ∧ LinearMap.det A' = LinearMap.det A ∧
      LinearMap.trace _ _ A' ^ Module.finrank R (TwistedFirstCohomology ψ') = LinearMap.trace _ _ A ^ Module.finrank R (TwistedFirstCohomology ψ) := by
  obtain ⟨E, hE⟩ := exists_cohomology_equiv_conj_transport σ hσ hσ' e a
  exact ⟨_, hE, LinearMap.det_conj A E, by rw [LinearMap.trace_conj', E.finrank_eq]⟩
end
variable {p : ℕ} [Fact p.Prime] {I : Type}
def onePlusXMulPderiv (i : I) (f : MvPowerSeries I ℤ_[p]) : MvPowerSeries I ℤ_[p] := (1 + X i) * pderiv (R := ℤ_[p]) i f
theorem kl_co (i : I) (f : MvPowerSeries I ℤ_[p]) (d : I →₀ ℕ) :
    coeff d (onePlusXMulPderiv i f) = d i * coeff d f + (d i + 1) * coeff (d + .single i 1) f := by
  classical
  rw [onePlusXMulPderiv, add_mul, one_mul, map_add, coeff_pderiv, add_comm, mul_comm (_ + 1), X, coeff_monomial_mul]
  congr 1
  split_ifs with h
  · have h1 : 1 ≤ d i := by simpa using h
    rw [coeff_pderiv, tsub_add_cancel_of_le h, one_mul, mul_comm]
    simp [h1]
  · have h1 : d i = 0 := by simpa using h
    simp [h1]
theorem continuous_padicInt_to_padicComplex₂ : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous
theorem kl_val {J : Type} [Fintype J] (f : J → MvPowerSeries I ℤ_[p]) (c : J → ℂ_[p]) (h : ∀ d, ∑ j, c j * zC p (coeff d (f j)) = 0)
    (ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) (hev : Continuous ev) : ∑ j, c j * ev (f j) = 0 := by
  have k : Continuous (C : ℤ_[p] →+* MvPowerSeries I ℤ_[p]) := WithPiTopology.continuous_C
  have a : ev ∘ C = zC p := PadicInt.denseRange_intCast.equalizer (hev.comp k) continuous_padicInt_to_padicComplex₂ (funext fun n => by simp)
  have m d r : ev (monomial d r) = zC p r * ev (monomial d 1) := by
    rw [← congrFun a r, Function.comp_apply, ← map_mul, ← smul_eq_C_mul, ← map_smul, smul_eq_mul, mul_one]
  have s := hasSum_sum (s := Finset.univ) fun j _ => (((WithPiTopology.hasSum_of_monomials_self (f j)).map ev hev).mul_left (c j))
  refine s.unique ?_
  convert hasSum_zero with d
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun j _ => by rw [m, ← mul_assoc], ← Finset.sum_mul, h, zero_mul]
theorem kl_div {J : Type} [Fintype J] (g : MvPowerSeries I ℤ_[p]) (hg : g ≠ 0) (f : J → MvPowerSeries I ℤ_[p]) (c : J → ℂ_[p])
    (h : ∀ d, ∑ j, c j * zC p (coeff d (g * f j)) = 0) (d) : ∑ j, c j * zC p (coeff d (f j)) = 0 := by
  have k (f : J → MvPowerSeries I ℤ_[p]) d : coeff d (∑ j, c j • MvPowerSeries.map (zC p) (f j)) = ∑ j, c j * zC p (coeff d (f j)) := by
    simp [coeff_map]
  have g0 : MvPowerSeries.map (zC p) g ≠ 0 := fun e => hg (by
    ext1 d
    have := congrArg (coeff d) e
    rw [coeff_map, map_zero, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this
    rw [this, map_zero])
  have : MvPowerSeries.map (zC p) g * ∑ j, c j • MvPowerSeries.map (zC p) (f j) = 0 := by
    ext1 d
    rw [map_zero, ← h d, ← k, Finset.mul_sum]
    simp only [map_mul, mul_smul_comm]
  rw [← k, (mul_eq_zero.1 this).resolve_left g0, map_zero]
def klF (ev : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p]) : MvPowerSeries I ℤ_[p] →+* ℂ_[p] := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev
theorem kl_F (ev : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p]) (f) : klF ev f = (ev f).fst := rfl
theorem continuous_fst_eval {ev : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p]} (hev : Continuous ev) : Continuous (klF ev) := TrivSqZeroExt.continuous_fst.comp hev
theorem snd_eval_eq_sum_pderiv [Fintype I] (ev : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p]) (hev : Continuous ev) (f) :
    (ev f).snd = ∑ i, (ev (X i)).snd * klF ev (pderiv (R := ℤ_[p]) i f) := by
  classical
  let e : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p] :=
    { toFun := fun f => inl (klF ev f) + inr (∑ i, (ev (X i)).snd * klF ev (pderiv (R := ℤ_[p]) i f))
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun f g => by ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_mul' := fun f g => by
        ext
        · simp
        · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, DualNumber.snd_mul, snd_add, fst_add, fst_inl, snd_inl, fst_inr, snd_inr, add_zero, zero_add,
            Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring }
  have cd i : Continuous (pderiv (R := ℤ_[p]) i : MvPowerSeries I ℤ_[p] → _) := continuous_pi fun d =>
    Continuous.congr ((WithPiTopology.continuous_coeff _ (d + .single i 1)).mul continuous_const) fun f => (coeff_pderiv f d).symm
  have ce : Continuous e := (TrivSqZeroExt.continuous_inl.comp (continuous_fst_eval hev)).add (TrivSqZeroExt.continuous_inr.comp
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_fst_eval hev).comp (cd i))))
  have := continuous_eval_mvPowerSeries_ext hev ce fun j => by
    ext
    · simp [e, kl_F]
    · simp [e, pderiv_X, Pi.single_apply, apply_ite]
  rw [DFunLike.congr_fun this f]
  simp [e]
section
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem isUnit_of_isSurfaceCohomologyMatrix {k J t δ} (j : IsSurfaceCohomologyMatrix x χ k J t δ) : IsUnit δ := by
  obtain ⟨-, j1, m, m1, -, -, m2⟩ := j
  have := congrArg constantCoeff m2
  rw [map_mul, m1, one_mul, RingHom.map_det, RingHom.mapMatrix_apply, j1, Matrix.det_one] at this
  rw [isUnit_iff_constantCoeff, this]
  exact isUnit_one
theorem kl_one {R : Type} [CommRing R] (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) (ev : SurfacePowerSeriesRing p h →+* R) (e : ∀ i, ev (X i) = 0) (y) : ev (χ y) = 1 := by
  obtain ⟨α, -, a⟩ := f1 y
  have := congrArg ev a
  simp only [map_sum, map_mul, e, mul_zero, Finset.sum_const_zero, map_sub, map_one] at this
  exact (sub_eq_zero.1 this.symm)
theorem snd_eval_eq_sum_onePlusXMulPderiv_surface (hx : IsUniversalSurfaceCharacter x χ) {ev : SurfacePowerSeriesRing p h →+* DualNumber ℂ_[p]} (hev : Continuous ev) {l : Q → ℂ_[p]} (s : ∀ y, (ev (χ y)).snd = (ev (χ y)).fst * l y) (f) :
    (ev f).snd = ∑ i, l (x i) * klF ev (onePlusXMulPderiv i f) := by
  rw [snd_eval_eq_sum_pderiv ev hev]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := s (x i)
  rw [hx.2.2.2, ← kl_F, map_add ev, snd_add, map_one, snd_one, zero_add] at this
  rw [this, onePlusXMulPderiv, map_mul]
  ring
end
theorem kl_of (fx : FX) (jm : SurfaceCohomologyMatrixStatement) (tp : SeriesVanishingAtTorsionPoints) : SurfaceDirectionsInSeriesRing := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ hO hx y l hy hl
  obtain ⟨f1, -, f3, -⟩ := fx p Q g a b G hp pp sf inn hG O h x χ hO hx
  have j := jm p Q g a b G hp pp sf inn hG O h x χ hO hx
  have key : ∀ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O, ∀ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ → ∀ ev : SurfacePowerSeriesRing p h →+* DualNumber ℂ_[p], Continuous ev → (∃ y, (ev (χ y)).fst ≠ 1) →
      ∃ A, IsActionOnCohomology (ev.toMonoidHom.comp χ) k A ∧ LinearMap.det A = ev δ ∧
        LinearMap.trace _ _ A ^ Module.finrank (DualNumber ℂ_[p]) (TwistedFirstCohomology (ev.toMonoidHom.comp χ)) = ev (t ^ (2 * h - 2)) := by
    rintro k hk J t δ hJ ev hev ⟨v, hv⟩
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (j k hk).2 J t δ hJ _ ev _ hev rfl (by
      by_contra! n
      exact hv (kl_one f1 (klF ev) (fun i => by simpa [isUnit_iff_isUnit_fst, kl_F] using n i) v))
    exact ⟨A, A1, A3, by rw [A2, Module.finrank_eq_card_basis B, Fintype.card_fin, map_pow]⟩
  simp only [← kl_co]
  have s1 : IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (fun _ => True) l → IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (IsFiniteOrderCharNontrivialAt p y) l :=
    fun H ψ c n _ => H ψ c n trivial
  have s2 : (∀ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O, ∀ J t δ γ d, IsSurfaceCohomologyMatrix x χ k J t δ → γ * δ = t ^ (2 * h - 2) → ∑ i, l (x i) * zC p (coeff d (onePlusXMulPderiv i γ)) = 0) →
      IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (fun _ => True) l := by
    intro H ψ c n _ s k hk A γ hA e
    obtain ⟨ev, hev, rfl⟩ := f3 ψ c
    obtain ⟨J, t, δ, hJ⟩ := (j k hk).1
    obtain ⟨A', A1, A2, A3⟩ := key k hk J t δ hJ ev hev n
    obtain rfl : A = A' := induced_cohomology_map_unique hA A1
    obtain ⟨u, hu⟩ := (isUnit_of_isSurfaceCohomologyMatrix hJ).exists_left_inv
    have e' : t ^ (2 * h - 2) * u * δ = t ^ (2 * h - 2) := by rw [mul_assoc, hu, mul_one]
    rw [A2, A3, ← e', map_mul, ((isUnit_of_isSurfaceCohomologyMatrix hJ).map ev).mul_left_inj] at e
    rw [e, snd_eval_eq_sum_onePlusXMulPderiv_surface hx hev s]
    exact kl_val _ _ (fun d => H k hk J t δ _ d hJ e') _ (continuous_fst_eval hev)
  have s3 : IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (IsFiniteOrderCharNontrivialAt p y) l →
      ∀ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O, ∀ J t δ γ d, IsSurfaceCohomologyMatrix x χ k J t δ → γ * δ = t ^ (2 * h - 2) → ∑ i, l (x i) * zC p (coeff d (onePlusXMulPderiv i γ)) = 0 := by
    intro H k hk J t δ γ d hJ e
    refine kl_div _ (sub_ne_zero.2 hy) _ _ (tp p _ _ _ _ fun e0 c0 ⟨n, hn⟩ => ?_) d
    by_cases y1 : e0 (χ y) = 1
    · simp [y1]
    have li (v : O) : Set.indicator (O : Set Q) l v = l v := Set.indicator_of_mem v.2 l
    have la (u v : O) : l (u * v : O) = l u + l v := by
      rw [← li, ← li, ← li]; exact hl.2.2 _ u.2 _ v.2
    have l1 : l (1 : O) = 0 := by simpa using la 1 1
    have lc : Continuous fun v : O => l v := (hl.1.comp continuous_subtype_val).congr li
    have cc : Continuous fun v => e0 (χ v) := c0.comp hx.2.2.1
    let ψ : O →* DualNumber ℂ_[p] :=
      { toFun := fun v => inl (e0 (χ v)) + inr (e0 (χ v) * l v)
        map_one' := by rw [l1]; ext <;> simp
        map_mul' := fun u v => by
          rw [la]
          ext
          · simp
          · simp; ring }
    have cψ : Continuous ψ := (TrivSqZeroExt.continuous_inl.comp cc).add (TrivSqZeroExt.continuous_inr.comp (cc.mul lc))
    have p1 v : (ψ v).fst = e0 (χ v) := by simp [ψ]
    have p2 v : (ψ v).snd = (ψ v).fst * l v := by simp [ψ]
    have p3 v : (ψ v).fst ^ p ^ n = 1 := by
      obtain ⟨ev, -, he⟩ := f3 ((powMonoidHom (p ^ n)).comp ψ) (cψ.pow _)
      have he' v : klF ev (χ v) = (ψ v).fst ^ p ^ n := by
        rw [← fst_pow]; exact congrArg fst (DFunLike.congr_fun he v)
      rw [← he']
      refine kl_one f1 _ (fun i => ?_) v
      have := he' (x i)
      rwa [p1, hx.2.2.2, map_add, map_add, map_one, map_one, hn, add_eq_left] at this
    have y2 : (ψ y).fst ≠ 1 := by rwa [p1]
    clear_value ψ
    obtain ⟨ev, hev, rfl⟩ := f3 ψ cψ
    obtain rfl : klF ev = e0 := continuous_eval_mvPowerSeries_ext (continuous_fst_eval hev) c0 fun i => by
      have : klF ev (χ (x i)) = _ := p1 (x i)
      rwa [hx.2.2.2, map_add, map_add, map_one, map_one, add_right_inj] at this
    obtain ⟨A, A1, A2, A3⟩ := key k hk J t δ hJ ev hev ⟨y, y2⟩
    have := H _ cψ ⟨y, y2⟩ ⟨y2, n, p3⟩ p2 k hk A (ev γ) A1 (by rw [A2, A3, ← map_mul, e])
    rw [snd_eval_eq_sum_onePlusXMulPderiv_surface hx hev p2] at this
    simp only [map_mul, mul_left_comm (l _), ← Finset.mul_sum, this, mul_zero]
  refine ⟨⟨fun H => s2 (s3 H), s1⟩, ⟨fun H => s3 (s1 H), s2⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ H ψ cψ ⟨v, hv⟩ - s k ⟨⟨_, ⟨c', hc', rfl⟩, k1⟩, k2⟩ A γ hA e
  have c1 := (hG c hc).1
  have c2 := (hG c⁻¹ (G.inv_mem hc)).1
  let σ : O ≃* O :=
    { toFun := fun v => ⟨c v, hO.2 c c1 _ v.2⟩
      invFun := fun v => ⟨c⁻¹ v, hO.2 _ c2 _ v.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      map_mul' := fun u v => Subtype.ext (by simp) }
  have σ1 : Continuous σ := (c1.comp continuous_subtype_val).subtype_mk _
  have σ2 : Continuous σ.symm := (c2.comp continuous_subtype_val).subtype_mk _
  obtain ⟨A', hE, E1, E2⟩ := kl_cj' (ψ' := ψ.comp σ.symm.toMonoidHom) σ σ1 σ2 (fun _ => rfl) hA
  refine H (ψ.comp σ.symm.toMonoidHom) (cψ.comp σ2) ⟨σ v, by simpa using hv⟩ trivial (fun u => (s (σ.symm u)).trans ?_) (σ ∘ k ∘ σ.symm)
    ⟨⟨_, ⟨c * c' * c⁻¹, G.mul_mem (G.mul_mem hc hc') (G.inv_mem hc), rfl⟩, fun u => congrArg c (k1 _)⟩, fun m cm u => ?_⟩ _ γ hE ?_
  · exact congrArg (fun z => (ψ (σ.symm u)).fst * l z) (congrArg Subtype.val (σ.apply_symm_apply u))
  · exact (k2 (m.comp σ.toMonoidHom) (cm.comp σ1) (σ.symm u)).trans (congrArg m (σ.apply_symm_apply u))
  · exact (congrArg (γ * ·) E1).trans (e.trans E2.symm)
end ProPGrothendieck.IR
