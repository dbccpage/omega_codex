import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Centre.Path

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Centre
open Filter Topology Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.W ProP.Family.Varieties.Centre

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} {Φ : Raw K₀ n g}
  {w : Fin n → ℂ} {ρ : ℂ} {F G : Fn n} {τ : (Fin n → ℂ) → Fin n → ℂ} {η : Fin n → ℂ_[p]}

variable (Φ w ρ) in
def rescaled : Fn n →+* Fn n := RingHom.pi fun ξ => Pi.evalRingHom (fun _ => ℂ) (Φ.sec w (ρ • ξ))

theorem rescaled_eq : rescaled Φ w ρ G = (G ∘ Φ.sec w) ∘ (ρ • ·) := rfl

variable (io Φ w ρ) in
def bounded : Subring (Fn n) := (BB io n).comap (rescaled Φ w ρ)

theorem const_mem_bounded (c : ℂ) : (fun _ => c) ∈ bounded io Φ w ρ :=
  ⟨analyticAt_const, mem_eq (A := (S.BoundedPowerSeries ℂ_[p] n).toSubring) ((S.BoundedPowerSeries ℂ_[p] n).algebraMap_mem (io c)) (T_C io c)⟩

theorem mem_bounded_congr (hF : Φ.Fam l) (hw : w ∈ Φ.T) (h : F ∈ bounded io Φ w ρ)
    (e : ∀ v ∈ Φ.T, F v = G v) : G ∈ bounded io Φ w ρ :=
  of_congr (F := rescaled Φ w ρ F) h
    (((tend (analyticAt_const_smul_id ρ 0) (smul_zero ρ)).eventually (hF.sec_mem hw)).mono fun _ k => e _ k)

theorem val_eq_rescaled (ρ0 : ρ ≠ 0) (h : G ∈ bounded io Φ w ρ) (η : Fin n → ℂ_[p]) :
    Φ.val io w (io ∘ Φ.y w + io ρ • η) G = S.ev η (W.T io (rescaled Φ w ρ G)) := by
  have an : AnalyticAt ℂ (G ∘ Φ.sec w) 0 := (h.1.comp_of_eq (analyticAt_const_smul_id ρ⁻¹ 0) (smul_zero _)).congr
    (.of_forall fun ξ => by simp [rescaled_eq, ρ0])
  refine tsum_congr fun d => ?_
  rw [rescaled_eq, W.scale io ρ d _ an, W.T, MvPowerSeries.coeff_map, Raw.ser, S.mo, Finsupp.degree_eq_sum]
  simp only [Pi.add_apply, Function.comp_apply, Pi.smul_apply, add_sub_cancel_left, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem exists_substitution (hF : Φ.Fam l) (hw : w ∈ Φ.T) (ρ0 : ρ ≠ 0) (an : AnalyticAt ℂ τ 0) (τ0 : τ 0 = w)
    (inside : ∀ i, IsSmallOnDisc₃ io (1 / 2) fun ξ => ρ⁻¹ * (Φ.y (τ ξ) i - Φ.y w i)) {ξ : Fin n → ℂ_[p]} (hξ : ‖ξ‖ < 1) :
    ∃ η : Fin n → ℂ_[p], ‖η‖ < 1 ∧ ∀ G ∈ bounded io Φ w ρ,
      G ∘ τ ∈ BB io n ∧ S.ev ξ (W.T io (G ∘ τ)) = Φ.val io w (io ∘ Φ.y w + io ρ • η) G := by
  let β (i : Fin n) : S.BoundedPowerSeries ℂ_[p] n := ⟨_, (inside i).mem.2⟩
  have le (i d) : ‖MvPowerSeries.coeff d (β i).1‖ ≤ 1 / 2 := ((inside i).le d).trans (by simp [τ0])
  have hβ : ‖β‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (S.norm_le (le i)).trans_lt one_half_lt_one
  refine ⟨fun i => S.ev ξ (β i).1,
    (pi_norm_lt_iff one_pos).2 fun i => (S.ev_le hξ (le i)).trans_lt one_half_lt_one, fun G hG => ?_⟩
  let u (ξ : Fin n → ℂ) := ρ⁻¹ • (Φ.y (τ ξ) - Φ.y w)
  have au : AnalyticAt ℂ u 0 := analyticAt_pi_iff.2 fun i => (inside i).1
  have u0 : u 0 = 0 := by simp [u, τ0]
  have e : rescaled Φ w ρ G ∘ u =ᶠ[𝓝 0] G ∘ τ :=
    ((tend an τ0).eventually (eventually_section_coordinate_sub hF hw)).mono fun ξ k => by
      simp only [rescaled_eq, u, Function.comp_apply, smul_inv_smul₀ ρ0, k]
  have growth : HasPolynomialGrowthCoeff (W.T io (rescaled Φ w ρ G)) := S.boundedSeries_hasPolynomialGrowthCoeff ⟨_, hG.2⟩
  have k := (MvPowerSeries.ext fun d => W.subst io au u0 β (fun _ => rfl) hβ d _ hG.1 growth).trans
    (T_congr io e)
  exact ⟨⟨(hG.1.comp_of_eq au u0).congr e, k ▸ (S.ev β _).2⟩, by
    rw [← k, ev_ev hξ hβ growth, val_eq_rescaled ρ0 hG]⟩

theorem exists_specialisation {ι : ℂ ≃+* ℂ_[p]} {Γ : Subring (Fn n)} (h : IsPath Φ Γ w τ)
    (hΓ : IsBranchRing ι.toRingHom Γ) (hF : Φ.Fam l) (ρ0 : ρ ≠ 0) {I : Set ℂ}
    (free : ∀ c ∈ I, ∃ i, Φ.y w i = c ∧ (fun ξ => Φ.y w i + ξ i) ∈ Γ)
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin ℤ I) (Φ.y w i)) {E : Set ℂ} (fin : E.Finite) :
    ∃ (R : Subring ℂ) (ψ : R →+* ℂ) (η : Fin n → ℂ_[p]), E ⊆ R ∧ ‖η‖ < 1 ∧
      (∀ i c, Takes ψ (Φ.y w i) c → c ∈ Qb) ∧ ∀ G ∈ bounded ι.toRingHom Φ w ρ, G ∘ τ ∈ Γ →
        Takes ψ (G w) (ι.symm (Φ.val ι.toRingHom w (ι.toRingHom ∘ Φ.y w + ι.toRingHom ρ • η) G)) := by
  choose b hb b0 using hΓ.exists_eq
  choose d hd using fun i => exists_forall_algebraic (alg i)
  have small {G : Fn n} (hG : G ∈ GermsWithSeriesIn ι.toRingHom (Cv n p)) := eventually_isSmallOnDisc_comp_smul hG one_half_pos
  obtain ⟨k, kE, ky, kt⟩ := (((fin.union (Set.finite_range d)).eventually_all.2 fun a _ =>
    small (hΓ.convergent (hb a))).and ((eventually_all.2 fun i =>
    small (mul_mem (const_mem_convergentGerms ρ⁻¹) (sub_mem (hΓ.convergent (h.y_mem i)) (const_mem_convergentGerms (Φ.y w i))))).and
    (eventually_all.2 fun i => small (add_mem (const_mem_convergentGerms (Φ.y w i)) (coordinate_mem i))))).exists
  have q0 : ι (p ^ k) ≠ 0 := pk0 ι.toRingHom k
  generalize (p : ℂ) ^ k = q at *
  have dense (i : Fin n) : ∃ ξ : ℂ_[p], ‖ξ‖ < 1 ∧ ι.symm (ι (Φ.y w i) + ι q * ξ) ∈ Qb := by
    obtain ⟨_, ⟨a, ha, rfl⟩, lt⟩ := ((fieldRow.1 p).2 ι).exists_dist_lt (ι (Φ.y w i)) (norm_pos_iff.2 q0)
    refine ⟨(ι a - ι (Φ.y w i)) / ι q, ?_, ?_⟩
    · rwa [norm_div, div_lt_one (norm_pos_iff.2 q0), ← dist_eq_norm']
    · rwa [mul_div_cancel₀ _ q0, add_sub_cancel, ι.symm_apply_apply]
  choose ξ hξ aξ using dense
  replace hξ : ‖ξ‖ < 1 := (pi_norm_lt_iff one_pos).2 hξ
  obtain ⟨R, ψ, hψ⟩ := hΓ.exists_takes_sum q hξ
  obtain ⟨η, hη, sum⟩ := exists_substitution hF h.base_mem ρ0
    (h.analytic.comp_of_eq (analyticAt_const_smul_id q 0) (smul_zero q)) (by simp [h.zero]) ky hξ
  have mem (a) (ha : a ∈ E ∪ Set.range d) : a ∈ R := b0 a ▸ (hψ _ (hb a) (kE a ha).mem).fst
  refine ⟨R, ψ, η, fun a ha => mem a (.inl ha), hη,
    fun i c => hd i R ψ c (mem _ (.inr ⟨i, rfl⟩)) fun t ht => ?_, fun G hG k => ?_⟩
  · obtain ⟨i, rfl, k⟩ := free t ht
    have : Takes ψ (Φ.y w i + 0) (ι.symm (S.ev ξ (W.T ι.toRingHom fun ξ => Φ.y w i + q * ξ i))) :=
      hψ _ k (kt i).mem
    have an := (coordinate_mem (io := ι.toRingHom) i).1
    rw [add_zero, T_add _ analyticAt_const (analyticAt_const.fun_mul an), T_cm _ q an, T_C, T_X] at this
    have e : S.evB hξ (algebraMap _ (S.BoundedPowerSeries ℂ_[p] n) (ι (Φ.y w i)) + algebraMap _ _ (ι q) * S.BoundedSeriesVariable i) =
        ι (Φ.y w i) + ι q * ξ i := by
      rw [map_add, _root_.map_mul, AlgHom.commutes, AlgHom.commutes, S.evB_X]; rfl
    exact ⟨_, aξ i, e ▸ this⟩
  · rw [← (sum G hG).2, ← h.zero]
    exact hψ _ k (sum G hG).1

variable (io Φ w) in
def sumMatrix (x : Fin n → ℂ_[p]) (M : (Fin n → ℂ) → Mx g ℂ) : Mx g ℂ_[p] :=
  of fun i j => Φ.val io w x (M · i j)

theorem sumMatrix_mul (ρ0 : ρ ≠ 0) (hη : ‖η‖ < 1) {x : Fin n → ℂ_[p]} (hx : x = io ∘ Φ.y w + io ρ • η)
    {M N : (Fin n → ℂ) → Mx g ℂ} (hM : ∀ i j, (M · i j) ∈ bounded io Φ w ρ)
    (hN : ∀ i j, (N · i j) ∈ bounded io Φ w ρ) :
    sumMatrix io Φ w x (fun v => M v * N v) = sumMatrix io Φ w x M * sumMatrix io Φ w x N := by
  obtain ⟨χ, hχ⟩ : ∃ χ : bounded io Φ w ρ →+* ℂ_[p], ∀ G, χ G = Φ.val io w x G.1 :=
    ⟨((S.evB (F := ℂ_[p]) hη).toRingHom.comp (W.GermTaylorHom io (S.BoundedPowerSeries ℂ_[p] n).toSubring)).comp
      ((rescaled Φ w ρ).restrict (bounded io Φ w ρ) (BB io n) fun _ h => h),
      fun G => hx ▸ (val_eq_rescaled ρ0 G.2 η).symm⟩
  ext i j
  have := hχ (∑ k, ⟨_, hM i k⟩ * ⟨_, hN k j⟩)
  simp only [map_sum, _root_.map_mul] at this
  simp only [hχ] at this
  exact (this.trans (congrArg _ (funext fun v => by simp [mul_apply]))).symm

theorem deRham_mem_bounded (hF : Φ.Fam l) (hP : Pre Φ) (hw : w ∈ Φ.T)
    (per : ∀ i j, (Φ.per · i j) ∈ bounded io Φ w ρ) (φ : Mx g ℤ) (i j) :
    (dRm Φ · φ i j) ∈ bounded io Φ w ρ := by
  let a : ℂ := 2 * Real.pi * Complex.I
  have const (A : Mx g ℂ) (i j) : (fun _ => A i j) ∈ bounded io Φ w ρ := const_mem_bounded _
  refine mem_bounded_congr hF hw (W.mem_mul (W.mem_mul per (const (φ.map Int.cast)))
    (W.mem_mul (const (-a • StandardAlternatingMatrix₂ ℂ g))
      (W.mem_mul (M := fun v => (Φ.per v)ᵀ) (fun i j => per j i) (const (StandardAlternatingMatrix₂ ℂ g)))) i j) fun v hv => ?_
  have : (Φ.per v)⁻¹ = -a • StandardAlternatingMatrix₂ ℂ g * ((Φ.per v)ᵀ * StandardAlternatingMatrix₂ ℂ g) := Matrix.inv_eq_left_inv (by
    rw [Matrix.mul_assoc, P.per_sim hP hv, smul_mul_smul_comm, symplecticForm_sq_eq_neg_one, _root_.neg_mul,
      mul_inv_cancel₀ Complex.two_pi_I_ne_zero]
    simp)
  rw [dRm, this]

theorem sumMatrix_deRham (hF : Φ.Fam l) (hP : Pre Φ) (hw : w ∈ Φ.T) (ρ0 : ρ ≠ 0) (hη : ‖η‖ < 1)
    {x : Fin n → ℂ_[p]} (hx : x = io ∘ Φ.y w + io ρ • η) (per : ∀ i j, (Φ.per · i j) ∈ bounded io Φ w ρ)
    (φ : Mx g ℤ) : sumMatrix io Φ w x (dRm Φ · φ) * Jm Φ io w x = Jm Φ io w x * (dRm Φ w φ).map io := by
  have frame := W.mem_mul (N := fun _ => (Φ.per w)⁻¹) per fun _ _ => const_mem_bounded _
  rw [show Jm Φ io w x = sumMatrix io Φ w x fun v => Φ.per v * (Φ.per w)⁻¹ from rfl,
    show (dRm Φ w φ).map io = sumMatrix io Φ w x fun _ => dRm Φ w φ from
      Matrix.ext fun _ _ => (val_const _).symm,
    ← sumMatrix_mul ρ0 hη hx (deRham_mem_bounded hF hP hw per φ) frame,
    ← sumMatrix_mul (N := fun _ => dRm Φ w φ) ρ0 hη hx frame fun _ _ => const_mem_bounded _]
  ext i j
  simp only [sumMatrix, of_apply, Raw.val]
  rw [hF.ser_congr hw (G := fun v => (Φ.per v * (Φ.per w)⁻¹ * dRm Φ w φ) i j) fun v hv => ?_]
  simp only [dRm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (hF.per_unit hv),
    nonsing_inv_mul_cancel_left _ _ (hF.per_unit hw)]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Centre
