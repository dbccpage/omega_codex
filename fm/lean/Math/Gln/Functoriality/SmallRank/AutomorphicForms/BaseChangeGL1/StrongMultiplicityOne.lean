import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
variable {K : Type} [Field K] [NumberField K]
theorem atI_eq_jI (v : Pl K) (b) : atI v b = localIdeleEmbedding₂ v b := isLocalIdeleAtFinitePlace_unique (isLocalIdeleAtFinitePlace_localIdele v b) (isConcentratedAt_localIdeleInclusion v b)
theorem fin_prod (ψ : Hecke K) (S : Finset (Pl K)) (a : IdeleGroup₃ K) (h : ∀ v ∉ S, ψ.loc v (evI v a) = 1) :
    ψ.χ (1, a.2) = ∏ v ∈ S, ψ.loc v (evI v a) := by
  refine tendsto_nhds_unique ((ψ.cont.tendsto _).comp (tends_prod a)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [Finset.prod_subset hT fun v _ => h v, Function.comp, map_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [atI_eq_jI, ψ.loc_apply]
theorem split (ψ : Hecke K) (a : IdeleGroup₃ K) : ψ.χ a = ψ.χ (a.1, 1) * ψ.χ (1, a.2) := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
open Classical in
def un {K : Type} [Field K] (b : K) : Kˣ := if h : b = 0 then 1 else Units.mk0 b h
theorem tend {F : Type} [NormedField F] (φ : K →+* F) {b : ℕ → K} (c : Fˣ)
    (h : Tendsto (fun j => φ (b j)) atTop (𝓝 c)) :
    Tendsto (fun j => Units.map φ.toMonoidHom (un (b j))) atTop (𝓝 c) := by
  rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
  refine h.congr' ?_
  filter_upwards [h.eventually_ne c.ne_zero] with j hj
  rw [Function.comp, un, dif_neg fun e => hj (by rw [e, map_zero])]; rfl
def sq (a : K) (N j : ℕ) : K := 1 + (a - 1) * (1 + (N : K)⁻¹ ^ j)⁻¹
theorem sq_inf {F : Type} [NormedField F] (φ : K →+* F) (a) {N : ℕ} (h : 1 < ‖(N : F)‖) :
    Tendsto (fun j => φ (sq a N j)) atTop (𝓝 (φ a)) := by
  have := ((((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (N : F)⁻¹)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)).const_add 1).inv₀ (by simp)).const_mul (φ a - 1)).const_add 1
  simpa [sq] using this
theorem sq_fin {F : Type} [NormedField F] (φ : K →+* F) (a) {N : ℕ} (n0 : N ≠ 0) (h : ‖(N : F)‖ < 1) :
    Tendsto (fun j => φ (sq a N j)) atTop (𝓝 1) := by
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  have := ((t.div (t.add_const 1) (by simp)).const_mul (φ a - 1)).const_add 1
  simp only [zero_div, mul_zero, add_zero] at this
  refine this.congr fun j => ?_
  have z : (N : F) ^ j ≠ 0 := pow_ne_zero _ (by rw [← map_natCast φ]; exact (map_ne_zero φ).2 (Nat.cast_ne_zero.2 n0))
  simp only [sq, map_add, map_mul, map_sub, map_one, map_inv₀, map_pow, map_natCast, Pi.div_apply]
  rw [inv_pow, ← inv_div, add_div, div_self z, one_div]
theorem loc_nhds (ψ : Hecke K) (v) : {b | ψ.loc v b = 1} ∈ 𝓝 1 := by
  have c : Continuous (GeneralLinearGroup.scalar (Fin 1) : (Fv K v)ˣ → _) :=
    Continuous.units_map _ (continuous_pi fun i => continuous_pi fun j => by
      rw [Subsingleton.elim i j]; exact continuous_id.congr fun x => (diagonal_apply_eq (fun _ => x) j).symm)
  refine mem_of_superset (((ker_open (ψ.loc_cont v)).preimage c).mem_nhds (by simp)) fun b hb => ?_
  have : ψ.loc v (GeneralLinearGroup.scalar (Fin 1) b).det = 1 := hb
  rwa [det_scalar', Fintype.card_fin, pow_one] at this
theorem inf_ind {p : IdeleGroup₃ K → Prop} (c : IsClosed {x | p x}) (h : ∀ a, p ((principalIdele₂ K a).1, 1)) (y) : p (y, 1) := by
  have := (dense_GL (K := K) (ι := Fin 1)).induction_on (p := fun g => p ((adelicDet (g, 1)).1, 1)) (scA (y, 1)).1
    (c.preimage ((continuous_adelicDet.comp (continuous_id.prodMk continuous_const)).fst.prodMk continuous_const))
    fun γ => (congrArg (fun z : IdeleGroup₃ K => p (z.1, 1)) (adelicDet_rational γ)).mpr (h _)
  exact (congrArg (fun z : IdeleGroup₃ K => p (z.1, 1)) (adelicDet_adelicScalar_fin_one (y, 1))).mp this
theorem heckeChar_eq_one_of_loc_eq_one (ψ : Hecke K) (S : Finset (Pl K)) (h : ∀ v ∉ S, ψ.loc v = 1) (a) : ψ.χ a = 1 := by
  have fp := fun a => fin_prod ψ S a fun v hv => by rw [h v hv]; rfl
  let N := 2 * ∏ v ∈ S, Ideal.absNorm v.asIdeal
  have N1 : 1 < N := lt_of_lt_of_le one_lt_two (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun v _ =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)))
  have N2 : ∀ v ∈ S, ‖(N : Fv K v)‖ < 1 := fun v hv => by
    have : (N : 𝓞 K) ∈ v.asIdeal := by
      obtain ⟨m, hm⟩ : Ideal.absNorm v.asIdeal ∣ N := (Finset.dvd_prod_of_mem _ hv).mul_left 2
      rw [hm, Nat.cast_mul]; exact v.asIdeal.mul_mem_right _ v.asIdeal.absNorm_mem
    simpa using (FinitePlace.norm_lt_one_iff_mem K v (N : 𝓞 K)).2 this
  have s1 : ∀ a : Kˣ, ψ.χ ((principalIdele₂ K a).1, 1) = 1 := fun a => by
    let u := fun j => un (sq (a : K) N j)
    have t1 : Tendsto (fun j => (((principalIdele₂ K (u j)).1, 1) : IdeleGroup₃ K)) atTop (𝓝 ((principalIdele₂ K a).1, 1)) :=
      ((tendsto_pi_nhds.2 fun w => tend (reE w) _ (sq_inf _ _ (by simpa using N1))).prodMk_nhds
        (tendsto_pi_nhds.2 fun w => tend (coE w) _ (sq_inf _ _ (by simpa using N1)))).prodMk_nhds tendsto_const_nhds
    have t2 := tendsto_finsetProd S fun v hv => ((ψ.loc_cont v).tendsto _).comp
      (tend (toV v) 1 (sq_fin _ (a : K) (by omega) (N2 v hv)))
    have := tendsto_nhds_unique (((ψ.cont.tendsto _).comp t1).mul t2) (tendsto_const_nhds (x := 1) |>.congr fun j =>
      (ψ.triv (u j)).symm.trans ((split ψ _).trans (congrArg _ (fp _))))
    simpa using this
  have s2 : ∀ y, ψ.χ (y, 1) = 1 := inf_ind (p := fun x => ψ.χ x = 1) (isClosed_eq ψ.cont continuous_const) s1
  obtain ⟨u, hu, -⟩ := ClassFieldsTheory.B.approx a S _ (loc_nhds ψ)
  have := split ψ (a * (principalIdele₄ K u)⁻¹)
  rw [s2, fp, Finset.prod_eq_one hu, map_mul, map_inv, show ψ.χ (principalIdele₄ K u) = 1 from ψ.triv u] at this
  simpa using this
def hdiv (χ η : Hecke K) : Hecke K := ⟨χ.χ / η.χ, χ.cont.div' η.cont, fun a => by simp [χ.triv, η.triv]⟩
theorem strong_multiplicity_one_heckeChar {χ η : Hecke K} (h : ∀ᶠ v in cofinite, χ.loc v = η.loc v) : χ = η := Hecke.ext' fun a =>
  congrArg _ (div_eq_one.1 (heckeChar_eq_one_of_loc_eq_one (hdiv χ η) (Set.Finite.toFinset h) (fun v hv => MonoidHom.ext fun b => by
    have := DFunLike.congr_fun (not_not.1 (mt (Set.Finite.mem_toFinset h).2 hv)) b
    rw [χ.loc_apply, η.loc_apply] at this
    rw [Hecke.loc_apply]; exact div_eq_one.2 this) a))
theorem unr_ae (χ : Hecke K) : ∀ᶠ v in cofinite, IsUnramifiedLocalChar (χ.loc v) :=
  (LocalHarmonicAnalysis.flathAll _ _ χ.cusp).unr.mono fun v h => (one_chr _).sph.1 (h _ (χ.isLoc v))
theorem unitaryIso_iff_eq_rankOne {π π' : Cusp K (Fin 1)} : LocalHarmonicAnalysis.CuspIsometricEquivalent π π' ↔ π = π' := ⟨LocalHarmonicAnalysis.multiplicityOne₄ _ _ _ _, fun h => h ▸ Lt.unitaryIso_refl π⟩
end LocalCoefficients.BaseChangeRankOne
namespace LocalCoefficients
open AutomorphicRepresentationsGL BaseChangeRankOne
theorem ms1 : ArchExponentBoundRank 1 := fun K _ _ π _ u => by
  obtain ⟨χ, rfl⟩ := exists_hecke π
  have u := χ.unitary_iff.1 u
  have B := LocalHarmonicAnalysis.locAll.2.1
  have l : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine ⟨fun w φ h a ha => ?_, fun w φ h a ha => ?_⟩
  · obtain ⟨e, t, x, hx⟩ := char_real _ (χ.re_cont w)
    rw [(((B K 1 _).1 w).1 φ).1 h, χ.parR_cusp B w e t x hx, Multiset.mem_singleton] at ha
    have := (congrArg Norm.norm (hx (Units.mk0 2 two_ne_zero))).symm.trans (u _)
    rw [chR, Units.val_mk0, sign_pos two_pos, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)] at this
    have : (2 : ℝ) ^ x = 1 := by simpa using this
    have := congrArg Real.log this
    rw [Real.log_rpow two_pos, Real.log_one, mul_eq_zero, or_iff_left l] at this
    rw [ha, this]; norm_num
  · obtain ⟨k, x, e, hx⟩ := χ.exists_complexParam_cusp B w
    rw [(((B K 1 _).2 w).1 φ).1 h, e, Multiset.mem_singleton] at ha
    have := (congrArg Norm.norm (hx (Units.mk0 2 two_ne_zero))).symm.trans (u _)
    rw [chC, Units.val_mk0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)] at this
    have : (2 : ℝ) ^ (2 * x.re) = 1 := by simpa using this
    have := congrArg Real.log this
    rw [Real.log_rpow two_pos, Real.log_one, mul_eq_zero, or_iff_left l] at this
    rw [ha, show x.re = 0 by linarith]; norm_num
theorem BaseChangeRankOne.m1 {m : Fin (borel 1).r → ℕ} (o : ∀ i, Fin (m i) ≃o (borel 1).B i) : m = fun _ => 1 :=
  funext fun i => by simpa using Fintype.card_congr (o i).toEquiv
theorem isobaric_strong_multiplicity_one_rank_one : IsobaricMultiplicityOneRank 1 := fun K _ _ x y V _ h => by
  obtain ⟨β, m, o, ρ, u, a⟩ := x
  obtain ⟨β', m', o', ρ', u', a'⟩ := y
  obtain rfl := blocks1 β
  obtain rfl := blocks1 β'
  obtain rfl := m1 o
  obtain rfl := m1 o'
  refine ⟨Equiv.refl _, fun i => ⟨rfl, unitaryIso_iff_eq_rankOne.2 ?_⟩⟩
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain ⟨χ, e⟩ := exists_hecke ((ρ default).twAbs (a default))
  obtain ⟨χ', e'⟩ := exists_hecke ((ρ' default).twAbs (a' default))
  refine e.trans (Eq.trans (congrArg _ (strong_multiplicity_one_heckeChar (V.eventually_cofinite_notMem.mono fun v hv => ?_))) e'.symm)
  obtain ⟨s, s', H⟩ := h v hv
  have p : One (((ρ default).twAbs (a default)).loc v) (χ.loc v) := e ▸ one_loc χ v
  have p' : One (((ρ' default).twAbs (a' default)).loc v) (χ'.loc v) := e' ▸ one_loc χ' v
  have q := p.of_iso (H _ _ ⟨p.good (χ.loc_cont v), s default, subQ_indS_of_one (p.reidx _) (χ.loc_cont v) (by simp) p⟩
    ⟨p'.good (χ'.loc_cont v), s' default, subQ_indS_of_one (p'.reidx _) (χ'.loc_cont v) (by simp) p'⟩)
  have := q.nt
  exact MonoidHom.ext fun b => Units.ext (q.1.uniq p'.1 b)
end LocalCoefficients
