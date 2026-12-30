import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionFarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.TwistRegularityAtCentre
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.MC
open ArtinSoluble.L.Blk (weilToGalois recip weil deg cyc mono)
open ArtinAllFields.EF.LocalAtP (IsOrd nrm)
open ArtinAllFields.EF.Companions₂

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem exists_cmType [HasQuad K] (t : Bool) : (cmType K t).Nonempty := by
  obtain ⟨w, hw⟩ := Blk.deg_surjective (p := p) (if t then 0 else 1)
  refine ⟨(Blk.gal w).toAlgHom.comp K.val, ?_⟩
  have := Blk.side_eq (σ := (Blk.gal w).toAlgHom.comp K.val) (w := w) fun x => rfl
  simp only [cmType, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [this, hw]
  cases t <;> simp

theorem exists_recip {u : Kˣ} (h : ‖(u : K)‖ = 1) : ∃ w : weil K, deg w.1 = 0 ∧ recip w = u := by
  obtain ⟨w, rfl⟩ := Blk.recip_surjective u
  refine ⟨w, ?_, rfl⟩
  have := Blk.norm_recip w
  rw [h, one_pow, eq_comm, zpow_eq_one_iff_right₀ p.cast_nonneg (Blk.WeilDegreesDigits.one_lt).ne'] at this
  omega

theorem norm_recip_one {w : weil K} (h : deg w.1 = 0) : ‖(recip w : K)‖ = 1 := by
  have := Blk.norm_recip w
  rw [h, neg_zero, zpow_zero] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1 this

theorem mono_add (a b : Emb p K → ℤ) (u : Kˣ) : mono (a + b) u = mono a u * mono b u := by
  simp [mono, ← Finset.prod_mul_distrib, zpow_add₀]

theorem mono_zpow (h : ℤ) (u : Kˣ) : mono (1 : Emb p K → ℤ) u ^ h = mono (fun _ => h) u := by
  simp [mono, ← Finset.prod_zpow]

theorem eq_zero_of_mono {n : Emb p K → ℤ} (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → mono n u = 1) : n = 0 := by
  funext σ
  obtain ⟨c, hc, e⟩ := LocalCharacterWeights.exists_form (p := p) (LocalCharacterWeights.eventually_norm p K) (Pi.single σ (1 : PadicAlgCl p))
  have key : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ∑ τ : Emb p K, (n τ : PadicAlgCl p) * τ (P.padicLogarithm (u : K)) = 0 := by
    intro u hu
    have L : ∀ τ : Emb p K, HasLog p (τ (u : K)) := fun τ => (LocalCharacterWeights.hasLog_emb_and_emb_padicLog τ hu).1
    have ne : ∀ τ : Emb p K, τ (u : K) ≠ 0 := fun τ => by simp
    have eq : ∏ τ : Emb p K, τ (u : K) ^ (n τ).toNat = ∏ τ : Emb p K, τ (u : K) ^ (-n τ).toNat := by
      refine (div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (ne τ))).1 ?_
      rw [← h u hu, ← Finset.prod_div_distrib, mono]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (ne τ), Int.toNat_sub_toNat_neg]
    have := congrArg P.padicLogarithm eq
    rw [HasLog.padicLog_prod₂ fun τ _ => (L τ).pow _, HasLog.padicLog_prod₂ fun τ _ => (L τ).pow _] at this
    simp only [fun τ (k : ℕ) => (L τ).padicLog_pow k, fun τ : Emb p K => ((LocalCharacterWeights.hasLog_emb_and_emb_padicLog τ hu).2).symm] at this
    rw [← sub_eq_zero.2 this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← sub_mul]
    congr 1
    exact_mod_cast (Int.toNat_sub_toNat_neg (n τ)).symm
  have : (0 : PadicAlgCl p) = c.sum fun u a => a * ∑ τ : Emb p K, (n τ : PadicAlgCl p) * τ (P.padicLogarithm (u : K)) := by
    simp only [Finsupp.sum]
    rw [Finset.sum_eq_zero]
    exact fun u hu => by rw [key u (hc u hu), mul_zero]
  have e' : ∀ τ : Emb p K, ∑ u ∈ c.support, c u * τ (P.padicLogarithm (u : K)) = (Pi.single σ (1 : PadicAlgCl p) : Emb p K → _) τ := e
  simp only [Finsupp.sum, Finset.mul_sum, mul_left_comm] at this
  rw [Finset.sum_comm] at this
  simp only [← Finset.mul_sum, e', Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact_mod_cast this.symm

theorem mono_one (w : weil K) (h : deg w.1 = 0) :
    mono (1 : Emb p K → ℤ) (recip w) = algebraMap ℚ_[p] (PadicAlgCl p) ((cyc w.1 : ℤ_[p]) : ℚ_[p]) := by
  have := Blk.algNorm_recip w
  rw [h, zpow_zero, mul_one] at this
  rw [← this, Algebra.norm_eq_prod_embeddings]
  simp [mono]

theorem padicInt_ringHom_ext_of_bounded {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (f g : ℤ_[p] →+* C) {M M' : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ M) (hg : ∀ x, ‖g x‖ ≤ M') : f = g := by
  refine RingHom.ext fun x => sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (f := fun n : ℕ => ‖(p : C)‖ ^ n * (M + M')) (x := atTop) (b := ‖f x - g x‖) ?_ fun n => ?_))
  · have : ‖(p : C)‖ < 1 := by
      rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
      exact Padic.norm_p_lt_one
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) this).mul_const (M + M')
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n x)
  have k : ∀ φ : ℤ_[p] →+* C, φ x = φ y * (p : C) ^ n + (x.appr n : C) := fun φ => by
    conv_lhs => rw [eq_add_of_sub_eq hy.symm]
    simp
  rw [k f, k g, add_sub_add_right_eq_sub, ← sub_mul, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hf y) (hg y))) (by positivity)

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section
variable [Fact (7 ≤ p)] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
variable {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Λ →+* C} (γ : Path 𝒯 t C m) (pt : IsPoint ι)

theorem constantCoeff_taylor₃ (a : Iwasawa Λ 𝒯.G) : PowerSeries.constantCoeff (γ.tay pt a) = ev ι a γ.χ :=
  γ.jet_zero (Torus.holOn_ev pt a)

theorem constantCoeff_taylor_localTwist₂ (r : MatRep K.fixingSubgroup ν Λ) (g : K.fixingSubgroup) (i k : ν) :
    PowerSeries.constantCoeff (γ.tay pt (locTw 𝒯.π r g i k)) = (γ.χ (𝒯.π g) : C) * ι (r g i k) := by
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  rw [constantCoeff_taylor₃]
  simp only [locTw, MatRep.twist_apply, MatRep.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [pt.ev_mul (p := p), ev_algebraMap (p := p)]
  congr 1
  exact ev_of (p := p) ι (𝒯.π g) γ.χ

theorem ctr_padicIntHom (z : ℤ_[p]) :
    PowerSeries.constantCoeff (γ.tay pt (padicIntHom p _ z)) = algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] (PadicAlgCl p) z) := by
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  obtain ⟨M, hM⟩ := pt.bdd
  refine RingHom.congr_fun (padicInt_ringHom_ext_of_bounded ((PowerSeries.constantCoeff.comp (γ.tay pt)).comp (padicIntHom p _))
    (((algebraMap (PadicAlgCl p) C).comp (algebraMap ℚ_[p] _)).comp PadicInt.Coe.ringHom) (M := M) (M' := 1) (fun x => ?_) fun x => ?_) z
  · simp only [RingHom.comp_apply, constantCoeff_taylor₃]
    exact norm_ev_le (p := p) hM _ _
  · simp only [RingHom.comp_apply, norm_algebraMap']
    exact x.2

theorem diag {r : MatRep K.fixingSubgroup ν Λ} {w : ν → ℤ} (o : IsOrd (r.map ι) w) (s : weil K) (hs : deg s.1 = 0) (i : ν) :
    (γ.χ (𝒯.π (weilToGalois s)) : C) * ι (r (weilToGalois s) i i) = algebraMap _ C (mono (fun σ => m σ + w i) (recip s)) := by
  have a := γ.centre (recip s) (norm_recip_one hs)
  have b := o.wt s hs i
  simp only [ContinuousMonoidHom.comp_toFun, Function.comp_apply] at a
  rw [← 𝒯.π_recip s, a]
  simp only [MatRep.map_apply, Matrix.map_apply] at b
  rw [b, nrm, ← map_zpow₀, ← map_mul, mono_zpow, ← mono_add]
  rfl

theorem not_type {r : MatRep K.fixingSubgroup ν Λ} {w : ν → ℤ} (o : IsOrd (r.map ι) w) (hi : High t m w) (i : ν) {e : ℤ} (he : e < 2)
    (h : ∀ s : weil K, deg s.1 = 0 → (γ.χ (𝒯.π (weilToGalois s)) : C) * ι (r (weilToGalois s) i i) = algebraMap _ C (mono (fun _ => e) (recip s))) :
    False := by
  obtain ⟨σ, hσ⟩ := exists_cmType (K := K) t
  have key : (fun σ => m σ + w i - e) = 0 := eq_zero_of_mono fun u hu => by
    obtain ⟨s, hs, rfl⟩ := exists_recip hu
    have h2 := (diag γ o s hs i).symm.trans (h s hs)
    have h3 := (algebraMap (PadicAlgCl p) C).injective h2
    have ne : mono (fun _ => e) (recip s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (by simp)
    refine mul_right_cancel₀ ne ?_
    rw [one_mul, ← mono_add]
    convert h3 using 2
    funext τ; simp
  have := congrFun key σ
  have := hi σ hσ i
  simp only [Pi.zero_apply] at *
  omega

theorem regular {r : MatRep K.fixingSubgroup ν Λ} {w : ν → ℤ} (o : IsOrd (r.map ι) w) (hi : High t m w) :
    Regular (γ.tay pt) (locTw 𝒯.π r) fun g => padicIntHom p _ (fixingCyclotomicCharacter g) := by
  have inj : ∀ i k, w i = w k → i = k := fun i k e => by_contra fun n => by
    have := o.gap n; simp [e] at this
  have nu : ∀ f : C⟦X⟧, f ∈ nonunits C⟦X⟧ ↔ PowerSeries.constantCoeff f = 0 := fun f => by
    simp [mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have tri : ∀ g i k, w i < w k → ι (r g i k) = 0 := fun g i k h => by simpa using o.tri g i k h
  refine ⟨fun v hv i => ?_, fun v hv i => ?_⟩ <;> rw [nu] <;> by_contra hne
  · let S : Finset ν := {k | PowerSeries.constantCoeff (v k) ≠ 0}
    obtain ⟨i₀, hi₀, least⟩ := S.exists_min_image w ⟨i, by simp [S, hne]⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ least
    refine not_type γ o hi i₀ (e := 0) (by norm_num) fun s hs => ?_
    have := (nu _).1 (hv (weilToGalois s) i₀)
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sub, map_sum, map_mul, constantCoeff_taylor_localTwist₂, sub_eq_zero] at this
    rw [Finset.sum_eq_single i₀ (fun k _ hk => ?_) (by simp)] at this
    · have h1 : (γ.χ (𝒯.π (weilToGalois s)) : C) * ι (r (weilToGalois s) i₀ i₀) = 1 := mul_right_cancel₀ hi₀ (this.trans (one_mul _).symm)
      rw [h1]; simp [mono]
    by_cases h0 : PowerSeries.constantCoeff (v k) = 0
    · simp [h0]
    rw [tri _ _ _ (lt_of_le_of_ne (least k h0) fun e => hk (inj _ _ e).symm), mul_zero, zero_mul]
  · let S : Finset ν := {k | PowerSeries.constantCoeff (v k) ≠ 0}
    obtain ⟨i₀, hi₀, most⟩ := S.exists_max_image w ⟨i, by simp [S, hne]⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ most
    refine not_type γ o hi i₀ (e := 1) (by norm_num) fun s hs => ?_
    have := (nu _).1 (hv (weilToGalois s) i₀)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.map_apply, map_sub, map_sum, map_mul, constantCoeff_taylor_localTwist₂, sub_eq_zero] at this
    rw [Finset.sum_eq_single i₀ (fun k _ hk => ?_) (by simp)] at this
    · rw [mul_right_cancel₀ hi₀ ((mul_comm _ _).trans this), ctr_padicIntHom]
      exact congrArg _ (mono_one s hs).symm
    by_cases h0 : PowerSeries.constantCoeff (v k) = 0
    · simp [h0]
    rw [tri _ _ _ (lt_of_le_of_ne (most k h0) fun e => hk (inj _ _ e)), mul_zero, mul_zero]
end

end ArtinAllFieldsProofs.TwistRegularityAtCentre
