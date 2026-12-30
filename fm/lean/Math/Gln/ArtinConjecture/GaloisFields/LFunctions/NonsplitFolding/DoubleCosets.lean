import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.IwasawaHaarMeasure
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5y_fold

theorem out_eq {G E : Type} [Group G] (K : Subgroup G) (f : G → E) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : G) :
    f (g : G ⧸ K).out = f g := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [hk, hf g k k.2]

section coset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem quot_countable (K : Subgroup G) (hK : IsOpen (K : Set G)) : Countable (G ⧸ K) := by
  have := QuotientGroup.discreteTopology hK
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

theorem cont_of_right {E : Type} [TopologicalSpace E] (K : Subgroup G) (hK : IsOpen (K : Set G)) (f : G → E)
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) : Continuous f := by
  have := QuotientGroup.discreteTopology hK
  rw [show f = (fun q : G ⧸ K => f q.out) ∘ ((↑) : G → G ⧸ K) from funext fun g => (out_eq K f hf g).symm]
  exact continuous_of_discreteTopology.comp QuotientGroup.continuous_mk

variable (μ : Measure G) [μ.IsHaarMeasure]

theorem fibre_meas (K : Subgroup G) (q : G ⧸ K) : μ (((↑) : G → G ⧸ K) ⁻¹' {q}) = μ K := by
  have e : ((↑) : G → G ⧸ K) ⁻¹' {q} = (fun g => q.out⁻¹ * g) ⁻¹' (K : Set G) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  rw [e, measure_preimage_mul]

theorem coset_lint (K : Subgroup G) (hK : IsOpen (K : Set G)) (f : G → ℝ≥0∞)
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) : ∫⁻ g, f g ∂μ = ∑' q : G ⧸ K, f q.out * μ K := by
  have := quot_countable K hK
  have := QuotientGroup.discreteTopology hK
  let S : G ⧸ K → Set G := fun q => ((↑) : G → G ⧸ K) ⁻¹' {q}
  have hS : ∀ q, MeasurableSet (S q) := fun q =>
    ((isOpen_discrete ({q} : Set (G ⧸ K))).preimage QuotientGroup.continuous_mk).measurableSet
  have hU : (⋃ q, S q) = Set.univ := Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨(g : G ⧸ K), rfl⟩
  have hd : Pairwise (Function.onFun Disjoint S) := fun a b h =>
    (Set.disjoint_singleton.2 h).preimage _
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hS hd]
  refine tsum_congr fun q => ?_
  have hm : μ (S q) = μ K := fibre_meas μ K q
  rw [setLIntegral_congr_fun (hS q) (fun g hg => show f g = f q.out by
    rw [← (show (g : G ⧸ K) = q from hg), out_eq K f hf]), setLIntegral_const, hm]

theorem coset_int (K : Subgroup G) (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (f : G → ℂ)
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) :
    (Integrable f μ → Summable fun q : G ⧸ K => f q.out) ∧
    ((Summable fun q : G ⧸ K => f q.out) → Integrable f μ) ∧
    (Integrable f μ → ∫ g, f g ∂μ = ((μ K).toReal : ℂ) * ∑' q : G ⧸ K, f q.out) := by
  have := quot_countable K hK
  have := QuotientGroup.discreteTopology hK
  have p0 : μ K ≠ 0 := (hK.measure_pos μ ⟨1, K.one_mem⟩).ne'
  have p1 : μ K ≠ ⊤ := hKc.measure_lt_top.ne
  have hl := coset_lint μ K hK (fun g => ‖f g‖ₑ) fun g k hk => by rw [hf g k hk]
  refine ⟨fun hi => ?_, fun hs => ?_, fun hi => ?_⟩
  · have h : ∫⁻ g, ‖f g‖ₑ ∂μ ≠ ⊤ := hi.2.ne
    rw [hl, ENNReal.tsum_mul_right] at h
    refine Summable.of_norm ?_
    have h' : ∑' q : G ⧸ K, ‖f q.out‖ₑ ≠ ⊤ := fun e => h (by rw [e, ENNReal.top_mul p0])
    simpa using ENNReal.summable_toReal h'
  · refine ⟨(cont_of_right K hK f hf).aestronglyMeasurable, ?_⟩
    show ∫⁻ g, ‖f g‖ₑ ∂μ < ⊤
    rw [hl, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ?_) hKc.measure_lt_top
    simp only [← ofReal_norm_eq_enorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs.norm]
    exact ENNReal.ofReal_ne_top
  · let S : G ⧸ K → Set G := fun q => ((↑) : G → G ⧸ K) ⁻¹' {q}
    have hS : ∀ q, MeasurableSet (S q) := fun q =>
      ((isOpen_discrete ({q} : Set (G ⧸ K))).preimage QuotientGroup.continuous_mk).measurableSet
    have hU : (⋃ q, S q) = Set.univ := Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨(g : G ⧸ K), rfl⟩
    have hd : Pairwise (Function.onFun Disjoint S) := fun a b h =>
      (Set.disjoint_singleton.2 h).preimage _
    rw [← setIntegral_univ, ← hU, integral_iUnion hS hd hi.integrableOn, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    have hm : μ (S q) = μ K := fibre_meas μ K q
    rw [setIntegral_congr_fun (hS q) (fun g hg => show f g = f q.out by
      rw [← (show (g : G ⧸ K) = q from hg), out_eq K f hf]), setIntegral_const, Complex.real_smul, measureReal_def, hm]

end coset

section double
variable {G H : Type} [Group G] [Group H] (i : H →* G) (K : Subgroup G)

def Dbl (a b : G) : Prop := ∃ h : H, ∃ k ∈ K, b = i h * a * k

theorem Dbl.refl (a : G) : Dbl i K a a := ⟨1, 1, K.one_mem, by simp⟩
theorem Dbl.symm {a b : G} : Dbl i K a b → Dbl i K b a := fun ⟨h, k, hk, e⟩ =>
  ⟨h⁻¹, k⁻¹, K.inv_mem hk, by subst e; simp [mul_assoc]⟩
theorem Dbl.trans {a b c : G} : Dbl i K a b → Dbl i K b c → Dbl i K a c := fun ⟨h, k, hk, e⟩ ⟨h', k', hk', e'⟩ =>
  ⟨h' * h, k * k', K.mul_mem hk hk', by subst e e'; simp [mul_assoc]⟩

def rep (a : G) : G := @Classical.epsilon G ⟨a⟩ (fun b => Dbl i K a b)

theorem rep_spec (a : G) : Dbl i K a (rep i K a) :=
  Classical.epsilon_spec (p := fun b => Dbl i K a b) ⟨a, Dbl.refl i K a⟩

theorem rep_eq {a b : G} (h : Dbl i K a b) : rep i K a = rep i K b := by
  have e : (fun c => Dbl i K a c) = fun c => Dbl i K b c :=
    funext fun c => propext ⟨fun h' => h.symm.trans i K h', fun h' => h.trans i K h'⟩
  unfold rep
  rw [e]

theorem reps (S : Finset G) : ∃ A : Finset G, (∀ g ∈ A, ∀ g' ∈ A, Dbl i K g g' → g = g') ∧
    ∀ s ∈ S, ∃ g ∈ A, Dbl i K g s := by
  classical
  refine ⟨S.image (rep i K), fun g hg g' hg' h => ?_, fun s hs =>
    ⟨rep i K s, Finset.mem_image_of_mem _ hs, (rep_spec i K s).symm⟩⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hg'
  exact rep_eq i K (((rep_spec i K a).trans i K h).trans i K (rep_spec i K b).symm)

def stab (g : G) : Subgroup H := (K.comap ((MulAut.conj g⁻¹).toMonoidHom)).comap i

theorem mem_stab {g : G} {h : H} : h ∈ stab i K g ↔ g⁻¹ * i h * g ∈ K := by
  simp [stab, MulAut.conj_apply]

theorem glue (A : Finset G) (hA : ∀ g ∈ A, ∀ g' ∈ A, Dbl i K g g' → g = g') (f : G → ℂ)
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (hsupp : ∀ a, f a ≠ 0 → ∃ g ∈ A, Dbl i K g a)
    (hs : ∀ g ∈ A, Summable fun q : H ⧸ stab i K g => f (i q.out * g)) :
    Summable (fun q : G ⧸ K => f q.out) ∧
      ∑' q : G ⧸ K, f q.out = ∑ g ∈ A, ∑' q : H ⧸ stab i K g, f (i q.out * g) := by
  let j : (Σ g : A, H ⧸ stab i K g.1) → G ⧸ K := fun p => ((i p.2.out * p.1.1 : G) : G ⧸ K)
  have hj : Function.Injective j := by
    rintro ⟨⟨g, hg⟩, q⟩ ⟨⟨g', hg'⟩, q'⟩ e
    have e' : (i q.out * g)⁻¹ * (i q'.out * g') ∈ K := QuotientGroup.eq.1 e
    have : g = g' := hA g hg g' hg' ⟨q'.out⁻¹ * q.out, _, e', by simp [mul_assoc]⟩
    subst this
    have : q = q' := by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      refine QuotientGroup.eq.2 ((mem_stab i K).2 ?_)
      simpa [mul_assoc] using e'
    rw [this]
  have hval : ∀ p, f (j p).out = f (i p.2.out * p.1.1) := fun p => out_eq K f hf _
  have h0 : ∀ q ∉ Set.range j, f q.out = 0 := fun q hq => by
    by_contra hne
    obtain ⟨g, hg, h, k, hk, e⟩ := hsupp _ hne
    refine hq ⟨⟨⟨g, hg⟩, (h : H ⧸ stab i K g)⟩, ?_⟩
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (stab i K g) h
    have hs' := (mem_stab i K).1 s.2
    show ((i (h : H ⧸ stab i K g).out * g : G) : G ⧸ K) = q
    rw [← QuotientGroup.out_eq' q, e, hs, QuotientGroup.eq]
    have := K.mul_mem (K.inv_mem hs') hk
    simpa [mul_assoc] using this
  have hSig : Summable fun p => f (j p).out := by
    simp only [hval]
    refine Summable.of_norm ((summable_sigma_of_nonneg fun p => norm_nonneg _).2
      ⟨fun g => (hs g.1 g.2).norm, Summable.of_finite⟩)
  refine ⟨(hj.summable_iff h0).1 hSig, ?_⟩
  rw [← hj.tsum_eq (f := fun q : G ⧸ K => f q.out) (fun q hq => by_contra fun h => hq (h0 q h)),
    hSig.tsum_sigma, tsum_fintype]
  simp only [hval]
  exact Finset.sum_coe_sort A fun g => ∑' q : H ⧸ stab i K g, f (i q.out * g)

end double

section beta
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]

theorem exists_beta (ν : Measure V) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] (P : V → G) (hc : Continuous P)
    (hP : ∀ C : Set G, IsCompact C → IsCompact (P ⁻¹' C)) (v₁ : V) (h1 : P v₁ = 1)
    (hmul : ∀ v w, ∃ z, P z = P v * P w) (hinv : ∀ v, ∃ z, P z = (P v)⁻¹)
    (hr : ∀ (w : V) (g : G → ℝ≥0∞), Measurable g → ∫⁻ v, g (P v * P w) ∂ν = ∫⁻ v, g (P v) ∂ν)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) :
    ∃ β : G → ℝ, (∀ a, 0 ≤ β a) ∧ (∀ a, ∀ k ∈ K, β (a * k) = β a) ∧
      ∀ a, Integrable (fun v => β (P v * a)) ν ∧ ∫ v, β (P v * a) ∂ν = 1 := by
  classical
  let R : G → G → Prop := fun a b => ∃ w, ∃ k ∈ K, b = P w * a * k
  have rs : ∀ {a b}, R a b → R b a := fun {a b} ⟨w, k, hk, e⟩ => by
    obtain ⟨z, hz⟩ := hinv w
    exact ⟨z, k⁻¹, K.inv_mem hk, by subst e; rw [hz]; simp [mul_assoc]⟩
  have rt : ∀ {a b c}, R a b → R b c → R a c := fun {a b c} ⟨w, k, hk, e⟩ ⟨w', k', hk', e'⟩ => by
    obtain ⟨z, hz⟩ := hmul w' w
    exact ⟨z, k * k', K.mul_mem hk hk', by subst e e'; rw [hz]; simp [mul_assoc]⟩
  let r : G → G := fun a => @Classical.epsilon G ⟨a⟩ (R a)
  have r1 : ∀ a, R a (r a) := fun a => Classical.epsilon_spec (p := R a) ⟨a, v₁, 1, K.one_mem, by simp [h1]⟩
  have r2 : ∀ {a b}, R a b → r a = r b := fun {a b} h => by
    have e : R a = R b := funext fun c => propext ⟨fun h' => rt (rs h) h', fun h' => rt h h'⟩
    simp only [r, e]
  let T : G → Set G := fun b => (fun a => b⁻¹ * a) ⁻¹' (K : Set G)
  have To : ∀ b, IsOpen (T b) := fun b => hK.preimage (continuous_const_mul _)
  let Z : G → ℝ≥0∞ := fun b => ν ((fun v => P v * b) ⁻¹' T b)
  have Zpos : ∀ b, Z b ≠ 0 := fun b =>
    (((To b).preimage (hc.mul continuous_const)).measure_pos ν ⟨v₁, by simp [T, h1]⟩).ne'
  have Ztop : ∀ b, Z b ≠ ⊤ := fun b => by
    refine ne_top_of_le_ne_top (hP _ (hKc.image ((continuous_const_mul b).mul continuous_const :
      Continuous fun k => b * k * b⁻¹))).measure_lt_top.ne (measure_mono fun v hv => ?_)
    exact ⟨b⁻¹ * (P v * b), hv, by simp [mul_assoc]⟩
  let β : G → ℝ := fun a => (T (r a)).indicator (fun _ => (Z (r a)).toReal⁻¹) a
  refine ⟨β, fun a => Set.indicator_nonneg (fun _ _ => inv_nonneg.2 ENNReal.toReal_nonneg) _, fun a k hk => ?_,
    fun a => ?_⟩
  · have e : r (a * k) = r a := r2 ⟨v₁, k⁻¹, K.inv_mem hk, by simp [h1]⟩
    have h : a * k ∈ T (r a) ↔ a ∈ T (r a) := by
      simp only [T, Set.mem_preimage, SetLike.mem_coe, ← mul_assoc]
      exact K.mul_mem_cancel_right hk
    simp only [β, e, Set.indicator_apply, h]
  · obtain ⟨w, k, hk, e⟩ := r1 a
    have er : ∀ v, r (P v * a) = r a := fun v => (r2 ⟨v, 1, K.one_mem, by simp⟩).symm
    set b := r a with hb
    have hS : MeasurableSet ((fun v => P v * a) ⁻¹' T b) :=
      ((To b).preimage (hc.mul continuous_const)).measurableSet
    have hv : ν ((fun v => P v * a) ⁻¹' T b) = Z b := by
      have hm : MeasurableSet ((fun g => g * b) ⁻¹' T b) := ((To b).preimage (continuous_mul_const b)).measurableSet
      have h' := hr w (((fun g => g * a) ⁻¹' T b).indicator 1)
        (measurable_one.indicator ((To b).preimage (continuous_mul_const a)).measurableSet)
      rw [← lintegral_indicator_one hS]
      have e0 : ((fun v => P v * a) ⁻¹' T b).indicator (1 : V → ℝ≥0∞) =
          fun v => ((fun g => g * a) ⁻¹' T b).indicator 1 (P v) := rfl
      rw [e0]
      refine h'.symm.trans ?_
      show _ = ν ((fun v => P v * b) ⁻¹' T b)
      have hb' : MeasurableSet ((fun v => P v * b) ⁻¹' T b) := ((To b).preimage (hc.mul continuous_const)).measurableSet
      rw [← lintegral_indicator_one hb']
      refine lintegral_congr fun v => ?_
      have : P v * P w * a ∈ T b ↔ P v * b ∈ T b := by
        simp only [T, Set.mem_preimage, SetLike.mem_coe]
        rw [← K.mul_mem_cancel_right (y := b⁻¹ * (P v * P w * a)) hk,
          show b⁻¹ * (P v * P w * a) * k = b⁻¹ * (P v * b) by rw [e]; group]
      simp only [Set.indicator_apply, Set.mem_preimage, this, Pi.one_apply]
    have hf : (fun v => β (P v * a)) =
        ((fun v => P v * a) ⁻¹' T b).indicator fun _ => (Z b).toReal⁻¹ := by
      funext v
      simp only [β, er, Set.indicator_apply, Set.mem_preimage, ← hb]
    rw [hf]
    refine ⟨(integrable_indicator_iff hS).2 (integrableOn_const (by rw [hv]; exact Ztop b)), ?_⟩
    rw [integral_indicator_const _ hS, measureReal_def, hv, smul_eq_mul,
      mul_inv_cancel₀ (ENNReal.toReal_pos (Zpos b) (Ztop b)).ne']

end beta

end ArtinGaloisProofs.a5y_fold
