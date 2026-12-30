import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.DualForm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_main
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount
open GeneralLinearForms.Proofs₂.VanishingOrderOfProducts

theorem sl_sum {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Form k → (k →+* ℂ) → ArchimedeanParameterMultiset} (h : ArchimedeanParameterAssignment P) {ι : Type} [Fintype ι] (f : ι → Form k) (hf : ∀ i, Eigen (f i)) (τ : k →+* ℂ) :
    IsSymmetricInOpenHalfStrip (∑ i, P (f i) τ) := by
  refine ⟨?_, fun x hx => ?_⟩
  · unfold IsSignSymmetricList
    rw [multiset_map_finset_sum₁₉]
    exact Finset.sum_congr rfl fun i _ => syP h _ τ (hf i)
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    exact (h.re _ τ (hf i)).2.1 x hi

theorem half (hq : NumberFieldPlaces.St_q1) (hok : RankinSelbergIntegrals.St_ok0) (hpf : PairGroupings.CuspidalPairFactorData) (htw : ArchimedeanParameters.TwistedFormSatakeParameters) (hns : WhittakerExponentBound.TemperedWeakProductHasNoShifts) (hpair : WhittakerExponentBound.RankinSelbergPairContinuation) (hOZ : ArchimedeanParameters.RankinSelbergOrderOfVanishing) (heul : ArchimedeanConverse.QuadraticBaseChangeEulerProduct) (hcnt : ArchimedeanConverse.St_cnt)
    {F K : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [AdeleTopologyProperties K] {A A' μ' Φ π P T η κ}
    (E : Env (F := F) (K := K) A A' μ' Φ π P T η κ) (S : Finset (Pl F)) (hG : IsGoodRamificationSet K T S) (c d φ : Form F) (a b e : Sys F) (hc : Par c S a) (hd : Par d S b) (hφ : Par φ S e)
    (ht : c.IsTemperedAtAlmostAllPlaces) (hn : c.n * d.n < φ.n) {ι : Type} [Fintype ι] (f : ι → Form F) (g : ι → Sys F) (hg : ∀ i, Par (f i) S (g i)) (hs : ∀ v ∉ S, ten (b v) (e v) = ∑ i, g i v) :
    HasContinuationWithZeroOrders S (fun u => ten (ArchimedeanConverse.dbl κ (fun u => ten (a u) (b u)) u) (e u)) fun s => ∑ τ, pc (tR (P c τ) (∑ i, P (f i) τ)) s := by
  obtain ⟨hTS, N, S', hN, hUn⟩ := hG
  have h0 := E.pp.p0
  obtain ⟨Λ, hΛ, hLe⟩ := holo hq hok hpf htw E.f0.1 hns N T S hN.1 hN.2.2.2.1 hTS η κ E.odd.1 c d φ a b e hc hd hφ ht hn
  refine ⟨Λ, hΛ, ⟨2, hLe⟩, fun s₁ hs₁ => ?_⟩
  have hht : ∀ τ, ∀ x ∈ tR (P c τ) (∑ i, P (f i) τ), |x.2.re| < 1 := by
    intro τ x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_tR.1 hx
    have b1 := (h0.re c τ (eig hc)).2.1 y hy
    have b2 := (sl_sum h0 f (fun i => eig (hg i)) τ).2 z hz
    rw [abs_lt] at *
    simp only [Prod.snd_add, add_re]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  show ((∑ τ, pc (tR (P c τ) (∑ i, P (f i) τ)) s₁ : ℕ) : ℕ∞) ≤ _
  rw [Finset.sum_congr rfl fun τ _ => (hcnt _ s₁ hs₁).2 (hht τ)]
  by_cases h1 : 1 ≤ s₁.re
  · rw [Finset.sum_eq_zero fun τ _ => Multiset.count_eq_zero.2 fun hm => ?_]
    · simp
    · have := hht τ _ hm
      simp only [neg_re, abs_neg] at this
      linarith [le_abs_self s₁.re]
  · push Not at h1
    obtain ⟨Dc, α, hα1, hα2, hα3⟩ := lift E.f0.2 A Φ π P N S S' E.h2 E.pp hN c a hc
    choose D β hβ1 hβ2 hβ3 using fun l => lift E.f0.2 A Φ π P N S S' E.h2 E.pp hN (f l) (g l) (hg l)
    choose H u hH1 hH2 using fun l i j => hpair K (Dc.f i) ((D l).f j) S' (α i) (β l j) (hα1 i) (hβ1 l j)
    have hE : ∀ l, IsEuler S (fun v => eulerFactorPolynomial (ten (ArchimedeanConverse.dbl κ a v) (g l v))) fun s => ∏ i, ∏ j, H l i j s / (s - 1 - u l i j * I) :=
      fun l => heul F K T S S' κ a (g l) _ _ α (β l) _ E.ql hTS (placesOver_of_compatible_placeSets hN) hα2 (hβ2 l) (fun i j => hH2 l i j)
    have hE2 := euler_prod S _ _ hE
    have hE3 := euler_congr (γ' := fun v => ∑ l, ten (ArchimedeanConverse.dbl κ a v) (g l v)) (fun v hv => ten_add_map_mul_eq_sum _ _ _ _ _ (hs v hv)) hLe
    have hord := ordersOn (J := Σ l : ι, Fin Dc.r × Fin (D l).r) Λ (fun x => H x.1 x.2.1 x.2.2) (fun x => u x.1 x.2.1 x.2.2) hΛ
      (fun x => hH1 _ _ _) (fun s hs' => by
        rw [(hE3 s hs').unique (hE2 s hs'), Fintype.prod_sigma]
        simp only [Fintype.prod_prod_type]) s₁ (by linarith) h1
    have hoz : ∀ x : (Σ l : ι, Fin Dc.r × Fin (D l).r),
        ((∑ w, (tR (Φ (Dc.f x.2.1) w) (Φ ((D x.1).f x.2.2) w)).count (0, -s₁) : ℕ) : ℕ∞) ≤ analyticOrderAt (H x.1 x.2.1 x.2.2) s₁ :=
      fun x => hOZ K (InfinitePlace K) A' μ' Φ E.sd E.ph _ _ S' _ _ _ _ s₁ hUn (hα1 _) (hβ1 _ _) (hH1 _ _ _) (hH2 _ _ _) hs₁ h1
    have hc1 : ∀ τ, (tR (P c τ) (∑ i, P (f i) τ)).count (0, -s₁)
        = ∑ x : (Σ l : ι, Fin Dc.r × Fin (D l).r), (tR (Φ (Dc.f x.2.1) (π τ)) (Φ ((D x.1).f x.2.2) (π τ))).count (0, -s₁) := by
      intro τ
      rw [hα3, tR_sum_right]
      simp only [hβ3, tR_sum_left]
      simp only [tR_sum_right, Multiset.count_sum', Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun τ _ => hc1 τ, Finset.sum_comm,
      Finset.sum_congr rfl fun x _ => Equiv.sum_comp π fun w => (tR (Φ (Dc.f x.2.1) w) (Φ ((D x.1).f x.2.2) w)).count (0, -s₁), Nat.cast_sum]
    exact (Finset.sum_le_sum fun x _ => hoz x).trans hord

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → PairGroupings.CuspidalPairFactorData → ArchimedeanParameters.TwistedFormSatakeParameters → WhittakerExponentBound.TemperedWeakProductHasNoShifts → WhittakerExponentBound.RankinSelbergPairContinuation → ArchimedeanParameters.RankinSelbergOrderOfVanishing → ArchimedeanConverse.QuadraticBaseChangeEulerProduct → ArchimedeanConverse.St_cnt → TwistsAndConjugates.ConjugateFormExists → RankinSelbergIntegrals.St_herm → GammaPoleCount.St_main := by
  intro hq hok hpf htw hns hpair hOZ heul hcnt hcj hh F K _ _ _ _ _ _ _ _ _ _ _ A A' μ' Φ π P T η κ E S c d φ a b e hG hc hd hφ htc htd hn
  have h0 := E.pp.p0
  obtain ⟨N, S', hN, -⟩ := hG.2
  obtain ⟨Y, g, hg, hs⟩ := prodF E.f0.1 hns N S hN.1 hN.2.2.2.1 d φ b e hd hφ htd
  refine ⟨fun τ => ∑ i, P (Y.f i) τ, fun τ => ⟨sl_sum h0 _ (fun i => eig (hg i)) τ, ?_⟩,
    half hq hok hpf htw hns hpair hOZ heul hcnt E S hG c d φ a b e hc hd hφ htc hn Y.f g hg hs, ?_⟩
  · have hPd : ArchimedeanConverse.IsProductDecomposition₄ S d φ b e (Finset.univ.val.map fun i => ((0 : ℝ), Y.f i, g i)) := by
      refine ⟨hd, hφ, ?_, fun v hv => ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
        exact hg i
      · rw [hs v hv]
        unfold shiftedSatakeUnion; rw [Multiset.bind_map]; simp; rfl
    rw [← E.ad τ S d φ b e _ hPd]
    unfold lsm; rw [Multiset.bind_map]; simp [shR]; rfl
  · obtain ⟨c', c1, c2, c3, c4⟩ := dual hq hcj hh h0 c S a hc
    obtain ⟨d', d1, d2, -, -⟩ := dual hq hcj hh h0 d S b hd
    obtain ⟨φ', p1, p2, -, -⟩ := dual hq hcj hh h0 φ S e hφ
    choose f' _ f2 _ f4 using fun i => dual hq hcj hh h0 (Y.f i) S (g i) (hg i)
    have := half hq hok hpf htw hns hpair hOZ heul hcnt E S hG c' d' φ' _ _ _ c2 d2 p2 (c3 htc) (by rw [c1, d1, p1]; exact hn) f' _ f2
      (fun v hv => by rw [← tensorMultiset_map_inv, hs v hv, multiset_map_finset_sum₁₉])
    have e1 : ∀ τ, tR (P c' τ) (∑ i, P (f' i) τ) = dualParameter (tR (P c τ) (∑ i, P (Y.f i) τ)) := fun τ => by
      rw [dualParameter_tensor, c4]
      simp only [f4, dualParameter, multiset_map_finset_sum₁₉]
    simp only [e1] at this
    refine OH_congr_of_eq_outside (fun v hv => ?_) this
    have hκ : (κ v)⁻¹ = κ v := by rcases E.ql v (fun h => hv (hG.1 h)) with e | e <;> simp [e.1]
    simp only [ArchimedeanConverse.dbl, Multiset.map_add, ← tensorMultiset_map_inv, Multiset.map_map, Function.comp_def, mul_inv, hκ]

end GeneralLinearForms.Proofs₂.GammaPoleCount_main
