import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.LocalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.LanglandsGroupStatements.Pair
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

theorem under_rat (w : Pl ℚ) : w.under (𝓞 ℚ) = w ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  obtain ⟨h0, h⟩ := (numberFieldPlaces_aux_holds ℚ ℚ).2.2 w
  have e : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := by simp only [q] at h; exact_mod_cast h
  have f := (e ▸ (deg_prime w).1).eq_one_of_pow
  rw [f, pow_one] at e
  exact ⟨(Descent.inv_norm _).symm.trans ((congrArg _ e.symm).trans (Descent.inv_norm w)), f⟩
theorem ind_rat (γ : Sys ℚ) : inductionToRat γ = γ := funext fun v => by
  have : Polynomial.nthRoots 1 = fun z : ℂ => ({z} : Multiset ℂ) := funext fun z => by simp [Polynomial.nthRoots]
  rw [inductionToRat_eq_sum_nthRoots (T := fun w => {w}) (fun w v => Finset.mem_singleton.trans (iff_of_eq (congrArg (· = w) (under_rat v).1.symm))), Finset.sum_singleton]
  refine (congrArg (fun f => (γ v).bind (Polynomial.nthRoots f)) (under_rat v).2).trans ?_
  simpa [this] using Multiset.bind_singleton (s := γ v) id
theorem over_rat {P S : Finset (Pl ℚ)} (h : Over P S) : S = P := Finset.ext fun w => (h w).trans (iff_of_eq (congrArg (· ∈ P) (under_rat w).1))
theorem q_rat {ℓ : ℕ} (p : ℓ.Prime) (v : Pl ℚ) (h : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) : q v = ℓ :=
  congrArg Nat.cast ((Nat.prime_dvd_prime_iff_eq (deg_prime v).1 p).1 (((deg_prime v).2 ℓ).1 h))
theorem q_gauss {ℓ : ℕ} (p : ℓ.Prime) (e : ℓ % 4 = 1) (v : Pl GaussianRationalField) (h : (ℓ : 𝓞 GaussianRationalField) ∈ v.asIdeal) : q v = ℓ := by
  have := Fact.mk p
  have := FormsAsCovers.Close.cyclotomic
  have := v.isPrime
  have : v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := ⟨(Int.ideal_span_isMaximal_of_prime ℓ).eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top)
    ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using h))⟩
  have d := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 4) ℓ GaussianRationalField v.asIdeal fun d => by
    have := Nat.le_of_dvd (by norm_num) d
    have := p.two_le
    omega
  rw [← ZMod.natCast_mod, e, Nat.cast_one, orderOf_one] at d
  rw [q, ← v.asIdeal.pow_inertiaDeg ℓ, d, pow_one]
theorem deg_gauss : Module.finrank ℚ GaussianRationalField = 2 := FormsAsCovers.Close.isImaginaryQuadratic.degree

variable {P : Finset (Pl ℚ)} {S : Finset (Pl K)} {α β : Sys K} {γ : Sys ℚ} {n : ℕ}
theorem ind_at (o : Over P S) (e : ∀ w ∉ S, α w = β w) : ∀ p ∉ P, inductionToRat α p = inductionToRat β p := fun p hp =>
  (s_InducedParameters_St_prj ℚ K p α).2.2.2.1 β fun w hw => e w fun c => hp (hw ▸ (o w).1 c)
theorem prj {p : Pl ℚ} (h : ∀ z ∈ γ p, ‖z‖ = 1) : inductionToRat (tn α (res K γ)) p = tn (inductionToRat α) γ p :=
  (s_InducedParameters_St_prj ℚ K p α).1 γ fun c => by simpa using h 0 c
theorem res_at {w : Pl K} (h : (γ (w.under (𝓞 ℚ))).card = n ∧ ∀ z ∈ γ (w.under (𝓞 ℚ)), ‖z‖ = 1) : (res K γ w).card = n ∧ ∀ z ∈ res K γ w, ‖z‖ = 1 :=
  ⟨by simpa [res] using h.1, fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, h.2 y hy, one_pow]⟩
variable (K) in
theorem ind_card : ∃ P₀ : Finset (Pl ℚ), ∀ p ∉ P₀, ∀ (n : ℕ) (α : Sys K), (∀ w, w.under (𝓞 ℚ) = p → (α w).card = n ∧ ∀ z ∈ α w, ‖z‖ = 1) →
    (inductionToRat α p).card = n * Module.finrank ℚ K ∧ ∀ z ∈ inductionToRat α p, ‖z‖ = 1 := by
  obtain ⟨P, hP, -⟩ := number_field_places_third_quadratic_statement ℚ (discr K : 𝓞 ℚ) (Int.cast_ne_zero.2 (discr_ne_zero K))
  choose T _ hT using (degs K).fib
  refine ⟨P, fun p hp n α h => ⟨(((s_InducedParameters_St_prj ℚ K p α).2.2.2.2 n fun w hw => (h w hw).1).2.2 fun c => hp ((hP p).2 c)).trans (mul_comm ..), fun z hz => ?_⟩⟩
  rw [inductionToRat_eq_sum_nthRoots hT] at hz
  obtain ⟨w, hw, hz⟩ := Multiset.mem_sum.1 hz
  obtain ⟨y, hy, hz⟩ := Multiset.mem_bind.1 hz
  have f := ((numberFieldPlaces_aux_holds ℚ K).2.2 w).1
  have := (h w ((hT p w).1 hw)).2 y hy
  rwa [← (Polynomial.mem_nthRoots f).1 hz, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) f.ne'] at this

theorem rk_chr {e : Pl K → ℂ} (h : Chr e) : IsCuspidalSystemOfRank ∅ 1 (ch e) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨v, -⟩ := (degs K).inf.exists
  exact ⟨f, (hf v (by simp)).1.symm, hf⟩
theorem tw_eq (α : Sys K) (e : Pl K → ℂ) : tw α e = tn (ch e) α := funext fun v => by simp [tw, tn, ten, ch, mul_comm]
theorem one_tensorSystem (α : Sys K) : tn one α = α := funext fun _ => one_tensor _
theorem powerSum_tensor₆ (j : ℕ) (a b : Multiset ℂ) : FunctorialLifts₂.ps j (ten a b) = FunctorialLifts₂.ps j a * FunctorialLifts₂.ps j b := by
  simp [FunctorialLifts₂.ps, ten, Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
theorem trace_tensorSystem (α β : Sys K) (v : Pl K) : tr (tn α β) v = tr α v * tr β v := by
  simpa [FunctorialLifts₂.ps, tr, tn] using powerSum_tensor₆ 1 (α v) (β v)
theorem Has.congr {Y : RealIsobaricSum K} (h : Has Y α) (e : α =ᶠ[cofinite] β) : Has Y β := ⟨h.1, (h.2.and e).mono fun _ h => h.2 ▸ h.1⟩
theorem big_of {Y : RealIsobaricSum K} {N : ℕ} (h : Has Y α) (e : ∀ v ∉ S, lr α v = α v ∧ (α v).card = N ∧ ∀ z ∈ α v, ‖z‖ = 1) (l : ∀ i, n < (Y.f i).n) : Big S n N α := by
  obtain ⟨v, -, s, hv⟩ := ((degs K).inf.and_eventually (h.2.and (ev_notMem S))).exists
  have r : N = Y.rank := (e v hv).2.1.symm.trans (LocalInverseRoots.sat (unr K) h s).2.1
  obtain ⟨c, F⟩ := s_unr K S Y α h fun v hv => by rw [(e v hv).1, ← r]; exact (e v hv).2
  exact ⟨_, c, _, F.congr fun v hv => (e v hv).1, l, r.ge⟩
theorem big_zero (h : IsWeaklyAutomorphic α) (e : ∀ᶠ v in cofinite, (α v).card = n) : ∃ S, Big S 0 n α := by
  obtain ⟨S, r, c, d, F⟩ := fam_of h
  obtain ⟨v, -, s, hv⟩ := ((degs K).inf.and_eventually (e.and (ev_notMem S))).exists
  exact ⟨S, r, c, d, F, fun i => (F.1 i).pos, ((F.card v hv).1.symm.trans s).le⟩
theorem exists_cuspidal_of_norm_one (h : IsWeaklyAutomorphic α) (i : HasMeanInnerProduct (tr α) (tr α) 1) : ∃ S, IsUnimodularCuspidalOff S α := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  rcases r with _ | r
  · exact (one_ne_zero (unique i (hasDirichletMean_zero_of_eventually_zero ((ev_notMem S).mono fun v hv => by simp [tr, e v hv])))).elim
  have z := (Descent.Part.two (hc 0).wa (IsWeaklyAutomorphic.sum Finset.univ (fun i : Fin r => c i.succ) fun i _ => (hc _).wa)
    ((ev_notMem S).mono fun v hv => by simp [e v hv, Fin.sum_univ_succ]) i).resolve_left (Descent.Part.ne (hc 0))
  obtain ⟨⟨f, hf⟩, h1⟩ := hc 0
  refine (exists_par_cus_of_eventually_sat (f := f) (((ev_notMem S).and z).mono fun v ⟨hv, z⟩ => ?_)).imp fun _ h => h.2
  rw [e v hv, Fin.sum_univ_succ, ← Finset.sum_apply, z, Pi.zero_apply, add_zero]
  exact ⟨hf v hv, h1 v hv⟩
theorem zero_lr (h : IsWeaklyAutomorphic α) (v) : 0 ∉ lr α v := by
  obtain ⟨_, _, -, -, p⟩ := (s_lr K (unr K)).ex α h v
  simpa using p 0

theorem lr_res [IsGalois ℚ K] {τ : Sys ℚ} (hτ : IsCuspidalSystemOfRank P n τ) (c : IsUnimodularCuspidalOff S (res K τ)) (h : ∀ e, Chr e → IsWeaklyAutomorphic (inductionToRat (ch e : Sys K)) ∧ IsWeaklyAutomorphic (tn (inductionToRat (ch e : Sys K)) τ))
    {w : Pl K} (hw : w.under (𝓞 ℚ) ∉ P) : lr (res K τ) w = res K τ w := by
  refine sep_at (fun z => (Multiset.mem_add.1 z).elim (zero_lr c.wa w) fun z => by simpa using (res_at (hτ.card _ hw)).2 0 z) fun e he => ?_
  have ae : tn (inductionToRat (ch e : Sys K)) τ =ᶠ[cofinite] inductionToRat (tw (res K τ) e) := (ev_notMem P).mono fun p hp => by rw [tw_eq, prj (hτ.card p hp).2]
  obtain ⟨m, hm⟩ := rk_of (((was K).tw S _ e he).2 c)
  rw [← LocalRootsTwistInduction.twist (s_lr K (unr K)) _ e c.wa he, ← (local_factors_product_induction K S m _ hm).2 ((h e he).2.congr ae), ← (s_lr ℚ (unr ℚ)).congr _ _ ae,
    (local_factors_product_induction ℚ P n τ hτ).1 _ (h e he).1 (h e he).2 _ hw, (local_factors_product_induction K ∅ 1 _ (rk_chr he)).2 (h e he).1, funext fun v => (rk_chr he).lr v (by simp), tw_eq, prj (hτ.card _ hw).2]
  rfl

end GeneralLinearForms.NoTransfers
