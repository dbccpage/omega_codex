import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.ProductDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_main
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount
open GeneralLinearForms.Proofs₂.VanishingOrderOfProducts

theorem multiset_map_finset_sum₁₉ {α β ι : Type} (f : α → β) (s : Finset ι) (m : ι → Multiset α) : (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) m s

variable {k : Type} [Field k] [NumberField k]

theorem exists_holomorphic_partialL_of_rank_lt (hq : NumberFieldPlaces.St_q1) (hok : RankinSelbergIntegrals.St_ok0) (hpf : PairGroupings.CuspidalPairFactorData) (f g : Form k) (S : Finset (Pl k)) (a b : Sys k) (hf : Par f S a) (hg : Par g S b) (hn : f.n < g.n) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧ IsEuler S (fun v => eulerFactorPolynomial (ten (a v) (b v))) H := by
  obtain ⟨H, u, m, ⟨hm, hH, hE⟩, hP, -⟩ := hpf satakeSystemTheory hok k S a b ⟨f, hf⟩ ⟨g, hg⟩
  have := (hq k).2.1
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  have h0 : m = 0 := by
    by_contra h
    have := congrArg Multiset.card (hP.1 (by omega) v hv)
    rw [Multiset.card_map, Multiset.card_map, (hf v hv).1, (hg v hv).1] at this
    omega
  subst h0
  exact ⟨H, hH, by simpa using hE⟩

theorem euler_congr {S : Finset (Pl k)} {γ γ' : Sys k} {H : ℂ → ℂ} (h : ∀ v ∉ S, γ v = γ' v) (hE : IsEuler S (fun v => eulerFactorPolynomial (γ v)) H) : IsEuler S (fun v => eulerFactorPolynomial (γ' v)) H := by
  intro s hs
  have := hE s hs
  rwa [show (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v.1) (qs v.1 s))⁻¹) = fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ' v.1) (qs v.1 s))⁻¹ from funext fun v => by rw [h v.1 v.2]] at this

theorem OH_congr_of_eq_outside {S : Finset (Pl k)} {γ γ' : Sys k} {n : ℂ → ℕ} (h : ∀ v ∉ S, γ v = γ' v) (hE : HasContinuationWithZeroOrders S γ n) : HasContinuationWithZeroOrders S γ' n := by
  obtain ⟨H, h1, ⟨σ, h2⟩, h3⟩ := hE
  refine ⟨H, h1, ⟨σ, fun s hs => ?_⟩, h3⟩
  have := h2 s hs
  rwa [show (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v.1) (qs v.1 s))⁻¹) = fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ' v.1) (qs v.1 s))⁻¹ from funext fun v => by rw [h v.1 v.2]] at this

theorem holo (hq : NumberFieldPlaces.St_q1) (hok : RankinSelbergIntegrals.St_ok0) (hpf : PairGroupings.CuspidalPairFactorData) (htw : ArchimedeanParameters.TwistedFormSatakeParameters) (h0 : LiftsAndProducts) (hns : WhittakerExponentBound.TemperedWeakProductHasNoShifts) [IsTotallyReal k] (N : ℕ) (T S : Finset (Pl k))
    (hN : N ≠ 0) (hS : ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) (hT : T ⊆ S) (η : Form k) (κ : Pl k → ℂ) (hη : Par η T (SatakeSystemBackground.ch κ)) (c d φ : Form k) (a b e : Sys k)
    (hc : Par c S a) (hd : Par d S b) (hφ : Par φ S e) (ht : c.IsTemperedAtAlmostAllPlaces) (hn : c.n * d.n < φ.n) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧ IsEuler S (fun v => eulerFactorPolynomial (ten (ArchimedeanConverse.dbl κ (fun u => ten (a u) (b u)) v) (e v))) H := by
  obtain ⟨Y, g, hg, hs⟩ := prodF h0 hns N S hN hS c d a b hc hd ht
  have := (hq k).2.1
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  have hη1 : η.n = 1 := by rw [← (hη v fun h => hv (hT h)).1]; simp [SatakeSystemBackground.ch]
  have hr : ∀ i, (Y.f i).n < φ.n := fun i => by
    have h1 := congrArg Multiset.card (hs v hv)
    rw [card_tensorMultiset₂, (hc v hv).1, (hd v hv).1, Multiset.card_sum] at h1
    have h2 := Finset.single_le_sum (f := fun j => (g j v).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 := (hg i v hv).1
    omega
  choose f' hf1 hf2 using fun i => htw k (Y.f i) η hη1
  choose H1 h11 h12 using fun i => exists_holomorphic_partialL_of_rank_lt hq hok hpf (Y.f i) φ S (g i) e (hg i) hφ (hr i)
  choose H2 h21 h22 using fun i => exists_holomorphic_partialL_of_rank_lt hq hok hpf (f' i) φ S (fun u => (g i u).map (· * κ u)) e
    (fun u hu => hf2 i u _ _ (hg i u hu) (hη u fun h => hu (hT h))) hφ (by rw [hf1]; exact hr i)
  refine ⟨fun s => ∏ x : Fin Y.r ⊕ Fin Y.r, Sum.elim H1 H2 x s, DifferentiableOn.fun_finsetProd fun x _ => by rcases x with x | x; exacts [h11 x, h21 x], ?_⟩
  refine euler_congr (fun u hu => ?_) (euler_prod S (fun x : Fin Y.r ⊕ Fin Y.r => Sum.elim (fun i u => ten (g i u) (e u)) (fun i u => ten ((g i u).map (· * κ u)) (e u)) x) (Sum.elim H1 H2)
    fun x => by rcases x with x | x; exacts [h12 x, h22 x])
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ArchimedeanConverse.dbl]
  rw [hs u hu, multisetTensor_add_left, tensorMultiset_sum_left, multiset_map_finset_sum₁₉, tensorMultiset_sum_left]

theorem dual (hq : NumberFieldPlaces.St_q1) (hcj : TwistsAndConjugates.ConjugateFormExists) (hh : RankinSelbergIntegrals.St_herm) {P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)} (h : ArchimedeanParameterAssignment P) (f : Form k) (S : Finset (Pl k)) (a : Sys k) (hf : Par f S a) :
    ∃ g : Form k, g.n = f.n ∧ Par g S (fun u => (a u).map (·⁻¹)) ∧ (f.IsTemperedAtAlmostAllPlaces → g.IsTemperedAtAlmostAllPlaces) ∧ ∀ τ, P g τ = dualParameter (P f τ) := by
  obtain ⟨g, hg⟩ := hcj k f
  have hp : Par g S fun u => (a u).map (·⁻¹) := fun v hv => by
    have h1 := congrArg (Multiset.map (·⁻¹)) (hh k f v _ (hf v hv))
    simp only [Multiset.map_map, Function.comp_def, inv_inv] at h1
    show Sat v g.φ ((a v).map (·⁻¹))
    rw [← h1]
    exact hg v _ (hf v hv)
  have := (hq k).2.1
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  refine ⟨g, by rw [← (hp v hv).1, Multiset.card_map, (hf v hv).1], hp, fun ht => Filter.Eventually.mono ht fun u ⟨x, hx, h1⟩ => ⟨_, hg u x hx, fun z hz => ?_⟩,
    fun τ => h.dual f g τ ((ev_off S).mono fun u hu => ⟨_, hf u hu, hp u hu⟩)⟩
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  simpa using h1 w hw

theorem dualParameter_tensor (a b : Multiset (ℤ × ℂ)) : dualParameter (tR a b) = tR (dualParameter a) (dualParameter b) := by
  simp only [dualParameter, tR, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, Prod.fst_add, Prod.snd_add, neg_add, Prod.mk_add_mk]

end GeneralLinearForms.Proofs₂.GammaPoleCount_main
