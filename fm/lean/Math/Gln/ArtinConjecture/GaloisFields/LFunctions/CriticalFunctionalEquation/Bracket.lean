import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.PartialContinuation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex Filter Polynomial ArtinSoluble ArtinSoluble.Z ArtinGalois ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂

theorem char_eq_of_place_eq₂ (π : Form) {u v : QPlace} (h : π.pl u = π.pl v) : u.char = v.char := by
  have hu : ((u.char : ℕ) : 𝓞 π.K) ∈ (π.pl u).asIdeal := by
    show _ ∈ Ideal.under _ _
    rw [Ideal.mem_comap, map_natCast]
    exact QPlace.char_mem u
  rw [h] at hu
  have hu' : ((u.char : ℕ) : 𝓞 π.K) ∈ Ideal.under (𝓞 π.K) v.ideal := hu
  rw [Ideal.mem_comap, map_natCast] at hu'
  exact (QPlace.char_eq_of_mem (QPlace.char_prime u) hu').symm

theorem finite_pl_image_of_isFinitePlaceSet (π : Form) {S : Set QPlace} (hS : IsFinitePlaceSet π.G S) : (π.pl '' S).Finite := by
  have h : ∀ᶠ v in almostAll, π.pl v ∉ π.pl '' S := by
    have : ∀ᶠ m : ℕ in atTop, m ∉ QPlace.char '' S := by
      rw [← Nat.cofinite_eq_atTop]; exact hS.finite.eventually_cofinite_notMem
    refine (Filter.Eventually.comap this QPlace.char).mono fun v hv => ?_
    rintro ⟨u, hu, e⟩
    exact hv ⟨u, hu, char_eq_of_place_eq₂ π e⟩
  exact (Filter.eventually_cofinite.1 (eventually_cofinite_of_almostAll₂ (K := π.K) π.pl (fun _ => rfl) (P := fun w => w ∉ π.pl '' S) h)).subset
    fun w hw => not_not.2 hw

def side {F : Type} [Field F] [NumberField F] {n : ℕ} (A : CompletedLFunctionResults.Aux F) (ψ : AutomorphicRepresentation.Fam F n) (E : ℂ → ℂ) (x : ℝ)
    (T : Finset (RamanujanSelberg.Pl F)) : ℂ → ℂ :=
  fun s => E (s + x) * (CompletedLFunctionResults.InfiniteLFactorInv A ψ (s + x) * ∏ v ∈ T, CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl v) (s + x))

theorem differentiable_inverse_LFactor (π : Form) {m : ℕ} {A : CompletedLFunctionResults.Aux π.K} {ψ : AutomorphicRepresentation.Fam π.K m} {w : RamanujanSelberg.Pl π.K}
    (h : ∀ s, (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl w) (s + π.x)) :
    Differentiable ℂ (CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl w)) := by
  have e : CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl w) = fun s => (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-(s - (π.x : ℂ)))) :=
    funext fun s => by rw [h, sub_add_cancel]
  rw [e]
  exact (Polynomial.differentiable _).comp (Differentiable.const_cpow ((differentiable_id.sub_const _).neg)
    (.inl (Nat.cast_ne_zero.2 (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne')))

theorem bracket_side (π : Form) {m : ℕ} (A : CompletedLFunctionResults.Aux π.K) (ψ : AutomorphicRepresentation.Fam π.K m) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hinf : Differentiable ℂ (CompletedLFunctionResults.InfiniteLFactorInv A ψ))
    (hψ : ∀ w s, (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl w) (s + π.x))
    (hΛ : ∀ s : ℂ, 1 < s.re → CompletedLFunctionResults.HasCompletedEulerProduct A ψ s (E s) ∧ E s ≠ 0) {S : Set QPlace} (hS : (π.pl '' S).Finite) :
    π.IsBracket S ∅ (π.bracket S ∅) ∧ π.bracket S ∅ = side A ψ E π.x hS.toFinset := by
  have hd : Differentiable ℂ (side A ψ E π.x hS.toFinset) :=
    (hE.comp (differentiable_id.add_const _)).mul ((hinf.comp (differentiable_id.add_const _)).mul
      (Differentiable.fun_finsetProd fun v _ => (differentiable_inverse_LFactor π (hψ v)).comp (differentiable_id.add_const _)))
  have hH : ∀ s : ℂ, 1 - π.x < s.re →
      HasProd (fun w : {w // w ∉ π.pl '' S} => ((π.euler w.1).eval (((LocalCorrespondence.lf w.1).q : ℂ) ^ (-s)))⁻¹)
        (side A ψ E π.x hS.toFinset s) := fun s hs => by
    obtain ⟨h1, h2⟩ := hΛ (s + π.x) (by simp; linarith)
    exact (lam_split h1 h2 hS).1.congr_fun fun w => by rw [hψ]
  have hB : π.IsBracket S ∅ (side A ψ E π.x hS.toFinset) :=
    ⟨hd, 1 - π.x, fun s hs => ⟨_, hH s hs, by simp⟩⟩
  have hsp : π.IsBracket S ∅ (π.bracket S ∅) := Classical.epsilon_spec (p := π.IsBracket S ∅) ⟨_, hB⟩
  refine ⟨hsp, ?_⟩
  obtain ⟨hd', c, hc⟩ := hsp
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((max c (1 - π.x) + 1 : ℝ) : ℂ))
    (hd'.differentiableOn.analyticOnNhd isOpen_univ) (hd.differentiableOn.analyticOnNhd isOpen_univ) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show max c (1 - π.x) < ((max c (1 - π.x) + 1 : ℝ) : ℂ).re by simp)] with s hs
  obtain ⟨L, hL, e⟩ := hc s (lt_of_le_of_lt (le_max_left _ _) hs)
  rw [e, hL.unique (hH s (lt_of_le_of_lt (le_max_right _ _) hs))]
  simp

theorem eps_split {F : Type} [Field F] [NumberField F] {n : ℕ} {ε : LocalCorrespondence.EpsilonFactorFunction} {A : CompletedLFunctionResults.Aux F} {φ : AutomorphicRepresentation.Fam F n}
    (hε : ∀ᶠ v in cofinite, CompletedLFunctionResults.epsAt ε A φ v = 1) (T : Finset (RamanujanSelberg.Pl F)) (z : ℂ) :
    CompletedLFunctionResults.globalEpsilon ε A φ z = (∏ v ∈ T, CompletedLFunctionResults.epsAt ε A φ (.inl v) z) *
      (∏ᶠ v ∈ ((T : Set (RamanujanSelberg.Pl F)))ᶜ, CompletedLFunctionResults.epsAt ε A φ (.inl v) z) * ∏ w, CompletedLFunctionResults.epsAt ε A φ (.inr w) z := by
  have hfin : {v : RamanujanSelberg.Pl F | CompletedLFunctionResults.epsAt ε A φ (.inl v) ≠ 1}.Finite :=
    (Filter.eventually_cofinite.1 hε).preimage Sum.inl_injective.injOn
  let U : Finset (RamanujanSelberg.Pl F) := hfin.toFinset ∪ T
  have out : ∀ v ∉ U, CompletedLFunctionResults.epsAt ε A φ (.inl v) z = 1 := fun v hv => by
    have : CompletedLFunctionResults.epsAt ε A φ (.inl v) = 1 := by simpa [U] using fun h => hv (Finset.mem_union_left _ (hfin.mem_toFinset.2 h))
    rw [this]; rfl
  rw [CompletedLFunctionResults.globalEpsilon, finprod_eq_prod_of_mulSupport_subset _ (s := U.disjSum Finset.univ) (fun v hv => ?_),
    Finset.prod_disjSum, ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hfin.toFinset) (s₂ := T))]
  · rw [finprod_mem_eq_prod_of_inter_mulSupport_eq _ (t := U \ T) (Set.ext fun v => ?_)]
    · ring
    · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff, Function.mem_mulSupport]
      exact ⟨fun h => ⟨⟨by_contra fun hv => h.2 (out v hv), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  · rcases v with v | v
    · simpa using by_contra fun h => hv (out v h)
    · simp

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂
