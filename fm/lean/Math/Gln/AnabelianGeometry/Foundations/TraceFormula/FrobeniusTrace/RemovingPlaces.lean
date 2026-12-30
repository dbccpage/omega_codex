import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.Part04
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RemovingPlaces
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem trace_eq_trace_add_sub_removing_places {k A B C : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [Module.Finite k A] [Module.Finite k B] [Module.Finite k C] (ι : A →ₗ[k] B) (e : B →ₗ[k] C) (σ : C →ₗ[k] B) (hι : Function.Injective ι) (hσ : e ∘ₗ σ = LinearMap.id)
    (hk : ∀ b, e b = 0 → ∃ a, ι a = b) (T : A →ₗ[k] A) (T' : B →ₗ[k] B) (h : T' ∘ₗ ι = ι ∘ₗ T) :
    LinearMap.trace k _ T' = LinearMap.trace k _ T + LinearMap.trace k _ (e ∘ₗ T' ∘ₗ σ) - LinearMap.trace k _ (e ∘ₗ ι ∘ₗ T ∘ₗ ι.leftInverse ∘ₗ σ) := by
  have r := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.2 hι)
  have : T' = (ι ∘ₗ T ∘ₗ ι.leftInverse) + (T' ∘ₗ σ) ∘ₗ e - (ι ∘ₗ T ∘ₗ ι.leftInverse ∘ₗ σ) ∘ₗ e := LinearMap.ext fun b => by
    obtain ⟨a, ha⟩ := hk (b - σ (e b)) (by rw [map_sub, show e (σ (e b)) = e b from congrArg (· (e b)) hσ, sub_self])
    have h2 : ι.leftInverse (ι a) = a := congrArg (· a) r
    have h1 : T' (ι a) = ι (T (ι.leftInverse (ι a))) := by rw [h2]; exact congrArg (· a) h
    rw [ha] at h1
    simp only [map_sub] at h1
    show _ = ι (T (ι.leftInverse b)) + T' (σ (e b)) - ι (T (ι.leftInverse (σ (e b))))
    rw [add_sub_right_comm, ← h1, sub_add_cancel]
  conv_lhs => rw [this]
  rw [map_sub, map_add, LinearMap.trace_comp_comm' _ ι, LinearMap.comp_assoc ι, r, LinearMap.comp_id, LinearMap.trace_comp_comm' e, LinearMap.trace_comp_comm' e]
theorem trace_pi_eq_sum_trace_diagonal {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] (T : (Fin n → V) →ₗ[k] (Fin n → V)) :
    LinearMap.trace k _ T = ∑ i, LinearMap.trace k _ (LinearMap.proj i ∘ₗ T ∘ₗ LinearMap.single k (fun _ => V) i) := by
  have : T = ∑ i, (T ∘ₗ LinearMap.single k (fun _ => V) i) ∘ₗ LinearMap.proj i := LinearMap.ext fun v => by
    simp [← map_sum, Finset.univ_sum_single]
  conv_lhs => rw [this]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _
theorem geometricCocycle_conj_of_dual_eq_one (h : IsMultiplicativeOn₄ H f) (hl : H₁ ≤ H) {z : GK K → Fin d → PadicAlgClosure₃ l} (hz : z ∈ GeometricCocycles₂ p H₁ Z f) (hg : g ∈ GeometricGaloisSubgroup₇ p H₁) (ha : a ∈ GeometricGaloisSubgroup₇ p H₁) (e : du f a = 1) :
    du f g *ᵥ z (g⁻¹ * a * g) = z a := by
  have z4 := (mem_geometricCocycles.1 hz).2.2.2
  have := z4 _ hg _ (mul_mem (mul_mem (inv_mem hg) ha) hg)
  rw [show g * (g⁻¹ * a * g) = a * g by group, z4 _ ha _ hg, e, one_mulVec, add_comm] at this
  exact (add_left_cancel this).symm
theorem loc (h1 : E1) (h6 : F6) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (hs : IsPlaceOff Z s) {Z' : ValuationSubringSet K} {τ : GK K} (hτ : τ ∈ H) (hi : InertAt τ s)
    {z : GK K → Fin d → PadicAlgClosure₃ l} (hz : z ∈ GeometricCocycles₂ p H₁ Z' f) : ((∀ k, ∃ z' ∈ GeometricCocycles₂ p H₁ Z' f, z' τ k = 1) → z τ = 0 → ∀ g ∈ H, InertAt g s → z g = 0) ∧
    ∀ a ∈ H, Fr p a s n → z τ = (p : PadicAlgClosure₃ l) ^ n • z (a⁻¹ * τ * a) := by
  have hH := (isUnramifiedNormalTower_refl hT).1
  have ie := ((h1 l p ka K hB H hH).2 s hs.1).2.2.2.1
  obtain ⟨t, ht⟩ := h6 l p ka K hB H s hH hs.1
  have m : ∀ g ∈ H ⊓ InertiaGroupAt s, g ∈ GeometricGaloisSubgroup₇ p H₁ := fun g hg => ge_in hB hs.1 ((ie g).1 hg.2) (hT.2.2.2.1 ⟨hg.1, s, hs, (ie g).1 hg.2⟩)
  have k := fun z (hz : z ∈ GeometricCocycles₂ p H₁ Z' f) k => ht (fun g => z g k) ((continuous_apply k).comp_continuousOn ((mem_geometricCocycles.1 hz).1.mono m)) fun g hg h hh => by
    rw [(mem_geometricCocycles.1 hz).2.2.2 _ (m g hg) _ (m h hh), dualRep_eq_one_of_inertiaOff hT.2.2.2.2.2.1 hg.1 ⟨s, hs, (ie g).1 hg.2⟩, one_mulVec]; rfl
  have τm : τ ∈ H ⊓ InertiaGroupAt s := ⟨hτ, (ie τ).2 hi⟩
  refine ⟨fun e z0 g hg hg' => funext fun j => ?_, fun a ha hf => funext fun j => ?_⟩
  · obtain ⟨z', b, e⟩ := e j
    obtain ⟨c', e'⟩ := (k z' b j).1
    obtain ⟨c, e''⟩ := (k z hz j).1
    have t0 : t τ ≠ 0 := fun q => by have := e' τ τm; simp [e, q] at this
    have := e'' τ τm
    simp only [z0, Pi.zero_apply, zero_eq_mul, t0, or_false] at this
    simpa [this] using e'' g ⟨hg, (ie g).2 hg'⟩
  · have := (k z hz j).2 a ha n hf (a⁻¹ * τ * a) ⟨H.mul_mem (H.mul_mem (H.inv_mem ha) hτ) ha, (ie _).2 (by
      simpa [act_i (act_iff.2 hf.2.1)] using inert_conj a⁻¹ hi)⟩
    simpa [mul_assoc] using this
theorem fsu (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) {Z' : ValuationSubringSet K} (hZ : Z ⊆ Z') {m : ℕ} (o : Fin m → PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁)) (hi : Function.Injective o)
    (ho : ∀ x, x ∈ Set.range o ↔ x.out ≠ ⊤ ∧ below x.out ∈ Z' \ Z) : fs p H₁ Z f F = fs p H₁ Z' f F +
      ∑ i, if ∃ g, Kf p H₁ F (o i).out g then (du f (epsilon (Kf p H₁ F (o i).out) * F)).trace else 0 := by
  have fn : {x : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁) | IsPlaceOff Z' x.out ∧ ∃ g, Kf p H₁ F x.out g}.Finite := (finsum_tv_eq_finsum_relIndex_mul_tv h1 hB hT).2.1.subset fun x ⟨a, g, b⟩ =>
    ⟨⟨a.1, fun k => a.2 (hZ k)⟩, _, kf_fr hB hT a.1 b⟩
  have e : {x : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁) | IsPlaceOff Z x.out ∧ ∃ g, Kf p H₁ F x.out g} = {x | IsPlaceOff Z' x.out ∧ ∃ g, Kf p H₁ F x.out g} ∪ o '' {i | ∃ g, Kf p H₁ F (o i).out g} := by
    ext x
    refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
    · by_cases k : below x.out ∈ Z'
      · obtain ⟨i, rfl⟩ := (ho x).2 ⟨a.1, k, a.2⟩
        exact .inr ⟨i, b, rfl⟩
      · exact .inl ⟨⟨a.1, k⟩, b⟩
    · rintro (⟨a, b⟩ | ⟨i, b, rfl⟩)
      exacts [⟨⟨a.1, fun k => a.2 (hZ k)⟩, b⟩, ⟨⟨((ho _).1 ⟨i, rfl⟩).1, ((ho _).1 ⟨i, rfl⟩).2.2⟩, b⟩]
  show ∑ᶠ x ∈ {x : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁) | IsPlaceOff Z x.out ∧ ∃ g, Kf p H₁ F x.out g}, _ = _
  rw [e, finsum_mem_union (Set.disjoint_left.2 (by rintro x a ⟨i, _, b⟩; exact a.1.2 ((ho x).1 ⟨i, b⟩).2.1)) fn (Set.toFinite _), finsum_mem_image hi.injOn,
    finsum_mem_eq_toFinset_sum _ {i | ∃ g, Kf p H₁ F (o i).out g}, Set.toFinset_setOf, Finset.sum_filter]
  rfl
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RemovingPlaces
