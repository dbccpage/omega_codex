import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Corner

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Filter MonoidAlgebra

variable {k : Type} [Field k] {T : Type} [CommGroup T] [TopologicalSpace T]

omit [TopologicalSpace T] in
theorem intertwines_asAlgebraHom {H : Type} [AddCommGroup H] [Module k H] (τ : Representation k T H)
    (a : k[T]) : Intertwines τ τ (τ.asAlgebraHom a) := fun x t => by
  simpa using LinearMap.congr_fun ((Commute.all a (single x 1)).map τ.asAlgebraHom).eq t

theorem Intertwines.mem_invariants {H H' : Type} [AddCommGroup H] [Module k H] [AddCommGroup H']
    [Module k H'] {τ : T → Module.End k H} {τ' : T → Module.End k H'} {f : H →ₗ[k] H'}
    (h : Intertwines τ τ' f) {L : OpenSubgroup T} {t : H} (ht : t ∈ invariants τ L) :
    f t ∈ invariants τ' L := fun x hx => by rw [← h, ht x hx]

variable [IsTopologicalGroup T]

theorem apply_eq_of_mem_invariants {L : OpenSubgroup T} {f : LocallyConstant T k}
    (hf : f ∈ invariants (regular k) L) {x y : T} (h : x⁻¹ * y ∈ L) : f y = f x := by
  simpa using (DFunLike.congr_fun (hf _ h) y).symm

theorem indicator_mul_of_mem_invariants {L : OpenSubgroup T} {f : LocallyConstant T k}
    (hf : f ∈ invariants (regular k) L) : indicator k L * f = f 1 • indicator k L := by
  ext x
  by_cases hx : x ∈ L
  · simp [indicator_apply, hx, apply_eq_of_mem_invariants (x := 1) (y := x) hf (by simpa)]
  · simp [indicator_apply, hx]

variable [CompactSpace T]

theorem indicator_mem (P : Subalgebra k (LocallyConstant T k)) {L : OpenSubgroup T}
    (h : ∀ x ∉ L, ∃ f ∈ P, f ∈ invariants (regular k) L ∧ f x ≠ f 1) : indicator k L ∈ P := by
  have key (q : T ⧸ L.toSubgroup) : ∃ f ∈ P, (∀ y ∈ L, f y = 1) ∧ ∀ y ∉ L, q = y → f y = 0 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    by_cases hx : x ∈ L
    · exact ⟨1, one_mem _, fun _ _ => rfl, fun y hy h =>
        (hy ((mul_mem_cancel_left (inv_mem hx)).1 (QuotientGroup.eq.1 h))).elim⟩
    obtain ⟨f, hP, hf, hne⟩ := h x hx
    refine ⟨(f 1 - f x)⁻¹ • (f - f x • 1), P.smul_mem (sub_mem hP (P.smul_mem (one_mem _) _)) _,
      fun y hy => ?_, fun y _ hy => ?_⟩
    · simp [LocallyConstant.sub_apply, apply_eq_of_mem_invariants (x := 1) (y := y) hf (by simpa),
        sub_ne_zero.2 hne.symm]
    · simp [LocallyConstant.sub_apply, apply_eq_of_mem_invariants hf (QuotientGroup.eq.1 hy)]
  choose f hP h₁ h₀ using key
  have := Fintype.ofFinite (T ⧸ L.toSubgroup)
  convert prod_mem fun q (_ : q ∈ Finset.univ) => hP q
  ext y
  refine Eq.trans ?_ (map_prod (LocallyConstant.evalMonoidHom y) f _).symm
  rw [indicator_apply]
  split_ifs with hy
  · exact (Finset.prod_eq_one fun q _ => h₁ q y hy).symm
  · exact (Finset.prod_eq_zero (Finset.mem_univ (y : T ⧸ L.toSubgroup)) (h₀ _ y hy rfl)).symm

variable [TotallyDisconnectedSpace T] [UniqueProds T] {E ι : Type} {γ : E → T →* T}
  (hγ : ∀ e, Function.Injective (γ e)) {l : Filter ι}
  {R : ι → Subalgebra k (Module.End k (LocallyConstant T k))} (hR : ∀ i a, convolution a ∈ R i)
  {φ : k[T × T]} (hφ : φ ≠ 0)

include hγ hR hφ

theorem exists_eventually_cut_mem (h : ∀ e f, ∀ᶠ i in l, twoSided (γ e) φ (mulBy f) ∈ R i) :
    ∃ μ : k[T], μ ≠ 0 ∧ ∀ e e', ∀ᶠ U in atBot, ∀ᶠ i in l,
      convolution (push (γ e) μ) * cut k U * convolution (push (γ e') μ) ∈ R i := by
  obtain ⟨a, b, z, ha, hb, hz⟩ := exists_twoSided_mul_twoSided hφ
  have key (e) : ∀ᶠ U in atBot, ∀ᶠ i in l,
      convolution (push (γ e) a) * cut k U * convolution (push (γ e) b) ∈ R i := by
    filter_upwards [hz _ (hγ e)] with U hU
    filter_upwards [h e (indicator k U)] with i hi
    exact hU ▸ mul_mem (mul_mem hi (by simpa using hR i (single (γ e z) 1))) hi
  refine ⟨b * a, mul_ne_zero hb ha, fun e e' => ?_⟩
  obtain ⟨w, hw⟩ := exists_cut_eq (push_ne_zero (hγ e) hb) (push_ne_zero (hγ e') ha)
  filter_upwards [hw, key e, key e'] with U hU h₁ h₂
  filter_upwards [h₁, h₂] with i h₁ h₂
  rw [← hU]
  simpa only [map_mul, mul_assoc] using
    mul_mem (hR i (push (γ e) b)) (mul_mem (mul_mem (mul_mem h₁ (hR i w)) h₂) (hR i (push (γ e') a)))

theorem exists_eventually_cut_mem_of_separates (L : ι → OpenSubgroup T) (N : ι → Set (LocallyConstant T k))
    (hN : ∀ i e, ∀ f ∈ N i, twoSided (γ e) φ (mulBy f) ∈ R i)
    (hL : ∀ i, ∀ f ∈ N i, f ∈ invariants (regular k) (L i)) (hall : ∀ f, ∀ᶠ i in l, f ∈ N i)
    (hsep : ∀ ν : k[T], ν ≠ 0 → ∃ F : Finset E, ∀ᶠ i in l, ∀ x ∉ L i, ∃ e ∈ F, ∃ f ∈ N i,
      convolution (push (γ e) ν) f x ≠ convolution (push (γ e) ν) f 1) :
    ∃ μ : k[T], μ ≠ 0 ∧ ∀ e e', ∀ᶠ i in l,
      convolution (push (γ e) μ) * cut k (L i) * convolution (push (γ e') μ) ∈ R i := by
  obtain ⟨μ, hμ, h⟩ := exists_eventually_cut_mem hγ hR hφ fun e f => (hall f).mono fun i => hN i e f
  obtain ⟨ν, z, hν, hz⟩ := exists_cut_twoSided (mul_ne_zero (tensor_ne_zero hμ hμ) hφ)
  obtain ⟨F, hF⟩ := hsep ν hν
  refine ⟨μ, hμ, fun e₁ e₂ => ?_⟩
  obtain ⟨w, hw⟩ := exists_cut_eq (push_ne_zero (hγ e₂) hμ) (push_ne_zero (hγ e₁) hμ)
  obtain ⟨U, ⟨hw, h₀⟩, hU⟩ := ((hw.and (h e₁ e₂)).and
    (F.eventually_all.2 fun e _ => (hz _ (hγ e)).and ((h e₁ e).and (h e e₂)))).exists
  filter_upwards [h₀, hF, hall (indicator k U),
    F.eventually_all.2 fun e he => (hU e he).2.1.and (hU e he).2.2] with i h₀ hF hUN h₁
  let P : Subalgebra k (LocallyConstant T k) :=
    { carrier :=
        {f | convolution (push (γ e₁) μ) * (mulBy f * cut k U) * convolution (push (γ e₂) μ) ∈ R i}
      algebraMap_mem' c := by
        simpa only [Set.mem_ofPred_eq, AlgHom.commutes, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
          using (R i).smul_mem h₀ c
      add_mem' hf hf' := by
        simpa only [Set.mem_ofPred_eq, map_add, mul_add, add_mul] using (R i).add_mem hf hf'
      mul_mem' {f f'} (hf : _ ∈ R i) (hf' : _ ∈ R i) := by
        have hc := ((Commute.all f' (indicator k U)).map mulBy).eq
        rw [hc] at hf'
        rw [Set.mem_ofPred_eq, map_mul, mul_assoc (mulBy f), hc, ← cut, ← hw]
        simpa only [mul_assoc] using mul_mem (mul_mem hf (hR i w)) hf' }
  suffices hP : indicator k (L i) ∈ P by
    change _ ∈ R i at hP
    rwa [← map_mul, indicator_mul_of_mem_invariants (hL i _ hUN), indicator_apply, ite_eq_left (one_mem U),
      one_smul] at hP
  refine indicator_mem P fun x hx => ?_
  obtain ⟨e, he, f, hf, hne⟩ := hF x hx
  refine ⟨_, ?_, (intertwines_asAlgebraHom _ _).mem_invariants (hL i f hf), hne⟩
  change _ ∈ R i
  rw [← (hU e he).1, twoSided_tensor_mul, mul_assoc _ _ (regular k _),
    ← Representation.asAlgebraHom_single_one, ← map_mul, mul_comm (push _ μ), map_mul]
  simpa only [mul_assoc] using
    mul_mem (mul_mem (mul_mem (h₁ e he).1 (hN i e f hf)) (hR i (single (γ e z) 1))) (h₁ e he).2

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
