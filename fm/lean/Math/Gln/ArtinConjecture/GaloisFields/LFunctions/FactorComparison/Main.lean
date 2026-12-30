import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.FamilyFactors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LEpsilonFactorComparison₂
open ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem hasProd_off {α β : Type} (f : β → ℂ) (x : ℂ) (hf : HasProd f x) (T : Finset β) (i : α → β)
    (hi : Function.Injective i) (hr : ∀ b, b ∈ Set.range i ↔ b ∉ T) (hT : ∀ b ∈ T, f b ≠ 0) :
    HasProd (fun a => f (i a)) (x * ∏ b ∈ T, (f b)⁻¹) := by
  let g : β → ℂ := fun b => if b ∈ T then (f b)⁻¹ else 1
  have hg : HasProd g (∏ b ∈ T, (f b)⁻¹) := by
    have e : ∏ b ∈ T, (f b)⁻¹ = ∏ b ∈ T, g b := Finset.prod_congr rfl fun b hb => (if_pos hb).symm
    rw [e]
    exact hasProd_prod_of_ne_finset_one fun b hb => if_neg hb
  have h := hf.mul hg
  have e : (fun a => f (i a)) = (fun b => f b * g b) ∘ i := funext fun a => by
    simp [g, (hr (i a)).1 ⟨a, rfl⟩]
  rw [e]
  refine (hi.hasProd_iff fun b hb => ?_).2 h
  have hbT : b ∈ T := not_not.1 fun h' => hb ((hr b).2 h')
  simp [g, hbT, mul_inv_cancel₀ (hT b hbT)]

theorem hasProd_ne {β : Type} {f : β → ℂ} {x : ℂ} (h : HasProd f x) (hx : x ≠ 0) (b : β) : f b ≠ 0 := by
  intro hb
  refine hx (h.unique (a₂ := 0) ?_)
  show Tendsto _ _ _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({b} : Finset β)] with T hT
  exact (Finset.prod_eq_zero (Finset.singleton_subset_iff.1 hT) hb).symm

theorem finprod_sum_type {α γ : Type} [Fintype γ] (f : α ⊕ γ → ℂ) (S : Finset α)
    (hS : ∀ a ∉ S, f (.inl a) = 1) : ∏ᶠ b, f b = (∏ a ∈ S, f (.inl a)) * ∏ c, f (.inr c) := by
  rw [finprod_eq_prod_of_mulSupport_subset f (s := S.disjSum Finset.univ) ?_, Finset.prod_disjSum]
  rintro (a | c) hb
  · exact Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (not_not.1 fun h => hb (hS a h)))
  · exact Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ c))

variable {F : Type} [Field F] [NumberField F]

def aux (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (hD : StdPsi D) (hΦ : IsGeometricFrobeniusFamily Φ) :
    CompletedLFunctionResults.Aux F where
  c := 1
  ψ v := (D v).ψ
  cont v := (D v).cont
  unr := hD.1
  triv y := by
    apply Circle.ext
    have h := hD.2 y
    have hm : (((∏ᶠ v, (D v).ψ (algebraMap F (lf v).K y)) : Circle) : ℂ) =
        ∏ᶠ v, ((D v).ψ (algebraMap F (lf v).K y) : ℂ) :=
      MonoidHom.map_finprod_of_injective Circle.coeHom Circle.coe_injective _
    rw [Circle.coe_mul, Circle.coe_one, hm, Circle.coe_exp, Units.val_one, one_mul, ← h]
    congr 2
    push_cast
    ring
  Φ := Φ
  frob := hΦ
  t w := w.embedding
  pl w := InfinitePlace.mk_embedding w

variable {φ : Fam F} {ψ : AutomorphicRepresentation.Fam F φ.n} {A : CompletedLFunctionResults.Aux F}

def invLFactorProd (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (S : Finset (RamanujanSelberg.Pl F)) (φ : Fam F) (s : ℂ) : ℂ :=
  ∏ v ∈ S, (φ.fin v).WeilDeligneLFactorInv (Φ v) s

theorem isLS_of_completed_lFunction (hc : A.c = 1) (ht : ∀ w, A.t w = w.embedding) (h : IsSameParameterFamily φ ψ) (S : Finset (RamanujanSelberg.Pl F)) (p : ℂ → ℂ)
    (E : ℂ → ℂ) (hE : ∀ s : ℂ, 1 < s.re → E s ≠ 0 ∧ ∃ x, CompletedLFunctionResults.HasCompletedEulerProduct A ψ s x ∧ E s = p s * x) :
    IsPartialLFunction₃ A.Φ S φ fun s => E s / p s * invLFactorInfinite φ s * invLFactorProd A.Φ S φ s := by
  refine ⟨1, fun s hs => ?_⟩
  obtain ⟨h0, x, hx, e⟩ := hE s hs
  rw [e] at h0
  obtain ⟨hp, hx0⟩ := mul_ne_zero_iff.1 h0
  have ex : E s / p s = x := by rw [e, mul_div_cancel_left₀ _ hp]
  have hne := hasProd_ne hx hx0
  have el : ∀ v, CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl v) s = (φ.fin v).WeilDeligneLFactorInv (A.Φ v) s := fun v =>
    ((iso_facts (h.1 v) (A.Φ v)).1 s).symm
  have key := hasProd_off _ x hx (S.disjSum Finset.univ)
    (fun v : {v // v ∉ S} => (Sum.inl v.1 : RamanujanSelberg.Pl F ⊕ InfinitePlace F))
    (fun a b hab => Subtype.ext (Sum.inl_injective hab)) ?_ (fun b _ => hne b)
  · have ev : x * ∏ b ∈ S.disjSum (Finset.univ : Finset (InfinitePlace F)), ((CompletedLFunctionResults.InverseLocalLFactor₂ A ψ b s)⁻¹)⁻¹ =
        E s / p s * invLFactorInfinite φ s * invLFactorProd A.Φ S φ s := by
      simp only [inv_inv, Finset.prod_disjSum, el, (infFac hc ht (fun _ _ _ => 0) h _ s).1]
      rw [ex, invLFactorInfinite, invLFactorProd]
      ring
    simp only [el] at key
    rw [ev] at key
    refine ⟨key, ?_⟩
    show E s / p s * invLFactorInfinite φ s * invLFactorProd A.Φ S φ s ≠ 0
    rw [← ev]
    exact mul_ne_zero hx0 (Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hne b))
  · rintro (v | w)
    · simp
    · simp

theorem eps_eq (ε : LocalCorrespondence.EpsilonFactorFunction) (hc : A.c = 1) (ht : ∀ w, A.t w = w.embedding) (h : IsSameParameterFamily φ ψ) (S : Finset (RamanujanSelberg.Pl F))
    (hS : ∀ v ∉ S, CompletedLFunctionResults.epsAt ε A ψ (.inl v) = 1) (s : ℂ) :
    CompletedLFunctionResults.globalEpsilon ε A ψ s = (∏ v ∈ S, (φ.fin v).eps ε (A.Φ v) (A.ψ v) s) * epsilonInfinite φ := by
  rw [CompletedLFunctionResults.globalEpsilon, finprod_sum_type _ S fun v hv => by rw [hS v hv]; rfl]
  simp only [(infFac hc ht ε h _ s).2]
  congr 1
  exact Finset.prod_congr rfl fun v _ => ((iso_facts (h.1 v) (A.Φ v)).2 ε (A.ψ v) s).symm

theorem famX_cast {φ' : Fam F} {n : ℕ} (e : n = φ'.n) {θ : AutomorphicRepresentation.Fam F φ'.n} (h : IsSameParameterFamily φ' θ) :
    IsSameParameterFamily φ' (e ▸ (e.symm ▸ θ)) := by subst e; exact h

theorem isLS_div_mul_invLFactorInfinite_mul_facS (hc : A.c = 1) (ht : ∀ w, A.t w = w.embedding) {φ' : Fam F} {n : ℕ} (e : n = φ'.n)
    {ψ' : AutomorphicRepresentation.Fam F n} (h : IsSameParameterFamily φ' (e ▸ ψ')) (S : Finset (RamanujanSelberg.Pl F)) (p : ℂ → ℂ) (E : ℂ → ℂ)
    (hE : ∀ s : ℂ, 1 < s.re → E s ≠ 0 ∧ ∃ x, CompletedLFunctionResults.HasCompletedEulerProduct A ψ' s x ∧ E s = p s * x) :
    IsPartialLFunction₃ A.Φ S φ' fun s => E s / p s * invLFactorInfinite φ' s * invLFactorProd A.Φ S φ' s := by
  subst e; exact isLS_of_completed_lFunction hc ht h S p E hE

theorem differentiable_invLFactorProd (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (S : Finset (RamanujanSelberg.Pl F)) (φ : Fam F) :
    Differentiable ℂ (invLFactorProd Φ S φ) :=
  Differentiable.fun_finsetProd fun v _ => differentiable_Linv (φ.fin v) (Φ v)

theorem diff_pol (p : Multiset ℂ) : Differentiable ℂ (CompletedLFunctionResults.pol p) := by
  induction p using Multiset.induction_on with
  | empty =>
    rw [show CompletedLFunctionResults.pol (0 : Multiset ℂ) = fun _ => 1 from funext fun s => by simp [CompletedLFunctionResults.pol]]
    exact differentiable_const 1
  | cons a p ih =>
    have e : CompletedLFunctionResults.pol (a ::ₘ p) = fun s => (s - a) * CompletedLFunctionResults.pol p s := funext fun s => by simp [CompletedLFunctionResults.pol]
    rw [e]
    exact (differentiable_id.sub_const a).mul ih

theorem mero {f : ℂ → ℂ} (h : Differentiable ℂ f) : MeromorphicOn f Set.univ :=
  fun z _ => (h.analyticAt z).meromorphicAt

theorem core {ε : LocalCorrespondence.EpsilonFactorFunction} {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    (hD : StdPsi D) (hΦ : IsGeometricFrobeniusFamily Φ) {φ' : Fam F} (e : φ.n = φ'.n) {ψ' : AutomorphicRepresentation.Fam F φ.n}
    (h : IsSameParameterFamily φ ψ) (h' : IsSameParameterFamily φ' (e ▸ ψ')) {p : Multiset ℂ} (hF : CompletedLFunctionResults.CompletedFunctionalEquation₃ ε (aux D Φ hD hΦ) ψ ψ' p) :
    ∃ E E' : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ E' ∧ CompletedLFunctionResults.Growth E 0 ∧ CompletedLFunctionResults.Growth E' 0 ∧
      (∀ S, IsPartialLFunction₃ Φ S φ fun s => E s / CompletedLFunctionResults.pol p s * invLFactorInfinite φ s * invLFactorProd Φ S φ s) ∧
      (∀ S, IsPartialLFunction₃ Φ S φ' fun s => E' s / CompletedLFunctionResults.pol p (1 - s) * invLFactorInfinite φ' s * invLFactorProd Φ S φ' s) ∧
      ∃ S₀ : Finset (RamanujanSelberg.Pl F), (∀ v ∉ S₀, ∀ s, (φ.fin v).eps ε (Φ v) (D v).ψ s = 1) ∧
        ∀ S, S₀ ⊆ S → ∀ s, E s = (∏ v ∈ S, (φ.fin v).eps ε (Φ v) (D v).ψ s) * epsilonInfinite φ * E' (1 - s) := by
  obtain ⟨E, E', hd, hd', hg, hg', hL, he, hfe, hne⟩ := hF
  have hne' : ∀ s : ℂ, 1 < s.re → E' s ≠ 0 := fun s hs h0 => by
    refine hne (1 - s) (Or.inl (by simp; linarith)) ?_
    rw [hfe, sub_sub_cancel, h0, mul_zero]
  have hfin : {v : RamanujanSelberg.Pl F | CompletedLFunctionResults.epsAt ε (aux D Φ hD hΦ) ψ (.inl v) ≠ 1}.Finite :=
    (eventually_cofinite.1 he).preimage Sum.inl_injective.injOn
  refine ⟨E, E', hd, hd', hg, hg', fun S => isLS_of_completed_lFunction (A := aux D Φ hD hΦ) rfl (fun _ => rfl) h S (CompletedLFunctionResults.pol p) E ?_,
    fun S => isLS_div_mul_invLFactorInfinite_mul_facS (A := aux D Φ hD hΦ) rfl (fun _ => rfl) e h' S (fun s => CompletedLFunctionResults.pol p (1 - s)) E' ?_,
    hfin.toFinset, ?_, fun S hS s => ?_⟩
  · intro s hs
    obtain ⟨x, x', hx, -, hE, -⟩ := hL s hs
    exact ⟨hne s (Or.inr hs.le), x, hx, hE⟩
  · intro s hs
    obtain ⟨x, x', -, hx', -, hE'⟩ := hL s hs
    exact ⟨hne' s hs, x', hx', hE'⟩
  · intro v hv s
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
    exact ((iso_facts (h.1 v) (Φ v)).2 ε _ s).trans (congrFun hv s)
  · rw [hfe s, eps_eq (A := aux D Φ hD hΦ) ε rfl (fun _ => rfl) h S ?_ s]
    · rfl
    intro v hv
    have hv' := fun hh => hv (hS hh)
    exact not_not.1 fun hh => hv' (hfin.mem_toFinset.2 hh)

theorem growth0 {E : ℂ → ℂ} (h : CompletedLFunctionResults.Growth E 0) : BoundedInVerticalStrips E := fun a b => by
  obtain ⟨C, hC⟩ := h a b
  exact ⟨C, fun s h1 h2 => by simpa using hC s h1 h2⟩

end ArtinGaloisProofs.LEpsilonFactorComparison₂

open ArtinGaloisProofs.LEpsilonFactorComparison₂ in
theorem ArtinGalois.LocalConstantReductions.lEpsilonComparisonReduction_holds : ArtinGalois.LocalConstantReductions.LEpsilonComparisonReduction := by
  unfold ArtinGalois.LocalConstantReductions.LEpsilonComparisonReduction
  intro _ _ hB a ε r _ F _ _ φ ψ hψ
  have hdual : ∀ φ' : ArtinGalois.Par.Fam F, ArtinGalois.Par.Dual φ φ' →
      ∃ (e : φ.n = φ'.n) (ψ' : AutomorphicRepresentation.Fam F φ.n), ArtinGalois.Par.IsSameParameterFamily φ' (e ▸ ψ') ∧ CompletedLFunctionResults.IsDualParameterFamily ψ ψ' := by
    intro φ' hd
    obtain ⟨e, hd'⟩ := id hd
    obtain ⟨θ, hθ⟩ := (hB F).1 φ'
    exact ⟨e, e.symm ▸ θ, famX_cast e hθ, ((hB F).2.2.1 φ φ' e ψ (e.symm ▸ θ) hψ (famX_cast e hθ)).2.1 hd⟩
  refine ⟨fun hN D Φ φ' hD hΦ hd => ?_, fun ⟨T, hW⟩ D Φ φ' hD hΦ hd => ?_⟩
  · obtain ⟨e, ψ', h', hX⟩ := hdual φ' hd
    obtain ⟨E, E', hd1, hd2, hg, hg', hL, hL', S₀, hS₀, hfe⟩ := core hD hΦ e hψ h' (hN _ ψ' hX)
    refine ⟨E, E', hd1, hd2, growth0 hg, growth0 hg', ?_, ?_, fun s => ?_⟩
    · simpa [CompletedLFunctionResults.pol, CompletedLFunctionResults.edge, invLFactorProd] using hL ∅
    · simpa [CompletedLFunctionResults.pol, CompletedLFunctionResults.edge, invLFactorProd] using hL' ∅
    · rw [finprod_eq_prod_of_mulSupport_subset _ (s := S₀) ?_]
      · exact hfe S₀ subset_rfl s
      intro v hv
      exact Finset.mem_coe.2 (not_not.1 fun hh => hv (hS₀ v hh s))
  · obtain ⟨e, ψ', h', hX⟩ := hdual φ' hd
    obtain ⟨⟨p, -, hF⟩, -⟩ := hW _ ψ' hX
    obtain ⟨E, E', hd1, hd2, -, -, hL, hL', S₀, -, hfe⟩ := core hD hΦ e hψ h' hF
    have h1 : Differentiable ℂ (fun s : ℂ => 1 - s) := differentiable_id.const_sub 1
    filter_upwards [eventually_ge_atTop S₀] with S hS
    refine ⟨_, _, ?_, ?_, hL S, hL' S, Eventually.of_forall fun s => ?_⟩
    · exact (((mero hd1).div (mero (diff_pol _))).mul (mero (diff_invLFactorInfinite φ))).mul (mero (differentiable_invLFactorProd Φ S φ))
    · exact (((mero hd2).div (mero ((diff_pol _).comp h1))).mul (mero (diff_invLFactorInfinite φ'))).mul (mero (differentiable_invLFactorProd Φ S φ'))
    · simp only [ArtinGalois.Par.num, ArtinGalois.Par.den, invLFactorProd, sub_sub_cancel, Finset.prod_mul_distrib, hfe S hS s]
      ring
