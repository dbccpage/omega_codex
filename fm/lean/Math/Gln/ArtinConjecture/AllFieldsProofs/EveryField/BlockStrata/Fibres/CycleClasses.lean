import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.Classes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ArtinAllFields.Kron.EulerLocalisation
open Filter Topology
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.FibreCubesAndLattices
open ArtinAllFields ArtinAllFields.Ch ArtinAllFields.Cx

variable {R Δ I Q W₀ M : Type} [CommRing R] [CommGroup Δ] [MulAction Δ I] [AddCommGroup Q] [TopologicalSpace Q]
  [NonarchimedeanAddGroup Q] [T2Space Q] [LocallyCompactSpace Q] [AddCommGroup W₀] [Module R W₀] [AddCommGroup M] [Module R M]
  {Λ : AddSubgroup Q} {τ : Δ → Q}
  (free : ∀ (γ : Δ) (i : I), γ • i = i → γ = 1) (mul : ∀ γ γ' : Δ, τ (γ * γ') = τ γ + τ γ') (de : DenseRange τ)
  (tf : ∀ γ : Δ, IsOfFinOrder γ → γ = 1) (cpt : IsCompact (Λ : Set Q))

include free mul de tf cpt in
theorem cycle_zero (q : (fib R I Λ τ W₀).Ch →ₗ[R] M) (hq : ∀ x, q (d x) = 0) (i : I)
    (q3 : ∀ (U : CompactOpenOverlattice Λ) ts, (∀ t ∈ ts, tau mul t ∈ U.1) → Kron.EulerLocalisation.ω i ts (cls q U 0) = 0)
    {z} (cl : d z = 0) : q z = 0 := by
  let Φ := fib R I Λ τ W₀
  have v : Φ.Valid := valid free mul
  obtain ⟨fr, hfr⟩ := v.exists_coord
  have key (j : Finset (Additive Δ) × CompactOpenOverlattice Λ) := ArtinAllFields.Cx.Tori.exact_of_tori (v := i) (fr := Additive.ofMul ∘ fr)
    (fun t v => congrArg Additive.ofMul (hfr t.toMul v))
    (fun t ht => ⟨1, by rw [one_nsmul]; exact congrArg Additive.ofMul (tf t.toMul ht), fun b => one_nsmul b⟩)
    ((QuotientAddGroup.mk' j.2.1).comp (tau mul)) (cls q j.2)
    (cls_nil q j.2) (cls_closed free mul q hq j.2) (fun t ξ => cls_eqv free mul q j.2 ξ t)
    (fun ξ us mu => by
      have mu' : ∀ t ∈ us, tau mul t ∈ j.2.1 := fun t h => (QuotientAddGroup.eq_zero_iff _).1 (mu t h)
      rw [ω_cls free mul q hq de j.2 ξ i i mu']; exact q3 _ _ mu') j.1
  choose β β1 β2 β3 using key
  have ne : Nonempty (CompactOpenOverlattice Λ) := ⟨(exists_flat cpt (P := ⊤) (by simp) le_top).choose⟩
  let l : Filter (Finset (Additive Δ) × CompactOpenOverlattice Λ) := atTop ×ˢ atBot
  have : l.NeBot := inferInstanceAs (atTop ×ˢ atBot : Filter (Finset (Additive Δ) × CompactOpenOverlattice Λ)).NeBot
  have fin {h} (m : h ∈ fibSub R Λ W₀) (U : CompactOpenOverlattice Λ) : {ξ : Q ⧸ U.1 | h ξ.out ≠ 0}.Finite := by
    have := QuotientAddGroup.discreteTopology U.2.1
    exact ((m.1.2.isCompact.image QuotientAddGroup.continuous_mk).finite_of_discrete).subset fun ξ k =>
      ⟨ξ.out, subset_tsupport _ k, Quotient.out_eq ξ⟩
  have per {h} (m : h ∈ fibSub R Λ W₀) : ∀ᶠ j in l, ∀ x x' : Q, (x : Q ⧸ j.2.1) = x' → h x = h x' := by
    obtain ⟨U, hU⟩ := exists_per cpt m
    filter_upwards [(eventually_le_atBot U).prod_inr _] with j le x x' e
    simpa using (hU _ (le (QuotientAddGroup.eq.1 e)) x).symm
  let g (j : Finset (Additive Δ) × CompactOpenOverlattice Λ) (s : List I) (h : Q → W₀) : M := ∑ᶠ ξ, β j ξ s (h ξ.out)
  have supp (j) (s) {h} (m : h ∈ fibSub R Λ W₀) : Function.support (fun ξ => β j ξ s (h ξ.out)) ⊆ (fin m j.2).toFinset := fun ξ k => by
    rw [Set.Finite.coe_toFinset]
    exact fun e => k (by show β j ξ s (h ξ.out) = 0; rw [e, map_zero])
  let γ (s : List I) (h : Q → W₀) : Germ l M := ↑(fun j => g j s h)
  have co : Φ.IsCo γ := by
    refine ⟨fun a => Germ.coe_eq.2 (.of_forall fun j => finsum_eq_zero_of_forall_eq_zero fun ξ => by rw [β1]; rfl),
      fun s => .of_comb fun r a ma b mb => ?_, fun s a _ z => ?_, fun δ s a m _ => Germ.coe_eq.2 ?_⟩
    · refine (Germ.coe_eq.2 (.of_forall fun j => ?_)).trans (show _ = r • γ s a + γ s b from rfl)
      have fa : (Function.support fun ξ => r • β j ξ s (a ξ.out)).Finite :=
        (fin ma j.2).subset fun ξ k e => k (by show r • β j ξ s (a ξ.out) = 0; rw [e, map_zero, smul_zero])
      have fb : (Function.support fun ξ => β j ξ s (b ξ.out)).Finite :=
        (fin mb j.2).subset fun ξ k e => k (by show β j ξ s (b ξ.out) = 0; rw [e, map_zero])
      show g j s (r • a + b) = r • g j s a + g j s b
      simp only [g, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
      rw [finsum_add_distrib fa fb, smul_finsum' r ((fin ma j.2).subset fun ξ k e => k (by show β j ξ s (a ξ.out) = 0; rw [e, map_zero]))]
    · obtain rfl := (Submodule.mem_bot R).1 (show a ∈ (⊥ : Submodule R (Q → W₀)) from z)
      exact Germ.coe_eq.2 (.of_forall fun j => finsum_eq_zero_of_forall_eq_zero fun ξ => by simp)
    · filter_upwards [(eventually_ge_atTop ({Additive.ofMul δ} : Finset _)).prod_inl _, per (show a ∈ fibSub R Λ W₀ from m)] with j hj p'
      refine (finsum_eq_of_bijective _ (Equiv.addLeft (τ δ : Q ⧸ j.2.1)).bijective fun ξ => ?_).symm
      have b3 : β j ((τ δ : Q ⧸ j.2.1) + ξ) (s.map (Φ.act δ)) = β j ξ s :=
        congrFun (β3 j ξ (Additive.ofMul δ) (hj (Finset.mem_singleton_self _))) s
      show β j ξ s (a ξ.out) = β j ((τ δ : Q ⧸ j.2.1) + ξ) (s.map (Φ.act δ)) (a (((τ δ : Q ⧸ j.2.1) + ξ).out - τ δ))
      rw [b3]
      refine congrArg _ (p' _ _ ?_)
      rw [QuotientAddGroup.mk_sub, Quotient.out_eq ξ |> fun e => (show ((ξ.out : Q) : Q ⧸ j.2.1) = ξ from e),
        show ((((τ δ : Q ⧸ j.2.1) + ξ).out : Q) : Q ⧸ j.2.1) = (τ δ : Q ⧸ j.2.1) + ξ from Quotient.out_eq _, add_sub_cancel_left]
  have key (x : Φ.Ch) : Φ.desc γ (d x) = (↑(q x) : Germ l M) := by
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]; rfl
    | of s h m =>
      have m' : h ∈ fibSub R Λ W₀ := m
      rw [co.desc_d v m]
      refine (ArtinSoluble.Z.K.map_cob (Germ.coeAddHom l) (fun t j => g j t h) s).symm.trans (Germ.coe_eq.2 ?_)
      filter_upwards [per m'] with j p'
      have gF (t : List I) : g j t h = ∑ ξ ∈ (fin m' j.2).toFinset, β j ξ t (h ξ.out) :=
        finsum_eq_sum_of_support_subset _ (supp j t m')
      rw [ArtinSoluble.Z.K.cob_apply]
      simp only [gF]
      rw [ArtinSoluble.Z.K.cob_sum]
      have e (ξ : Q ⧸ j.2.1) : ArtinSoluble.Z.K.cob (fun t => β j ξ t (h ξ.out)) s = cls q j.2 ξ s (h ξ.out) :=
        (ArtinSoluble.Z.K.map_cob (LinearMap.applyₗ (R := R) (h ξ.out)) (β j ξ) s).symm.trans
          (congrArg (fun φ : W₀ →ₗ[R] M => φ (h ξ.out)) (congrFun (β2 j ξ) s))
      simp only [e, cls, LinearMap.comp_apply]
      rw [← map_sum, ← map_sum]
      refine congrArg q ?_
      show gn s _ = gn s ⟨h, m'⟩
      refine congrArg (gn s) (Subtype.ext (funext fun x => ?_))
      simp only [Submodule.coe_sum, Finset.sum_apply, overlatticeCosetFunction_apply, Finset.sum_ite_eq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have e' : h (x : Q ⧸ j.2.1).out = h x := p' _ _ (Quotient.out_eq _)
      rw [e']; split <;> simp_all
  have := key z
  rw [cl, map_zero] at this
  exact (Germ.const_inj (l := l)).1 (this.symm.trans rfl)

end ArtinAllFieldsProofs.StrataBlockAnnihilation.FibreCubesAndLattices
