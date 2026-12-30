import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module MvPowerSeries TensorProduct
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
section
variable {R R' M M' N : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [Fintype N]
theorem free_of_stablyFree_of_semilocal [Finite (MaximalSpectrum R)] (e : (N → R) ≃ₗ[R] M × (R × R)) : Module.Free R M ∧ Module.Finite R M := by
  have : Module.Finite R M := .of_surjective (LinearMap.fst R M _ ∘ₗ e.toLinearMap) (Prod.fst_surjective.comp e.surjective)
  have : Projective R M := .of_split (e.symm.toLinearMap ∘ₗ LinearMap.inl R M _) (LinearMap.fst R M _ ∘ₗ e.toLinearMap) (by ext; simp)
  refine ⟨free_of_flat_of_finrank_eq R M (Fintype.card N - 2) fun P => ?_, ‹_›⟩
  have := P.2
  let _ := Ideal.Quotient.field P.1
  have : Nontrivial R := (Ideal.Quotient.mk P.1).domain_nontrivial
  have := ((e.baseChange R (R ⧸ P.1) _ _).trans (prodRight R (R ⧸ P.1) _ _ _)).finrank_eq
  rw [finrank_prod, finrank_baseChange, finrank_baseChange (M' := R × R)] at this
  simp at this
  omega
theorem trace_det_map_of_direct_summand [Nontrivial R'] [Module.Free R M] [Module.Finite R M] (f : R →+* R') {ι : M →ₗ[R] N → R} {ρ : (N → R) →ₗ[R] M} {ι' : M' →ₗ[R'] N → R'} {ρ' : (N → R') →ₗ[R'] M'}
    (h : ∀ v, ρ (ι v) = v) (h' : ∀ v, ρ' (ι' v) = v) (H : ∀ w, ι' (ρ' (f ∘ w)) = f ∘ ι (ρ w)) : finrank R M = finrank R' M' ∧
    ∀ (A : End R M) (B : End R' M'), (∀ v, ∃ v', ι' v' = f ∘ ι v ∧ ι' (B v') = f ∘ ι (A v)) → f (LinearMap.trace _ _ A) = LinearMap.trace _ _ B ∧ f (LinearMap.det A) = LinearMap.det B := by
  classical
  have := f.domain_nontrivial
  let b := Free.chooseBasis R M
  let φ : M → M' := fun v => ρ' (f ∘ ι v)
  have h1 : ∀ v, ι' (φ v) = f ∘ ι v := fun v => by rw [H, h]
  have ij : Function.Injective ι' := Function.LeftInverse.injective h'
  let E := toLin' ((LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ ρ)).map f) ∘ₗ ι'
  have hE : ∀ v j, E (φ v) j = f (b.repr v j) := fun v j => by
    simp only [E, LinearMap.comp_apply, h1, toLin'_apply, ← f.map_mulVec, LinearMap.toMatrix'_mulVec, h]; rfl
  let G := Fintype.linearCombination R' (φ ∘ b)
  have GE : ∀ v, G (E (φ v)) = φ v := fun v => ij (funext fun i => by
    conv_rhs => rw [h1, ← b.sum_repr v, map_sum]
    simp [G, Fintype.linearCombination_apply, hE, h1])
  let e : M' ≃ₗ[R'] _ → R' := LinearEquiv.ofLinearMap E G (LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun i => by simp [G, hE, Finsupp.single_apply, Pi.single_apply, eq_comm])) (LinearMap.ext fun v => by
    have : G ∘ₗ E ∘ₗ ρ' = ρ' := LinearMap.pi_ext' fun j => LinearMap.ext_ring (by
      have k : ρ' (Pi.single j 1) = φ (ρ (Pi.single j 1)) := ij (by rw [h1, ← H]; congr; ext i; simp [Pi.single_apply])
      simp [k, GE])
    simpa [h'] using LinearMap.congr_fun this (ι' v))
  let b' := Basis.ofEquivFun e
  refine ⟨(finrank_eq_card_basis b).trans (finrank_eq_card_basis b').symm, fun A B k => ?_⟩
  have m : LinearMap.toMatrix b' b' B = (LinearMap.toMatrix b b A).map f := Matrix.ext fun i j => by
    obtain ⟨v, k1, k2⟩ := k (b j)
    have : b' j = v := by rw [ij (k1.trans (h1 _).symm)]; simp [b', e, G]
    rw [map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, this, ij (k2.trans (h1 _).symm), ← hE]; rfl
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.trace_eq_matrix_trace R' b', ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b', m]
  exact ⟨AddMonoidHom.map_trace f _, f.map_det _⟩
variable {h : ℕ} {ξ b : Fin h ⊕ Fin h → R}
theorem symplecticForm_swap_eq_neg (v w : Fin h ⊕ Fin h → R) : mu v w = -mu w v := by
  simp only [mu, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplecticForm_map_ringHom (f : R →+* R') (v w : Fin h ⊕ Fin h → R) : mu (f ∘ v) (f ∘ w) = f (mu v w) := by simp [mu]
theorem symplecticForm_add_smul_sub_smul (u w : Fin h ⊕ Fin h → R) (s t : R) : mu u (w + s • ξ - t • b) = mu u w + s * mu u ξ - t * mu u b := by
  simp only [← koszulMap_eq_mu, map_add, map_sub, map_smul, smul_eq_mul]
theorem exists_symplecticForm_eq_one (u : Ideal.span (Set.range ξ) = ⊤) : ∃ b, mu ξ b = 1 := by
  obtain ⟨a, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 u)
  exact ⟨Sum.elim (fun i => -a (.inr i)) fun i => a (.inl i), by simp [mu, ← e, Finset.sum_add_distrib, mul_comm]⟩
theorem nonempty_linearEquiv_prod_of_retraction (u : mu ξ b = 1) {ι : M →ₗ[R] _ → R} {ρ : (_ → R) →ₗ[R] M} (k : ∀ v, ρ (ι v) = v) (H : ∀ w, ι (ρ w) = w + mu b w • ξ - mu ξ w • b) :
    Nonempty ((Fin h ⊕ Fin h → R) ≃ₗ[R] M × (R × R)) := by
  have u' := symplecticForm_swap_eq_neg b ξ
  have a1 : ∀ v, mu ξ (ι v) = 0 := fun v => by rw [← k v, H, symplecticForm_add_smul_sub_smul, mu_self_eq_zero, u]; ring
  have a2 : ∀ v, mu b (ι v) = 0 := fun v => by rw [← k v, H, symplecticForm_add_smul_sub_smul, mu_self_eq_zero, u', u]; ring
  refine ⟨.ofBijective (ρ.prod ((kaPhi b).prod (kaPhi ξ))) ⟨(injective_iff_map_eq_zero _).2 fun w e => ?_, fun ⟨v, s, t⟩ => ⟨ι v + (-s) • ξ - (-t) • b, ?_⟩⟩⟩
  · replace e : (ρ w, mu b w, mu ξ w) = 0 := e
    simp only [Prod.mk_eq_zero] at e
    simpa [e] using (H w).symm
  · have c1 : mu b (ι v + (-s) • ξ - (-t) • b) = s := by rw [symplecticForm_add_smul_sub_smul, mu_self_eq_zero, u', u, a2]; ring
    have c2 : mu ξ (ι v + (-s) • ξ - (-t) • b) = t := by rw [symplecticForm_add_smul_sub_smul, mu_self_eq_zero, u, a1]; ring
    exact Prod.ext (Function.LeftInverse.injective k ((H _).trans (by rw [c1, c2]; module))) (Prod.ext c1 c2)
end
section
variable {V R R' : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [CommRing R'] [TopologicalSpace R'] {ψ : V →* R}
theorem ringHom_comp_mem_Zc (f : R →+* R') (c : Continuous f) {ψ' : V →* R'} (e : ∀ y, f (ψ y) = ψ' y) : ∀ z ∈ ContinuousTwistedCocycles ψ, f ∘ z ∈ ContinuousTwistedCocycles ψ' := fun z m => by
  induction m using Submodule.span_induction with
  | mem z m => exact Submodule.subset_span ⟨c.comp m.1, fun u v => by simp [m.2, e]⟩
  | zero => convert (ContinuousTwistedCocycles ψ').zero_mem; ext; simp
  | add _ _ _ _ a b => convert add_mem a b; ext; simp
  | smul r _ _ a => convert Submodule.smul_mem _ (f r) a; ext; simp
theorem cohomology_directSummand_generator_values [IsTopologicalRing R] {h : ℕ} {x : Fin h ⊕ Fin h → V} {ξ b : Fin h ⊕ Fin h → R} (c : Continuous ψ) (u : mu ξ b = 1) (e : ∀ i, ψ (x i) - 1 = ξ i)
    (h1 : ∀ z ∈ ContinuousTwistedCocycles ψ, z ∘ x = 0 → z = 0) (h2 : ∀ w, mu ξ w = 0 ↔ ∃ z ∈ ContinuousTwistedCocycles ψ, z ∘ x = w) : ∃ (ι : TwistedFirstCohomology ψ →ₗ[R] _ → R) (ρ : (_ → R) →ₗ[R] TwistedFirstCohomology ψ), (∀ v, ρ (ι v) = v) ∧
      (∀ w, ι (ρ w) = w + mu b w • ξ - mu ξ w • b) ∧ ∀ z : ContinuousTwistedCocycles ψ, ι (Submodule.Quotient.mk z) = z.1 ∘ x + mu b (z.1 ∘ x) • ξ := by
  have u' := symplecticForm_swap_eq_neg b ξ
  let π : (_ → R) →ₗ[R] _ → R := .id + (kaPhi b).smulRight ξ - (kaPhi ξ).smulRight b
  have hπ : ∀ w, π w = w + mu b w • ξ - mu ξ w • b := fun _ => rfl
  let l : ContinuousTwistedCocycles ψ →ₗ[R] _ → R := π ∘ₗ LinearMap.funLeft R R x ∘ₗ (ContinuousTwistedCocycles ψ).subtype
  have hl : ∀ z, l z = z.1 ∘ x + mu b (z.1 ∘ x) • ξ := fun z => (hπ (z.1 ∘ x)).trans (by rw [(h2 _).2 ⟨_, z.2, rfl⟩, zero_smul, sub_zero])
  have o : (fun y => ψ y - 1) ∈ ContinuousTwistedCocycles ψ := Submodule.subset_span ⟨c.sub continuous_const, fun y z => by simp only [map_mul]; ring⟩
  have e' : (fun y => ψ y - 1) ∘ x = ξ := funext e
  have k : (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) = LinearMap.ker l := Submodule.ext fun z => by
    refine Submodule.mem_span_singleton.trans ⟨fun ⟨r, q⟩ => ?_, fun q => ⟨-mu b (z.1 ∘ x), ?_⟩⟩
    · obtain rfl : r • ⟨_, o⟩ = z := Subtype.ext q
      rw [LinearMap.mem_ker, map_smul, hl, e', u', u]; simp
    · refine (sub_eq_zero.1 (h1 _ (sub_mem z.2 (Submodule.smul_mem _ _ o)) ?_)).symm
      rw [← LinearMap.mem_ker.1 q, hl, ← e']; ext; simp
  let ι := Submodule.liftQ _ l k.le
  have ij : Function.Injective ι := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ k.ge)
  have pp : ∀ w, π (π w) = π w := fun w => by rw [hπ (π w), hπ, symplecticForm_add_smul_sub_smul, symplecticForm_add_smul_sub_smul, mu_self_eq_zero, mu_self_eq_zero, u', u]; simp
  have rg : ∀ w, π w ∈ LinearMap.range ι := fun w => by
    obtain ⟨z, m, q⟩ := (h2 (π w)).1 (by rw [hπ, symplecticForm_add_smul_sub_smul, mu_self_eq_zero, u]; ring)
    exact ⟨Submodule.Quotient.mk ⟨z, m⟩, (congrArg π q).trans (pp w)⟩
  refine ⟨ι, π.codRestrictOfInjective ι ij rg, fun v => ij ?_, fun w => π.codRestrictOfInjective_comp_apply ι ij rg w, hl⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [LinearMap.codRestrictOfInjective_comp_apply]
  exact pp _
end
theorem eval_mem_closed_subring_of_X_mem {p : ℕ} [Fact p.Prime] {I A : Type} [CommRing A] [TopologicalSpace A] (ev : MvPowerSeries I ℤ_[p] →+* A) (c : Continuous ev) (S : Subring A) (s : IsClosed (S : Set A))
    (h : ∀ i, ev (X i) ∈ S) (a) : ev a ∈ S := by
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on a (s.preimage c) fun P => ?_
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C]
    exact PadicInt.denseRange_intCast.induction_on r (s.preimage (c.comp WithPiTopology.continuous_C)) fun z => by simp
  | add _ _ a b => rw [MvPolynomial.coe_add, map_add]; exact add_mem a b
  | mul_X _ i a => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]; exact mul_mem a (h i)
end ProPGrothendieck.IR
