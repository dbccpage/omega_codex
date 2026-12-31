import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.EigenspaceBound.GeneralizedEigenspaces
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.EigenspaceBound.Dual
noncomputable section
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.EigenspaceBound
open CategoryTheory
variable {T Γ : Type} [CommRing T] [Algebra ℂ T] [Group Γ] {θ : T →ₐ[ℂ] ℂ} {H : ℕ → ModuleCat.{0} T} {C D : Rep.{0} T Γ} {n : ℕ}

theorem Step.retract (h : Step θ n H (groupCohomology C)) (i : D ⟶ C) (p : C ⟶ D) {e} (he : θ e ≠ 0) (a : ∀ x, p.hom (i.hom x) = x)
    (b : ∀ x, i.hom (p.hom x) = e • x) : Step θ n H (groupCohomology D) := by
  have key {C D : Rep.{0} T Γ} (i : D ⟶ C) (p : C ⟶ D) (e : T) (b : ∀ x, i.hom (p.hom x) = e • x) (k y) :
      ((groupCohomology.functor T Γ k).map i).hom (((groupCohomology.functor T Γ k).map p).hom y) = e • y :=
    (congrArg (·.hom y) ((groupCohomology.functor T Γ k).map_comp p i)).symm.trans
      (map_scalar _ k ((groupCohomology.cochainsFunctor T Γ).map (p ≫ i)) e (fun x => funext fun g => b (x g)) y)
  exact h.sub (fun k => ((groupCohomology.functor T Γ k).map i).hom)
    (fun k => Function.LeftInverse.injective (g := ((groupCohomology.functor T Γ k).map p).hom) fun y =>
      (key p i 1 (by simpa using a) k y).trans (one_smul _ _)) he fun k y => ⟨_, key i p e b k y⟩

theorem Step.ker (h : Step θ n H (groupCohomology C)) (i : D ⟶ C) (inj : Function.Injective i.hom) {u} (z : θ u = 0)
    (ex : ∀ y : C, u • y = 0 ↔ ∃ x, i.hom x = y) (sur : ∀ y : C, ∃ x : C, u • x = y) : Step θ (n + 1) H (groupCohomology D) := by
  let X : ShortComplex (Rep.{0} T Γ) := .mk i (u • 𝟙 C) (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => (ex _).2 ⟨x, rfl⟩)))
  have m := (Rep.mono_iff_injective i).2 inj
  have hX : X.ShortExact := .mk' ((forget₂ (Rep.{0} T Γ) (ModuleCat T)).reflects_exact_of_faithful _ ((ShortComplex.moduleCat_exact_iff _).2 fun y => (ex y).1))
    m ((Rep.epi_iff_surjective _).2 sur)
  refine h.succ (fun k => ((groupCohomology.functor T Γ k).map i).hom) ((ModuleCat.mono_iff_injective _).1 (groupCohomology.mono_map_0_of_mono i))
    (fun k => (groupCohomology.δ hX k _ rfl).hom) (fun k => (ShortComplex.moduleCat_exact_iff _).1 (groupCohomology.mapShortComplex₁_exact hX (i := k) rfl)) z
    fun k y hy => (ShortComplex.moduleCat_exact_iff _).1 (groupCohomology.mapShortComplex₂_exact hX k) y ?_
  exact (map_scalar _ k ((groupCohomology.cochainsFunctor T Γ).map (u • 𝟙 C)) u (fun _ => rfl) y).trans hy

def incl {s t : Set T} (h : s ⊆ t) : tors C t ⟶ tors C s :=
  Rep.ofHom ⟨Submodule.inclusion (show tor C t ≤ tor C s from fun _ m u k => m u (h k)), fun _ => rfl⟩

variable (C) in
theorem step (I : Ideal T) (z : ∀ t ∈ I, θ t = 0) (u : Fin n → T) (mem : ∀ i, u i ∈ I)
    (reg : ∀ i, ∀ y ∈ tor C (u '' .Iio i), ∃ x ∈ tor C (u '' .Iio i), u i • x = y) {e} (he : 1 - e ∈ I)
    (kill : ∀ t ∈ I, ∀ y ∈ tor C (.range u), (e * t) • y = 0) : Step θ n (groupCohomology C) (groupCohomology (tors C I)) := by
  have key (m : ℕ) (le : m ≤ n) : Step θ m (groupCohomology C) (groupCohomology (tors C (u '' {i | i.1 < m}))) := by
    induction m with
    | zero =>
      rw [show u '' {i | i.1 < 0} = ∅ by simp]
      exact Step.retract (C := .of C.ρ) (D := tors C ∅) .refl (Rep.ofHom ⟨(tor C ∅).subtype, fun _ => rfl⟩)
        (Rep.ofHom ⟨LinearMap.id.codRestrict (tor C ∅) fun _ _ => False.elim, fun _ => rfl⟩) (e := 1) (by simp) (fun _ => rfl) fun _ => (one_smul _ _).symm
    | succ m ih =>
      rw [show {i : Fin n | i.1 < m + 1} = insert ⟨m, le⟩ {i | i.1 < m} by ext; simp [Fin.ext_iff]; omega, Set.image_insert_eq]
      refine (ih (by omega)).ker (incl (Set.subset_insert _ _)) (fun x y h => Subtype.ext (congrArg Subtype.val h :)) (z _ (mem ⟨m, le⟩))
        (fun y => ⟨fun h => ⟨⟨y.1, Set.forall_mem_insert.2 ⟨congrArg Subtype.val h, y.2⟩⟩, rfl⟩, ?_⟩) fun y => ?_
      · rintro ⟨x, rfl⟩; exact Subtype.ext (x.2 _ (.inl rfl))
      · obtain ⟨x, a, b⟩ := reg ⟨m, le⟩ y.1 y.2
        exact ⟨⟨x, a⟩, Subtype.ext b⟩
  have h := key n le_rfl
  rw [show u '' {i | i.1 < n} = .range u by simp] at h
  have k : ∀ y ∈ tor C (.range u), LinearMap.lsmul T C e y ∈ tor C I := fun y m t ht => by rw [LinearMap.lsmul_apply, smul_smul, mul_comm, kill t ht y m]
  refine h.retract (incl (Set.range_subset_iff.2 mem)) (Rep.ofHom ⟨LinearMap.restrict _ k, fun g => LinearMap.ext fun x => Subtype.ext ((C.ρ g).map_smul e x.1).symm⟩)
    (e := e) (fun h => by simpa [h] using z _ he) (fun x => Subtype.ext ?_) fun _ => rfl
  have := x.2 _ he
  rw [sub_smul, one_smul, sub_eq_zero] at this
  exact this.symm

open ModuleCat.Algebra in
theorem edim_X_eq_cdim {M : ModuleCat.{0} T} (_ : FiniteDimensional ℂ M) {ι X : Type} {_ : AddCommGroup X} {_ : Module ℂ X} (p : MvPolynomial ι ℂ → Module.End ℂ X) (c : ι → ℂ)
    (σ : T →ₐ[ℂ] MvPolynomial ι ℂ) (s : Function.Surjective σ) (hθ : ∀ t, MvPolynomial.eval c (σ t) = θ t)
    (h : ∃ Φ : M ≃+ Module.Dual ℂ X, (∀ (c : ℂ) y, Φ (algebraMap ℂ T c • y) = c • Φ y) ∧ ∀ t m x, Φ m (p (σ t) x) = Φ (t • m) x) :
    genEigenspaceDim (fun i => p (.X i)) c = characterEigenspaceDim M θ := by
  obtain ⟨Φ, a, b⟩ := h
  exact edim_X_eq_of_dual (act M) θ p c σ s hθ (Φ.toLinearEquiv a) b

theorem groupHomology_dual_torsion {G Y W : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {L : ArithmeticGroupCohomology.Level ℂ G} (a : L.Act T)
    (ρ : Representation ℂ Γ W) (ι : Γ →* G) (τ : Representation ℂ Γ Y) {s : Set T} (q : MonoidAlgebra ℂ G →ₗ[ℂ] Y) (sur : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ x ∈ L.ideal ⊔ .span (a.op '' s)) (eq : ∀ γ x, q (.single (ι γ) 1 * x) = τ γ (q x)) (k : ℕ) :
    ∃ Φ : groupCohomology (tors (AutomorphicCohomology.coefficientModule a ρ ι) s) k ≃+ Module.Dual ℂ (groupHomology (.of (ρ.dual.tprod τ)) k),
      (∀ (c : ℂ) y, Φ (algebraMap ℂ T c • y) = c • Φ y) ∧ ∀ (t : T) (f : (ρ.dual.tprod τ).IntertwiningMap (ρ.dual.tprod τ)),
        (∀ w x, f (w ⊗ₜ q x) = w ⊗ₜ q (x * a.op t)) → ∀ m x, Φ m (((groupHomology.functor ℂ Γ k).map (Rep.ofHom f)).hom x) = Φ (t • m) x := by
  obtain ⟨E, Eρ, Et⟩ := exists_hom a ρ ι τ q sur ker eq
  obtain ⟨D, hD⟩ := exists_pair Y W
  obtain ⟨Φ, l, m⟩ := groupHomology_dual (.of (ρ.dual.tprod τ)) (tors (AutomorphicCohomology.coefficientModule a ρ ι) s) (E.trans D.toAddEquiv) (fun γ f => TensorProduct.ext' fun w y => by
    change D (E _) _ = D (E _) (ρ.dual γ⁻¹ w ⊗ₜ τ γ⁻¹ y)
    rw [hD, hD, Eρ, Representation.dual_apply, inv_inv]; rfl) k
  refine ⟨Φ, fun c => l _ c fun y => TensorProduct.ext' fun w => sur.forall.2 fun x => ?_, fun t f h => m t _ fun y => TensorProduct.ext' fun w => sur.forall.2 fun x => ?_⟩
  · change D (E _) _ = c • D (E _) _
    rw [hD, hD, Et, mul_op_alg a q fun x m => (ker x).2 (Ideal.mem_sup_left m), map_smul, map_smul]
  · change D (E _) _ = D (E _) (f _)
    rw [h, hD, hD, Et]

def endHom (A : Rep.{0} ℂ Γ) : End A →ₐ[ℂ] Module.End ℂ A where
  toFun f := f.hom.toLinearMap
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} (S V : Finset (Pl K)) (ξ : Top.Chars K N ℂ) {r : Pl K → ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ Γ W) (φ : Γ →* GLq K N) (Q : Pl K → Polynomial ℂ)

def spec : MvPolynomial (HeckeLetter N S V) ℂ →ₐ[ℂ] AutomorphicCohomology.TS V N := MvPolynomial.aeval (Sum.elim .X fun x => .C (∏ i, ξ x.1 i (x.2.1 i)))

theorem spec_surj : Function.Surjective (spec S V ξ) := fun t => ⟨MvPolynomial.rename .inl t, by
  rw [spec, MvPolynomial.aeval_rename, Sum.elim_comp_inl, MvPolynomial.aeval_X_left_apply]⟩

theorem eval_spec (t) : MvPolynomial.eval (eigs N V Q) (spec S V ξ t) = MvPolynomial.aeval (value S V ξ Q) t := by
  refine AlgHom.congr_fun (φ₁ := (MvPolynomial.aeval (eigs N V Q)).comp (spec S V ξ)) (MvPolynomial.algHom_ext fun i => ?_) t
  rw [AlgHom.comp_apply, spec, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  cases i
  exacts [MvPolynomial.aeval_X _ _, MvPolynomial.aeval_C _ _]

variable {S V ξ} {a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ)} (h : Presents ξ a)
include h

theorem steps : Step (MvPolynomial.aeval (value S V ξ Q)) (N * S.card) (AutomorphicCohomology.coefficientCohomology a ρ ((rationalToAdelicGL₅ K N).comp φ))
    (groupCohomology (tors (AutomorphicCohomology.coefficientModule a ρ ((rationalToAdelicGL₅ K N).comp φ)) (ideal S V ξ))) := by
  obtain ⟨u, mem, reg, e, he, k⟩ := h.reg
  have z : ideal S V ξ ≤ RingHom.ker (MvPolynomial.aeval (R := ℂ) (value S V ξ Q)) := Ideal.span_le.2 (Set.range_subset_iff.2 fun x => by
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]; exact sub_self _)
  exact step (AutomorphicCohomology.coefficientModule a ρ _) _ (fun _ m => z m) u mem (fun i => divisible a (reg i)) he fun t m => kills a (k t m)

theorem dual [FiniteDimensional ℂ W] (k : ℕ) :
    ∃ Φ : groupCohomology (tors (AutomorphicCohomology.coefficientModule a ρ ((rationalToAdelicGL₅ K N).comp φ)) (ideal S V ξ)) k ≃+ Module.Dual ℂ (groupHomology (.of (co S ξ ρ φ)) k),
      (∀ (c : ℂ) y, Φ (algebraMap ℂ (MvPolynomial (HeckeLetter N S V) ℂ) c • y) = c • Φ y) ∧ ∀ t m x, Φ m (onH S V ξ ρ φ k (spec S V ξ t) x) = Φ (t • m) x := by
  obtain ⟨q, sur, ker, eq, op⟩ := h.map
  have z (x) (m : x ∈ (AutomorphicCohomology.principalLevel₂ N r).ideal) : q x = 0 := (ker x).2 (Ideal.mem_sup_left m)
  obtain ⟨o, ho⟩ : ∃ o : AutomorphicCohomology.TS V N →ₐ[ℂ] Module.End ℂ ((series S ξ).ind ℂ), ∀ t y, onSeries S V ξ t y = o t y :=
    ⟨(endHom _).comp (((series S ξ).exists_op ℂ).choose.comp (MvPolynomial.rename fun a => (a.1.1, a.2))), fun t y => by rw [onSeries, Top.Chr.op_eq]; rfl⟩
  have key (t x) : q (x * a.op t) = onSeries S V ξ (spec S V ξ t) (q x) := (mul_op a (fun x => ∏ i, ξ x.1 i (x.2.1 i)) q o z (fun x b => (op x b).trans (ho _ _))
    (fun x b => (ker _).2 (Ideal.mul_mem_left _ x (Ideal.mem_sup_right (Ideal.subset_span ⟨_, Ideal.subset_span ⟨b, rfl⟩, rfl⟩)))) t x).trans (ho _ _).symm
  obtain ⟨Φ, l, m⟩ := groupHomology_dual_torsion a ρ ((rationalToAdelicGL₅ K N).comp φ) (((series S ξ).rho ℂ).comp φ) q sur ker (fun γ x => Subtype.ext (funext (eq _ x))) k
  exact ⟨Φ, l, fun t => m t (onCo S V ξ ρ φ _) fun w x => congrArg (w ⊗ₜ[ℂ] ·) (key t x).symm⟩

theorem gone [FiniteDimensional ℂ W] (d : ∀ k, IsKilledOffCharacter (MvPolynomial.aeval (value S V ξ Q)) (AutomorphicCohomology.coefficientCohomology a ρ ((rationalToAdelicGL₅ K N).comp φ) k)) : Gone S V ξ ρ φ Q := fun k => by
  obtain ⟨t, ne, z⟩ := (steps ρ φ Q h).dead d k
  obtain ⟨Φ, -, m⟩ := dual ρ φ h k
  exact ⟨_, (eval_spec S V ξ Q t).trans_ne ne, LinearMap.ext fun x => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (Φ.surjective.forall.2 fun y =>
    (m t y x).trans (LinearMap.congr_fun (Φ.map_eq_zero_iff.2 (z y)) x))⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.EigenspaceBound
