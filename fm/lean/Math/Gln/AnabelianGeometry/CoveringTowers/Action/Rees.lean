import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open CategoryTheory Limits

section Abelian

variable {C : Type*} [Category C] [Abelian C] {Z : C} (P : ProjectiveResolution Z)

def HomExactAt (A : C) (n : ℕ) : Prop :=
  ∀ c : P.complex.X n ⟶ A, P.complex.d (n + 1) n ≫ c = 0 → ∃ b, P.complex.d n (n - 1) ≫ b = c

theorem shortExact_cokernel {A A' : C} (f : A ⟶ A') [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  .mk' (ShortComplex.exact_cokernel f) ‹_› (inferInstanceAs (Epi (cokernel.π f)))

theorem exists_coboundary_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}
    (h : ∀ i < n, HomExactAt P S.X₃ i) {c : P.complex.X n ⟶ S.X₁}
    (hc : ∃ b, P.complex.d n (n - 1) ≫ b = c ≫ S.f) : ∃ b, P.complex.d n (n - 1) ≫ b = c := by
  have := hS.mono_f
  have := hS.epi_g
  obtain _ | n := n
  · obtain ⟨b, hb⟩ := hc
    exact ⟨0, by simp [← cancel_mono S.f, ← hb]⟩
  rw [Nat.add_sub_cancel] at hc ⊢
  obtain ⟨b, hb⟩ := hc
  obtain ⟨a, ha⟩ := h n n.lt_succ_self (b ≫ S.g) (by simp [reassoc_of% hb])
  exact ⟨hS.exact.lift (b - P.complex.d n (n - 1) ≫ Projective.factorThru a S.g) (by simp [ha]),
    by simp [← cancel_mono S.f, hb]⟩

end Abelian

variable {R H D M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def HasRegularSequence (τ : D → Module.End R M) : ℕ → Submodule R M → Prop
  | 0, _ => True
  | n + 1, N => ∃ d, (∀ m, τ d m - m ∈ N → m ∈ N) ∧
      HasRegularSequence τ n (LinearMap.range (τ d - 1) ⊔ N)

theorem isZero_groupCohomology_iff [Group H] (P : ProjectiveResolution (Rep.trivial R H R))
    {A : Rep.{0} R H} {n : ℕ} : IsZero (groupCohomology A n) ↔ HomExactAt P A n := by
  rw [(groupCohomologyIso A n P).isZero_iff, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by cases n <;> simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rfl

section Commutative

variable [CommGroup H] (P : ProjectiveResolution (Rep.trivial R H R))

theorem exists_coboundary_applyAsHom {A : Rep.{0} R H} (x : H) {n : ℕ} {c : P.complex.X n ⟶ A}
    (hc : P.complex.d (n + 1) n ≫ c = 0) :
    ∃ b, P.complex.d n (n - 1) ≫ b = c ≫ (A.applyAsHom x - 𝟙 A) := by
  let φ : P.complex ⟶ P.complex := ⟨fun i => Rep.applyAsHom _ x, fun _ _ _ => Rep.applyAsHom_comm ..⟩
  have hφ : φ ≫ P.π = P.π := HomologicalComplex.to_single_hom_ext (Rep.applyAsHom_comm (P.π.f 0) x)
  have h := P.liftHomotopy (𝟙 _) φ (𝟙 _) (by simpa using hφ) (by simp)
  have hn : (P.complex.X n).applyAsHom x = _ := h.comm n
  refine ⟨h.hom (n - 1) n ≫ c, ?_⟩
  rw [Preadditive.comp_sub, ← Rep.applyAsHom_comm, hn, dNext_nat, Homotopy.prevD_chainComplex]
  simp [hc]

theorem HasRegularSequence.homExactAt {τ : D → Module.End R M} {A : Rep.{0} R H} {π : M →ₗ[R] A}
    {n : ℕ} (h : HasRegularSequence τ n (LinearMap.ker π)) (hπ : Function.Surjective π) (ψ : D → H)
    (hψ : ∀ d m, π (τ d m) = A.ρ (ψ d) (π m)) : ∀ i < n, HomExactAt P A i := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    obtain ⟨d, hd, h⟩ := h
    let f : A ⟶ A := A.applyAsHom (ψ d) - 𝟙 A
    have hf (m : M) : f.hom (π m) = π (τ d m - m) := by rw [map_sub, hψ]; rfl
    have : Mono f := (Rep.mono_iff_injective f).2 <| (injective_iff_map_eq_zero _).2 <|
      hπ.forall.2 fun m hm => hd m ((hf m).symm.trans hm)
    have hS := shortExact_cokernel f
    have hker : LinearMap.range f.hom.toLinearMap = LinearMap.ker (cokernel.π f).hom.toLinearMap :=
      (hS.exact.map (forget₂ (Rep R H) (ModuleCat R))).moduleCat_range_eq_ker
    refine fun i hi c hc => exists_coboundary_of_shortExact P hS (fun j hj => ?_)
      (exists_coboundary_applyAsHom P _ hc)
    refine ih (π := (cokernel.π f).hom.toLinearMap ∘ₗ π) ?_
      (((Rep.epi_iff_surjective _).1 hS.epi_g).comp hπ)
      (fun d m => (congrArg (cokernel.π f).hom (hψ d m)).trans (Rep.hom_comm_apply ..)) j (by omega)
    rwa [LinearMap.ker_comp, ← hker,
      ← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hπ),
      show f.hom.toLinearMap ∘ₗ π = π ∘ₗ (τ d - 1) from LinearMap.ext hf, LinearMap.range_comp,
      Submodule.comap_map_eq]

end Commutative

variable [Group H] (B : Subgroup H) [B.Normal]

def coindComponent (A : Rep.{0} R H) (x : H) :
    Rep.res B.subtype (Rep.coind B.subtype (Rep.res B.subtype A)) ⟶ Rep.res B.subtype A :=
  Rep.ofHom ⟨A.ρ x⁻¹ ∘ₗ LinearMap.proj x ∘ₗ Submodule.subtype _, fun b => LinearMap.ext fun f => by
    have := f.2 (MulAut.conjNormal x b) x
    change A.ρ x⁻¹ (f.1 (x * b)) = A.ρ b (A.ρ x⁻¹ (f.1 x))
    simp_all⟩

theorem coindComponent_apply (A : Rep.{0} R H) (x : H) (f : Rep.coind B.subtype (Rep.res B.subtype A)) :
    (coindComponent B A x).hom f = A.ρ x⁻¹ (f.1 x) := rfl

theorem HomExactAt.res_coind {P : ProjectiveResolution (Rep.trivial R B R)} {A : Rep.{0} R H} {n : ℕ}
    (h : HomExactAt P (Rep.res B.subtype A) n) :
    HomExactAt P (Rep.res B.subtype (Rep.coind B.subtype (Rep.res B.subtype A))) n := by
  intro c hc
  choose! s hs using h
  let t (x : H) := s (c ≫ coindComponent B A x)
  have ht (b : B) (x : H) : t (b * x) = t x := by
    refine congrArg (fun u => s (c ≫ u)) (Rep.hom_ext (DFunLike.ext _ _ fun f => ?_))
    rw [coindComponent_apply, coindComponent_apply, show f.1 (b * x) = _ from f.2 b x]
    simp
  refine ⟨Rep.ofHom ⟨(LinearMap.pi fun x => A.ρ x ∘ₗ (t x).hom.toLinearMap).codRestrict _
    fun v b x => by simp [ht], fun b => ?_⟩, ?_⟩
  · ext v x
    change A.ρ x ((t x).hom ((P.complex.X (n - 1)).ρ b v)) = A.ρ (x * b) ((t (x * b)).hom v)
    rw [Rep.hom_comm_apply, ← ht (MulAut.conjNormal x b) x]
    simp
  · ext v x
    have := hs (c ≫ coindComponent B A x) (by rw [reassoc_of% hc, zero_comp])
    exact congr(A.ρ x (($this).hom v)).trans (A.ρ.self_inv_apply x _)

theorem isZero_groupCohomology_of_normal {A : Rep.{0} R H} {n : ℕ}
    (h : ∀ i < n, IsZero (groupCohomology (Rep.res B.subtype A) i)) :
    ∀ i < n, IsZero (groupCohomology A i) := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    let P := Rep.barResolution R H
    let f : A ⟶ Rep.coind B.subtype (Rep.res B.subtype A) := Rep.resCoindHomEquiv.{0} _ _ _ (𝟙 _)
    have : Mono f := (Rep.mono_iff_injective f).2 fun a a' ha =>
      (A.ρ.apply_bijective 1).1 congr(($ha).1 1)
    have hS := shortExact_cokernel f
    have hQ := ih (A := cokernel f) fun i hi =>
      (groupCohomology.mapShortComplex₃_exact ((Rep.shortExact_res B.subtype).2 hS)
        (i := i) rfl).isZero_of_both_isZero ((isZero_groupCohomology_iff (Rep.barResolution R B)).2
          (.res_coind B ((isZero_groupCohomology_iff _).1 (h i (by omega))))) (h (i + 1) (by omega))
    refine fun i hi => (isZero_groupCohomology_iff P).2 fun c hc => exists_coboundary_of_shortExact P hS
      (fun j hj => (isZero_groupCohomology_iff P).1 (hQ j (by omega))) ?_
    exact (isZero_groupCohomology_iff P).1 ((h i hi).of_iso (groupCohomology.coindIso _ i)) (c ≫ f)
      (by rw [reassoc_of% hc, zero_comp])

structure LowCohomologyVanishes (σ : H → M → M) : Prop where
  zero : ∀ a : M, (∀ x, σ x a = a) → a = 0
  one : ∀ c : H → M, (∀ x y, σ x (c y) - c (x * y) + c x = 0) → ∃ b : M, ∀ x, c x = σ x b - b
  two : ∀ c : H → H → M, (∀ x y z, σ x (c y z) - c (x * y) z + c x (y * z) - c x y = 0) →
    ∃ b : H → M, ∀ x y, c x y = σ x (b y) - b (x * y) + b x
  three : ∀ c : H → H → H → M,
    (∀ x y z w, σ x (c y z w) - c (x * y) z w + c x (y * z) w - c x y (z * w) + c x y z = 0) →
    ∃ b : H → H → M, ∀ x y z, c x y z = σ x (b y z) - b (x * y) z + b x (y * z) - b x y

theorem exists_inhomogeneous_coboundary {A : Rep.{0} R H} {n : ℕ} (h : IsZero (groupCohomology A (n + 1)))
    (c : (Fin (n + 1) → H) → A) (hc : ∀ x, (inhomogeneousCochains.d A (n + 1)).hom c x = 0) :
    ∃ b : List H → A, ∀ x, c x = (inhomogeneousCochains.d A n).hom (fun y => b (List.ofFn y)) x := by
  rw [groupCohomology, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  rw [← groupCohomology.inhomogeneousCochains.d_def] at hc ⊢
  obtain ⟨b, hb⟩ := h c (funext hc)
  refine ⟨Function.extend List.ofFn b 0, ?_⟩
  rw [funext (List.ofFn_injective.extend_apply b 0)]
  exact congrFun hb.symm

attribute [local simp high] inhomogeneousCochains.d_hom_apply Fin.sum_univ_succ Fin.contractNth pow_succ
  sub_eq_add_neg add_assoc neg_add in
theorem LowCohomologyVanishes.of_isZero {σ : Representation R H M}
    (h : ∀ i < 4, IsZero (groupCohomology (Rep.of σ) i)) : LowCohomologyVanishes fun x a => σ x a where
  zero a ha := congrArg Subtype.val <| (ModuleCat.subsingleton_of_isZero
    ((h 0 (by omega)).of_iso (groupCohomology.H0Iso _).symm)).elim ⟨a, ha⟩ 0
  one c hc := by
    obtain ⟨b, hb⟩ := exists_inhomogeneous_coboundary (h 1 (by omega)) (fun x => c (x 0))
      fun x => by simpa using hc (x 0) (x 1)
    exact ⟨b [], fun x => by simpa using hb ![x]⟩
  two c hc := by
    obtain ⟨b, hb⟩ := exists_inhomogeneous_coboundary (h 2 (by omega)) (fun x => c (x 0) (x 1))
      fun x => by simpa using hc (x 0) (x 1) (x 2)
    exact ⟨fun x => b [x], fun x y => by simpa using hb ![x, y]⟩
  three c hc := by
    obtain ⟨b, hb⟩ := exists_inhomogeneous_coboundary (h 3 (by omega)) (fun x => c (x 0) (x 1) (x 2))
      fun x => by simpa using hc (x 0) (x 1) (x 2) (x 3)
    exact ⟨fun x y => b [x, y], fun x y z => by simpa using hb ![x, y, z]⟩

theorem HasRegularSequence.lowCohomologyVanishes [Group D] {A : Type} [AddCommGroup A] [Module R A]
    {τ : D → Module.End R M} {π : M →ₗ[R] A} (h : HasRegularSequence τ 4 (LinearMap.ker π))
    (hπ : Function.Surjective π) (σ : Representation R H A) (ψ : D →* H) (hnormal : ψ.range.Normal)
    (hcomm : ∀ d d', Commute (ψ d) (ψ d')) (hψ : ∀ d m, π (τ d m) = σ (ψ d) (π m)) :
    LowCohomologyVanishes fun x a => σ x a := by
  let _ : CommGroup ψ.range :=
    { mul_comm := ψ.rangeRestrict_surjective.forall₂.2 fun d d' => Subtype.ext (hcomm d d') }
  exact .of_isZero <| isZero_groupCohomology_of_normal ψ.range fun i hi =>
    (isZero_groupCohomology_iff (Rep.barResolution _ _)).2 <|
      h.homExactAt (A := Rep.res ψ.range.subtype (.of σ)) _ hπ ψ.rangeRestrict hψ i hi

end MainClauses.AnabelianReciprocity.Tower.Action
