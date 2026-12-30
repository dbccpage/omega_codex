import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.TensorKernel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.RieszProjector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


theorem homologyMap_zero_of {R : Type} [Ring R] {K K' : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ K') (k : ℤ)
    (h : ∀ x : K.X k, (K.d k (k + 1)).hom x = 0 → ∃ y : K'.X (k - 1), (K'.d (k - 1) k).hom y = (f.f k).hom x) :
    (homologyMap f k).hom = 0 := by
  have e : K.homologyπ k ≫ homologyMap f k = 0 := by
    rw [HomologicalComplex.homologyπ_naturality]
    ext z
    have hz : (K.d k (k + 1)).hom ((K.iCycles k).hom z) = 0 := by
      have := congrArg (fun g => g.hom z) (K.iCycles_d k (k + 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
      exact this
    obtain ⟨y, hy⟩ := h _ hz
    have inj : Function.Injective (K'.iCycles k).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
    have e1 : (HomologicalComplex.cyclesMap f k).hom z = (K'.toCycles (k - 1) k).hom y := by
      apply inj
      have a1 := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i f k)
      have a2 := congrArg (fun g => g.hom y) (K'.toCycles_i (k - 1) k)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at a1 a2
      rw [a1, a2, hy]
    have a3 := congrArg (fun g => g.hom y) (K'.toCycles_comp_homologyπ (k - 1) k)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at a3
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, e1, a3]
    rfl
  have : homologyMap f k = 0 := by rwa [← cancel_epi (K.homologyπ k), Limits.comp_zero]
  rw [this]; rfl

theorem eq_zero_of_pow_smul_eq_zero_of_torsionFree₄ {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {ϖ : R} (tf : ∀ x : M, ϖ • x = 0 → x = 0)
    (j : ℕ) (x : M) (h : ϖ ^ j • x = 0) : x = 0 := by
  induction j generalizing x with
  | zero => simpa using h
  | succ j ih => exact tf x (ih _ (by rw [smul_smul, ← pow_succ]; exact h))

theorem krull_cycle {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {ϖ c : 𝔒} (irr : Irreducible ϖ)
    {Y : ArtinAllFields.OperatorCalculus.Cx 𝔒} (tf : ∀ i (x : Y.X i), ϖ • x = 0 → x = 0) (perf : Perf c Y) (k : ℤ) (x : Y.X k)
    (hx : (Y.d k (k + 1)).hom x = 0) (hb : ∀ j : ℕ, x ∈ LinearMap.range (Y.d (k - 1) k).hom ⊔ (Ideal.span {ϖ}) ^ j • ⊤) :
    ∃ K : ℕ, c ^ K • x ∈ LinearMap.range (Y.d (k - 1) k).hom := by
  classical
  have := ArtinSoluble.CA.IsCNL.isLocalRing (R := 𝔒)
  have := ArtinSoluble.CA.IsCNL.isNoetherianRing (R := 𝔒)
  obtain ⟨r, hr⟩ := perf
  obtain ⟨K, hK⟩ := hr k
  obtain ⟨a, b, s, t, e⟩ := ArtinAllFields.EF.Sh.PerfectComplexOperators.rankAt_id hK
  have eK : ∀ z : Y.X k, (Y.d k (k + 1)).hom z = 0 → c ^ K • z = (Y.d (k - 1) k).hom (a.hom z) + t.hom (s.hom z) := by
    intro z hz
    have := congrArg (fun φ => φ.hom z) e
    simp only [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, add_zero] at this
    rw [← this]; rfl
  refine ⟨K, ?_⟩
  set Bd := LinearMap.range (Y.d (k - 1) k).hom with hBd
  set V : Submodule 𝔒 (Fin (r k) → 𝔒) := LinearMap.ker ((Y.d k (k + 1)).hom ∘ₗ t.hom) with hV
  let Φ : V →ₗ[𝔒] Y.X k ⧸ Bd := Bd.mkQ ∘ₗ t.hom ∘ₗ V.subtype
  set H' := LinearMap.range Φ with hH'
  have : Module.Finite 𝔒 V := Module.IsNoetherian.finite 𝔒 V
  have : Module.Finite 𝔒 H' := Module.Finite.range Φ
  have dd (z : Y.X (k - 1)) : (Y.d k (k + 1)).hom ((Y.d (k - 1) k).hom z) = 0 := by
    have := congrArg (fun g => g.hom z) (Y.d_comp_d (k - 1) k (k + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact this
  have inV (z : Y.X k) (hz : (Y.d k (k + 1)).hom z = 0) : s.hom z ∈ V := by
    show (Y.d k (k + 1)).hom (t.hom (s.hom z)) = 0
    have := eK z hz
    rw [show t.hom (s.hom z) = c ^ K • z - (Y.d (k - 1) k).hom (a.hom z) by rw [this]; abel, map_sub, map_smul, hz, dd]
    simp
  have z0 (z : Y.X (k - 1)) : Bd.mkQ ((Y.d (k - 1) k).hom z) = 0 := (Submodule.Quotient.mk_eq_zero Bd).2 ⟨_, rfl⟩
  have mem : Bd.mkQ (c ^ K • x) ∈ H' := ⟨⟨s.hom x, inV x hx⟩, by
    simp only [Φ, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [eK x hx, map_add, z0, zero_add]⟩
  set e' : H' := ⟨_, mem⟩
  have key : ∀ j : ℕ, e' ∈ (Ideal.span {ϖ}) ^ j • (⊤ : Submodule 𝔒 H') := by
    intro j
    obtain ⟨y, ⟨y', rfl⟩, w, hw, hxw⟩ := Submodule.mem_sup.1 (hb j)
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hw
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
    have hz : (Y.d k (k + 1)).hom z = 0 := by
      apply eq_zero_of_pow_smul_eq_zero_of_torsionFree₄ (tf (k + 1)) j
      have := congrArg (Y.d k (k + 1)).hom hxw
      rw [map_add, dd, hx, zero_add, map_smul] at this
      exact this
    have ez : Bd.mkQ (c ^ K • x) = ϖ ^ j • Φ ⟨s.hom z, inV z hz⟩ := by
      rw [← hxw, smul_add, map_add, ← map_smul, z0, zero_add, smul_comm, map_smul, eK z hz, map_add, z0, zero_add]
      rfl
    have : e' = ϖ ^ j • (⟨Φ ⟨s.hom z, inV z hz⟩, ⟨_, rfl⟩⟩ : H') := Subtype.ext ez
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) j) trivial
  have hI : Ideal.span {ϖ} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact irr.not_isUnit
  have h0 := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := H') _ hI
  have e0 : e' = 0 := by
    have : e' ∈ ⨅ i, (Ideal.span {ϖ}) ^ i • (⊤ : Submodule 𝔒 H') := Submodule.mem_iInf _ |>.2 key
    rw [h0] at this; simpa using this
  have : Bd.mkQ (c ^ K • x) = 0 := congrArg Subtype.val e0
  exact (Submodule.Quotient.mk_eq_zero Bd).1 this

theorem vanish {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {L : Type} [Field L] [Algebra 𝔒 L] [IsFractionRing 𝔒 L] {c ϖ : 𝔒} (hc : c ≠ 0) (irr : Irreducible ϖ) {C : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (flat : ∀ i, Module.Flat (DiscRing₂ 𝔒) (C.X i))
    (perf : Perf c ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.obj C)) (U : End C) (k : ℤ) {M : 𝔒} (hM : M ≠ 0)
    (h : ∀ j, ∀ v ∈ cyc C (J ϖ j) k, (MvPowerSeries.C M : DiscRing₂ 𝔒) • (U.f k).hom v ∈ boundary₂ C (J ϖ j) k) :
    (homologyMap ((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.map U) k).hom = 0 := by
  classical
  set φ : DiscRing₂ 𝔒 →+* 𝔒 := MvPowerSeries.constantCoeff with hφdef
  set C0 := (ArtinAllFields.OperatorCalculus.tens φ).cx.obj C with hC0
  letI alg0 : Algebra (DiscRing₂ 𝔒) 𝔒 := φ.toAlgebra
  letI algL : Algebra (DiscRing₂ 𝔒) L := (pt (𝔒 := 𝔒) L).toAlgebra
  haveI tower : IsScalarTower (DiscRing₂ 𝔒) 𝔒 L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsurj : Function.Surjective φ := fun x => ⟨MvPowerSeries.C x, by simp [hφdef]⟩
  let π : ∀ i, C.X i →ₗ[DiscRing₂ 𝔒] TensorProduct (DiscRing₂ 𝔒) 𝔒 (C.X i) := fun i => TensorProduct.mk (DiscRing₂ 𝔒) 𝔒 (C.X i) 1
  have πsurj (i) : Function.Surjective (π i) := TensorProduct.mk_surjective (DiscRing₂ 𝔒) (C.X i) 𝔒 hsurj
  have πd (i j) (x : C.X i) : (C0.d i j).hom (π i x) = π j ((C.d i j).hom x) := by
    simp only [π, C0, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_obj_d, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have πmap (f : End C) (i) (x : C.X i) : (((ArtinAllFields.OperatorCalculus.tens φ).cx.map f).f i).hom (π i x) = π i ((f.f i).hom x) := by
    simp only [π, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_map_f, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have πsmul (i) (a : DiscRing₂ 𝔒) (x : C.X i) : π i (a • x) = φ a • π i x := by
    simp only [π, TensorProduct.mk_apply, TensorProduct.tmul_smul]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
  have πker (i) (x : C.X i) (hx : π i x = 0) : x ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X i)) := tmul_eq_zero φ hsurj x hx
  have multisetTrace (i) (s : 𝔒) (hs : s ≠ 0) (x : TensorProduct (DiscRing₂ 𝔒) 𝔒 (C.X i)) (hx : s • x = 0) : x = 0 := by
    haveI := flat i
    haveI : Module.Flat 𝔒 (TensorProduct (DiscRing₂ 𝔒) 𝔒 (C.X i)) := Module.Flat.baseChange (DiscRing₂ 𝔒) 𝔒 (C.X i)
    have reg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := TensorProduct (DiscRing₂ 𝔒) 𝔒 (C.X i)) (mem_nonZeroDivisors_of_ne_zero hs)
    exact reg (by simpa using hx)
  have tf (i) (x : C0.X i) (hx : ϖ • x = 0) : x = 0 := multisetTrace i ϖ irr.ne_zero x hx
  have πI (i) (x : C.X i) (hx : x ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X i))) : π i x = 0 := by
    refine Submodule.smul_induction_on (p := fun x => π i x = 0) hx ?_ ?_
    · intro β hβ w _
      rw [πsmul, show φ β = 0 from hβ, zero_smul]
    · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  have φJ (j : ℕ) (β : DiscRing₂ 𝔒) (hβ : β ∈ J ϖ j) : φ β ∈ (Ideal.span {ϖ}) ^ j := by
    obtain ⟨i, hi, γ, hγ, rfl⟩ := Submodule.mem_sup.1 hβ
    rw [map_add, show φ i = 0 from hi, zero_add]
    have := Ideal.mem_map_of_mem φ hγ
    rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton, show φ (MvPowerSeries.C ϖ) = ϖ by simp [hφdef]] at this
  have πbdy (j : ℕ) (z : C.X k) (hz : z ∈ boundary₂ C (J ϖ j) k) :
      (show C0.X k from π k z) ∈ LinearMap.range (C0.d (k - 1) k).hom ⊔ (Ideal.span {ϖ}) ^ j • (⊤ : Submodule 𝔒 (C0.X k)) := by
    obtain ⟨x, ⟨y, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    have e : (show C0.X k from π k ((dif C (k - 1) k) y + w)) = (C0.d (k - 1) k).hom (π (k - 1) y) + (show C0.X k from π k w) := by
      rw [map_add, πd]; rfl
    rw [e]
    refine Submodule.add_mem_sup ⟨π (k - 1) y, rfl⟩ ?_
    refine Submodule.smul_induction_on (p := fun w => (show C0.X k from π k w) ∈ (Ideal.span {ϖ}) ^ j • (⊤ : Submodule 𝔒 (C0.X k))) hw ?_ ?_
    · intro β hβ w _
      have e2 : (show C0.X k from π k (β • w)) = φ β • (show C0.X k from π k w) := πsmul k β w
      rw [e2]
      exact Submodule.smul_mem_smul (φJ j β hβ) trivial
    · intro x y hx hy
      have e3 : (show C0.X k from π k (x + y)) = (show C0.X k from π k x) + (show C0.X k from π k y) := map_add _ _ _
      rw [e3]; exact add_mem hx hy
  let ι : ∀ i, C.X i →ₗ[DiscRing₂ 𝔒] TensorProduct (DiscRing₂ 𝔒) L (C.X i) := fun i => TensorProduct.mk (DiscRing₂ 𝔒) L (C.X i) 1
  have ιd (i j) (x : C.X i) : (((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.obj C).d i j).hom (ι i x) = ι j ((C.d i j).hom x) := by
    simp only [ι, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_obj_d, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have ιmap (i) (x : C.X i) : (((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.map U).f i).hom (ι i x) = ι i ((U.f i).hom x) := by
    simp only [ι, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_map_f, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have ιsmul (i) (a : DiscRing₂ 𝔒) (x : C.X i) : ι i (a • x) = (pt (𝔒 := 𝔒) L a) • ι i x := by
    simp only [ι, TensorProduct.mk_apply, TensorProduct.tmul_smul]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
  have ιC (i) (a : 𝔒) (x : C.X i) : ι i ((MvPowerSeries.C a : DiscRing₂ 𝔒) • x) = algebraMap 𝔒 L a • ι i x := by
    rw [ιsmul]; simp [pt]
  have ιI (i) (x : C.X i) (hx : x ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X i))) : ι i x = 0 := by
    refine Submodule.smul_induction_on (p := fun x => ι i x = 0) hx ?_ ?_
    · intro β hβ w _
      rw [ιsmul, show pt (𝔒 := 𝔒) L β = 0 by simp [pt, show MvPowerSeries.constantCoeff β = 0 from hβ], zero_smul]
    · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  have rep (ξ : TensorProduct (DiscRing₂ 𝔒) L (C.X k)) : ∃ a : 𝔒, a ≠ 0 ∧ ∃ v : C.X k, algebraMap 𝔒 L a • ξ = ι k v := by
    induction ξ using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | tmul l m =>
      obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective 𝔒 l
      have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
      refine ⟨q, hq0, (MvPowerSeries.C p : DiscRing₂ 𝔒) • m, ?_⟩
      rw [ιC, TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)]
      simp only [ι, TensorProduct.mk_apply, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨a₁, h₁, v₁, e₁⟩ := hx
      obtain ⟨a₂, h₂, v₂, e₂⟩ := hy
      refine ⟨a₁ * a₂, mul_ne_zero h₁ h₂, (MvPowerSeries.C a₂ : DiscRing₂ 𝔒) • v₁ + (MvPowerSeries.C a₁ : DiscRing₂ 𝔒) • v₂, ?_⟩
      rw [map_add, ιC, ιC, ← e₁, ← e₂, smul_add, map_mul, smul_smul, smul_smul, mul_comm (algebraMap 𝔒 L a₂)]
  apply homologyMap_zero_of
  intro ξ hξ
  obtain ⟨a, ha, v, hv⟩ := rep ξ
  have hv' : (algebraMap 𝔒 L a • ξ : ((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.obj C).X k) = (ι k v : ((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.obj C).X k) := hv
  have hdv0 : ι (k + 1) ((C.d k (k + 1)).hom v) = 0 := by
    rw [← ιd, ← hv', map_smul, hξ, smul_zero]
    rfl
  have hπdv : π (k + 1) ((C.d k (k + 1)).hom v) = 0 := by
    have e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul (DiscRing₂ 𝔒) 𝔒 L (1 : L) ((C.d k (k + 1)).hom v)
    have h0 : (TensorProduct.mk 𝔒 L (TensorProduct (DiscRing₂ 𝔒) 𝔒 (C.X (k + 1))) 1) (π (k + 1) ((C.d k (k + 1)).hom v)) = 0 := by
      simp only [TensorProduct.mk_apply, π]
      rw [← e1]
      have : (1 : L) ⊗ₜ[DiscRing₂ 𝔒] ((C.d k (k + 1)).hom v) = 0 := hdv0
      rw [this, map_zero]
    haveI : IsLocalizedModule (nonZeroDivisors 𝔒) (TensorProduct.mk 𝔒 L (TensorProduct (DiscRing₂ 𝔒) 𝔒 (C.X (k + 1))) 1) :=
      (isLocalizedModule_iff_isBaseChange (nonZeroDivisors 𝔒) L _).2 (TensorProduct.isBaseChange 𝔒 _ L)
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors 𝔒) _).1 h0
    exact multisetTrace (k + 1) s (nonZeroDivisors.ne_zero hs) _ hs0
  have hvI : (C.d k (k + 1)).hom v ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X (k + 1))) := πker _ _ hπdv
  have hvc (j : ℕ) : v ∈ cyc C (J ϖ j) k := Submodule.smul_mono_left (I_le_J ϖ j) hvI
  have hdU : (C.d k (k + 1)).hom ((U.f k).hom v) = (U.f (k + 1)).hom ((C.d k (k + 1)).hom v) := by
    have := congrArg (fun g => g.hom v) (U.comm k (k + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this
  set x0 : C0.X k := (π k ((MvPowerSeries.C M : DiscRing₂ 𝔒) • (U.f k).hom v) : C0.X k) with hx0
  have hx0c : (C0.d k (k + 1)).hom x0 = 0 := by
    rw [hx0, πd, map_smul, hdU]
    exact πI _ _ (Submodule.smul_mem _ _ (small_map _ hvI))
  have hb (j : ℕ) : x0 ∈ LinearMap.range (C0.d (k - 1) k).hom ⊔ (Ideal.span {ϖ}) ^ j • (⊤ : Submodule 𝔒 (C0.X k)) :=
    πbdy j _ (h j v (hvc j))
  obtain ⟨K', y0, hy0⟩ := krull_cycle irr tf perf k x0 hx0c hb
  obtain ⟨y, rfl⟩ := πsurj (k - 1) y0
  have hy1 : π k ((C.d (k - 1) k).hom y) = c ^ K' • π k ((MvPowerSeries.C M : DiscRing₂ 𝔒) • (U.f k).hom v) :=
    (πd _ _ y).symm.trans hy0
  have e2 : π k ((MvPowerSeries.C (c ^ K' * M) : DiscRing₂ 𝔒) • (U.f k).hom v - (C.d (k - 1) k).hom y) = 0 := by
    rw [map_sub, hy1, πsmul, πsmul]
    simp [hφdef, mul_smul]
  have e3 := ιI k _ (πker k _ e2)
  rw [map_sub, sub_eq_zero, ιC] at e3
  set q : L := algebraMap 𝔒 L (c ^ K' * M) * algebraMap 𝔒 L a with hq
  have s1 : algebraMap 𝔒 L a • (((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.map U).f k).hom ξ = ι k ((U.f k).hom v) :=
    (LinearMap.map_smul _ _ _).symm.trans ((congrArg _ hv').trans (ιmap k v))
  have e4 : q • (((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.map U).f k).hom ξ = (((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.obj C).d (k - 1) k).hom (ι (k - 1) y) := by
    rw [hq, mul_smul, s1]
    exact e3.trans (ιd _ _ y).symm
  have hq0 : q ≠ 0 := by
    rw [hq, ← map_mul]
    exact (map_ne_zero_iff _ (IsFractionRing.injective 𝔒 L)).2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) hM) ha)
  refine ⟨q⁻¹ • ι (k - 1) y, ?_⟩
  refine (LinearMap.map_smul _ _ _).trans ?_
  rw [← e4, smul_smul, inv_mul_cancel₀ hq0, one_smul]


end ArtinAllFieldsProofs.FiniteSlopeHomology
