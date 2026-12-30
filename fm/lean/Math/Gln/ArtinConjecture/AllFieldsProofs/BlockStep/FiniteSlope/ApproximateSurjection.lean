import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.TensorKernel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


section NearAux
open CochainComplex

theorem smul_hom_mem {A : Type} [CommRing A] {M : ModuleCat.{0} A} (𝔪 : Ideal A) (p : ℕ) {m : M ⟶ M}
    (hm : m ∈ 𝔪 • (⊤ : Submodule A (M ⟶ M))) {e : M} (he : e ∈ 𝔪 ^ p • (⊤ : Submodule A M)) :
    m.hom e ∈ 𝔪 ^ (p + 1) • (⊤ : Submodule A M) := by
  refine Submodule.smul_induction_on (p := fun m : M ⟶ M => m.hom e ∈ 𝔪 ^ (p + 1) • (⊤ : Submodule A M)) hm ?_ ?_
  · intro μ hμ g _
    rw [ModuleCat.hom_smul, LinearMap.smul_apply]
    have hg : g.hom e ∈ 𝔪 ^ p • (⊤ : Submodule A M) := small_map g.hom he
    refine Submodule.smul_induction_on (p := fun z : M => μ • z ∈ 𝔪 ^ (p + 1) • (⊤ : Submodule A M)) hg ?_ ?_
    · intro ν hν y _
      rw [smul_smul, pow_succ']
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hμ hν) trivial
    · intro x y hx hy; rw [smul_add]; exact add_mem hx hy
  · intro x y hx hy; rw [ModuleCat.hom_add, LinearMap.add_apply]; exact add_mem hx hy

theorem cycle_mem_boundaries_of_null_residue {A : Type} [CommRing A] [IsLocalRing A] {K : ArtinAllFields.OperatorCalculus.Cx A} {i : ℤ}
    (hK : ArtinAllFields.OperatorCalculus.RankAt (residue A) (𝟙 K) i 0) {J : Ideal A} {n : ℕ} (hJ : maximalIdeal A ^ n ≤ J)
    {c : K.X i} (hc : c ∈ cyc K J i) : c ∈ boundary₂ K J i := by
  obtain ⟨h, hu, a, b, s, t, hm⟩ := hK
  have st : s ≫ t = 0 := by
    ext x
    have : s.hom x = 0 := Subsingleton.elim _ _
    simp [this]
  rw [st, sub_zero, ker_residue] at hm
  have hh : IsUnit h := (isUnit_map_iff (residue A) h).1 hu
  have mapp (e : K.X i) : (h • (𝟙 K : K ⟶ K).f i - a ≫ K.d (i - 1) i - K.d i (i + 1) ≫ b).hom e =
      h • e - (K.d (i - 1) i).hom (a.hom e) - b.hom ((K.d i (i + 1)).hom e) := by
    simp
  have dd (e : K.X (i - 1)) : (K.d i (i + 1)).hom ((K.d (i - 1) i).hom e) = 0 := by
    have := congrArg (fun g => g.hom e) (K.d_comp_d (i - 1) i (i + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact this
  have step : ∀ p : ℕ, ∃ e ∈ maximalIdeal A ^ p • (⊤ : Submodule A (K.X i)), e ∈ cyc K J i ∧ h ^ p • c - e ∈ boundary₂ K J i := by
    intro p
    induction p with
    | zero => exact ⟨c, by simp, hc, by simp⟩
    | succ p ih =>
      obtain ⟨e, he, hec, heb⟩ := ih
      refine ⟨_, smul_hom_mem _ p hm he, ?_, ?_⟩
      · simp only [cyc, Submodule.mem_comap] at hec ⊢
        rw [mapp]
        change (K.d i (i + 1)).hom _ ∈ _
        change (K.d i (i + 1)).hom e ∈ _ at hec
        rw [map_sub, map_sub, map_smul, dd, sub_zero]
        exact sub_mem (Submodule.smul_mem _ _ hec) (small_map _ (small_map _ hec))
      · rw [mapp]
        have : h ^ (p + 1) • c - (h • e - (K.d (i - 1) i).hom (a.hom e) - b.hom ((K.d i (i + 1)).hom e)) =
            h • (h ^ p • c - e) + ((K.d (i - 1) i).hom (a.hom e) + b.hom ((K.d i (i + 1)).hom e)) := by
          rw [pow_succ', mul_smul, smul_sub]; abel
        rw [this]
        refine add_mem (Submodule.smul_mem _ _ heb) (add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ?_))
        exact small_map b.hom hec
  obtain ⟨e, he, -, heb⟩ := step n
  have hn : h ^ n • c ∈ boundary₂ K J i := by
    have h2 : e ∈ boundary₂ K J i := Submodule.mem_sup_right (Submodule.smul_mono_left hJ he)
    simpa using add_mem heb h2
  obtain ⟨u, rfl⟩ := hh
  have : c = ((u⁻¹ : Aˣ) : A) ^ n • ((u : A) ^ n • c) := by
    rw [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
  rw [this]; exact Submodule.smul_mem _ _ hn


theorem cone_onto {A : Type} [CommRing A] [IsLocalRing A] {F G : ArtinAllFields.OperatorCalculus.Cx A} (f : F ⟶ G) (near : Near (residue A) f)
    {J : Ideal A} {n : ℕ} (hJ : maximalIdeal A ^ n ≤ J) (k : ℤ) (v : G.X k) (hv : v ∈ cyc G J k) :
    ∃ x ∈ cyc F J k, v - (f.f k).hom x ∈ boundary₂ G J k := by
  have hc : ((mappingCone.inr f).f k).hom v ∈ cyc (mappingCone f) J k := by
    simp only [cyc, Submodule.mem_comap] at hv ⊢
    rw [← hom_dif]
    exact small_map _ hv
  have hb := cycle_mem_boundaries_of_null_residue (near k) hJ hc
  simp only [boundary₂] at hb
  obtain ⟨_, ⟨w, rfl⟩, ξ, hξ, hsum⟩ := Submodule.mem_sup.1 hb
  have hsum' : ((mappingCone f).d (k - 1) k).hom w + ξ = ((mappingCone.inr f).f k).hom v := hsum
  have e1 := congrArg (fun g => g.hom w) (mappingCone.d_fst_v' f k (k + 1) rfl)
  have e2 := congrArg (fun g => g.hom v) (mappingCone.inr_f_fst_v f k (k + 1) rfl)
  have e3 := congrArg (fun g => g.hom w) (mappingCone.d_snd_v' f k)
  have e4 := congrArg (fun g => g.hom v) (mappingCone.inr_f_snd_v f k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_id, LinearMap.id_apply] at e1 e2 e3 e4
  refine ⟨((mappingCone.fst f).1.v (k - 1) k (by omega)).hom w, ?_, ?_⟩
  · simp only [cyc, Submodule.mem_comap]
    have hf := congrArg (((mappingCone.fst f).1.v k (k + 1) rfl).hom) hsum'
    rw [map_add, e1, e2] at hf
    have : (F.d k (k + 1)).hom (((mappingCone.fst f).1.v (k - 1) k (by omega)).hom w) =
        ((mappingCone.fst f).1.v k (k + 1) rfl).hom ξ := by
      linear_combination (norm := abel) -hf
    change (F.d k (k + 1)).hom _ ∈ _
    rw [this]; exact small_map _ hξ
  · have hs := congrArg (((mappingCone.snd f).v k k (add_zero k)).hom) hsum'
    rw [map_add, e3, e4] at hs
    have : v - (f.f k).hom (((mappingCone.fst f).1.v (k - 1) k (by omega)).hom w) =
        (G.d (k - 1) k).hom (((mappingCone.snd f).v (k - 1) (k - 1) (add_zero _)).hom w) +
          ((mappingCone.snd f).v k k (add_zero k)).hom ξ := by
      rw [← hs]; abel
    rw [this]
    exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right (small_map _ hξ))

end NearAux

theorem near_onto {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {ϖ : 𝔒} (irr : Irreducible ϖ) {C' C : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (r : C' ⟶ C)
    (near : Near (residue 𝔒) ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.map r)) (j : ℕ) (k : ℤ) (v : C.X k) (hv : v ∈ cyc C (J ϖ j) k) :
    ∃ v' ∈ cyc C' (J ϖ j) k, v - (r.f k).hom v' ∈ boundary₂ C (J ϖ j) k := by
  classical
  set φ : DiscRing₂ 𝔒 →+* 𝔒 := MvPowerSeries.constantCoeff with hφdef
  letI := φ.toAlgebra
  have hsurj : Function.Surjective φ := fun x => ⟨MvPowerSeries.C x, by simp [hφdef]⟩
  let π : ∀ (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i : ℤ), Y.X i →ₗ[DiscRing₂ 𝔒] TensorProduct (DiscRing₂ 𝔒) 𝔒 (Y.X i) :=
    fun Y i => TensorProduct.mk (DiscRing₂ 𝔒) 𝔒 (Y.X i) 1
  let P : ∀ (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i : ℤ), Y.X i → ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).X i := fun Y i x => π Y i x
  have Psurj (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i) : Function.Surjective (P Y i) := TensorProduct.mk_surjective (DiscRing₂ 𝔒) (Y.X i) 𝔒 hsurj
  have Padd (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i) (x y : Y.X i) : P Y i (x + y) = P Y i x + P Y i y := map_add (π Y i) x y
  have Psub (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i) (x y : Y.X i) : P Y i (x - y) = P Y i x - P Y i y := map_sub (π Y i) x y
  have Pd (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i j) (x : Y.X i) :
      (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).d i j).hom (P Y i x) = P Y j ((Y.d i j).hom x) := by
    simp only [P, π, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_obj_d, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have Pmap {Y Y' : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (f : Y ⟶ Y') (i) (x : Y.X i) :
      (((ArtinAllFields.OperatorCalculus.tens φ).cx.map f).f i).hom (P Y i x) = P Y' i ((f.f i).hom x) := by
    simp only [P, π, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_map_f, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have Psmul (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i) (a : DiscRing₂ 𝔒) (x : Y.X i) : P Y i (a • x) = φ a • P Y i x := by
    change π Y i (a • x) = φ a • π Y i x
    simp only [π, TensorProduct.mk_apply, TensorProduct.tmul_smul]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
  have Pker (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i) (x : Y.X i) (h : P Y i x = 0) : x ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X i)) :=
    tmul_eq_zero φ hsurj x h
  set J0 : Ideal 𝔒 := Ideal.span {ϖ} ^ j with hJ0
  have hmax : maximalIdeal 𝔒 ^ j ≤ J0 := by
    rw [hJ0, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 irr]
  have hidealMapEq : J0 = (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j).map φ := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]; simp [hφdef, hJ0]
  have hJmap : (J ϖ j).map φ ≤ J0 := by
    rw [J, Ideal.map_sup, ← hidealMapEq]
    refine sup_le ?_ le_rfl
    rw [Ideal.map_le_iff_le_comap]
    intro β hβ
    simp only [DiscRing₂.I, RingHom.mem_ker] at hβ
    simp [Ideal.mem_comap, hφdef, hβ]
  have hφJ (β : DiscRing₂ 𝔒) (hβ : β ∈ J ϖ j) : φ β ∈ J0 := hJmap (Ideal.mem_map_of_mem φ hβ)
  have down (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i) (y : Y.X i) (hy : y ∈ J ϖ j • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X i))) :
      P Y i y ∈ J0 • (⊤ : Submodule 𝔒 (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).X i)) := by
    refine Submodule.smul_induction_on (p := fun y : Y.X i =>
      P Y i y ∈ J0 • (⊤ : Submodule 𝔒 (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).X i))) hy ?_ ?_
    · intro β hβ z _
      rw [Psmul]
      exact Submodule.smul_mem_smul (hφJ β hβ) trivial
    · intro y₁ y₂ h₁ h₂
      rw [Padd]; exact add_mem h₁ h₂
  have up (Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)) (i) (y : Y.X i)
      (hy : P Y i y ∈ J0 • (⊤ : Submodule 𝔒 (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).X i))) :
      y ∈ J ϖ j • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X i)) := by
    have lift : ∀ y0 ∈ J0 • (⊤ : Submodule 𝔒 (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).X i)),
        ∃ y' ∈ J ϖ j • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X i)), P Y i y' = y0 := by
      intro y0 hy0
      refine Submodule.smul_induction_on (p := fun y0 : ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).X i =>
        ∃ y' ∈ J ϖ j • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X i)), P Y i y' = y0) hy0 ?_ ?_
      · intro β0 hβ0 z0 _
        obtain ⟨z, rfl⟩ := Psurj Y i z0
        have hβ0' : β0 ∈ (J ϖ j).map φ := by
          rw [hidealMapEq] at hβ0
          exact Ideal.map_mono le_sup_right hβ0
        obtain ⟨β, hβ, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).1 hβ0'
        exact ⟨β • z, Submodule.smul_mem_smul hβ trivial, Psmul Y i β z⟩
      · rintro _ _ ⟨y₁, h₁, rfl⟩ ⟨y₂, h₂, rfl⟩
        exact ⟨y₁ + y₂, add_mem h₁ h₂, Padd Y i y₁ y₂⟩
    obtain ⟨y', hy', hyy⟩ := lift _ hy
    have : y - y' ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X i)) := Pker Y i _ (by rw [Psub, hyy, sub_self])
    have h2 : y = (y - y') + y' := by abel
    rw [h2]
    exact add_mem (Submodule.smul_mono_left (I_le_J ϖ j) this) hy'
  have hv0 : P C k v ∈ cyc ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj C) J0 k := by
    rw [cyc, Submodule.mem_comap]
    show (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj C).d k (k + 1)).hom (P C k v) ∈ J0 • (⊤ : Submodule 𝔒 _)
    rw [Pd]
    exact down C (k + 1) _ hv
  obtain ⟨x0, hx0, hb0⟩ := cone_onto ((ArtinAllFields.OperatorCalculus.tens φ).cx.map r) near hmax k _ hv0
  obtain ⟨x', rfl⟩ := Psurj C' k x0
  refine ⟨x', ?_, ?_⟩
  · rw [cyc, Submodule.mem_comap] at hx0 ⊢
    apply up C' (k + 1)
    have : (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj C').d k (k + 1)).hom (P C' k x') ∈ J0 • (⊤ : Submodule 𝔒 _) := hx0
    rwa [Pd] at this
  · rw [boundary₂] at hb0 ⊢
    obtain ⟨_, ⟨y0, rfl⟩, z0, hz0, hsum⟩ := Submodule.mem_sup.1 hb0
    obtain ⟨y, rfl⟩ := Psurj C (k - 1) y0
    have hsum' : (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj C).d (k - 1) k).hom (P C (k - 1) y) + z0 =
        P C k v - (((ArtinAllFields.OperatorCalculus.tens φ).cx.map r).f k).hom (P C' k x') := hsum
    rw [Pd, Pmap] at hsum'
    have hz : z0 = P C k (v - (r.f k).hom x' - (C.d (k - 1) k).hom y) := by
      rw [Psub, Psub, ← hsum']; abel
    have hz' : v - (r.f k).hom x' - (C.d (k - 1) k).hom y ∈ J ϖ j • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X k)) := by
      apply up C k; rw [← hz]; exact hz0
    have : v - (r.f k).hom x' = (C.d (k - 1) k).hom y + (v - (r.f k).hom x' - (C.d (k - 1) k).hom y) := by abel
    rw [this]
    exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right hz')


theorem near_chase {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] {ϖ : 𝔒} (irr : Irreducible ϖ) {C' C : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (r : C' ⟶ C)
    (near : Near (residue 𝔒) ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.map r)) {op' : 𝔄 →ₐ[DiscRing₂ 𝔒] End C'} {op : 𝔄 →ₐ[DiscRing₂ 𝔒] End C}
    (car : Carries r op' op) (T : ℕ → 𝔄) (k : ℤ) (j : ℕ)
    (h : ∀ a : ℕ → 𝔄, ∀ v ∈ cyc C' (J ϖ j) k, ∃ n₁ n₂ n₃ n₄ : ℕ,
      ((op' (T n₄ * a n₃ * T n₃ * a n₂ * T n₂ * a n₁ * T n₁)).f k).hom v ∈ boundary₂ C' (J ϖ j) k)
    (a : ℕ → 𝔄) (v : C.X k) (hv : v ∈ cyc C (J ϖ j) k) :
    ∃ n₁ n₂ n₃ n₄ : ℕ, ((op (T n₄ * a n₃ * T n₃ * a n₂ * T n₂ * a n₁ * T n₁)).f k).hom v ∈ boundary₂ C (J ϖ j) k := by
  obtain ⟨v', hv', hd⟩ := near_onto irr r near j k v hv
  obtain ⟨n₁, n₂, n₃, n₄, h'⟩ := h a v' hv'
  refine ⟨n₁, n₂, n₃, n₄, ?_⟩
  have e : v = (v - (r.f k).hom v') + (r.f k).hom v' := by abel
  rw [e, map_add, carries_apply car]
  exact add_mem (map_mem_boundaries _ hd) (map_mem_boundaries r h')


end ArtinAllFieldsProofs.FiniteSlopeHomology
