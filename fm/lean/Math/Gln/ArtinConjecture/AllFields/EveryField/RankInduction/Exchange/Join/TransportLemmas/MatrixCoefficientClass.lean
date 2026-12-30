import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas
open CategoryTheory Function OrdinaryComplexParts CochainComplex
open ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.OperatorCalculus (Htpy tens)
variable {A B K : Type} {Ω : Type*} [CommRing A] [CommRing B] [Field K] {i j c : ℤ}

theorem mem_boundary_of_homologyMap_eq_zero {P : CyclicPatchedModules.Cx A} {f : P ⟶ P} (h : HomologicalComplex.homologyMap f i = 0) {y} (m : y ∈ cyc P ⊥ i) : (f.f i).hom y ∈ boundary₂ P ⊥ i := by
  obtain ⟨z, rfl⟩ : ∃ z, (P.iCycles i).hom z = y := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (P.iCycles_d i (i + 1))) (P.cyclesIsKernel _ _ (by simp))) y (cyc_bot.1 m)
  have : P.iCycles i ≫ f.f i ≫ P.pOpcycles i = 0 := by simpa using congrArg (P.homologyπ i ≫ · ≫ P.homologyι i) h
  exact mem_boundaries_bot_iff₄.2 ((ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (P.d_pOpcycles (i - 1) i)) (P.opcyclesIsCokernel _ _ (by simp))) _ congr($(this).hom z))

theorem isHomotopyEquivalence_tens_of_isog {P Q : CyclicPatchedModules.Cx A} {g : P ⟶ Q} {u} (h : Sh.Isog u g) {ψ : A →+* B} (un : IsUnit (ψ u)) (f : B →+* K) : Sh.IsHomotopyEquivalence ((tens f).cx.map ((tens ψ).cx.map g)) := by
  have key {A B : Type} [CommRing A] [CommRing B] {P Q : CyclicPatchedModules.Cx A} {g : P ⟶ Q} {u} (ψ : A →+* B) : Sh.Isog u g → Sh.Isog (ψ u) ((tens ψ).cx.map g) := fun ⟨k, a, b⟩ =>
    ⟨(tens ψ).cx.map k, by simpa only [Functor.map_comp, (tens ψ).coeffComplex_map_smul, CategoryTheory.Functor.map_id] using And.intro (homotopic_tens_map a ψ) (homotopic_tens_map b ψ)⟩
  exact (key f (key ψ h)).isHomotopyEquivalence_of_isog_of_isUnit (un.map f)

theorem isHomotopyEquivalence_tens_of_red {P Q : CyclicPatchedModules.Cx A} {g : P ⟶ Q} {I : Ideal A} (h : ∀ k, UnipotentRadical₂.Red I (g.f k).hom) {ψ : A →+* B} {f : B →+* K} (le : I ≤ RingHom.ker (f.comp ψ)) :
    Sh.IsHomotopyEquivalence ((tens f).cx.map ((tens ψ).cx.map g)) := by
  obtain ⟨E, e⟩ := exists_cancel ψ f
  have (k : ℤ) : IsIso (((tens f).cx.map ((tens ψ).cx.map g)).f k) := by
    have b : Bijective (coefficientEntry (tens (f.comp ψ)) (g.f k).hom) := by
      let _ := (f.comp ψ).toAlgebra
      have ex := lTensor_exact K (g.f k).hom.exact_subtype_ker_map (h k).surj
      refine ⟨(LinearMap.injective_iff_eq_zero_of_exact ex).2 (TensorProduct.ext' fun a x => ?_), LinearMap.lTensor_surjective K (h k).surj⟩
      have : (1 : K) ⊗ₜ[A] x.1 = 0 := up_small le ((h k).ker.le x.2)
      simpa [TensorProduct.smul_tmul'] using congrArg (a • ·) this
    rw [ConcreteCategory.isIso_iff_bijective, ← (ConcreteCategory.bijective_of_isIso ((E Q).hom.f k)).of_comp_iff']
    exact (congrArg Bijective (funext (e P Q k k (g.f k).hom))).mpr (b.comp (ConcreteCategory.bijective_of_isIso ((E P).hom.f k)))
  have := HomologicalComplex.Hom.isIso_of_components ((tens f).cx.map ((tens ψ).cx.map g))
  exact ⟨.ofIso (asIso ((tens f).cx.map ((tens ψ).cx.map g))), rfl⟩

def IsCone (X C : OrdinaryComplexParts A Ω) {Q} (g : X.X ⟶ Q) : Prop := ∃ e : C.X ≅ mappingCone g, ∀ T i,
  (C.op T).f i ≫ e.hom.f i ≫ (mappingCone.fst g).1.v i _ rfl = (e.hom.f i ≫ (mappingCone.fst g).1.v i _ rfl) ≫ (X.op T).f _

theorem IsCone.of {X C : OrdinaryComplexParts A Ω} {Q Z} {g : X.X ⟶ Q} {b : Ω → (Q ⟶ Q)} {z} (d : C.X ≅ Z) (e : Z ≅ mappingCone g) (hd : Sh.Carries d.hom C.op z) (k : ∀ T, g ≫ b T = X.op T ≫ g)
    (h : Sh.Carries e.hom z fun T => mappingCone.map _ _ _ _ (k T)) : IsCone X C g := ⟨d ≪≫ e, fun T i => by
  rw [← HomologicalComplex.comp_f_assoc, Iso.trans_hom, reassoc_of% hd T, h T]
  simp [mappingCone.map, mappingCone.desc_f _ _ _ _ i (i + 1) rfl]⟩

theorem IsCone.bc {X C : OrdinaryComplexParts A Ω} {Q} {g : X.X ⟶ Q} (h : IsCone X C g) (ψ : A →+* B) : IsCone (X.bc ψ) (C.bc ψ) ((tens ψ).cx.map g) := by
  obtain ⟨e, h⟩ := h
  have key (F : ModuleCat.{0} A ⥤ ModuleCat.{0} B) [F.Additive] (i) :
      (mappingCone.mapHomologicalComplexIso g F).hom.f i ≫ (mappingCone.fst _).1.v i _ rfl = F.map ((mappingCone.fst g).1.v i _ rfl) := by
    have {P Q : CyclicPatchedModules.Cx B} (u : P ⟶ Q) {M} (a : M ⟶ _) (b) : (a ≫ (mappingCone.inl u).v (i + 1) i (by omega) + b ≫ (mappingCone.inr u).f i) ≫ (mappingCone.fst u).1.v i _ rfl = a := by simp
    exact this ((F.mapHomologicalComplex _).map g) _ _
  obtain ⟨d, k⟩ : ∃ d : (C.bc ψ).X ≅ mappingCone ((tens ψ).cx.map g), ∀ i, d.hom.f i ≫ (mappingCone.fst _).1.v i _ rfl = (tens ψ).F.map (e.hom.f i ≫ (mappingCone.fst g).1.v i _ rfl) :=
    ⟨(tens ψ).cx.mapIso e ≪≫ mappingCone.mapHomologicalComplexIso g (tens ψ).F, fun i => (congrArg ((tens ψ).F.map (e.hom.f i) ≫ ·) (key (tens ψ).F i)).trans (Functor.map_comp ..).symm⟩
  exact ⟨d, fun T i => by rw [k]; exact ((CommSq.mk (h T i)).map (tens ψ).F).w⟩

theorem IsCone.kills {X C : OrdinaryComplexParts A Ω} {Q} {g : X.X ⟶ Q} (h : IsCone X C g) {z} (k : ∀ j, HomologicalComplex.homologyMap (C.act z) j = 0) {x} (m : x ∈ cyc X.X ⊥ j)
    (b : (g.f j).hom x ∈ boundary₂ Q ⊥ j) : ((X.act z).f j).hom x ∈ boundary₂ X.X ⊥ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨e, h⟩ := h
  rw [mem_boundaries_bot_iff₄, add_sub_cancel_right] at b ⊢
  obtain ⟨v, b : (Q.d _ _).hom v = _⟩ := b
  replace m : (X.X.d _ _).hom x = 0 := cyc_bot.1 m
  have ap {L M N : ModuleCat.{0} A} {a : L ⟶ M} {b : M ⟶ N} {c} (h : a ≫ b = c) (x) : b.hom (a.hom x) = c.hom x := congr($(h).hom x)
  obtain ⟨w, cw, rfl⟩ : ∃ w ∈ cyc (mappingCone g) ⊥ i, ((mappingCone.fst g).1.v i _ rfl).hom w = x := by
    refine ⟨((mappingCone.inl g).v _ i (by omega)).hom x - ((mappingCone.inr g).f i).hom v, cyc_bot.2 ((map_sub ((mappingCone g).d _ _).hom ..).trans ?_), ?_⟩
    · rw [ap (mappingCone.inl_v_d g (i + 1) i (i + 1 + 1) _ (by omega)), ap (mappingCone.inr_f_d ..)]; simp [m, b]
    · rw [map_sub, ap (mappingCone.inl_v_fst_v ..), ap (mappingCone.inr_f_fst_v ..)]; simp
  obtain ⟨u, l⟩ := mem_boundaries_bot_iff₄.1 (hom_apply_mem_boundaries₃ e.hom (mem_boundary_of_homologyMap_eq_zero (k i) (hom_cyc e.inv cw)))
  refine ⟨-((mappingCone.fst g).1.v _ i (by omega)).hom u, (map_neg ..).trans (((ap (mappingCone.d_fst_v g (i - 1) i _ (by omega) rfl) u).symm.trans (congrArg _ l)).trans ?_)⟩
  simp only [act_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun T _ => congrArg _ ((ap (h T i) _).trans (congrArg ((mappingCone.fst g).1.v i _ rfl ≫ (X.op T).f _).hom (hom_inv e i w)))

theorem htpy_cl {P : CyclicPatchedModules.Cx A} {a : P ⟶ P} (h : Homotopy a (𝟙 _)) {x} (m : x ∈ cyc P ⊥ j) : (a.f j).hom x - x ∈ boundary₂ P ⊥ j := by
  replace m : (P.d _ _).hom x = 0 := cyc_bot.1 m
  refine mem_boundaries_bot_iff₄.2 ⟨(h.hom j _).hom x, show (P.d _ _).hom _ = _ from ?_⟩
  rw [h.comm j, dNext_eq h.hom (i' := j + 1) rfl, prevD_eq h.hom (j' := j - 1) (sub_add_cancel j 1)]
  simp [m]

variable [Monoid Ω] (𝔐 : Submonoid Ω) (θ : Ω → K)

def HasMatrixCoefficient (Y : OrdinaryComplexParts K Ω) (v : Y.X.X j) : Prop := ∃ ε : Y.X.X j →ₗ[K] K, (∀ z ∈ boundary₂ Y.X ⊥ j, ε z = 0) ∧ ∀ T ∈ 𝔐, ε (((Y.op T).f j).hom v) = θ T

def Keeps (Y : OrdinaryComplexParts K Ω) {Q} (g : Y.X ⟶ Q) : Prop := ∀ j v, HasMatrixCoefficient 𝔐 θ Y v →
  ∃ ε : Y.X.X j →ₗ[K] K, (∀ z ∈ cyc Y.X ⊥ j, (g.f j).hom z ∈ boundary₂ Q ⊥ j → ε z = 0) ∧ ∀ T ∈ 𝔐, ε (((Y.op T).f j).hom v) = θ T

def ImageHasMatrixCoefficient (f : B →+* K) {P : CyclicPatchedModules.Cx B} (Y : OrdinaryComplexParts B Ω) (t : P.X i →ₗ[B] Y.X.X j) : Prop := ∃ y ∈ cyc _ ⊥ i, HasMatrixCoefficient 𝔐 θ (Y.bc f) (coefficientEntry (tens f) t y)

variable {𝔐 θ}

section
variable {Y Z : OrdinaryComplexParts K Ω} {v v' : Y.X.X j} {Q : CyclicPatchedModules.Cx K}

theorem HasMatrixCoefficient.congr (h : HasMatrixCoefficient 𝔐 θ Y v) (e : CyclicPatchedModules.cl ⊥ v' = CyclicPatchedModules.cl ⊥ v) : HasMatrixCoefficient 𝔐 θ Y v' :=
  h.imp fun ε h => ⟨h.1, fun T m => by rw [← h.2 T m, ← sub_eq_zero, ← map_sub, ← map_sub]; exact h.1 _ (hom_apply_mem_boundaries₃ _ (CyclicPatchedModules.cl_eq.1 e))⟩

theorem HasMatrixCoefficient.pull {g} (k : Sh.Carries g Y.op Z.op) : HasMatrixCoefficient 𝔐 θ Z ((g.f j).hom v) → HasMatrixCoefficient 𝔐 θ Y v := fun ⟨ε, a, b⟩ =>
  ⟨ε ∘ₗ (g.f j).hom, fun _ m => a _ (hom_apply_mem_boundaries₃ g m), fun T m => (congrArg (fun u => ε ((u.f j).hom v)) (k T)).trans (b T m)⟩

theorem HasMatrixCoefficient.push {g} (h : HasMatrixCoefficient 𝔐 θ Y v) (k : Sh.Carries g Y.op Z.op) (kp : Keeps 𝔐 θ Y g) (cy : v ∈ cyc _ ⊥ j) : HasMatrixCoefficient 𝔐 θ Z ((g.f j).hom v) := by
  obtain ⟨ε, a, b⟩ := kp j v h
  obtain ⟨l, e⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (CyclicPatchedModules.cl ⊥ ∘ₗ (g.f j).hom ∘ₗ (cyc Y.X ⊥ j).subtype)).ge
    ((Submodule.mem_dualAnnihilator (ε ∘ₗ (cyc Y.X ⊥ j).subtype)).2 fun z m => a z z.2 (CyclicPatchedModules.cl_eq_zero.1 m))
  exact ⟨l ∘ₗ CyclicPatchedModules.cl ⊥, fun z m => (congrArg l (CyclicPatchedModules.cl_eq_zero.2 m)).trans l.map_zero, fun T m =>
    (congrArg (fun u => l (CyclicPatchedModules.cl ⊥ ((u.f j).hom v))) (k T)).symm.trans ((LinearMap.congr_fun e ⟨_, hom_cyc (Y.op T) cy⟩).trans (b T m))⟩

theorem keeps_of_isHomotopyEquivalence {g : Y.X ⟶ Q} (h : Sh.IsHomotopyEquivalence g) : Keeps 𝔐 θ Y g := by
  obtain ⟨e, rfl⟩ := h
  exact fun j v h => h.imp fun ε h => ⟨fun z c b => h.1 z ((Submodule.sub_mem_iff_right _ (hom_apply_mem_boundaries₃ e.inv b)).1 (htpy_cl e.homotopyHomInvId c)), h.2⟩

theorem IsCone.keeps {g : Y.X ⟶ Q} (h : IsCone Y Z g) (ab : Z.Absent 𝔐 θ) (mul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, θ (T * T') = θ T * θ T') (op : ∀ S T, Y.op (S * T) = Y.op T ≫ Y.op S) :
    Keeps 𝔐 θ Y g := fun j v ⟨ε, a, b⟩ => by
  obtain ⟨z, u, k⟩ := ab
  refine ⟨(Finsupp.linearCombination K θ z)⁻¹ • ε ∘ₗ ((Y.act z).f j).hom, fun x c m => mul_eq_zero_of_right _ (a _ (h.kills k c m)), fun T m => (inv_mul_eq_iff_eq_mul₀ u.unit.ne_zero).2 ?_⟩
  rw [LinearMap.comp_apply, act_apply, map_sum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S s => by rw [map_smul, smul_mul_assoc, ← mul S (u.supp S s) T m, ← b _ (mul_mem (u.supp S s) m), op]; rfl
end

variable {f : B →+* K} {ψ : A →+* B}

omit [Monoid Ω] in
theorem carries_baseChange {Y Z : OrdinaryComplexParts A Ω} {g} (k : Sh.Carries g Y.op Z.op) (ψ : A →+* B) : Sh.Carries ((tens ψ).cx.map g) (Y.bc ψ).op (Z.bc ψ).op := fun T => ((CommSq.mk (k T)).map (tens ψ).cx).w

section
variable {Y Z : OrdinaryComplexParts B Ω} {P Q : CyclicPatchedModules.Cx B} {s : Mat P Y.X} {t : Mat Q Z.X} {a : P ⟶ Q} {g : Y.X ⟶ Z.X} (k : Sh.Carries g Y.op Z.op)
include k

theorem ImageHasMatrixCoefficient.factor {u : Q.X i →ₗ[B] Y.X.X j} : ImageHasMatrixCoefficient 𝔐 θ f Z ((g.f j).hom ∘ₗ u ∘ₗ (a.f i).hom) → ImageHasMatrixCoefficient 𝔐 θ f Y u := fun ⟨y, c, h⟩ =>
  ⟨_, hom_cyc ((tens f).cx.map a) c, HasMatrixCoefficient.pull (Z := Z.bc f) (carries_baseChange k f) (by rwa [cent_map_comp, cent_map_comp] at h)⟩

theorem sn_transfer_of_isHomotopyEquivalence (sq : CyclicPatchedModules.Null ⊥ c (t ∘[0] mat a - mat g ∘[c] s)) (e : i + c = j) (cs : IsChainMapMod ⊥ c s) (ct : IsChainMapMod ⊥ c t) :
    (Keeps 𝔐 θ (Y.bc f) ((tens f).cx.map g) → ImageHasMatrixCoefficient 𝔐 θ f Y (s i j) → ImageHasMatrixCoefficient 𝔐 θ f Z (t i j)) ∧ (Sh.IsHomotopyEquivalence ((tens f).cx.map a) → ImageHasMatrixCoefficient 𝔐 θ f Z (t i j) → ImageHasMatrixCoefficient 𝔐 θ f Y (s i j)) := by
  replace sq := sq.coeff (tens f) Ideal.map_bot.le
  rw [map_sub, cmat_map_comp, cmat_map_comp, cmat_mat_eq_mat_map, cmat_mat_eq_mat_map] at sq
  refine ⟨fun kp ⟨y, m, h⟩ => ⟨_, hom_cyc ((tens f).cx.map a) m, (h.push (carries_baseChange k f) kp ((cs.coeff (tens f) Ideal.map_bot.le).map_cyc m j e)).congr (sq.square m j e)⟩,
    fun ⟨E, l⟩ ⟨y, m, h⟩ => ⟨_, hom_cyc E.inv m, .pull (carries_baseChange k f) (h.congr ((sq.square (hom_cyc E.inv m) j e).symm.trans (CyclicPatchedModules.cl_eq.2 ?_)))⟩⟩
  have := (ct.coeff (tens f) Ideal.map_bot.le).map_mem_bdy_of_isCh (htpy_cl E.homotopyInvHomId m) j e
  rwa [map_sub, l] at this
end

variable {𝒮 𝒯 : Type*} [Category 𝒮] [Category 𝒯] (Φ : 𝒯 ⥤ CyclicPatchedModules.Cx A) (O : Ω → ∀ V, Φ.obj V ⟶ Φ.obj V)

abbrev functorOrdinaryComplex (V : 𝒯) : OrdinaryComplexParts A Ω := ⟨Φ.obj V, fun T => O T V⟩

seal ArtinAllFields.OperatorCalculus.tens ImageHasMatrixCoefficient Keeps IsCone CyclicPatchedModules.Null IsChainMapMod CyclicPatchedModules.comp CyclicPatchedModules.mat in
set_option maxHeartbeats 1000000 in
theorem diagram (nat : ∀ {V V'} (g : V ⟶ V') T, Φ.map g ≫ O T V' = O T V ≫ Φ.map g) (op : ∀ S T V, O (S * T) V = O T V ≫ O S V) (mul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, θ (T * T') = θ T * θ T')
    (I J : 𝒮 ⥤ 𝒯) {π : Fin 5 → 𝒮} {U V C} (e₁ : I.obj (π 0) ≅ U) (e₂ : J.obj (π 0) ≅ V) (γ : Mat (Φ.obj U) (Φ.obj V))
    (t : ∀ a, Mat ((I ⋙ Φ ⋙ (tens ψ).cx).obj (π a)) ((J ⋙ Φ ⋙ (tens ψ).cx).obj (π a))) (ch : ∀ a, IsChainMapMod ⊥ c (t a))
    (sq : ∀ a b (g : π a ⟶ π b), a ≠ 3 → CyclicPatchedModules.Null ⊥ c (t b ∘[0] mat ((I ⋙ Φ ⋙ (tens ψ).cx).map g) - mat ((J ⋙ Φ ⋙ (tens ψ).cx).map g) ∘[c] t a))
    (t0 : t 0 = UnipotentRadical₂.baseChangeMatrix ψ (mat (Φ.map e₂.inv) ∘[c] (γ ∘[0] mat (Φ.map e₁.hom)))) {u} (un : IsUnit (ψ u)) (q : π 1 ⟶ π 0) (hq : Sh.Isog u (Φ.map (I.map q)))
    (k : π 1 ⟶ π 2) (hk : IsCone (functorOrdinaryComplex Φ O _) (functorOrdinaryComplex Φ O C) (Φ.map (J.map k))) (ab : ((functorOrdinaryComplex Φ O C).bc (f.comp ψ)).Absent 𝔐 θ) {𝔞 : Ideal A} (le : 𝔞 ≤ RingHom.ker (f.comp ψ))
    (r : π 2 ⟶ π 3) (hr : ∀ n, UnipotentRadical₂.Red 𝔞 ((Φ.map (J.map r)).f n).hom) (s : π 4 ⟶ π 3) (hs : ∀ n, UnipotentRadical₂.Red 𝔞 ((Φ.map (I.map s)).f n).hom) (e : i + c = j)
    (h : ImageHasMatrixCoefficient 𝔐 θ f ((functorOrdinaryComplex Φ O V).bc ψ) (coefficientEntry (tens ψ) (γ i j))) : ImageHasMatrixCoefficient 𝔐 θ f ((functorOrdinaryComplex Φ O (J.obj (π 4))).bc ψ) (t 4 i j) := by
  have car {V V'} (g : V ⟶ V') := carries_baseChange (Y := functorOrdinaryComplex Φ O V) (Z := functorOrdinaryComplex Φ O V') (fun T => (nat g T).symm) ψ
  have S {a b} (g : π a ⟶ π b) (n) := sn_transfer_of_isHomotopyEquivalence (𝔐 := 𝔐) (θ := θ) (f := f) (c := c) (Y := (functorOrdinaryComplex Φ O (J.obj (π a))).bc ψ) (Z := (functorOrdinaryComplex Φ O (J.obj (π b))).bc ψ)
    (P := (tens ψ).cx.obj (Φ.obj (I.obj (π a)))) (Q := (tens ψ).cx.obj (Φ.obj (I.obj (π b)))) (s := t a) (t := t b) (a := (tens ψ).cx.map (Φ.map (I.map g))) (car (J.map g)) (sq a b g n) e (ch a) (ch b)
  refine (S s (by decide)).2 (isHomotopyEquivalence_tens_of_red hs le) ((S r (by decide)).1 (keeps_of_isHomotopyEquivalence (isHomotopyEquivalence_tens_of_red hr le)) ((S k (by decide)).1
    (((hk.bc ψ).bc f).keeps (ab.eqv (baseChange_baseChange₂ _ ψ f).symm) mul fun S T => by simp only [op, Functor.map_comp]) ((S q (by decide)).2 (isHomotopyEquivalence_tens_of_isog hq un f) ?_)))
  have : γ i j = ((Φ.map e₂.hom).f j).hom ∘ₗ (mat (Φ.map e₂.inv) ∘[c] (γ ∘[0] mat (Φ.map e₁.hom))) i j ∘ₗ ((Φ.map e₁.inv).f i).hom := LinearMap.ext fun x => by
    have l {U V} (e : U ≅ V) (i x) : ((Φ.map e.hom).f i).hom (((Φ.map e.inv).f i).hom x) = x := hom_inv (Φ.mapIso e) i x
    simp [mat_comp_at _ _ e, l]
  rw [this, cent_map_comp, cent_map_comp] at h
  rw [t0]
  exact ImageHasMatrixCoefficient.factor (Y := (functorOrdinaryComplex Φ O (J.obj (π 0))).bc ψ) (Z := (functorOrdinaryComplex Φ O V).bc ψ) (a := (tens ψ).cx.map (Φ.map e₁.inv)) (car e₂.hom) h

theorem exists_red {G : Type} [Group G] {φ : A →+* B} (su : Surjective φ) (V : Sh.RepCochainComplex B G) :
    ∃ Q : Sh.RepCochainComplex A G, ∀ U, Nonempty (Sh.ComplexBaseChangeData φ U V) → ∃ q : U ⟶ Q, ∀ k, UnipotentRadical₂.Red (RingHom.ker φ) (q.f k).hom.toLinearMap := by
  let _ := fun k => Module.compHom (V.X k) φ
  let res {a b} (g : V.X a →ₗ[B] V.X b) : V.X a →ₗ[A] V.X b := ⟨g.toAddHom, fun r => g.map_smul (φ r)⟩
  let ρ (k) : Representation A G (V.X k) := ⟨⟨fun g => res ((V.X k).ρ g), congrArg res (map_one _)⟩, fun _ _ => congrArg res (map_mul ..)⟩
  have ex {U V : Rep.{0} A G} {f g : U ⟶ V} (h : ∀ v, f.hom v = g.hom v) : f = g := by ext v; exact h v
  refine ⟨⟨fun k => .of (ρ k), fun a b => Rep.ofHom ⟨res (V.d a b).hom.toLinearMap, fun g => LinearMap.ext (Rep.hom_comm_apply (V.d a b) g)⟩,
    fun a b n => ex fun v => congrArg (·.hom v) (V.shape a b n), fun a b c _ _ => ex fun v => congrArg (·.hom v) (V.d_comp_d a b c)⟩, fun U ⟨b⟩ => ?_⟩
  let q (k) : U.X k →ₗ[A] V.X k := ⟨(b.η k).f.toAddHom, (b.η k).f.map_smulₛₗ⟩
  refine ⟨⟨fun k => Rep.ofHom (ρ := (U.X k).ρ) ⟨q k, fun g => LinearMap.ext ((b.η k).eqv g)⟩, fun i j _ => ex fun v => (b.d i j v).symm⟩, fun k => ?_⟩
  obtain ⟨ι, u, v, h⟩ := b.bc k
  have co (x i) : v.repr (q k x) i = φ (u.repr x i) := by
    classical
    exact LinearMap.congr_fun (u.ext (f₁ := (v.coord i).comp (b.η k).f) (f₂ := φ.toSemilinearMap.comp (u.coord i)) fun j => by simp [h, Finsupp.single_apply]) x
  change UnipotentRadical₂.Red _ (q k)
  refine ⟨fun y => ?_, le_antisymm (fun x (z : q k x = 0) => ?_) (Submodule.smul_le.2 fun r (z : φ r = 0) x _ => v.ext_elem fun i => by rw [co]; simp [z])⟩
  · obtain ⟨x, e⟩ := Finsupp.mapRange_surjective φ φ.map_zero su (v.repr y)
    exact ⟨u.repr.symm x, v.ext_elem fun i => by rw [co, ← e]; simp⟩
  · rw [← u.linearCombination_repr x, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (by simp [← co, z]) trivial

end ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas
