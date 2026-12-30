import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.ProjectiveModels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.StalkSheaf
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Rep.StalkComplexes
open ArtinSoluble.R TensorProduct LinearMap Function T2 ArtinSoluble.R.Bundle
variable {S : Type} [CommRing S] {u : S} {T : Submonoid S} {m : ℕ} {K M Q V E E₁ E₂ : Type} [AddCommGroup K] [Module S K]
  [AddCommGroup M] [Module S M] [AddCommGroup Q] [Module S Q] [AddCommGroup V] [Module S V] [AddCommGroup E] [Module S E]
  [AddCommGroup E₁] [Module S E₁] [AddCommGroup E₂] [Module S E₂] {α : K →ₗ[S] M} {β : M →ₗ[S] Q} {γ : Q →ₗ[S] V}

theorem lives_of_end (h : Lives u m T E) (φ : Module.End S E →ₐ[S] Module.End S M) : Lives u m T M :=
  ⟨fun x => by rw [← Module.algebraMap_end_apply S S, ← φ.commutes, show algebraMap S (Module.End S E) _ = 0 from LinearMap.ext h.kill]; simp,
    fun t ht => (Module.End.isUnit_iff (algebraMap S _ t)).1 (φ.commutes t ▸ ((Module.End.isUnit_iff (algebraMap S _ t)).2 (h.bij t ht)).map φ)⟩

theorem lives_tensor (h : Lives u m T E) : Lives u m T (M ⊗[S] E) := lives_of_end h (Module.End.lTensorAlgHom _ _ _)
theorem lives_hom (h : Lives u m T E) : Lives u m T (M →ₗ[S] E) := lives_of_end h (.ofLinearMap (llcomp S M E E) rfl fun _ _ => rfl)

theorem lives_loc (h : ∀ x : M, u • x = 0) : Lives u 1 T (LocalizedModule T M) :=
  ⟨LocalizedModule.induction_on (by simp [LocalizedModule.smul'_mk, h]),
    fun t ht => (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap T M) (⟨t, ht⟩ : T))⟩

theorem lives_ker (h : Lives u m T E) (h' : Lives u m T E₂) (φ : E →ₗ[S] E₂) : Lives u m T (ker φ) :=
  ⟨fun x => Subtype.ext (h.kill x.1), fun t ht => ⟨fun _ _ e => Subtype.ext ((h.bij t ht).1 congr($e.1)), fun x =>
    ((h.bij t ht).2 x.1).elim fun y (e : t • y = _) => ⟨⟨y, (h'.bij t ht).1 (show t • φ y = t • 0 by rw [← map_smul, e]; simp)⟩, Subtype.ext e⟩⟩⟩

theorem lift_loc (h : Lives u m T E) (φ : M →ₗ[S] E) : ∃ ψ : LocalizedModule T M →ₗ[S] E, ∀ x, ψ (.mk x 1) = φ x :=
  ⟨LocalizedModule.lift T φ fun t => (Module.End.isUnit_iff _).2 (h.bij t t.2), LocalizedModule.lift_mk_one _ _ _⟩

variable (u T) in abbrev Λ : Type := LocalizedModule T (QuotSMulTop u S)
variable (u T) in def one : Λ u T := .mk (Red.mk u 1) 1

theorem lift_one (h : Lives u 1 T E) (x : E) : ∃ ψ : Λ u T →ₗ[S] E, ψ (one u T) = x :=
  (lift_loc h (Red.lift u (toSpanSingleton S E x) (by simpa using h.kill))).imp fun _ e => (e _).trans (by simp)

variable (α β E) in def IsExactTensor₂ : Prop := ∀ x, β.rTensor E x = 0 → ∃ y, α.rTensor E y = x
variable (u T α β) in def ExMod : Prop := ∀ x z, u • z = β x → ∃ t ∈ T, ∃ y w, t • x = α y + u • w
variable (u T α β) in def AllEx : Prop := ∀ {m} (E : Type) [AddCommGroup E] [Module S E], Lives u m T E → IsExactTensor₂ E α β

variable (u T M) in
def IsFlatOnLivingModules : Prop := ∀ ⦃m⦄ {E E' : Type} [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E'], Lives u m T E → Lives u m T E' →
  ∀ φ : E →ₗ[S] E', Injective φ → Injective (φ.lTensor M)

theorem fl [Module.Flat S M] : IsFlatOnLivingModules u T M := fun _ _ _ _ _ _ _ _ _ => Module.Flat.lTensor_preserves_injective_linearMap

theorem prod_ext {x y : (M × Q) ⊗[S] E} : x = y ↔ (fst S M Q).rTensor E x = (fst S M Q).rTensor E y ∧ (snd S M Q).rTensor E x = (snd S M Q).rTensor E y := by
  have (x : (M × Q) ⊗[S] E) : (inl S M Q).rTensor E ((fst S M Q).rTensor E x) + (inr S M Q).rTensor E ((snd S M Q).rTensor E x) = x := by
    rw [← rTensor_comp_apply, ← rTensor_comp_apply, ← LinearMap.add_apply, ← rTensor_add, ← LinearMap.coprod, coprod_inl_inr, rTensor_id_apply]
  exact ⟨fun e => by simp [e], fun e => by rw [← this x, e.1, e.2, this]⟩

theorem IsFlatOnLivingModules.prod (h : IsFlatOnLivingModules u T M) (k : IsFlatOnLivingModules u T Q) : IsFlatOnLivingModules u T (M × Q) := fun _ _ _ _ _ _ _ a b φ i x y e => by
  rw [prod_ext] at e ⊢; simpa only [rTensor_lTensor, (h a b φ i).eq_iff, (k a b φ i).eq_iff] using e

theorem dd (h : ∀ x, β (α x) = 0) (x) : β.rTensor E (α.rTensor E x) = 0 := by induction x <;> simp [*]

theorem ExMod.ex (h : ExMod u T α β) : IsExactTensor₂ (Λ u T) α β := fun x hx => by
  have L : Lives u 1 T (Λ u T) := lives_loc (Red.kill u)
  have (x : M ⊗[S] Λ u T) : ∃ t ∈ T, ∃ a, a ⊗ₜ one u T = t • x := by
    induction x with
    | zero => exact ⟨1, T.one_mem, 0, by simp⟩
    | tmul a l =>
      induction l using LocalizedModule.induction_on with | _ s t
      obtain ⟨s, rfl⟩ := Red.mk_surj u s
      refine ⟨t, t.2, s • a, ?_⟩
      rw [smul_tmul, ← tmul_smul, one, LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel, ← map_smul, smul_eq_mul, mul_one]
    | add x y a b =>
      obtain ⟨⟨s, hs, a, ha⟩, t, ht, b, hb⟩ := And.intro a b
      exact ⟨_, mul_mem hs ht, t • a + s • b, by rw [add_tmul, ← smul_tmul', ← smul_tmul', ha, hb]; module⟩
  obtain ⟨t, ht, a, e⟩ := this x
  obtain ⟨ψ, hψ⟩ := lift_one (lives_hom (lives_loc (Red.kill u))) (LocalizedModule.mkLinearMap T _ ∘ₗ Red.mk u (M := Q))
  obtain ⟨s, hs, z⟩ := Cech.mk_eq_zero.1 (show LocalizedModule.mk (Red.mk u (β a)) (1 : T) = 0 by
    simpa [hx, hψ] using congr(TensorProduct.lift ψ.flip (β.rTensor _ $e)))
  rw [← map_smul, ← map_smul, Red.mk_eq_zero] at z
  obtain ⟨r, hr, y, w, eq⟩ := z.elim (h _)
  have mem := mul_mem hr (mul_mem hs ht)
  obtain ⟨b, hb⟩ := ((lives_tensor L).bij _ mem).2 (y ⊗ₜ one u T)
  refine ⟨b, ((lives_tensor L).bij _ mem).1 ?_⟩
  beta_reduce at hb ⊢
  rw [← map_smul, hb, mul_smul, mul_smul, ← e, smul_tmul', smul_tmul', eq, add_tmul, smul_tmul, show u • one u T = 0 by simpa using L.kill _]; simp

theorem ExMod.all (h : ExMod u T α β) (ab : ∀ x, β (α x) = 0) (bc : ∀ x, γ (β x) = 0) (next : AllEx u T β γ) (fQ : IsFlatOnLivingModules u T Q) (fV : IsFlatOnLivingModules u T V) :
    AllEx u T α β := by
  have base (E : Type) [AddCommGroup E] [Module S E] (L : Lives u 1 T E) : IsExactTensor₂ E α β := by
    obtain ⟨F, _, _, π, surj, LF, ex⟩ : ∃ (F : Type) (_ : AddCommGroup F) (_ : Module S F) (π : F →ₗ[S] E), Surjective π ∧ Lives u 1 T F ∧ IsExactTensor₂ F α β := by
      obtain ⟨ψ, e⟩ := lift_one (lives_hom L) (Finsupp.linearCombination S fun x : E => x)
      have : Exact (α.rTensor (Λ u T)) (β.rTensor _) := fun x => ⟨h.ex x, fun ⟨y, e⟩ => e ▸ dd ab y⟩
      exact ⟨_, _, _, TensorProduct.lift ψ, fun x => ⟨one u T ⊗ₜ .single x 1, by simp [e]⟩, lives_of_end (lives_loc (Red.kill u)) (Module.End.rTensorAlgHom _ _ _),
        fun x => (Exact.of_ladder_linearEquiv_of_exact (e₁ := TensorProduct.assoc ..) (e₂ := TensorProduct.assoc ..) (e₃ := TensorProduct.assoc ..)
          (g₁₂ := α.rTensor _) (g₂₃ := β.rTensor _) (ext_threefold fun _ _ _ => by simp) (ext_threefold fun _ _ _ => by simp) (Module.Flat.rTensor_exact (E →₀ S) this) x).1⟩
    refine (lTensor_surjective M surj).forall.2 fun x hx => ?_
    rw [rTensor_lTensor] at hx
    obtain ⟨q, hq⟩ := (lTensor_exact Q (exact_subtype_ker_map π) surj _).1 hx
    have LK := lives_ker LF L π
    obtain ⟨z, rfl⟩ := next _ LK q (fV LK LF _ (ker π).injective_subtype (by rw [← rTensor_lTensor, hq, dd bc, map_zero]))
    obtain ⟨y, e⟩ := ex (x - (ker π).subtype.lTensor M z) (by rw [map_sub, rTensor_lTensor, hq, sub_self])
    exact ⟨π.lTensor _ y, by rw [rTensor_lTensor, e, map_sub, (lTensor_exact M (exact_subtype_ker_map π) surj).apply_apply_eq_zero, sub_zero]⟩
  intro m
  induction m with
  | zero => exact fun E _ _ L => base E ⟨fun x => by simpa using L.kill (u • x), L.bij⟩
  | succ m ih =>
    intro E _ _ L x hx
    obtain ⟨F, _, _, π, surj, LF, kill⟩ : ∃ (F : Type) (_ : AddCommGroup F) (_ : Module S F) (π : E →ₗ[S] F), Surjective π ∧ Lives u m T F ∧ ker π = ker (lsmul S E u) :=
      have s := (lsmul S E u).surjective_rangeRestrict
      ⟨_, _, _, _, s, ⟨s.forall.2 fun x => Subtype.ext (by simpa [pow_succ, mul_smul] using L.kill x), fun t ht => ⟨fun _ _ e => Subtype.ext ((L.bij t ht).1 congr($e.1)),
        (s.comp (L.bij t ht).2).forall.2 fun x => ⟨_, (map_smul _ t x).symm⟩⟩⟩, ker_rangeRestrict _⟩
    obtain ⟨y, e⟩ := (lTensor_surjective K surj).exists.1 (ih F LF (π.lTensor _ x) (by rw [rTensor_lTensor, hx, map_zero]))
    obtain ⟨z, hz⟩ := (lTensor_exact M (exact_subtype_ker_map π) surj (x - α.rTensor E y)).1 (by rw [map_sub, ← rTensor_lTensor, e, sub_self])
    have LK : Lives u _ T (ker π) := kill ▸ lives_ker L L _
    obtain ⟨w, rfl⟩ := base (ker π) ⟨fun x => Subtype.ext (by simpa using kill.le x.2), LK.bij⟩ z
      (fQ LK L _ (ker π).injective_subtype (by rw [← rTensor_lTensor, hz, map_sub, hx, dd ab, sub_self, map_zero]))
    exact ⟨(ker π).subtype.lTensor _ w + y, by rw [map_add, rTensor_lTensor, hz, sub_add_cancel]⟩

variable {N B : T2 S} {P : N.Res} {X : B.Res}

theorem computes (P : N.Res) [Module.Flat S P.P1] [Module.Flat S P.P2] (ψ : N.Hom B) (reg : IsRegular u) (tC : IsSMulRegular N.C u) (tZ : IsSMulRegular N.Z u)
    (fC : IsFlatOnLivingModules u T B.C) (fZ : IsFlatOnLivingModules u T B.Z) {r : B.C →ₗ[S] M} {r' : B.Z →ₗ[S] Q} (hr : Glue.Red u r) (hr' : Glue.Red u r') (comm : ∀ x, β (r x) = r' (B.d x))
    (q : Divides.Stalk.IsQuasiIsoMod T u N β (fun x => r (ψ.c x)) fun x => r' (ψ.z x)) (L : Lives u m T E) :
    Injective (P.d0.rTensor E) ∧ (∀ x, P.d1.rTensor E x = 0 → ((ψ.c ∘ₗ P.a1).rTensor E x = 0 ↔ x ∈ range (P.d0.rTensor E))) ∧
      ∀ y, B.d.rTensor E y = 0 → ∃ x, P.d1.rTensor E x = 0 ∧ (ψ.c ∘ₗ P.a1).rTensor E x = y := by
  have e3 : AllEx u T ((ψ.z ∘ₗ P.a2).coprod (-B.d)) (0 : _ →ₗ[S] Unit) := ExMod.all (γ := .id) (fun z _ _ => by
    obtain ⟨t, ht, y, w, e⟩ := q.surj (r' z)
    obtain ⟨w, rfl⟩ := hr.surj w
    obtain ⟨x, c, hx⟩ := P.surj y
    obtain ⟨a, ha⟩ := (hr'.ker (t • z - (ψ.z y - B.d w))).1 (by simp [← comm, e])
    exact ⟨t, ht, (x, w + ψ.c c), a, by simp [ha, hx, ψ.comm]; abel⟩) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ => ⟨0, Subsingleton.elim _ _⟩) fl fl
  have c2 (x) : (ψ.z ∘ₗ P.a2).coprod (-B.d) (P.d1.prod (ψ.c ∘ₗ P.a1) x) = 0 := by simp [P.comm, ψ.comm]
  have c1 (x) : P.d1.prod (ψ.c ∘ₗ P.a1) (P.d0 x) = 0 := by simp [P.dd, P.a1_d0]
  have e2 : AllEx u T (P.d1.prod (ψ.c ∘ₗ P.a1)) ((ψ.z ∘ₗ P.a2).coprod (-B.d)) := ExMod.all (fun x z e => by
    obtain ⟨t, ht, c, z, e, e'⟩ := q.mid (P.a2 x.1) (r x.2) (by simpa [hr'.kill, comm, add_neg_eq_zero] using congrArg r' e.symm)
    obtain ⟨a, c', ha⟩ := P.surj z
    obtain ⟨y, hy⟩ := P.ex2 (t • x.1 - u • a) (c - u • c') (by simp [e, ha]; abel)
    obtain ⟨b, hb⟩ := (hr.ker (t • x.2 - ψ.c (P.a1 y))).1 (by simp [hy, e', hr.kill])
    exact ⟨t, ht, y, (a, b), by ext <;> simp [hy.1, hb]⟩) c2 (fun _ => rfl) e3 fZ fl
  have e1 : AllEx u T P.d0 (P.d1.prod (ψ.c ∘ₗ P.a1)) := ExMod.all (fun x z e => by
    have e₁ : u • z.1 = P.d1 x := congr($e.1)
    obtain ⟨t, ht, c, hc⟩ := q.inj (P.a1 x) (P.a2 z.1) (by rw [← map_smul, e₁, P.comm]) ((hr.ker _).2 ⟨z.2, congr($e.2)⟩)
    obtain ⟨y, hy⟩ := P.ex2 (t • z.1) c (tZ (by simpa [← P.comm, ← e₁, smul_comm t u] using congrArg N.d hc.symm))
    obtain ⟨w, hw⟩ := P.ex1 (t • x - u • y) (by simp [hy, ← e₁, smul_comm t u]) (by simp [hy, hc])
    exact ⟨t, ht, w, y, by simp [hw]⟩) c1 c2 e2 (IsFlatOnLivingModules.prod fl fC) fZ
  have e0 : AllEx u T (0 : S →ₗ[S] _) P.d0 := ExMod.all (fun x z e => by
    obtain ⟨y, rfl⟩ := P.ex1 z ((Module.Flat.isSMulRegular_of_isRegular reg).right_eq_zero_of_smul (by rw [← map_smul, e, P.dd]))
      (tC.right_eq_zero_of_smul (by rw [← map_smul, e, P.a1_d0]))
    exact ⟨1, T.one_mem, 0, y, P.inj (by simp [e])⟩) (by simp) c1 e1 fl (IsFlatOnLivingModules.prod fl fC)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x h => by simpa [eq_comm] using e0 E L x h,
    fun x h => ⟨fun k => e1 E L x ?_, fun ⟨y, e⟩ => e ▸ dd (by simp [P.a1_d0]) y⟩, fun y h => ?_⟩
  · simp [prod_ext, ← rTensor_comp_apply, h, k]
  · simpa [prod_ext, ← rTensor_comp_apply] using e2 E L ((inr ..).rTensor E y) (by simp [← rTensor_comp_apply, h])

theorem cob_iff (φ : Chain P X) (h : Bijective (φ.H true E)) {x} (hx : P.d1.rTensor E x = 0) :
    φ.φ1.rTensor E x ∈ range (X.d0.rTensor E) ↔ x ∈ range (P.d0.rTensor E) := by
  have := map_eq_zero_iff _ h.1 (x := P.cl1 E ⟨x, hx⟩)
  rwa [Chain.cohomologyMap_cl1, Res.cl1_eq_zero_iff, Res.cl1_eq_zero_iff] at this

theorem exists_rep (φ : Chain P X) (h : Bijective (φ.H true E)) {y} (hy : X.d1.rTensor E y = 0) :
    ∃ x r, P.d1.rTensor E x = 0 ∧ y = X.d0.rTensor E r + φ.φ1.rTensor E x := by
  obtain ⟨x, e⟩ := h.2.comp (P.cl1_surjective E) (X.cl1 E ⟨y, hy⟩)
  exact ⟨x, ((X.cl1_eq_iff E _ _).1 e.symm).imp fun r e => ⟨x.2, sub_eq_iff_eq_add.1 e.symm⟩⟩

variable (F : ℕ → Type) [∀ n, AddCommGroup (F n)] [∀ n, Module S (F n)]

variable (P) in
def PI : Prop := ∀ x : P.P1 ⊗[S] ∀ n, F n, P.d1.rTensor _ x = 0 → (∀ n, (proj n).lTensor _ x ∈ range (P.d0.rTensor (F n))) → x ∈ range (P.d0.rTensor _)

variable (X) in
theorem pi_iff [Module.Flat S X.P1] [Module.Flat S X.P2] {f : N.Hom B} (q : f.IsQuasiIso) : PI X F ↔ PI N.free F := by
  obtain ⟨φ, h⟩ : ∃ φ : Chain N.free X, ∀ (E : Type) [AddCommGroup E] [Module S E], Bijective (φ.H true E) := ⟨_, ((Over.some f N.free X).cone q).2 true⟩
  have k {x} (hx : N.free.d1.rTensor (∀ n, F n) x = 0) (n) := cob_iff φ (h (F n)) (x := (proj n).lTensor _ x) (by rw [rTensor_lTensor, hx, map_zero])
  refine ⟨fun H x hx => ?_, fun H y hy => ?_⟩
  · simpa only [← rTensor_lTensor, k hx, cob_iff φ (h _) hx] using H (φ.φ1.rTensor _ x) (by rw [Chain.comm1_tensor, hx, map_zero])
  · obtain ⟨x, r, hx, rfl⟩ := exists_rep φ (h _) hy
    simpa only [map_add, ← rTensor_lTensor, Submodule.add_mem_iff_right _ (mem_range_self _ _), k hx, cob_iff φ (h _) hx] using H x hx

variable (S M) in
theorem pi_bij [Module.Free S M] [Module.Finite S M] : Bijective fun (x : M ⊗[S] ∀ n, F n) n => (proj n).lTensor M x := by
  classical
  have b := Module.Free.chooseBasis S M
  have (x : M ⊗[S] ∀ n, F n) (n i) : equivFinsuppOfBasisLeft b ((proj n).lTensor M x) i = equivFinsuppOfBasisLeft b x i n := by induction x <;> simp [*]
  refine ⟨fun x y e => (equivFinsuppOfBasisLeft b).injective ?_, fun y =>
    ⟨(equivFinsuppOfBasisLeft b).symm (Finsupp.equivFunOnFinite.symm fun i n => equivFinsuppOfBasisLeft b (y n) i), funext fun n => (equivFinsuppOfBasisLeft b).injective ?_⟩⟩
  · ext i n; simp only [← this, funext_iff.1 e n]
  · ext i; rw [this, LinearEquiv.apply_symm_apply]; rfl

variable (P) in
theorem pi_free [Module.Free S P.P0] [Module.Free S P.P1] [Module.Finite S P.P1] : PI P F := fun x _ h => by
  have : Module.Finite S P.P0 := by
    rcases subsingleton_or_nontrivial S with _ | _
    · have := Module.subsingleton S P.P0; infer_instance
    exact Module.rank_lt_aleph0_iff.1 ((rank_le_of_injective _ P.inj).trans_lt (Module.rank_lt_aleph0 _ _))
  choose y e using h
  obtain ⟨y, rfl⟩ := (pi_bij S P.P0 F).2 y
  exact ⟨y, (pi_bij S P.P1 F).1 (funext fun n => (rTensor_lTensor _ _ _).symm.trans (e n))⟩

end ArtinSoluble.L.Rep.StalkComplexes
