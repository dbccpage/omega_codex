import Gln.GaussianModel.Cohomology.Rank.Defs

namespace GaussianCohomology
open RamanujanBound Function Submodule
variable {R K L M N : Type} [Ring R] [Norm R] [Neumann R] [AddCommGroup K] [Module R K] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem moduleDim_eq_tot : moduleLength R M = Dimension.tot R M := (Neumann.chosenLength R).2 _

@[simp] theorem moduleDim_span_singleton (x : R) : moduleLength R (R ∙ x) = .ofReal ‖x‖ := by
  rw [LinearMap.span_singleton_eq_range, moduleDim_eq_tot]; exact (Dimension.rk_ring _).trans (by simp)

@[simp] theorem moduleDim_self : moduleLength R R = 1 := by
  rw [← moduleLength_top, ← show (R ∙ (1 : R)) = ⊤ from Ideal.span_singleton_one, moduleDim_span_singleton]; simp

theorem norm_le_moduleDim (φ : M →ₗ[R] R) (x) : .ofReal ‖φ x‖ ≤ moduleLength R M :=
  (moduleDim_span_singleton _).ge.trans ((moduleLength_mono ((span_singleton_le_iff_mem ..).2 (φ.mem_range_self x))).trans (moduleLength_range_le φ))

theorem moduleLength_pi {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] : moduleLength R (∀ i, M i) = ∑ i, moduleLength R (M i) :=
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := ModuleCat.{0} R)
  (objectLength_congr ((ModuleCat.productConeIsLimit fun i => ModuleCat.of R (M i)).conePointUniqueUpToIso (CategoryTheory.Limits.biproduct.isLimit _))).trans (objectLength_biproduct _)

namespace FinDim
theorem of_le [FinDim R N] (h : moduleLength R M ≤ moduleLength R N) : FinDim R M := ⟨ne_top_of_le_ne_top ne_top h⟩
theorem of_null (h : moduleLength R M = 0) : FinDim R M := ⟨by simp [h]⟩
theorem of_injective [FinDim R N] (f : M →ₗ[R] N) (i : Injective f) : FinDim R M := of_le (moduleLength_le_of_injective f i)
theorem of_surjective [FinDim R M] (f : M →ₗ[R] N) (s : Surjective f) : FinDim R N := of_le (moduleLength_le_of_surjective f s)

instance [FinDim R M] (A : Submodule R M) : FinDim R A := of_le (moduleLength_submodule_le A)
instance [FinDim R M] (A : Submodule R M) : FinDim R (M ⧸ A) := of_le (moduleLength_quotient_le A)
instance [FinDim R M] (f : M →ₗ[R] N) : FinDim R f.range := of_le (moduleLength_range_le f)
instance (A : Submodule R M) [FinDim R A] (f : M →ₗ[R] N) : FinDim R (A.map f) := of_le (moduleLength_map_le f A)
instance instProd [FinDim R M] [FinDim R N] : FinDim R (M × N) := ⟨by simp [ne_top]⟩
instance (A B : Submodule R M) [FinDim R A] [FinDim R B] : FinDim R ↥(A ⊔ B) := of_le ((moduleLength_sup_le A B).trans moduleLength_prod.ge)

instance {ι : Type} [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, FinDim R (M i)] : FinDim R (∀ i, M i) :=
  have := Fintype.ofFinite ι; ⟨by simp [moduleLength_pi, ne_top]⟩

instance (priority := 90) [Module.Finite R M] : FinDim R M :=
  let ⟨_, f, s⟩ := Module.Finite.exists_fin' R M
  have : FinDim R R := ⟨by simp⟩
  of_surjective f s

theorem of_exact [FinDim R L] [FinDim R N] {f : L →ₗ[R] M} {g : M →ₗ[R] N} (h : g.ker ≤ f.range) : FinDim R M := of_le ((moduleLength_le_of_ker_le_range h).trans moduleLength_prod.ge)
end FinDim

variable (R M) in
theorem moduleDim_eq_realDim [FinDim R M] : moduleLength R M = .ofReal (rdim R M) := (ENNReal.ofReal_toReal FinDim.ne_top).symm

@[simp] theorem realModuleDim_nonneg : 0 ≤ rdim R M := ENNReal.toReal_nonneg
@[simp] theorem realDim_self : rdim R R = 1 := by simp [rdim]
@[simp] theorem realDim_span_singleton (x : R) : rdim R (R ∙ x) = ‖x‖ := by rw [rdim, moduleDim_span_singleton]; simp
@[simp] theorem realDim_of_subsingleton [Subsingleton M] : rdim R M = 0 := by simp [rdim]
@[simp] theorem realModuleDim_top : rdim R (⊤ : Submodule R M) = rdim R M := by simp [rdim]
theorem realModuleDim_congr (e : M ≃ₗ[R] N) : rdim R M = rdim R N := congrArg _ (moduleLength_congr e)
theorem realDim_eq_zero_of_moduleDim_eq_zero (h : moduleLength R M = 0) : rdim R M = 0 := by simp [rdim, h]
theorem moduleDim_eq_zero_iff_realDim_nonpos [FinDim R M] : moduleLength R M = 0 ↔ rdim R M ≤ 0 := by simp [moduleDim_eq_realDim R M]
theorem realDim_le_of_moduleDim_le [FinDim R N] (h : moduleLength R M ≤ moduleLength R N) : rdim R M ≤ rdim R N := ENNReal.toReal_mono FinDim.ne_top h
theorem realDim_le_of_injective [FinDim R N] (f : M →ₗ[R] N) (i : Injective f) : rdim R M ≤ rdim R N := realDim_le_of_moduleDim_le (moduleLength_le_of_injective f i)
theorem realDim_le_of_surjective [FinDim R M] (f : M →ₗ[R] N) (s : Surjective f) : rdim R N ≤ rdim R M := realDim_le_of_moduleDim_le (moduleLength_le_of_surjective f s)
theorem realModuleDim_mono {A B : Submodule R M} [FinDim R B] (h : A ≤ B) : rdim R A ≤ rdim R B := realDim_le_of_moduleDim_le (moduleLength_mono h)
theorem norm_le_realDim [FinDim R M] (φ : M →ₗ[R] R) (x) : ‖φ x‖ ≤ rdim R M := by simpa [moduleDim_eq_realDim R M] using norm_le_moduleDim φ x

theorem realDim_add_of_exact [FinDim R M] {f : L →ₗ[R] M} {g : M →ₗ[R] N} (e : Exact f g) (i : Injective f) (s : Surjective g) : rdim R M = rdim R L + rdim R N :=
  (congrArg _ (moduleLength_eq_add_of_exact e i s)).trans (ENNReal.toReal_add (FinDim.of_injective f i).1 (FinDim.of_surjective g s).1)

theorem realModuleDim_add_quotient [FinDim R M] (A : Submodule R M) : rdim R A + rdim R (M ⧸ A) = rdim R M :=
  (realDim_add_of_exact (LinearMap.exact_subtype_mkQ A) A.injective_subtype A.mkQ_surjective).symm

theorem realDim_ker_add_lrank [FinDim R M] (f : M →ₗ[R] N) : rdim R f.ker + linearMapRealRank f = rdim R M := by
  rw [← realModuleDim_add_quotient f.ker, realModuleDim_congr f.quotKerEquivRange, linearMapRealRank]

@[simp] theorem realModuleDim_prod [FinDim R M] [FinDim R N] : rdim R (M × N) = rdim R M + rdim R N :=
  realDim_add_of_exact Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective

@[simp] theorem realModuleDim_pi {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, FinDim R (M i)] :
    rdim R (∀ i, M i) = ∑ i, rdim R (M i) := (congrArg _ (moduleLength_pi M)).trans (ENNReal.toReal_sum fun _ _ => FinDim.ne_top)

theorem realModuleDim_inf_ker_add_map (f : M →ₗ[R] N) (A : Submodule R M) [FinDim R A] : rdim R ↥(A ⊓ f.ker) + rdim R (A.map f) = rdim R A := by
  rw [← realDim_ker_add_lrank (f ∘ₗ A.subtype), linearMapRealRank, realModuleDim_congr (A.equivSubtypeMap _), LinearMap.ker_comp, map_comap_subtype, LinearMap.range_comp, range_subtype]

theorem realModuleDim_sup_add_inf (A B : Submodule R M) [FinDim R A] [FinDim R B] : rdim R ↥(A ⊔ B) + rdim R ↥(A ⊓ B) = rdim R A + rdim R B := by
  have a := realModuleDim_inf_ker_add_map B.mkQ A
  have b := realModuleDim_inf_ker_add_map B.mkQ (A ⊔ B)
  rw [ker_mkQ] at a b
  rw [inf_of_le_right le_sup_right, Submodule.map_sup, mkQ_map_self, sup_bot_eq] at b; linarith

theorem exists_fg_near (A : Submodule R M) [FinDim R A] {ε : ℝ} (pos : 0 < ε) : ∃ B ≤ A, B.FG ∧ rdim R A - ε < rdim R B := by
  by_contra! h
  have p := realModuleDim_nonneg.trans (h ⊥ bot_le fg_bot)
  have : rdim R A ≤ _ := ENNReal.toReal_le_of_le_ofReal p (moduleLength_le_of_fg fun B l b =>
    have := FinDim.of_le (moduleLength_mono l); (moduleDim_eq_realDim R B).trans_le (ENNReal.ofReal_le_ofReal (h B l b)))
  linarith

@[simp] theorem linearMapRealRank_nonneg (f : M →ₗ[R] N) : 0 ≤ linearMapRealRank f := realModuleDim_nonneg
@[simp] theorem linearMapRealRank_zero : linearMapRealRank (0 : M →ₗ[R] N) = 0 := by rw [linearMapRealRank, LinearMap.range_zero]; simp
@[simp] theorem linearMapRealRank_neg (f : M →ₗ[R] N) : linearMapRealRank (-f) = linearMapRealRank f := by rw [linearMapRealRank, LinearMap.range_neg, linearMapRealRank]
theorem linearMapRealRank_of_injective {f : M →ₗ[R] N} (i : Injective f) : linearMapRealRank f = rdim R M := (realModuleDim_congr (.ofInjective f i)).symm
theorem linearMapRealRank_of_surjective {f : M →ₗ[R] N} (s : Surjective f) : linearMapRealRank f = rdim R N := by rw [linearMapRealRank, f.range_eq_top_of_surjective s, realModuleDim_top]
@[simp] theorem linearMapRealRank_id : linearMapRealRank (.id : M →ₗ[R] M) = rdim R M := linearMapRealRank_of_injective injective_id
theorem linearMapRealRank_le_src [FinDim R M] (f : M →ₗ[R] N) : linearMapRealRank f ≤ rdim R M := realDim_le_of_moduleDim_le (moduleLength_range_le f)
theorem linearMapRealRank_le_tgt [FinDim R N] (f : M →ₗ[R] N) : linearMapRealRank f ≤ rdim R N := realDim_le_of_moduleDim_le (moduleLength_submodule_le _)
theorem linearMapRealRank_add_coker [FinDim R N] (f : M →ₗ[R] N) : linearMapRealRank f + rdim R (N ⧸ f.range) = rdim R N := realModuleDim_add_quotient _
theorem linearMapRealRank_comp (g : M →ₗ[R] N) (f : L →ₗ[R] M) : linearMapRealRank (g ∘ₗ f) = rdim R (f.range.map g) := by rw [linearMapRealRank, LinearMap.range_comp]
theorem linearMapRealRank_comp_le_left (g : M →ₗ[R] N) (f : L →ₗ[R] M) [FinDim R g.range] : linearMapRealRank (g ∘ₗ f) ≤ linearMapRealRank g := realModuleDim_mono (f.range_comp_le_range g)

theorem linearMapRealRank_comp_le_right (g : M →ₗ[R] N) (f : L →ₗ[R] M) [FinDim R f.range] : linearMapRealRank (g ∘ₗ f) ≤ linearMapRealRank f :=
  (linearMapRealRank_comp g f).trans_le (realDim_le_of_moduleDim_le (moduleLength_map_le ..))

theorem linearMapRealRank_add_le (f g : M →ₗ[R] N) [FinDim R f.range] [FinDim R g.range] : linearMapRealRank (f + g) ≤ linearMapRealRank f + linearMapRealRank g :=
  (realModuleDim_mono (f.range_add_le g)).trans ((le_add_of_nonneg_right realModuleDim_nonneg).trans (realModuleDim_sup_add_inf ..).le)

theorem linearMapRealRank_frobenius [FinDim R L] (h : M →ₗ[R] N) (g : L →ₗ[R] M) (f : K →ₗ[R] L) : linearMapRealRank (h ∘ₗ g) + linearMapRealRank (g ∘ₗ f) ≤ linearMapRealRank g + linearMapRealRank (h ∘ₗ g ∘ₗ f) := by
  have := FinDim.of_le (moduleLength_mono (f.range_comp_le_range g))
  have := FinDim.of_le (moduleLength_mono (inf_le_left (a := g.range) (b := h.ker)))
  rw [linearMapRealRank_comp h, linearMapRealRank_comp h]; unfold linearMapRealRank
  linarith [realModuleDim_inf_ker_add_map h g.range, realModuleDim_inf_ker_add_map h (g ∘ₗ f).range, realModuleDim_mono (inf_le_inf_right h.ker (f.range_comp_le_range g))]

theorem linearMapRealRank_add_of_exact [FinDim R M] {f : L →ₗ[R] M} {g : M →ₗ[R] N} (e : Exact f g) : linearMapRealRank f + linearMapRealRank g = rdim R M := by
  rw [linearMapRealRank, ← e.linearMap_ker_eq, realDim_ker_add_lrank]

variable [Module.Projective R N]

theorem eq_bot_of_null {A : Submodule R N} (h : moduleLength R A = 0) : A = ⊥ := eq_bot_iff.2 fun x m => by
  obtain ⟨φ, e⟩ := exists_functional (R := R) x
  rw [← e, Neumann.eq_zero ((Neumann.nonneg (φ x)).antisymm' (by simpa [h] using norm_le_moduleDim (φ ∘ₗ A.subtype) ⟨x, m⟩))]; simp

@[simp] theorem linearMapRealRank_eq_zero_iff {f : M →ₗ[R] N} [FinDim R f.range] : linearMapRealRank f = 0 ↔ f = 0 :=
  ⟨fun h => LinearMap.range_eq_bot.1 (eq_bot_of_null (moduleDim_eq_zero_iff_realDim_nonpos.2 h.le)), fun h => h ▸ linearMapRealRank_zero⟩

theorem realDim_eq_zero_iff [Module.Finite R N] : rdim R N = 0 ↔ Subsingleton N :=
  ⟨fun h => subsingleton_of_forall_eq 0 (DFunLike.congr_fun (linearMapRealRank_eq_zero_iff.1 (linearMapRealRank_id.trans h))), fun _ => realDim_of_subsingleton⟩

theorem realDim_pos [Module.Finite R N] [Nontrivial N] : 0 < rdim R N := realModuleDim_nonneg.lt_of_ne' (realDim_eq_zero_iff.not.2 (not_subsingleton N))

theorem injective_iff_linearMapRealRank [Module.Finite R N] {f : N →ₗ[R] M} : Injective f ↔ rdim R N ≤ linearMapRealRank f :=
  ⟨fun i => (linearMapRealRank_of_injective i).ge, fun h => LinearMap.ker_eq_bot.1 (eq_bot_of_null (moduleDim_eq_zero_iff_realDim_nonpos.2 (by linarith [realDim_ker_add_lrank f])))⟩

theorem eq_of_le_of_realDim_le {A B : Submodule R N} [Module.Finite R A] [FinDim R B] (l : A ≤ B) (h : rdim R B ≤ rdim R A) : A = B := by
  have := realModuleDim_inf_ker_add_map A.mkQ B
  rw [ker_mkQ, inf_of_le_right l] at this
  exact l.antisymm ((LinearMap.le_ker_iff_map.2 (eq_bot_of_null (moduleDim_eq_zero_iff_realDim_nonpos.2 (by linarith)))).trans A.ker_mkQ.le)

theorem surjective_iff_linearMapRealRank [Module.Finite R M] [Module.Finite R N] {f : M →ₗ[R] N} : Surjective f ↔ rdim R N ≤ linearMapRealRank f :=
  ⟨fun s => (linearMapRealRank_of_surjective s).ge, fun h => LinearMap.range_eq_top.1 (eq_of_le_of_realDim_le le_top (realModuleDim_top.trans_le h))⟩

theorem exact_iff_linearMapRealRank [Module.Finite R L] [Module.Finite R N] {f : L →ₗ[R] N} {g : N →ₗ[R] M} : Exact f g ↔ g ∘ₗ f = 0 ∧ linearMapRealRank f + linearMapRealRank g = rdim R N :=
  ⟨fun e => ⟨e.linearMap_comp_eq_zero, linearMapRealRank_add_of_exact e⟩, fun h => LinearMap.exact_iff.2
    (eq_of_le_of_realDim_le (LinearMap.range_le_ker_iff.2 h.1) (add_right_cancel ((realDim_ker_add_lrank g).trans h.2.symm)).le).symm⟩

end GaussianCohomology
