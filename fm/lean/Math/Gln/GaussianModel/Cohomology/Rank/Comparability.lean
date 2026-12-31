import Gln.GaussianModel.Cohomology.Rank.RealDimension
import Mathlib.Algebra.Module.Injective

namespace GaussianCohomology
open RamanujanBound Function Submodule Filter Topology
variable {R L M N : Type} [Ring R] [Norm R] [Neumann R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace Neumann

theorem exists_near_unit (I : Submodule R R) {ε : ℝ} (pos : 0 < ε) : ∃ a : I, ∀ x ∈ I, ‖x - x * a‖ ≤ ε := by
  obtain ⟨B, l, b, h⟩ := exists_fg_near I pos
  obtain ⟨p, m, e⟩ := exists_retraction_of_fg b
  refine ⟨⟨p 1, l (m 1)⟩, fun x k => ?_⟩
  have u : ‖x - p x‖ ≤ _ := norm_le_realDim (I.map (.id - p)).subtype ⟨_, x, k, rfl⟩
  have v := realModuleDim_mono (show B ≤ I ⊓ (LinearMap.id - p).ker from le_inf l fun x k => by simp [e x k])
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]; linarith [realModuleDim_inf_ker_add_map (.id - p) I]

theorem baer (I : Submodule R R) (f : I →ₗ[R] R) : ∃ y, ‖y‖ ≤ rdim R I ∧ ∀ x : I, x.1 * y = f x := by
  have le (x : I) : ‖f x‖ ≤ ‖x.1‖ := by
    obtain ⟨y, h⟩ := regular x.1
    rw [← congrArg f (show (x.1 * y) • x = x from Subtype.ext h), map_smul, mul_smul]; exact mul_le_left ..
  choose a h using fun n : ℕ => exists_near_unit I (show (0 : ℝ) < 2⁻¹ ^ n by positivity)
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → I, e 0 = a 0 ∧ ∀ n, e (n + 1) = e n + (a (n + 1) - (a (n + 1)).1 • e n) :=
    ⟨fun n => Nat.rec (a 0) (fun n e => e + (a (n + 1) - (a (n + 1)).1 • e)) n, rfl, fun _ => rfl⟩
  have k (n) (x : I) : ‖f x - x.1 * f (e n)‖ ≤ 2⁻¹ ^ n := by
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    refine (le _).trans (le_trans ?_ (h n x x.2))
    rcases n with _ | n
    · simp [e0]
    · convert mul_le_left (x.1 - x.1 * a (n + 1)) (1 - e n) using 2; simp [e1]; noncomm_ring
  obtain ⟨y, t⟩ := complete (fun n => f (e n)) fun n => by simpa [e1] using k n (a (n + 1))
  refine ⟨y, ge_of_tendsto' (by simpa using t.const_add (rdim R I)) fun n => ?_, fun x => (sub_eq_zero.1 (eq_zero ((nonneg _).antisymm' ?_))).symm⟩
  · have := sub_le (f (e n)) (f (e n) - y)
    rw [sub_sub_cancel] at this; linarith [norm_le_realDim f (e n)]
  · exact (ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) two_inv_lt_one).add t) fun n =>
      (triangle ..).trans (add_le_add (k n x) (mul_sub x.1 _ _ ▸ mul_le_right ..))).trans (add_zero 0).le

end Neumann

theorem exists_extend_of_ker [Module.Finite R N] [Module.Projective R N] (i : L →ₗ[R] M) (f : L →ₗ[R] N) (h : i.ker ≤ f.ker) : ∃ g : M →ₗ[R] N, g ∘ₗ i = f := by
  have b : Module.Baer R R := fun I f => let ⟨y, _, e⟩ := Neumann.baer I f; ⟨.toSpanSingleton R R y, fun x m => e ⟨x, m⟩⟩
  obtain ⟨n, p, s, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  choose g w using fun j : Fin n => b.extension_property (i.ker.liftQ i le_rfl) (LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ le_rfl))
    (LinearMap.proj (φ := fun _ => R) j ∘ₗ s ∘ₗ i.ker.liftQ f h)
  exact ⟨p ∘ₗ .pi g, LinearMap.ext fun x => (congrArg p (funext fun j => congr($(w j) (i.ker.mkQ x)))).trans congr($e (f x))⟩

theorem le_ker_of_null [Module.Projective R N] (f : M →ₗ[R] N) {A : Submodule R M} (h : moduleLength R A = 0) : A ≤ f.ker :=
  LinearMap.le_ker_iff_map.2 (eq_bot_of_null (nonpos_iff_eq_zero.1 ((moduleLength_map_le f A).trans h.le)))

theorem exists_extend [Module.Finite R N] [Module.Projective R N] (i : L →ₗ[R] M) (h : moduleLength R i.ker = 0) (f : L →ₗ[R] N) : ∃ g : M →ₗ[R] N, g ∘ₗ i = f :=
  exists_extend_of_ker i f (le_ker_of_null f h)

theorem null_iff_functionals : moduleLength R M = 0 ↔ ∀ (φ : M →ₗ[R] R) x, φ x = 0 := by
  refine ⟨fun h φ x => le_ker_of_null φ (moduleLength_top.trans h) mem_top, fun h => ?_⟩
  have (x : M) : moduleLength R (LinearMap.toSpanSingleton R M x).range = 0 := by
    obtain ⟨y, l, e⟩ := Neumann.baer _ (LinearMap.toSpanSingleton R M x).ker.subtype
    obtain ⟨φ, w⟩ := exists_extend_of_ker (.toSpanSingleton R M x) (.toSpanSingleton R R (y - 1)) fun r m =>
      (mul_sub_one r y).trans (sub_eq_zero.2 (e ⟨r, m⟩))
    obtain rfl : y = 1 := by simpa [h φ, sub_eq_zero] using congr($w 1).symm
    exact moduleDim_eq_zero_iff_realDim_nonpos.2 (show linearMapRealRank _ ≤ 0 by linarith [realDim_ker_add_lrank (LinearMap.toSpanSingleton R M x), realDim_self (R := R), Neumann.one (R := R)])
  simpa [this] using (moduleLength_iSup_le fun x => (LinearMap.toSpanSingleton R M x).range).trans' (moduleLength_mono (A := ⊤) fun x _ => mem_iSup_of_mem x ⟨1, one_smul R x⟩)

theorem exists_free_vector {A : Submodule R M} (h : moduleLength R (M ⧸ A) ≠ 0) :
    ∃ (u : M) (e : R), e ≠ 0 ∧ (∀ r, r • u ∈ A → r * e = 0) ∧ ∀ r, r * e = 0 → r • u = 0 := by
  simp only [ne_eq, null_iff_functionals, not_forall] at h
  obtain ⟨φ, u, n⟩ := h
  obtain ⟨u, rfl⟩ := A.mkQ_surjective u
  obtain ⟨y, e⟩ := Neumann.regular (φ (A.mkQ u))
  refine ⟨(φ (A.mkQ u) * y) • u, _, n, fun r m => ?_, fun r z => by rw [smul_smul, ← mul_assoc, z]; simp⟩
  simpa only [map_smul, smul_eq_mul, e, map_zero] using congrArg φ (LinearMap.mem_ker.1 (A.ker_mkQ.ge m))

theorem exists_graph (R M N : Type) [Ring R] [Norm R] [Neumann R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    ∃ G : Submodule R (M × N), (∀ p ∈ G, p.1 = 0 ↔ p.2 = 0) ∧ (moduleLength R (M ⧸ G.map (.fst R M N)) = 0 ∨ moduleLength R (N ⧸ G.map (.snd R M N)) = 0) := by
  obtain ⟨G, -, g, max⟩ : ∃ G, ⊥ ≤ G ∧ Maximal (· ∈ {G : Submodule R (M × N) | ∀ p ∈ G, p.1 = 0 ↔ p.2 = 0}) G := by
    refine zorn_le_nonempty₀ _ (fun c h k y m => ⟨sSup c, fun p q => ?_, fun _ => le_sSup⟩) ⊥ (by rintro _ rfl; exact iff_of_true rfl rfl)
    obtain ⟨_, a, b⟩ := (mem_sSup_of_directed ⟨y, m⟩ k.directedOn).1 q
    exact h a p b
  refine ⟨G, g, ?_⟩
  by_contra! n
  obtain ⟨u, e, a, u₁, u₂⟩ := exists_free_vector n.1
  obtain ⟨v, f, b, v₁, v₂⟩ := exists_free_vector n.2
  obtain ⟨θ, c⟩ := Neumann.prime a b
  obtain ⟨w, r⟩ := Neumann.regular (e * θ * f)
  have same (t : R) : t * (e * θ * f * w) * e = 0 ↔ t * (e * θ) * f = 0 :=
    ⟨fun h => by linear_combination (norm := noncomm_ring) h * θ * f - t * r, fun h => by linear_combination (norm := noncomm_ring) h * w * e⟩
  suffices G ⊔ (R ∙ ((e * θ * f * w) • u, (e * θ) • v)) ≤ G by
    have := mem_map_of_mem (f := LinearMap.snd R M N) (this (mem_sup_right (mem_span_singleton_self _)))
    exact c (v₁ (e * θ) this)
  refine max (fun p m => ?_) le_sup_left
  obtain ⟨p, k, _, s, rfl⟩ := mem_sup.1 m
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 s
  simp only [Prod.smul_mk, smul_smul, Prod.fst_add, Prod.snd_add]
  by_cases z : t * (e * θ) * f = 0
  · rw [u₂ _ ((same t).2 z), v₂ _ z]; simpa using g p k
  · refine iff_of_false (fun h => z ((same t).1 (u₁ _ ?_))) fun h => z (v₁ _ ?_) <;> rw [← neg_eq_of_add_eq_zero_right h] <;> exact neg_mem (mem_map.2 ⟨p, k, rfl⟩)

section
variable [Module.Finite R N] [Module.Projective R N]

theorem exists_null_ker [FinDim R M] (h : rdim R M ≤ rdim R N) : ∃ f : M →ₗ[R] N, moduleLength R f.ker = 0 := by
  obtain ⟨G, g, o⟩ := exists_graph R M N
  have a : Injective (.fst R M N ∘ₗ G.subtype) := (injective_iff_map_eq_zero _).2 fun p z => Subtype.ext (Prod.ext z ((g p p.2).1 z))
  have b : Injective (.snd R M N ∘ₗ G.subtype) := (injective_iff_map_eq_zero _).2 fun p z => Subtype.ext (Prod.ext ((g p p.2).2 z) z)
  obtain ⟨f, e⟩ := exists_extend_of_ker _ (.snd R M N ∘ₗ G.subtype) ((LinearMap.ker_eq_bot.2 a).trans_le bot_le)
  have l := e ▸ linearMapRealRank_comp_le_left f (.fst R M N ∘ₗ G.subtype)
  replace a := linearMapRealRank_of_injective a; replace b := linearMapRealRank_of_injective b
  rw [linearMapRealRank_comp, range_subtype] at a b l
  refine ⟨f, moduleDim_eq_zero_iff_realDim_nonpos.2 ?_⟩
  rcases o with o | o <;> linarith [realDim_eq_zero_of_moduleDim_eq_zero o, realDim_ker_add_lrank f, realModuleDim_add_quotient (G.map (.fst R M N)), realModuleDim_add_quotient (G.map (.snd R M N))]

theorem linearMapRealRank_of_null_ker {N : Type} [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (h : moduleLength R f.ker = 0) : linearMapRealRank f = rdim R M := by
  rw [rdim, moduleLength_eq_ker_add_range f, h, zero_add]; rfl

theorem exists_closure (A : Submodule R N) : ∃ B : Submodule R N, A ≤ B ∧ Module.Finite R B ∧ rdim R B = rdim R A := by
  obtain ⟨f, h⟩ := exists_null_ker (realDim_le_of_surjective _ A.mkQ_surjective)
  have := realDim_ker_add_lrank (f ∘ₗ A.mkQ)
  rw [linearMapRealRank, LinearMap.range_comp_of_range_eq_top f A.range_mkQ, ← linearMapRealRank, linearMapRealRank_of_null_ker h] at this
  exact ⟨(f ∘ₗ A.mkQ).ker, le_comap_mkQ A f.ker, inferInstance, by linarith [realModuleDim_add_quotient A]⟩

variable [Module.Finite R M] [Module.Projective R M]

theorem exists_injective_of_realDim_le (h : rdim R M ≤ rdim R N) : ∃ f : M →ₗ[R] N, Injective f :=
  (exists_null_ker h).imp fun _ k => LinearMap.ker_eq_bot.1 (eq_bot_of_null k)

theorem nonempty_equiv_of_realDim_eq (h : rdim R M = rdim R N) : Nonempty (M ≃ₗ[R] N) :=
  let ⟨f, i⟩ := exists_injective_of_realDim_le h.le; ⟨.ofBijective f ⟨i, surjective_iff_linearMapRealRank.2 ((linearMapRealRank_of_injective i).trans h).ge⟩⟩
end

variable (R M) in
theorem exists_coordinates [FinDim R M] : ∃ (n : ℕ) (f : M →ₗ[R] Fin n → R), moduleLength R f.ker = 0 :=
  (exists_nat_ge (rdim R M)).imp fun _ h => exists_null_ker (by simpa)

theorem exists_subspace {c : ENNReal} (h : c < moduleLength R M) : ∃ A : Submodule R M, Module.Finite R A ∧ Module.Projective R A ∧ c < moduleLength R A := by
  obtain ⟨A, a, l⟩ : ∃ A : Submodule R M, A.FG ∧ c < moduleLength R A := lt_biSup_iff.1 (h.trans_le (elength_le_iSup_fg (.of R M)))
  have := Module.Finite.iff_fg.2 a
  obtain ⟨n, f, z⟩ := exists_coordinates R A
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  have E := LinearEquiv.ofInjective (A.subtype ∘ₗ s) (A.injective_subtype.comp (LinearMap.injective_of_comp_eq_id _ _ e))
  exact ⟨_, .equiv E, .of_equiv E, by rwa [moduleLength_eq_ker_add_range f, z, zero_add, moduleLength_congr E] at l⟩

end GaussianCohomology
