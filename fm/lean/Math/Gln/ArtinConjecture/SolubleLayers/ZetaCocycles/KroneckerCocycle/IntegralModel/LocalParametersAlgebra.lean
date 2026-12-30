import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
noncomputable section
open Filter Topology Asymptotics
namespace ArtinSoluble.Z.K.Model.Params
variable {O J : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Fintype J]

section
variable {A : Type} [CommRing A] [Algebra O A] [Algebra.Smooth O A] (ε : A →ₐ[O] O)

omit [ValuationRing O] in
theorem mem_sq {a : A} (ha : ε a = 0) {s : O} (hs : s ≠ 0) (h : s • a ∈ RingHom.ker ε ^ 2) : a ∈ RingHom.ker ε ^ 2 := by
  set I := RingHom.ker ε
  let l : A →ₗ[O] I := ⟨⟨fun a => ⟨a - algebraMap _ _ (ε a), by simp [I]⟩, fun a b => Subtype.ext (by simp; ring)⟩,
    fun r a => Subtype.ext (by simp [Algebra.smul_def, mul_sub])⟩
  let d : Derivation O A I.Cotangent := .mk' (I.toCotangent.restrictScalars O ∘ₗ l) fun a b => by
    show I.toCotangent (l _) = I.toCotangent (a • l b + b • l a)
    rw [I.toCotangent_eq, sq]
    convert neg_mem (Ideal.mul_mem_mul (l a).2 (l b).2) using 1
    simp [l]; ring
  have key : ∀ δ : Derivation O A A, δ a ∈ I := fun δ => by
    have : ε (δ (s • a)) = 0 := by
      rw [sq] at h
      refine Submodule.mul_induction_on h (fun x (hx : ε x = 0) y (hy : ε y = 0) => ?_) fun x y hx hy => ?_ <;> simp [hx, hy]
    simpa [hs, I] using this
  obtain ⟨σ, hσ⟩ := Module.projective_def.1 (inferInstance : Module.Projective A Ω[A⁄O])
  have : d a = 0 := by
    rw [← d.liftKaehlerDifferential_comp_D, ← hσ (KaehlerDifferential.D O A a), Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finset.sum_eq_zero fun ω _ => (map_smul _ _ _).trans ?_
    exact Ideal.Cotangent.smul_eq_zero_of_mem (key ((Finsupp.lapply ω ∘ₗ σ).compDer (KaehlerDifferential.D O A))) _
  simpa [l, ha] using (I.toCotangent_eq_zero (l a)).1 this

theorem exists_gens {K V : Type} [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] (b : Module.Basis J K V) (D : A →ₗ[O] V) (mul : ∀ a b, ε b = 0 → D (a * b) = ε a • D b)
    (inj : ∀ a, ε a = 0 → D a = 0 → ∃ s : O, s ≠ 0 ∧ s • a ∈ RingHom.ker ε ^ 2)
    (surj : ∀ v, ∃ s : O, s ≠ 0 ∧ ∃ a, ε a = 0 ∧ D a = s • v) :
    ∃ (t : J → A) (u : A), (∀ i, ε (t i) = 0) ∧ LinearIndependent K (fun i => D (t i)) ∧ ε u = 1 ∧
      ∀ a, ε a = 0 → ∃ g : J → A, ∑ i, g i * t i = u * a := by
  set I := RingHom.ker ε
  have fg : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective ε fun r => ⟨_, ε.commutes r⟩
  let N := (I.restrictScalars O).map D
  have : Module.Finite O N := by
    obtain ⟨r, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
    have m : ∀ i, f i ∈ I := fun i => hf.le (Submodule.subset_span ⟨i, rfl⟩)
    refine Module.Finite.iff_fg.2 (Submodule.fg_iff_exists_fin_generating_family.2 ⟨r, D ∘ f,
      le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨f i, m i, rfl⟩)) ?_⟩)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hf.ge ha)
    exact (Submodule.mem_span_range_iff_exists_fun O).2 ⟨ε ∘ g, by simp [mul _ _ (m _)]⟩
  have : Module.IsTorsionFree O V := .trans_faithfulSMul O K V
  have : Module.Flat O N := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free O N := Module.free_of_flat_of_isLocalRing
  have li : ∀ {ι : Type} (e : Module.Basis ι O N), LinearIndependent K fun i => (e i).1 := fun e =>
    (LinearIndependent.iff_fractionRing O K).1 (e.linearIndependent.map' _ N.ker_subtype)
  obtain ⟨e⟩ : Nonempty (Module.Basis J O N) := by
    have e := Module.Free.chooseBasis O N
    refine ⟨e.reindex ((Module.Basis.mk (li e) fun v _ => ?_).indexEquiv b)⟩
    obtain ⟨s, n, m : _ ∈ N⟩ := surj v
    obtain ⟨c, hc⟩ := e.mem_submodule_iff'.1 m
    rw [← Submodule.smul_mem_iff _ (show algebraMap O K s ≠ 0 by simpa), algebraMap_smul, hc]
    exact sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht⟩ : ∃ t : J → A, (∀ i, ε (t i) = 0) ∧ ∀ i, D (t i) = e i :=
    ⟨_, forall_and.1 fun i => (e i).2.choose_spec⟩
  obtain ⟨u, u1, hu⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := Ideal.span (Set.range t)) fg le_rfl
    fun a (ha : ε a = 0) => by
      obtain ⟨c, hc⟩ := e.mem_submodule_iff'.1 ⟨a, ha, rfl⟩
      have z : ε (a - ∑ i, c i • t i) = 0 := by simp [ha, t0]
      obtain ⟨s, n, m⟩ := inj _ z (by simp [hc, ht])
      exact Submodule.mem_sup.2 ⟨∑ i, c i • t i, sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
        _, (sq I).le (mem_sq ε z n m), add_sub_cancel _ _⟩
  exact ⟨t, u, t0, by simpa only [ht] using li e, by simpa [I, sub_eq_zero] using u1,
    fun a ha => Ideal.mem_span_range_iff_exists_fun.1 (hu ⟨a, ha, rfl⟩)⟩
end

variable {L : Submodule ℤ (J → ℂ)} {U : Set (J → ℂ)} {G : (J → ℂ) → ℂ}

theorem isBigO_sq {x} (h : AnalyticAt ℂ G x) (h0 : G x = 0) (h1 : fderiv ℂ G x = 0) : G =O[𝓝 x] fun z => ‖z - x‖ ^ 2 := by
  obtain ⟨q, h⟩ := h
  rw [h.fderiv_eq, LinearIsometryEquiv.map_eq_zero_iff] at h1
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, h.coeff_zero, h0, h1, Function.comp_def] using
    (h.isBigO_sub_partialSum_pow 2).comp_tendsto (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 x)))

theorem exists_params_ring [Algebra O ℂ] [IsFractionRing O ℂ] (aff : IsAff L U) {A : Type} [CommRing A] [Algebra O A] [Algebra.Smooth O A]
    (j : A →ₐ[O] U → ℂ) (inj : Function.Injective j) (le : ∀ a, j a ∈ regRing L U)
    (sc : ∀ g ∈ regRing L U, ∃ s : O, s ≠ 0 ∧ ∃ a, j a = s • g) (x : U) (ε : A →ₐ[O] O) (hε : ∀ a, j a x = algebraMap O ℂ (ε a))
    (f : A → (J → ℂ) → ℂ) (hf : ∀ a (z : U), f a z = j a z) (reg : ∀ a, IsReg L U (f a)) :
    ∃ (t : J → A) (u : A), (∀ i, ε (t i) = 0) ∧ LinearIndependent ℂ (fun i => fderiv ℂ (f (t i)) x) ∧ ε u = 1 ∧
      ∀ a, ε a = 0 → ∃ g : J → A, ∑ i, g i * t i = u * a := by
  have o : ∀ᶠ z in 𝓝 x.1, z ∈ U := by
    obtain ⟨_, -, θ, h, rfl⟩ := aff
    exact (h.1 _).continuousAt.eventually_ne x.2
  have an : ∀ a, AnalyticAt ℂ (f a) x := fun a => by
    obtain ⟨_, -, θ, h, θ', h', e⟩ := reg a
    exact ((h'.1 _).div (h.1 _) (e _ x.2).1).congr (o.mono fun z m => (e z m).2.symm)
  have d := fun a => (an a).differentiableAt.hasFDerivAt
  have eq : ∀ {a G v}, HasFDerivAt G v x.1 → (∀ z : U, j a z = G z) → fderiv ℂ (f a) x = v := fun h e =>
    (h.congr_of_eventuallyEq (o.mono fun z m => (hf _ ⟨z, m⟩).trans (e _))).fderiv
  have zero : ∀ {a}, j a x = 0 → ε a = 0 := by simp [hε]
  classical
  refine exists_gens ε ((Pi.basisFun ℂ J).dualBasis.map LinearMap.toContinuousLinearMap)
    ⟨⟨fun a => fderiv ℂ (f a) x, fun a b => eq ((d a).add (d b)) fun z => by simp [hf]⟩,
      fun r a => (eq ((d a).const_smul (algebraMap O ℂ r)) fun z => by simp [hf, Algebra.smul_def]).trans (algebraMap_smul _ _ _)⟩
    (fun a b z => (eq ((d a).mul (d b)) fun z => by simp [hf]).trans (by simp [hf, hε, z])) (fun a h0 h1 => ?_) fun v => ?_
  · have m := aff.mem_pow x 2 ⟨_, le a⟩ (fun z => (hf a z).symm) (isBigO_sq (an a) (by simp [hf, hε, h0]) h1)
    rw [sq] at m ⊢
    suffices ∃ s : O, s ≠ 0 ∧ ∃ b ∈ RingHom.ker ε * RingHom.ker ε, j b = s • (⟨_, le a⟩ : regRing L U).1 from
      this.imp fun s ⟨n, b, m, e⟩ => ⟨n, inj (e.trans (map_smul j s a).symm) ▸ m⟩
    refine Submodule.mul_induction_on m (fun g (hg : g.1 x = 0) g' (hg' : g'.1 x = 0) => ?_) ?_
    · obtain ⟨s, n, b, e⟩ := sc _ g.2
      obtain ⟨s', n', b', e'⟩ := sc _ g'.2
      exact ⟨_, mul_ne_zero n n', b * b', Ideal.mul_mem_mul (zero (by simp [e, hg])) (zero (by simp [e', hg'])),
        by rw [map_mul, e, e', smul_mul_smul_comm]; rfl⟩
    · rintro g g' ⟨s, n, b, m, e⟩ ⟨s', n', b', m', e'⟩
      exact ⟨_, mul_ne_zero n n', _, add_mem (Submodule.smul_of_tower_mem _ s' m) (Submodule.smul_of_tower_mem _ s m'),
        by simp [e, e', smul_smul, mul_comm]⟩
  · obtain ⟨G, r, h⟩ := aff.jets {x.1} (by simp) (by simp) (fun _ z => v (z - x))
      (fun _ _ => (v.analyticAt _).comp (analyticAt_id.sub analyticAt_const)) 2
    replace h := h x (by simp)
    obtain ⟨s, n, a, e⟩ := sc _ (Algebra.subset_adjoin ⟨G, r, rfl⟩)
    have h0 : G x = 0 := by simpa using h.eq_zero_of_norm_pow two_ne_zero
    have h1 : HasFDerivAt G v x := .of_isLittleO (by
      simpa only [h0, sub_zero, Pi.sub_def] using h.trans_isLittleO (isLittleO_pow_sub_sub x.1 one_lt_two))
    exact ⟨s, n, a, zero (by simp [e, h0]), (eq (h1.const_smul (algebraMap O ℂ s)) fun z => by simp [e, Algebra.smul_def]).trans (algebraMap_smul _ _ _)⟩

end ArtinSoluble.Z.K.Model.Params
