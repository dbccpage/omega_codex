import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Blocks
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] {σ : Representation k G V} {U U' : Subgroup G} {χ ψ : G → kˣ} {v : V} {u : G}

theorem eig_apply (h : v ∈ eig σ U χ) (m : u ∈ U) : σ u v = (χ u : k)⁻¹ • v := (eq_inv_smul_iff₀ (Units.ne_zero _)).2 (h u m)
theorem eig_stable (m : u ∈ U) : eig σ U χ ≤ (eig σ U χ).comap (σ u) := fun v h => by
  rw [Submodule.mem_comap, eig_apply h m]; exact Submodule.smul_mem _ _ h
theorem eig_anti (le : U' ≤ U) : eig σ U χ ≤ eig σ U' χ := fun _ h u m => h u (le m)
theorem mem_aug (m : u ∈ U) (v : V) : (χ u : k) • σ u v - v ∈ aug σ U χ := Submodule.subset_span ⟨u, m, v, rfl⟩

theorem mem_of_eig {A : Submodule k V} (h : v ∈ eig σ U χ) (m : u ∈ U) (n : ψ u ≠ χ u) (a : (ψ u : k) • σ u v - v ∈ A) : v ∈ A := by
  refine (A.smul_mem_iff (s := (ψ u : k) * (χ u : k)⁻¹ - 1) fun e => n (Units.ext ((mul_inv_eq_one₀ (Units.ne_zero _)).1 (sub_eq_zero.1 e)))).1 ?_
  rwa [sub_smul, one_smul, mul_smul, ← eig_apply h m]

variable (σ U χ) in
def other : Submodule k V := ⨆ ψ : {ψ : G → kˣ // ∃ u ∈ U, ψ u ≠ χ u}, eig σ U ψ

theorem disjoint_other : Disjoint (eig σ U χ) (other σ U χ) := by
  classical
  refine Submodule.disjoint_def.2 fun v h o => ?_
  obtain ⟨s, m⟩ := Submodule.mem_iSup_iff_exists_finset.1 o
  induction s using Finset.induction with
  | empty => simpa using m
  | insert ψ s _ ih =>
    rw [Finset.iSup_insert] at m
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨u, hu, n⟩ := ψ.2
    refine ih (mem_of_eig h hu n ?_)
    rw [map_add, smul_add, ha u hu, add_sub_add_left_eq_sub]
    refine sub_mem (Submodule.smul_mem _ _ ((?_ : _ ≤ Submodule.comap (σ u) (⨆ i ∈ s, eig σ U i.1)) hb)) hb
    exact iSup₂_le fun i hi x hx => Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (eig_stable hu hx))

theorem isCompl_top [CharZero k] (h : ∀ v, ∃ U : Subgroup G, U.FiniteIndex ∧ v ∈ ⨆ ψ, eig σ U ψ) : IsCompl (eig σ ⊤ 1) (aug σ ⊤ 1) := by
  constructor
  · refine Submodule.disjoint_def.2 fun w e a => ?_
    have : ∃ U : Subgroup G, U.FiniteIndex ∧ ∀ U' ≤ U, U'.Normal → ∀ [Fintype (G ⧸ U')], ∑ q : G ⧸ U', σ q.out w ∈ other σ U' 1 := by
      clear e
      induction a using Submodule.span_induction with
      | zero => exact ⟨⊤, inferInstance, by simp⟩
      | smul t x _ ih => exact ih.imp fun U h => ⟨h.1, fun U' l n _ => by
          simpa [Finset.smul_sum] using Submodule.smul_mem _ t (h.2 U' l n)⟩
      | add x y _ _ a b =>
        obtain ⟨⟨U, _, a⟩, U₁, _, b⟩ := And.intro a b
        exact ⟨U ⊓ U₁, inferInstance, fun U' l n _ => by
          simpa [Finset.sum_add_distrib] using add_mem (a U' (l.trans inf_le_left) n) (b U' (l.trans inf_le_right) n)⟩
      | mem x m =>
        obtain ⟨g, -, v, rfl⟩ := m
        refine (h v).imp fun U h => ⟨h.1, fun U' l n _ => ?_⟩
        have key (a : G) : σ (a : G ⧸ U').out v - σ a v ∈ other σ U' 1 := by
          obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U' a
          rw [e]
          refine (iSup_le fun ψ x m => ?_ : _ ≤ (other σ U' 1).comap (σ (a * u) - σ a)) h.2
          replace m := eig_anti l m
          rw [Submodule.mem_comap, LinearMap.sub_apply, map_mul, Module.End.mul_apply, eig_apply m u.2, map_smul]
          by_cases z : ψ u = 1
          · simp [z]
          have : σ a x ∈ other σ U' 1 := Submodule.mem_iSup_of_mem ⟨fun b => ψ (a⁻¹ * b * a), _, n.conj_mem _ u.2 a, by simpa [mul_assoc]⟩
            fun b hb => by simpa using congrArg (σ a) (m _ (n.conj_mem' b hb a))
          exact sub_mem (Submodule.smul_mem _ _ this) this
        have := neg_mem (sum_mem (t := .univ) fun (q : G ⧸ U') _ => key (q.out * g))
        have e := Equiv.sum_comp (.mulRight (g : G ⧸ U')) fun q => σ q.out v
        simp only [Equiv.coe_mulRight] at e
        rw [Finset.sum_sub_distrib, neg_sub] at this
        simpa [e] using this
    obtain ⟨U, _, m⟩ := this
    let _ := Fintype.ofFinite (G ⧸ U.normalCore)
    replace m := m _ U.normalCore_le inferInstance
    simp only [eig_apply e trivial, Finset.sum_const, Pi.one_apply, ← Nat.cast_smul_eq_nsmul k] at m
    rw [Submodule.smul_mem_iff _ (by simp), Submodule.smul_mem_iff _ (by simp)] at m
    exact Submodule.disjoint_def.1 disjoint_other w (eig_anti le_top e) m
  · refine codisjoint_iff_le_sup.2 fun v _ => ?_
    obtain ⟨U, _, m⟩ := h v
    refine (iSup_le fun ψ x m => ?_ : _ ≤ eig σ ⊤ 1 ⊔ aug σ ⊤ 1) m
    by_cases! n : ∃ u ∈ U, 1 ≠ ψ u
    · obtain ⟨u, hu, n⟩ := n
      exact Submodule.mem_sup_right (mem_of_eig (ψ := 1) m hu n (mem_aug (Subgroup.mem_top u) x))
    let _ := Fintype.ofFinite (G ⧸ U)
    have key (a : G) : σ (a : G ⧸ U).out x = σ a x := by
      obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U a
      simp [e, eig_apply m u.2, ← n u u.2]
    have a : ∑ q : G ⧸ U, σ q.out x ∈ eig σ ⊤ 1 := fun g _ => by
      rw [Pi.one_apply, Units.val_one, one_smul, map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (QuotientGroup.mk_surjective.forall.2 fun a => ?_)
      simp [key]
    have := Submodule.sub_mem_sup a (sum_mem (t := .univ) fun (q : G ⧸ U) _ => mem_aug (σ := σ) (U := ⊤) (χ := 1) (u := q.out) trivial x)
    exact (Submodule.smul_mem_iff _ (s := (Fintype.card (G ⧸ U) : k)) (by simp)).1 (by simpa [Nat.cast_smul_eq_nsmul] using this)

theorem isCompl_eig [CharZero k] (h : ∀ v, v ∈ Submodule.span k {v | ∃ (U : Subgroup G) (ψ : _), U.FiniteIndex ∧ v ∈ eig σ U ψ}) (hχ : IsChar U χ) :
    IsCompl (eig σ U χ) (aug σ U χ) := by
  let τ : Representation k U V := ⟨⟨fun u => (χ u : k) • σ u, by simp [hχ.map_one]⟩, fun a b => by simp [hχ a a.2 b b.2, smul_smul, mul_comm]⟩
  convert isCompl_top (σ := τ) fun v => ?_ using 1
  · ext; simp [eig, τ]
  · simp [aug, τ]
  induction h v using Submodule.span_induction with
  | zero => exact ⟨⊤, inferInstance, zero_mem _⟩
  | smul t x _ ih => exact ih.imp fun U h => ⟨h.1, Submodule.smul_mem _ t h.2⟩
  | add x y _ _ a b =>
    obtain ⟨⟨U, _, a⟩, U₁, _, b⟩ := And.intro a b
    exact ⟨U ⊓ U₁, inferInstance, add_mem (iSup_mono (fun _ => eig_anti inf_le_left) a) (iSup_mono (fun _ => eig_anti inf_le_right) b)⟩
  | mem x m =>
    obtain ⟨U', ψ, _, m⟩ := m
    exact ⟨U'.subgroupOf U, inferInstance, Submodule.mem_iSup_of_mem (fun u : U => ψ u / χ u) fun u h => by simpa [τ, smul_smul] using m u h⟩

section
variable {C W X M : Type} [NormedField C] [Module C V] [AddCommGroup M] [Module C M] [TopologicalSpace X] {e e' : X → V}

variable (C) in
def Weak (e : X → V) : Prop := ∀ l : V →ₗ[C] C, Continuous fun x => l (e x)

theorem Weak.const (v : V) : Weak C fun _ : X => v := fun _ => continuous_const
theorem Weak.add (a : Weak C e) (b : Weak C e') : Weak C fun x => e x + e' x := fun l => by simpa using (a l).fun_add (b l)
theorem Weak.smul {f : X → C} (a : Weak C e) (h : Continuous f) : Weak C fun x => f x • e x := fun l => by simpa using h.fun_mul (a l)
theorem Weak.map (a : Weak C e) (f : V →ₗ[C] M) : Weak C fun x => f (e x) := fun l => a (l ∘ₗ f)
theorem Weak.comp {Y : Type} [TopologicalSpace Y] {f : Y → X} (a : Weak C e) (h : Continuous f) : Weak C fun y => e (f y) := fun l => (a l).comp h
theorem Weak.closure (a : Weak C e) (b : Weak C e') {s : Set X} (h : s.EqOn e e') : (closure s).EqOn e e' := fun _ m =>
  Module.eval_apply_injective C (LinearMap.ext fun l => Set.EqOn.closure (fun _ k => congrArg l (h k)) (a l) (b l) m)
theorem Weak.ext (a : Weak C e) (b : Weak C e') {j : W → X} (d : DenseRange j) (h : ∀ w, e (j w) = e' (j w)) (x) : e x = e' x :=
  a.closure b (Set.forall_mem_range.2 h) (d x)

theorem exists_extension [Group W] [TopologicalSpace G] [IsTopologicalGroup G] {j : W →* G} (d : DenseRange j) (ρ : Representation C W V)
    (h : ∀ v, v ∈ Submodule.span C {v | ∃ (U : Subgroup G) (χ : G → Cˣ), IsOpen (U : Set G) ∧ ContinuousOn χ U ∧ v ∈ eig ρ (U.comap j) (χ ∘ j)}) :
    ∃ σ : Representation C G V, (∀ v, Weak C (σ · v)) ∧ ∀ s v, σ (j s) v = ρ s v := by
  have (v : V) : ∃ e : G → V, Weak C e ∧ ∀ s, e (j s) = ρ s v := by
    induction h v using Submodule.span_induction with
    | zero => exact ⟨_, .const 0, by simp⟩
    | smul t x _ ih => exact ih.elim fun e h => ⟨_, h.1.smul (continuous_const (y := t)), by simp [h.2]⟩
    | add x y _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, a.1.add b.1, by simp [a.2, b.2]⟩
    | mem x m =>
      obtain ⟨U, χ, o, co, m⟩ := m
      have := QuotientGroup.discreteTopology o
      choose t ht using denseRange_discrete.1 ((QuotientGroup.mk_surjective (s := U)).denseRange.comp d continuous_quot_mk)
      have mem (g : G) : (j (t g))⁻¹ * g ∈ U := QuotientGroup.eq.1 (ht g)
      have w : Weak C fun q => ρ (t q) x := fun _ => continuous_of_discreteTopology
      have c : Continuous fun g : G => (j (t g))⁻¹ * g :=
        ((continuous_of_discreteTopology (f := fun q => (j (t q))⁻¹)).comp continuous_quot_mk).mul continuous_id
      refine ⟨_, (w.comp QuotientGroup.continuous_mk).smul (Units.continuous_coe_inv.comp (co.comp_continuous c mem)), fun s => ?_⟩
      simpa using congrArg (ρ (t (j s))) (eig_apply m (u := (t (j s))⁻¹ * s) (by simpa using mem (j s))).symm
  choose e w he using this
  have mul (s v) : ∀ g, e v (j s * g) = ρ s (e v g) :=
    ((w v).comp (continuous_const_mul _)).ext ((w v).map _) d fun t => by rw [← map_mul, he, he]; simp
  exact ⟨⟨⟨fun g => ⟨⟨(e · g), fun a b => (w _).ext ((w a).add (w b)) d (by simp [he]) g⟩,
    fun t a => (w _).ext ((w a).smul (continuous_const (y := t))) d (by simp [he]) g⟩, LinearMap.ext fun v => by simpa using he v 1⟩,
    fun a b => LinearMap.ext fun v => ((w v).comp (continuous_mul_const b)).ext (w (e v b)) d (by simp [he, mul]) a⟩, w, fun s v => he v s⟩
end

end ArtinSoluble.L.Purity₂.Mod
