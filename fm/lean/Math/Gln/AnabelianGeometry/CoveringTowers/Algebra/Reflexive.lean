import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.ReflexiveModule

open Module Function

variable {R S M N V W : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]

def hull (L : Submodule R V) : Submodule R V where
  carrier := {v | ∀ q : Ideal R, q.IsPrime → q.height ≤ 1 → ∃ s ∉ q, s • v ∈ L}
  zero_mem' := fun q hq _ => ⟨1, hq.one_notMem, by simp⟩
  add_mem' := fun {v w} hv hw q hq h => by
    obtain ⟨s, hs, hv⟩ := hv q hq h
    obtain ⟨t, ht, hw⟩ := hw q hq h
    refine ⟨t * s, hq.mul_notMem ht hs, ?_⟩
    rw [smul_add, mul_smul, mul_comm, mul_smul]
    exact L.add_mem (L.smul_mem _ hv) (L.smul_mem _ hw)
  smul_mem' := fun a v hv q hq h =>
    (hv q hq h).imp fun s hs => ⟨hs.1, smul_comm a s v ▸ L.smul_mem a hs.2⟩

variable {L : Submodule R V} {v : V}

theorem le_hull (L : Submodule R V) : L ≤ hull L := fun _ hv _ hq _ => ⟨1, hq.one_notMem, by simpa⟩

@[simp]
theorem hull_hull (L : Submodule R V) : hull (hull L) = hull L := by
  refine le_antisymm (fun v hv q hq h => ?_) (le_hull _)
  obtain ⟨s, hs, hv⟩ := hv q hq h
  obtain ⟨t, ht, hv⟩ := hv q hq h
  exact ⟨t * s, hq.mul_notMem ht hs, by rwa [mul_smul]⟩

theorem apply_mem_hull (σ : R ≃+* S) {f : V → W} (hf : ∀ (a : R) v, f (a • v) = σ a • f v)
    {P : Submodule S W} (h : ∀ v ∈ L, f v ∈ P) (hv : v ∈ hull L) : f v ∈ hull P := by
  intro q _ hq
  obtain ⟨s, hs, hv⟩ := hv (q.comap σ) inferInstance (by rwa [σ.height_comap])
  exact ⟨σ s, hs, hf s v ▸ h _ hv⟩

theorem map_mem_hull (f : V →ₗ[R] N) {P : Submodule R N} (h : ∀ v ∈ L, f v ∈ P) (hv : v ∈ hull L) :
    f v ∈ hull P :=
  apply_mem_hull (.refl R) f.map_smul h hv

variable [IsDomain R]

theorem exists_eq_smul_of_forall_dvd [IsReflexive R M] {a : R} {m : M}
    (h : ∀ φ : Dual R M, a ∣ φ m) : ∃ k, m = a • k := by
  choose F hF using h
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, (bijective_dual_eval R M).1 (LinearMap.ext fun φ => by simpa using hF φ)⟩
  let F' : Dual R (Dual R M) :=
    { toFun := F
      map_add' _ _ := mul_left_cancel₀ ha (by simp [mul_add, ← hF])
      map_smul' _ _ := mul_left_cancel₀ ha (by simp [mul_left_comm a, ← hF]) }
  obtain ⟨k, hk⟩ := (bijective_dual_eval R M).2 F'
  exact ⟨k, (bijective_dual_eval R M).1 (by rw [map_smul, hk]; exact LinearMap.ext hF)⟩

theorem exists_eq_smul_of_prime [IsReflexive R M] {π a : R} (hπ : Prime π) (ha : ¬ π ∣ a) {m n : M}
    (h : a • m = π • n) : ∃ k, m = π • k :=
  exists_eq_smul_of_forall_dvd fun φ =>
    (hπ.dvd_or_dvd ⟨φ n, by simpa using congr(φ $h)⟩).resolve_left ha

variable [UniqueFactorizationMonoid R]

theorem exists_eq_smul [IsReflexive R M] {a b : R} (hab : IsRelPrime a b) {m n : M}
    (h : a • m = b • n) : ∃ k, m = b • k ∧ n = a • k := by
  obtain ⟨k, rfl⟩ := exists_eq_smul_of_forall_dvd (a := b) (m := m) fun φ =>
    hab.symm.dvd_of_dvd_mul_left ⟨φ n, by simpa using congr(φ $h)⟩
  obtain rfl | hb := eq_or_ne b 0
  · obtain ⟨u, rfl⟩ := isRelPrime_zero_right.1 hab
    exact ⟨(u⁻¹).1 • n, by simp, by simp [smul_smul]⟩
  · exact ⟨k, rfl, smul_right_injective M hb (h.symm.trans (smul_comm a b k))⟩

omit [IsDomain R] in
theorem exists_primitive [IsReflexive R M] {m : M} (hm : m ≠ 0) :
    ∃ (a : R) (k : M), m = a • k ∧ ∀ π : R, Prime π → ∀ n, k ≠ π • n := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual R M, φ m ≠ 0 := by
    by_contra! h
    exact hm ((bijective_dual_eval R M).1 (LinearMap.ext (by simpa using h)))
  obtain ⟨k, ⟨a, rfl⟩, hk⟩ :=
    (InvImage.wf φ wellFounded_dvdNotUnit).has_min {k | ∃ a : R, m = a • k} ⟨m, 1, by simp⟩
  refine ⟨a, k, rfl, ?_⟩
  rintro π hπ n rfl
  exact hk n ⟨a * π, smul_smul ..⟩ ⟨fun h => by simp [h] at hφ, π, hπ.2.1, by simp [mul_comm]⟩

theorem exists_eq_smul_of_primitive [IsReflexive R M] {k m : M}
    (hk : ∀ π : R, Prime π → ∀ n, k ≠ π • n) {a b : R} (ha : a ≠ 0) (h : a • m = b • k) :
    ∃ c : R, m = c • k := by
  obtain ⟨a, b, c, hab, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha b
  rw [mul_smul, mul_smul] at h
  obtain ⟨z, rfl, rfl⟩ := exists_eq_smul hab (smul_right_injective M (left_ne_zero_of_mul ha) h)
  obtain ⟨u, rfl⟩ : IsUnit a := by
    by_contra hu
    obtain ⟨π, hπ, d, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu (right_ne_zero_of_mul ha)
    exact hk π hπ.prime _ (mul_smul ..)
  exact ⟨b * (u⁻¹).1, by simp [smul_smul]⟩

theorem nonempty_linearEquiv_of_finrank_eq_one [IsReflexive R M] (h : finrank R M = 1) :
    Nonempty (M ≃ₗ[R] R) := by
  have := nontrivial_of_finrank_eq_succ h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨c, k, rfl, hk⟩ := exists_primitive (R := R) hm
  have hk₀ := right_ne_zero_of_smul hm
  refine ⟨.symm (.ofBijective (.toSpanSingleton R M k) ⟨smul_left_injective R hk₀, fun m => ?_⟩)⟩
  by_contra hm
  have hli : LinearIndependent R ![m, k] := LinearIndependent.pair_iff.2 fun a b hab => by
    obtain rfl | ha := eq_or_ne a 0
    · simpa [hk₀] using hab
    · exact absurd ((exists_eq_smul_of_primitive hk ha
        ((eq_neg_of_add_eq_zero_left hab).trans (neg_smul b k).symm)).imp fun _ => Eq.symm) hm
  simpa [rank_eq_one_iff_finrank_eq_one.2 h] using hli.cardinal_lift_le_rank

variable [IsNoetherianRing R]

theorem isPrime_and_height_le_one_iff {q : Ideal R} :
    q.IsPrime ∧ q.height ≤ 1 ↔ q = ⊥ ∨ ∃ π, Prime π ∧ q = Ideal.span {π} := by
  refine ⟨fun ⟨hq, h⟩ => or_iff_not_imp_left.2 fun h₀ => ?_, ?_⟩
  · obtain ⟨π, hπq, hπ⟩ := hq.exists_mem_prime_of_ne_bot h₀
    exact ⟨π, hπ, Ideal.eq_span_singleton_of_height_eq_one
      (h.antisymm (Order.one_le_iff_ne_zero.2 (q.height_eq_zero_iff_eq_bot.not.2 h₀))) hπq hπ⟩
  · rintro (rfl | ⟨π, hπ, rfl⟩)
    · exact ⟨inferInstance, by simp⟩
    · exact ⟨(Ideal.span_singleton_prime hπ.1).2 hπ, Ideal.height_span_singleton_le_one hπ.2.1⟩

theorem mem_hull_iff_prime : v ∈ hull L ↔
    (∃ s : R, s ≠ 0 ∧ s • v ∈ L) ∧ ∀ π : R, Prime π → ∃ s, ¬ π ∣ s ∧ s • v ∈ L := by
  refine ⟨fun h => ⟨h ⊥ inferInstance (by simp), fun π hπ => ?_⟩, fun h q hq h₁ => ?_⟩
  · obtain ⟨hq, h₁⟩ := isPrime_and_height_le_one_iff.2 (.inr ⟨π, hπ, rfl⟩)
    simpa only [Ideal.mem_span_singleton] using h _ hq h₁
  · obtain rfl | ⟨π, hπ, rfl⟩ := isPrime_and_height_le_one_iff.1 ⟨hq, h₁⟩
    · exact h.1
    · simpa only [Ideal.mem_span_singleton] using h.2 π hπ

theorem mem_hull_of_isRelPrime {a b : R} (hab : IsRelPrime a b) (ha : a • v ∈ L) (hb : b • v ∈ L) :
    v ∈ hull L := by
  have (π : R) (hπ : ¬ IsUnit π) : ∃ s, ¬ π ∣ s ∧ s • v ∈ L := by
    by_cases h : π ∣ a
    exacts [⟨b, fun h' => hπ (hab h h'), hb⟩, ⟨a, h, ha⟩]
  exact mem_hull_iff_prime.2 ⟨by simpa using this 0, fun π hπ => this π hπ.2.1⟩

theorem hull_range_of_forall_prime [IsTorsionFree R V] {f : M →ₗ[R] V} (hf : Injective f)
    (h : ∀ π a : R, Prime π → ¬ π ∣ a → ∀ m n : M, a • m = π • n → ∃ k, m = π • k) :
    hull (LinearMap.range f) = LinearMap.range f := by
  refine le_antisymm (fun v hv => ?_) (le_hull _)
  obtain ⟨⟨a, ha, hav⟩, -⟩ := mem_hull_iff_prime.1 hv
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing v with
  | h₁ => exact absurd rfl ha
  | h₂ u hu => exact (Submodule.smul_mem_iff_of_isUnit _ hu).1 hav
  | h₃ a π ha₀ hπ ih =>
    obtain ⟨m, hm⟩ := ih (π • v) (Submodule.smul_mem _ π hv) ha₀ (by rwa [smul_smul, mul_comm])
    obtain ⟨s, hs, n, hn⟩ := (mem_hull_iff_prime.1 hv).2 π hπ
    obtain ⟨k, rfl⟩ := h π s hπ hs m n (hf (by rw [map_smul, map_smul, hm, hn, smul_comm]))
    exact ⟨k, smul_right_injective V hπ.1 (by simpa using hm)⟩

theorem hull_eq_self [IsTorsionFree R V] (L : Submodule R V) [IsReflexive R L] : hull L = L := by
  simpa using hull_range_of_forall_prime L.injective_subtype fun _ _ hπ ha _ _ =>
    exists_eq_smul_of_prime hπ ha

theorem hull_range [IsReflexive R M] [IsTorsionFree R V] {f : M →ₗ[R] V} (hf : Injective f) :
    hull (LinearMap.range f) = LinearMap.range f :=
  hull_range_of_forall_prime hf fun _ _ hπ ha _ _ => exists_eq_smul_of_prime hπ ha

theorem exists_free_smul_mem [IsTorsionFree R V] (hL : L.FG) {q : Ideal R} (hq : q.IsPrime)
    (h : q.height ≤ 1) :
    ∃ s ∉ q, ∃ P : Submodule R V, Module.Finite R P ∧ Free R P ∧ ∀ v ∈ L, s • v ∈ P := by
  classical
  obtain ⟨t₀, ht₀⟩ := hL
  obtain ⟨t, ⟨s, hs, ht⟩, hmin⟩ := wellFounded_lt.has_min
    {t : Finset V | ∃ s ∉ q, ∀ v ∈ L, s • v ∈ Submodule.span R (t : Set V)}
    ⟨t₀, 1, hq.one_notMem, by simp [ht₀]⟩
  have hrel (c : V → R) (hc : ∑ v ∈ t, c v • v = 0) (w) (hw : w ∈ t) : c w ∈ q := by
    by_contra hcw
    have : Submodule.span R (t : Set V) ≤
        (Submodule.span R (t.erase w : Set V)).comap (LinearMap.lsmul R V (c w)) := by
      refine Submodule.span_le.2 fun v hv => show c w • v ∈ Submodule.span R _ from ?_
      obtain rfl | hne := eq_or_ne v w
      · rw [← Finset.add_sum_erase _ _ hw, add_eq_zero_iff_eq_neg] at hc
        rw [hc]
        exact neg_mem (sum_mem fun _ hu => Submodule.smul_mem _ _ (Submodule.subset_span hu))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_erase.2 ⟨hne, hv⟩))
    exact hmin (t.erase w) ⟨c w * s, hq.mul_notMem hcw hs, fun v hv => by
      rw [mul_smul]; exact this (ht v hv)⟩ (Finset.erase_ssubset hw)
  have hli : LinearIndepOn R id (t : Set V) := linearIndepOn_finset_iff.2 fun c hc w hw => by
    obtain rfl | ⟨π, hπ, rfl⟩ := isPrime_and_height_le_one_iff.1 ⟨hq, h⟩
    · exact hrel c hc w hw
    induction c using (InvImage.wf (fun c : V → R => c w) wellFounded_dvdNotUnit).induction
      with | _ c ih
    choose! d hd using fun v hv => Ideal.mem_span_singleton.1 (hrel c hc v hv)
    rw [hd w hw]
    refine mul_eq_zero_of_right _ (by_contra fun h₀ => h₀ (ih d ?_ ?_))
    · exact ⟨h₀, π, hπ.2.1, (hd w hw).trans (mul_comm ..)⟩
    · rw [← smul_eq_zero_iff_right hπ.1, ← hc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v hv => by rw [hd v hv, mul_smul]
  exact ⟨s, hs, _, .of_basis (Basis.span hli), .of_basis (Basis.span hli), by simpa using ht⟩

theorem of_forall_prime [Module.Finite R M] [IsTorsionFree R M]
    (h : ∀ π a : R, Prime π → ¬ π ∣ a → ∀ m n : M, a • m = π • n → ∃ k, m = π • k) :
    IsReflexive R M := by
  have hinj : Injective (Dual.eval R M) := fun m m' hm => by
    obtain ⟨s, hs, P, _, _, hP⟩ :=
      exists_free_smul_mem (Finite.fg_top (R := R) (M := M)) (q := ⊥) inferInstance (by simp)
    let g := (LinearMap.lsmul R M s).codRestrict P fun m => hP m trivial
    have : g m = g m' := (bijective_dual_eval R P).1 congr(g.dualMap.dualMap $hm)
    exact smul_right_injective M (r := s) hs congr($(this).1)
  refine ⟨hinj, fun F => (hull_range_of_forall_prime hinj h).le fun q hq h₁ => ?_⟩
  obtain ⟨s, hs, P, _, _, hP⟩ := exists_free_smul_mem (Finite.fg_top (R := R) (M := M)) hq h₁
  let g := (LinearMap.lsmul R M s).codRestrict P fun m => hP m trivial
  obtain ⟨k, hk⟩ := (bijective_dual_eval R P).2 (g.dualMap.dualMap F)
  refine ⟨s, hs, k, LinearMap.ext fun φ => (LinearMap.congr_fun hk (φ ∘ₗ P.subtype)).trans ?_⟩
  exact (congrArg F (LinearMap.ext (φ.map_smul s))).trans (F.map_smul s φ)

variable (R M N) in
theorem linearMap [Module.Finite R M] [Module.Finite R N] [IsReflexive R N] :
    IsReflexive R (M →ₗ[R] N) := by
  refine of_forall_prime fun π a hπ ha f g h => ?_
  choose k hk using fun m => exists_eq_smul_of_prime hπ ha (m := f m) (n := g m) congr($h m)
  refine ⟨⟨⟨k, fun _ _ => ?_⟩, fun _ _ => ?_⟩, LinearMap.ext hk⟩ <;> apply smul_right_injective N hπ.1
  · simp [← hk]
  · simp [smul_comm π, ← hk]

theorem of_hull_eq_of_forall_prime [IsTorsionFree R V] [Module.Finite R L] (hL : hull L = L)
    (h : ∀ π a : R, Prime π → ¬ π ∣ a → ∀ m n : V, a • m = π • n → ∃ k, m = π • k) :
    IsReflexive R L := by
  refine of_forall_prime fun π a hπ ha m n hmn => ?_
  have hmn : a • m.1 = π • n.1 := congr($(hmn).1)
  obtain ⟨k, hk⟩ := h π a hπ ha m n hmn
  rw [hk, smul_comm] at hmn
  exact ⟨⟨k, hL.le (mem_hull_of_isRelPrime (hπ.irreducible.isRelPrime_iff_not_dvd.2 ha) (hk ▸ m.2)
    (smul_right_injective V hπ.1 hmn ▸ n.2))⟩, Subtype.ext hk⟩

theorem of_hull_eq [Module.Finite R V] [IsReflexive R V] (h : hull L = L) : IsReflexive R L :=
  of_hull_eq_of_forall_prime h fun _ _ hπ ha _ _ => exists_eq_smul_of_prime hπ ha

theorem of_saturated [Module.Finite R V] [IsReflexive R V]
    (h : ∀ a : R, a ≠ 0 → ∀ v, a • v ∈ L → v ∈ L) : IsReflexive R L :=
  of_hull_eq <| (le_hull L).antisymm' fun v hv =>
    let ⟨a, ha, hav⟩ := (mem_hull_iff_prime.1 hv).1
    h a ha v hav

theorem ker [Module.Finite R M] [IsReflexive R M] [IsTorsionFree R N] (f : M →ₗ[R] N) :
    IsReflexive R (LinearMap.ker f) :=
  of_saturated fun a ha v => by simp [ha]

variable (R M) in
omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem exists_exact [Module.Finite R M] [IsReflexive R M] :
    ∃ (a b : ℕ) (f : M →ₗ[R] Fin a → R) (g : (Fin a → R) →ₗ[R] Fin b → R),
      Injective f ∧ Exact f g := by
  have := finitePresentation_of_finite R (Dual R M)
  obtain ⟨a, b, f, g, hf, hg⟩ := FinitePresentation.exists_fin' R (Dual R M)
  let e (n : ℕ) := LinearEquiv.piRing R R (Fin n) R
  refine ⟨a, b, (e a ∘ₗ f.dualMap) ∘ₗ (evalEquiv R M).toLinearMap,
    e b ∘ₗ g.dualMap ∘ₗ (e a).symm.toLinearMap, ((e a).injective.comp
      (LinearMap.dualMap_injective_of_surjective hf)).comp (evalEquiv R M).injective, ?_⟩
  rw [LinearEquiv.precomp_exact_iff_exact, LinearEquiv.postcomp_exact_iff_exact,
    LinearEquiv.conj_exact_iff_exact]
  exact LinearMap.exact_lcomp_of_exact_of_surjective R hg hf

omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem of_isBaseChange [IsDomain S] [UniqueFactorizationMonoid S] [IsNoetherianRing S] [Algebra R S]
    [Flat R S] [Module R W] [IsScalarTower R S W] [Module.Finite R M] [IsReflexive R M]
    {f : M →ₗ[R] W} (hf : IsBaseChange S f) : IsReflexive S W := by
  obtain ⟨a, b, i, g, hi, hg⟩ := exists_exact R M
  have hg : Exact (i.baseChange S) (g.baseChange S) := Flat.lTensor_exact S hg
  have := ker (g.baseChange S)
  exact Module.equiv (.ofEq _ _ hg.linearMap_ker_eq ≪≫ₗ (LinearEquiv.ofInjective (i.baseChange S)
    (Flat.lTensor_preserves_injective_linearMap i hi)).symm ≪≫ₗ hf.equiv)

theorem hull_fg [IsTorsionFree R V] (h : L.FG) : (hull L).FG := by
  obtain ⟨s, hs, P, hP, _, hLP⟩ := exists_free_smul_mem h (q := ⊥) inferInstance (by simp)
  refine Submodule.fg_of_fg_map_injective (LinearMap.lsmul R V s) (smul_right_injective V hs)
    ((Finite.iff_fg.1 hP).of_le (Submodule.map_le_iff_le_comap.2 fun v hv => ?_))
  exact (hull_eq_self P).le (map_mem_hull (LinearMap.lsmul R V s) hLP hv)

theorem isReflexive_hull (K : Type*) [Field K] [Algebra R K] [FaithfulSMul R K] [Module K V]
    [IsScalarTower R K V] (h : L.FG) : IsReflexive R (hull L) := by
  have : IsTorsionFree R V := .trans K
  have := Finite.iff_fg.2 (hull_fg h)
  refine of_hull_eq_of_forall_prime (hull_hull L) fun π _ hπ _ m _ _ =>
    ⟨(algebraMap R K π)⁻¹ • m, ?_⟩
  rw [← algebraMap_smul K π, smul_inv_smul₀ (by simpa using hπ.1)]

end MainClauses.AnabelianReciprocity.Tower.ReflexiveModule
