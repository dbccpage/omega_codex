import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularFamily

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Finset

variable {S U V W : Type} [CommRing S] [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
  [AddCommGroup W] [Module S W]

namespace QuasiRegular

variable {κ : Type} [Fintype κ] [DecidableEq κ] {t : κ → S}

theorem mem_of_monomial_smul_mem (h : IsRegularFamily W t) (α : κ → ℕ) {m : W}
    (hm : (∏ l, t l ^ α l) • m ∈
      Ideal.span (Set.range fun l => t l ^ (α l + 1)) • (⊤ : Submodule S W)) :
    m ∈ Ideal.span (Set.range t) • (⊤ : Submodule S W) := by
  rw [mem_span_range_smul_top] at hm ⊢
  suffices ∀ s : Finset κ, (∃ a : κ → W, (∏ l ∈ s, t l ^ α l) • m =
      ∑ l, t l ^ (if l ∈ s then α l + 1 else 1) • a l) → ∃ a : κ → W, m = ∑ l, t l • a l from
    this univ (by simpa using hm)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rintro ⟨a, ha⟩
    rw [prod_insert hi, ← add_sum_erase _ _ (mem_univ i), ite_eq_left (mem_insert_self i s)] at ha
    obtain ⟨b, hb⟩ := (h.pow (Function.update (fun l => if l ∈ s then α l + 1 else 1) i
      (α i))).exists_eq_sum (notMem_erase i univ) (m := (∏ l ∈ s, t l ^ α l) • m - t i • a i)
      (a := a) (by
        rw [Function.update_self, smul_sub, smul_smul, ha, smul_smul, ← pow_succ, add_sub_cancel_left]
        exact sum_congr rfl fun l hl => by simp [ne_of_mem_erase hl])
    refine ih ⟨Function.update b i (a i), ?_⟩
    rw [← add_sum_erase _ _ (mem_univ i), ite_eq_right hi, pow_one, Function.update_self,
      ← sub_eq_iff_eq_add', hb]
    exact sum_congr rfl fun l hl => by simp [ne_of_mem_erase hl]

theorem pow_le_span (t : κ → S) (k : ℕ) : Ideal.span (Set.range t) ^ k ≤
    Ideal.span ((fun α : κ → ℕ => ∏ l, t l ^ α l) '' (piAntidiag univ k : Finset (κ → ℕ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span]
    apply Ideal.span_mono
    rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    refine ⟨α + Pi.single i 1, ?_, by
      simp only [Pi.add_apply, pow_add, prod_mul_distrib]; simp [Pi.single_apply]⟩
    simpa [sum_add_distrib] using hα

theorem exists_eq_sum {k : ℕ} {N : Submodule S V} {x : V}
    (hx : x ∈ Ideal.span (Set.range t) ^ k • N) :
    ∃ c : (κ → ℕ) → N, x = ∑ α ∈ piAntidiag univ k, (∏ l, t l ^ α l) • (c α : V) := by
  obtain ⟨c, hc⟩ := mem_span_image_smul_top.1 ((Submodule.mem_smul_top_iff _ N
    ⟨x, Submodule.smul_le_right hx⟩).2 (Submodule.smul_mono_left (pow_le_span t k) hx))
  exact ⟨c, by simpa using congrArg Subtype.val hc⟩

theorem sum_sub_mem {k : ℕ} {α : κ → ℕ} (hα : α ∈ piAntidiag univ k) (γ : κ → ℕ)
    (c : (κ → ℕ) → W) :
    ∑ β ∈ piAntidiag univ k, (∏ l, t l ^ (β l + γ l)) • c β - (∏ l, t l ^ (α l + γ l)) • c α ∈
      Ideal.span (Set.range fun l => t l ^ (α l + γ l + 1)) • (⊤ : Submodule S W) := by
  rw [← sum_erase_eq_sub hα]
  refine sum_mem fun β hβ => Submodule.smul_mem_smul ?_ trivial
  obtain ⟨l, hl⟩ : ∃ l, α l < β l := by
    by_contra! h
    refine ne_of_mem_erase hβ (funext fun l => (sum_eq_sum_iff_of_le fun l _ => h l).1 ?_ l (mem_univ l))
    exact (mem_piAntidiag.1 (mem_of_mem_erase hβ)).1.trans (mem_piAntidiag.1 hα).1.symm
  exact Ideal.mem_of_dvd _ ((pow_dvd_pow (t l) (by omega : α l + γ l + 1 ≤ β l + γ l)).trans
    (dvd_prod_of_mem (fun l => t l ^ (β l + γ l)) (mem_univ l))) (Ideal.subset_span ⟨l, rfl⟩)

theorem mem_smul_comap (h : IsRegularFamily W t) (f : V →ₗ[S] W) {N : Submodule S W}
    (hN : Ideal.span (Set.range t) • ⊤ ≤ N) (γ : κ → ℕ) {k : ℕ} {x : V}
    (hx : x ∈ Ideal.span (Set.range t) ^ k • (⊤ : Submodule S V))
    (hf : (∏ l, t l ^ γ l) • f x ∈ Ideal.span (Set.range t) ^ (k + ∑ l, γ l) • N) :
    x ∈ Ideal.span (Set.range t) ^ k • N.comap f := by
  obtain ⟨c, rfl⟩ := exists_eq_sum hx
  obtain ⟨e, he⟩ := exists_eq_sum hf
  refine sum_mem fun α hα => Submodule.smul_mem_smul ?_ ?_
  · rw [← (mem_piAntidiag.1 hα).1, ← prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun l _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self l)) _
  have h₁ := sum_sub_mem (t := t) hα γ fun β => f (c β)
  have h₂ := sum_sub_mem (t := t) (α := α + γ) (k := k + ∑ l, γ l)
    (by simpa [sum_add_distrib] using hα) 0 fun β => (e β : W)
  simp only [Pi.zero_apply, add_zero, Pi.add_apply, ← he] at h₂
  refine (N.sub_mem_iff_left (e (α + γ)).2).1 (hN (mem_of_monomial_smul_mem h (fun l => α l + γ l) ?_))
  convert sub_mem h₂ h₁ using 1
  simp only [map_sum, map_smul, smul_sum, smul_smul, pow_add, prod_mul_distrib, smul_sub,
    mul_comm (∏ l, t l ^ γ l)]
  abel

end QuasiRegular

structure IsRegularIdeal (J : Ideal S) : Prop where
  ne_top : J ≠ ⊤
  exists_family : ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (t : κ → S),
    IsRegularFamily S t ∧ Ideal.span (Set.range t) = J

theorem map_mem_smul_top {J : Ideal S} (f : V →ₗ[S] W) {x : V} (hx : x ∈ J • (⊤ : Submodule S V)) :
    f x ∈ J • (⊤ : Submodule S W) :=
  Submodule.smul_top_le_comap_smul_top J f hx

theorem mem_smul_range {J : Ideal S} {f : V →ₗ[S] W} {y : W} :
    y ∈ J • LinearMap.range f ↔ ∃ x ∈ J • (⊤ : Submodule S V), f x = y := by
  rw [LinearMap.range_eq_map, ← Submodule.map_smul'', Submodule.mem_map]

theorem mem_sup_of_mem_smul_sup {J : Ideal S} {N N' : Submodule S V} {x : V} (h : x ∈ J • N ⊔ N') :
    x ∈ N ⊔ N' :=
  sup_le_sup_right (Submodule.smul_le_right (I := J) (N := N)) N' h

namespace IsRegularIdeal

variable {J : Ideal S} (h : IsRegularIdeal J) {k m : ℕ}
include h

theorem mem_of_forall [IsNoetherianRing S] [IsLocalRing S] [Module.Finite S V] {N : Submodule S V}
    {x : V} (hx : ∀ k, x ∈ N ⊔ J ^ k • ⊤) : x ∈ N := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot S,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing J h.ne_top, Submodule.mem_iInf]
  intro k
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx k)
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).2 hy, zero_add]
  exact map_mem_smul_top N.mkQ hz

variable [Module.Flat S W]

theorem mem_smul_comap (f : V →ₗ[S] W) {N : Submodule S W} (hN : J • ⊤ ≤ N) {x : V}
    (hx : x ∈ J ^ k • (⊤ : Submodule S V)) (hf : f x ∈ J ^ k • N) : x ∈ J ^ k • N.comap f := by
  classical
  obtain ⟨κ, _, _, t, ht, rfl⟩ := h.exists_family
  exact QuasiRegular.mem_smul_comap (ht.of_flat W) f hN 0 hx (by simpa using hf)

theorem mem_of_forall_smul_mem {N : Submodule S W} (hN : J • ⊤ ≤ N) {x : W}
    (hx : x ∈ J ^ k • (⊤ : Submodule S W)) (hf : ∀ s ∈ J, s • x ∈ J ^ (k + 1) • N) :
    x ∈ J ^ k • N := by
  classical
  obtain ⟨κ, _, ⟨i⟩, t, ht, rfl⟩ := h.exists_family
  exact QuasiRegular.mem_smul_comap (ht.of_flat W) .id hN (Pi.single i 1) hx
    (by simpa [Pi.single_apply] using hf (t i) (Ideal.subset_span ⟨i, rfl⟩))

theorem mem_sup_pow {g : V →ₗ[S] W} {B : Submodule S V} (hB : B ≤ LinearMap.ker g)
    (hZ : J ^ m • (J • ⊤ : Submodule S W).comap g ≤ B ⊔ J ^ (m + 1) • ⊤) {y : V}
    (hy : y ∈ B ⊔ J ^ m • ⊤) (hg : g y ∈ J ^ k • (⊤ : Submodule S W)) : y ∈ B ⊔ J ^ k • ⊤ := by
  rcases le_total k m with hk | hk
  · exact sup_le_sup_left (Submodule.smul_mono_left (Ideal.pow_le_pow_right hk)) B hy
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1
      (ih (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hg))
    rw [map_add, LinearMap.mem_ker.1 (hB hb), zero_add, add_right_comm, pow_succ, mul_smul] at hg
    have h₁ := h.mem_smul_comap g le_rfl hz hg
    rw [pow_add, mul_smul] at h₁
    have h₂ := Submodule.smul_mono le_rfl hZ h₁
    rw [Submodule.smul_sup, ← mul_smul, ← pow_add, ← add_assoc, add_right_comm] at h₂
    exact add_mem (Submodule.mem_sup_left hb) (mem_sup_of_mem_smul_sup h₂)

variable [IsNoetherianRing S] [IsLocalRing S] [Module.Finite S V] {f : U →ₗ[S] V} {g : V →ₗ[S] W}

theorem exact_and_lift (hfg : ∀ u, g (f u) = 0)
    (hJ : ∀ y, g y ∈ J • (⊤ : Submodule S W) → ∃ u, y - f u ∈ J • (⊤ : Submodule S V)) :
    (∀ y, g y = 0 → ∃ u, f u = y) ∧
      ∀ u, f u ∈ J • (⊤ : Submodule S V) → ∃ u', f u' = 0 ∧ u - u' ∈ J • (⊤ : Submodule S U) := by
  have key (m : ℕ) (y : V) (hy : y ∈ J ^ m • (⊤ : Submodule S V)) (hg : g y = 0) :
      y ∈ J ^ m • LinearMap.range f := by
    refine h.mem_of_forall fun k => h.mem_sup_pow (g := g) (m := m)
      (Submodule.smul_le_right.trans ?_) ?_ (Submodule.mem_sup_right hy) (hg ▸ zero_mem _)
    · rintro _ ⟨u, rfl⟩
      exact hfg u
    · rw [pow_succ, mul_smul, ← Submodule.smul_sup]
      refine Submodule.smul_mono le_rfl fun z hz => ?_
      obtain ⟨u, hu⟩ := hJ z hz
      exact Submodule.mem_sup.2 ⟨f u, ⟨u, rfl⟩, _, hu, by abel⟩
  refine ⟨fun y hy => by simpa using key 0 y (by simp) hy, fun u hu => ?_⟩
  obtain ⟨w, hw, e⟩ := mem_smul_range.1 (key 1 (f u) (by simpa using hu) (hfg u))
  exact ⟨u - w, by simp [e], by simpa using hw⟩

end IsRegularIdeal

end MainClauses.AnabelianReciprocity.Tower.Cyclic
