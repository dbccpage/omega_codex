import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.RelativeExactness
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Measures
noncomputable section
open scoped Classical
open Function Filter Topology Finset
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings
variable {U k A : Type} [AddCommGroup U] [AddCommGroup A]

def periods {A : Type} (f : U → A) : AddSubgroup U := ⟨⟨⟨{t | Periodic f t}, Periodic.add_period⟩, periodic_with_period_zero f⟩, Periodic.neg⟩

theorem sum_per {f : U → A} {u : U} {n : ℕ} (h : Periodic f (n • u)) (r : ℕ) (y) :
    ∑ j ∈ range (n * r), f (y + j • u) = r • ∑ j ∈ range n, f (y + j • u) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [mul_add_one, sum_range_add, ih, succ_nsmul]
    exact congrArg _ (sum_congr rfl fun j _ => by rw [add_comm _ j, add_smul, mul_nsmul, ← add_assoc, h.nsmul])

variable [TopologicalSpace U] [Tate U] [Field k] [TopologicalSpace k] [DiscreteTopology k]

variable (k) in
theorem exists_period (u : U) (T : Set U) : ∃ m : ℕ, m ≠ 0 ∧ ∀ φ : U → k, IsPer φ → T ⊆ periods φ →
    ∃ h : U → k, Continuous h ∧ T ⊆ periods h ∧ Periodic (dif u h - φ) (m • u) := by
  let n (K : OpenAddSubgroup U) := addOrderOf (u : U ⧸ K.1)
  have dv (K) (j : ℕ) : n K ∣ j ↔ j • u ∈ K := addOrderOf_dvd_iff_nsmul_eq_zero.trans (QuotientAddGroup.eq_zero_iff (j • u))
  have n0 (K : _) : n K ≠ 0 := (absorb_one u K.mem_nhds_zero).elim fun j h => ne_zero_of_dvd_ne_zero h.1 ((dv K j).2 h.2)
  have nm (K : _) := (dv K _).1 dvd_rfl
  have ex (K : OpenAddSubgroup U) : ∃ e : U → k, K.1 ≤ periods e ∧ ∀ y, ∑ j ∈ range (n K), e (y + j • u) = 1 := by
    let Z := AddSubgroup.zmultiples (u : U ⧸ K.1)
    let e (y : U ⧸ K.1) : k := if (y : _ ⧸ Z).out = y then 1 else 0
    refine ⟨fun y => e y, fun t m y => congrArg e (QuotientAddGroup.mk_add_of_mem y m), fun y => ?_⟩
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_out_eq_mul Z (y : U ⧸ K.1)
    obtain ⟨i, mi, ei⟩ := mem_image.1 ((addOrderOf_ne_zero_iff.1 (n0 K)).mem_zmultiples_iff_mem_range_addOrderOf.1 z.2)
    refine (sum_congr rfl fun j mj => if_congr ?_ rfl rfl).trans (sum_ite_eq_of_mem _ i (fun _ => (1 : k)) mi)
    rw [QuotientAddGroup.mk_add K.1, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.nsmul_mem_zmultiples _ j), hz, ← ei, add_right_inj]
    exact nsmul_injOn_Iio_addOrderOf.eq_iff (mem_range.1 mi) (mem_range.1 mj)
  have key (K : OpenAddSubgroup U) (l : T ⊆ K) (φ e : U → k) (a : K.1 ≤ periods φ) (b : K.1 ≤ periods e) (s : ∀ y, ∑ j ∈ range (n K), e (y + j • u) = 1)
      (t) (pe : Periodic (fun y => e y * ∑ j ∈ range (n K), φ (y + j • -u)) t) : ∃ h : U → k, Continuous h ∧ T ⊆ periods h ∧ Periodic (dif u h - φ) t := by
    let h (y) := ∑ j ∈ range (n K), ∑ i ∈ range j, e (y + i • u) * φ (y + i • u + j • -u)
    have ph (t) (m : t ∈ K) : Periodic h t := fun y => by simp only [h, add_right_comm _ t, a m _, b m _]
    refine ⟨h, (isPer_of K ph).const.continuous, fun t m => ph t (l m), ?_⟩
    convert pe.comp Neg.neg using 1
    ext y
    have (j : ℕ) := sum_range_sub (fun i : ℕ => e (y + i • u) * φ (y + i • u + j • -u)) j
    simp only [succ_nsmul', ← add_assoc] at this
    simp only [Pi.sub_apply, dif, h, ← sum_sub_distrib, this]
    simp [← sum_mul, s, mul_sum]
  by_cases c : ∃ K₀ : OpenAddSubgroup U, T ⊆ K₀ ∧ ∀ K ≤ K₀, T ⊆ K → ∀ r : ℕ, n K = n K₀ * r → (r : k) ≠ 0
  · obtain ⟨K₀, l, c⟩ := c
    obtain ⟨e, pe, se⟩ := ex K₀
    refine ⟨_, n0 K₀, fun φ o t => ?_⟩
    let K := K₀ ⊓ ⟨periods φ, AddSubgroup.isOpen_of_mem_nhds _ o⟩
    obtain ⟨r, hr⟩ := (dv K₀ _).2 (nm K).1
    refine key K (Set.subset_inter l t) φ (fun y => (r : k)⁻¹ * e y) inf_le_right (fun t m => (pe m.1).comp _) (fun y => ?_) _
      (((pe (nm K₀)).comp _).mul (Periodic.nsmul (fun y => ?_) _))
    · simp [← mul_sum, hr, sum_per (pe (nm K₀)), se, c K inf_le_left (Set.subset_inter l t) r hr]
    · have := sum_range_sub (fun j : ℕ => φ (y + u + j • -u)) (n K)
      rw [smul_neg (n K), Periodic.neg (nm K).2] at this
      simpa only [succ_nsmul', ← add_assoc, add_neg_cancel_right, sum_sub_distrib, zero_smul, add_zero, sub_self, sub_eq_zero, eq_comm (a := ∑ j ∈ _, φ (y + j • -u))] using this
  · push Not at c
    refine ⟨1, one_ne_zero, fun φ o t => ?_⟩
    let K₀ : OpenAddSubgroup U := ⟨periods φ, AddSubgroup.isOpen_of_mem_nhds _ o⟩
    obtain ⟨K, le, l, r, hr, z⟩ := c K₀ t
    obtain ⟨e, pe, se⟩ := ex K
    refine key K l φ e le pe se _ fun y => ?_
    simp only [hr, sum_per (f := φ) (u := -u) (n := n K₀) (by rw [smul_neg]; exact Periodic.neg (nm K₀)), nsmul_eq_mul, z, zero_mul, mul_zero]

variable (U k) in
def CompactlySupportedMeasureFamilies : Submodule k (U → Meas U k) where
  carrier := {f | f ∈ Meas.fam U U k ∧ HasCompactSupport f}
  zero_mem' := ⟨zero_mem _, .zero⟩
  add_mem' f g := ⟨add_mem f.1 g.1, f.2.add g.2⟩
  smul_mem' r _ f := ⟨Subalgebra.smul_mem _ f.1 r, f.2.comp_left (g := (r • ·)) (smul_zero r)⟩

theorem CompactlySupportedMeasureFamilies.exists_dif {f} (hf : f ∈ CompactlySupportedMeasureFamilies U k) (u : U) {T : Set U} (fin : T.Finite) (pe : T ⊆ periods f) :
    ∃ h ∈ CompactlySupportedMeasureFamilies U k, T ⊆ periods h ∧ ∃ m : ℕ, m ≠ 0 ∧ Periodic (fun y => h (y + u) - h y - f y) (m • u) := by
  obtain ⟨⟨w, C, c, o⟩, su⟩ := hf
  obtain ⟨K, ck, l⟩ := Tate.large _ ((IsCompact.union su fin.isCompact).insert u)
  obtain ⟨m, m0, ex⟩ := exists_period k u T
  obtain ⟨σ, hσ⟩ := ArtinSoluble.Z.K.exists_linear_choice (R := k) (P := continuousSubmodule U k k)
    (fun ψ (h : U → k) => Continuous h ∧ T ⊆ periods h ∧ Periodic (dif u h - (f · ψ.1)) (m • u))
    (fun _ _ _ _ a b => ⟨a.1.add b.1, fun t m => Periodic.add (a.2.1 m) (b.2.1 m), by convert a.2.2.add b.2.2 using 1; ext; simp [dif]; ring⟩)
    (fun r _ _ a => ⟨a.1.const_smul r, fun t m => Periodic.smul (a.2.1 m) r, by convert a.2.2.smul r using 1; ext; simp [dif]; ring⟩)
    fun ψ => ex _ (IsSch.per ⟨w _ ψ.2, su.comp_left (g := fun m : Meas U k => m ψ.1) rfl⟩) fun t m y => congrArg (· ψ.1) (pe m y)
  obtain ⟨σ, rfl⟩ := σ.exists_extend
  obtain ⟨D, cd, ld⟩ := Tate.large _ c
  have cu {ψ : U → k} (h : Continuous ψ) := hσ ⟨cs k D 0 * ψ, continuous_cs.mul h⟩
  have onD (y : U) : IsSupportedOnSet D fun ψ => cs k K 0 y * σ (cs k D 0 * ψ) y := fun ψ _ z => by
    simp [show cs k D 0 * ψ = 0 from funext fun y => by simpa [cs] using z y]
  have : ∀ y, ∃ h : Meas U k, ∀ ψ, Continuous ψ → h ψ = cs k K 0 y * σ (cs k D 0 * ψ) y := fun y =>
    ⟨_, fun _ => Meas.of_apply ⟨fun c φ ψ _ _ => by
      rw [show (cs k D 0 * fun y => c * φ y + ψ y) = c • (cs k D 0 * φ) + cs k D 0 * ψ by ext; simp; ring]; simp; ring, D, cd, onD y⟩⟩
  choose h eq using this
  refine ⟨h, ⟨⟨fun ψ c => ?_, D, cd, fun y ψ c z => (eq y ψ c).trans (onD y ψ c z)⟩, .intro ck fun y n => ?_⟩, fun t m y => ?_, m, m0, ?_⟩
  · simp only [eq _ ψ c]; exact continuous_cs.mul (cu c).1
  · ext ψ c; simp [eq y ψ c, cs, show y ∉ K from n]
  · ext ψ c; rw [eq _ ψ c, eq _ ψ c]; exact (cs_per (l (.inr (.inr m)))).mul ((cu c).2.1 m) y
  · have uk := cs_per (k := k) (a := 0) (l (.inl rfl))
    have (y ψ) (c : Continuous ψ) : (h (y + u) - h y - f y) ψ = cs k K 0 y * (dif u (σ (cs k D 0 * ψ)) y - f y (cs k D 0 * ψ)) := by
      rw [(o y).congr (φ := cs k D 0 * ψ) (ψ := ψ) (fun y m => by simp [cs_zero (ld m)]) (continuous_cs.mul c) c]
      simp only [Meas.sub_apply, eq _ ψ c, uk y]
      by_cases n : y ∈ K
      · simp [cs_zero n, dif]
      · simp [cs, n, image_eq_zero_of_notMem_tsupport fun m => n (l (.inr (.inl m)))]
    intro y; ext ψ c; rw [this _ ψ c, this _ ψ c]; exact (uk.nsmul m).mul (cu c).2.2 y

def Generates (s : Finset U) : Prop := ∀ C : AddSubgroup U, IsClosed (C : Set U) → (∀ u ∈ s, ∃ n : ℕ, n ≠ 0 ∧ n • u ∈ C) → (C : Set U) ∈ 𝓝 0

theorem CompactlySupportedMeasureFamilies.ex (p : ℕ) [hp : Fact p.Prime] [CharP k p] [Module (ZMod p) (CompactlySupportedMeasureFamilies U k)] {G W N : Type} [Group G] [AddCommGroup N] [Module k N]
    {X : CarrierData k G W (CompactlySupportedMeasureFamilies U k) N} {A : Subgroup G} (ce : X.Central A) (τ : G → U) (ρ : ∀ a ∈ A, ∀ f, (X.ρ a f).1 = fun y => f.1 (y + τ a))
    (σ : ∀ a ∈ A, ∀ y, X.σ a y = y) {s : Finset U} (ge : Generates s) (su : ∀ u ∈ s, ∃ a ∈ A, τ a = u) {D : AddSubgroup (CompactlySupportedMeasureFamilies U k)}
    (hD : ∀ f, f ∈ D ↔ IsPer f.1) : X.IsRelativelyExact A (fun _ => D) ⊤ := by
  let B (s : Finset U) : AddSubgroup (CompactlySupportedMeasureFamilies U k) := .ofSub {f | ∀ u ∈ s, ∃ n : ℕ, n ≠ 0 ∧ Periodic f.1 (n • u)} ⟨0, fun _ _ => ⟨1, one_ne_zero, fun _ => rfl⟩⟩
    fun f a g b u m => by
      obtain ⟨n, n0, a⟩ := a u m
      obtain ⟨r, r0, b⟩ := b u m
      exact ⟨n * r, mul_ne_zero n0 r0, Periodic.add (by rw [mul_nsmul]; exact a.nsmul r) (by rw [mul_smul]; exact (b.nsmul n).comp Neg.neg)⟩
  have st (s : _) : ∀ a ∈ A, ∀ f ∈ B s, X.ρ a f ∈ B s := fun a h f b u m => (b u m).imp fun n k => ⟨k.1, ρ a h f ▸ k.2.add_const _⟩
  obtain rfl : D = B s := AddSubgroup.ext fun f => (hD f).trans ⟨fun h u _ => absorb_one u h, ge (periods f.1) (by
    change IsClosed {t | ∀ y, f.1 (y + t) = f.1 y}
    simp only [Meas.ext_iff, Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun ψ => isClosed_iInter fun c => isClosed_eq ((f.2.1.1 ψ c).comp (by fun_prop)) continuous_const)⟩
  clear hD ge
  induction s using Finset.induction with
  | empty => exact .of_le fun _ _ _ _ m => by simp at m
  | insert u s _ ih =>
    obtain ⟨⟨a, ha, rfl⟩, su'⟩ := (forall_mem_insert _ _ _).1 su
    have le : B (insert (τ a) s) ≤ B s := fun f h u m => h u (mem_insert_of_mem m)
    refine (ce.ex_of_bijective p ha (σ _ (inv_mem ha)) le (st _) (st _) (fun f b h => (forall_mem_insert _ _ _).2 ⟨?_, b⟩) fun f b => ?_).trans (ih su') (fun _ => le) le_top
    · obtain ⟨n, n0, h⟩ := h _ (mem_insert_self _ _)
      rw [Submodule.coe_sub, ρ a ha] at h
      have pe : Periodic (fun y => f.1 (y + n • τ a) - f.1 y) (τ a) := fun y => by
        simpa only [Pi.sub_apply, add_right_comm y (τ a)] using sub_eq_sub_iff_sub_eq_sub.1 (h y)
      refine ⟨p * n, mul_ne_zero hp.1.ne_zero n0, fun y => ?_⟩
      have := sum_range_sub (fun j : ℕ => f.1 (y + j • n • τ a)) p
      simp only [succ_nsmul, ← add_assoc, (pe.nsmul n).nsmul _ y] at this
      simpa [mul_smul, sub_eq_zero] using this.symm
    · choose! n n0 pe using b
      obtain ⟨h, m, t, e⟩ := CompactlySupportedMeasureFamilies.exists_dif f.2 (τ a) (s.finite_toSet.image fun u => n u • u) (Set.image_subset_iff.2 pe)
      have hb : ⟨h, m⟩ ∈ B s := fun u m => ⟨_, n0 u m, t ⟨u, m, rfl⟩⟩
      refine ⟨_, hb, (forall_mem_insert _ _ _).2 ⟨?_, (B s).sub_mem (sub_mem (st _ a ha _ hb) hb) fun u m => ⟨_, n0 u m, pe u m⟩⟩⟩
      rw [Submodule.coe_sub, Submodule.coe_sub, ρ a ha]; exact e

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
