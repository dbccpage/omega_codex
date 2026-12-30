import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd.LatticeCount₂
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
variable {A B R W : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] [CommRing R] [AddCommGroup W] [Module R W]
  {F : A × B → W} {μ : A → Set B → R}

theorem integ_eq {Y Z : Type} {μ : Set Y → R} {ν : Set Z → R} {f : Y → W} {g : Z → W} (h : ∀ x ≠ 0, μ (f ⁻¹' {x}) = ν (g ⁻¹' {x})) :
    integ μ f = integ ν g := finsum_congr fun x => by
  by_cases e : x = 0
  · simp [e]
  · rw [h x e]

theorem isSchwartz_slice₂ (h : IsSch .univ F) (a) : IsSch .univ fun b => F (a, b) :=
  h.precomp (Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (g := Prod.mk a) (fun _ => rfl) continuous_snd (by fun_prop))

theorem isSchwartz_curry₂ (h : IsSch .univ F) : IsSch .univ fun a b => F (a, b) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, .intro (h.compact.image continuous_fst) fun a k =>
    funext fun b => image_eq_zero_of_notMem_tsupport fun m => k ⟨_, m, rfl⟩, Set.subset_univ _⟩
  filter_upwards [(h.compact.image continuous_snd).eventually_forall_of_forall_eventually (x₀ := a) (P := fun x b => F (x, b) = F (a, b)) fun b _ =>
    ((h.smooth.eventually_eq (a, b)).and (((isSchwartz_slice₂ h a).smooth.comp_continuous continuous_snd).eventually_eq (a, b))).mono
      fun _ k => k.1.trans k.2.symm] with x k
  ext b
  by_cases m : b ∈ Prod.snd '' tsupport F
  · exact k b m
  · simp only [fun x => image_eq_zero_of_notMem_tsupport (f := F) (x := (x, b)) fun c => m ⟨_, c, rfl⟩]

variable (d : ∀ a, IsDist .univ (μ a)) (sm : ∀ U, IsTest .univ U → IsLocallyConstant (μ · U))
include d sm

theorem isSchwartz_integral (h : IsSch .univ F) : IsSch .univ fun a => integ (μ a) fun b => F (a, b) := by
  refine (isSchwartz_curry₂ h).of_le ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_) fun a e => by rw [e]; exact integ_zero (d a).empty
  have s := isSchwartz_slice₂ h a
  filter_upwards [(isSchwartz_curry₂ h).smooth.eventually_eq a,
    (s.finite.diff (t := {0})).eventually_all.2 fun w m => (sm _ (s.fibre m.2)).eventually_eq a] with x e k
  rw [e]
  refine integ_eq fun w ne => ?_
  by_cases m : w ∈ Set.range fun b => F (a, b)
  · exact k w ⟨m, ne⟩
  · rw [Set.preimage_singleton_eq_empty.2 m, (d _).empty, (d _).empty]

theorem fubini {ν : Set A → R} (dν : IsDist .univ ν) (h : IsSch .univ F) :
    integ (fun U => integ ν fun a => μ a (Prod.mk a ⁻¹' U)) F = integ ν fun a => integ (μ a) fun b => F (a, b) := by
  have s (w : W) (ne : w ≠ 0) : IsSch .univ fun a => μ a (Prod.mk a ⁻¹' (F ⁻¹' {w})) := by
    convert isSchwartz_integral d sm (IsSch.ite (h.fibre ne) (1 : R)) using 2 with a
    exact ((integ_ite (d a).empty _ (1 : R)).trans (mul_one _)).symm
  have e (a) := integ_eq_sum (f := fun b => F (a, b)) (d a).empty (s := h.finite.toFinset) fun _ => h.finite.mem_toFinset.2 ⟨_, rfl⟩
  simp only [e]
  rw [h.integ_eq (by simp only [Set.preimage_empty, (d _).empty, integ_zero dν.empty]), integ_sum dν fun w _ => ?_]
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases z : w = 0
    · simp only [z, smul_zero, integ_zero dν.empty]
    · exact (integ_map dν (s w z) (.toSpanSingleton R W w)).symm
  by_cases z : w = 0
  · simpa only [z, smul_zero] using IsSch.zero
  · exact (s w z).comp (· • w) (zero_smul ..)

omit d sm
theorem extend_test [LocallyCompactSpace B] [TotallyDisconnectedSpace B] {i : A → B} {r : B → A} (ci : Continuous i) (cr : Continuous r)
    (ri : ∀ a, r (i a) = a) {V} (t : IsTest .univ V) : ∃ U, IsTest .univ U ∧ i ⁻¹' U = V := by
  obtain ⟨U, u, le⟩ : ∃ U, IsTest .univ U ∧ i '' V ⊆ U := by
    refine (t.1.image ci).induction_on (p := fun C => ∃ U, IsTest .univ U ∧ C ⊆ U) ⟨∅, .empty, le_rfl⟩ (fun _ _ l ⟨U, a, c⟩ => ⟨U, a, l.trans c⟩)
      (fun _ _ ⟨U, a, c⟩ ⟨U', a', c'⟩ => ⟨_, a.union a', Set.union_subset_union c c'⟩) fun x _ => ?_
    obtain ⟨C, c, m⟩ := exists_compact_mem_nhds x
    obtain ⟨U, o, k, l⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 m
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (o.2.mem_nhds k), U, ⟨c.of_isClosed_subset o.1 l, o.2, Set.subset_univ _⟩, le_rfl⟩
  exact ⟨_, u.inter (t.isClopen.preimage cr), Set.ext fun a => by simpa [ri] using fun m => le ⟨a, m, rfl⟩⟩

theorem kuhn_base {N J : Type} [AddCommGroup N] {g : ℕ} (t : Fin g → N) {c : List (N × J) → W} (cl : ∀ s, cob c s = 0)
    (inv : ∀ i (s : List (N × J)), c (s.map fun x => (t i + x.1, x.2)) = c s) (j j') :
    kuhn c (fun I => (∑ i ∈ I, t i, j)) = kuhn c fun I => (∑ i ∈ I, t i, j') := by
  have := Kron.kuhn_cob (c := c) (v := fun I : Finset (Fin (g + 1)) => (∑ i ∈ I, vecCons 0 t i, if 0 ∈ I then j else j'))
  rw [Kron.kuhn_eq_zero fun s _ _ => cl s, Fin.sum_univ_succ, Finset.sum_eq_zero (s := (.univ : Finset (Fin g))) fun i _ => ?_] at this
  · simpa [sub_eq_zero] using this.symm
  refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
  conv_rhs => rw [← funext (inv i), Kron.kuhn_map]
  simp [i.succ_ne_zero.symm]

end ArtinAllFields.Bd.LatticeCount₂
