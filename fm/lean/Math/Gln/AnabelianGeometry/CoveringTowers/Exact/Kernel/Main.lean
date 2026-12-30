import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Nonvanishing
import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Relations

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters Kernel Tower.Profinite

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem kernelStep (h : Setting ρ Φ) : KernelStep Φ := by
  refine fun O => ⟨fun s hs => (exists_johnson_ne_zero h O hs).imp fun c hc =>
    ⟨hc.1, infinite_range_johnson h.two_le hc.1.1 hc.2⟩, fun s t hst => ?_⟩
  obtain ⟨R, mem⟩ : ∃ R : Submodule (ZMod p) (DualModule Φ × DualModule Φ), ∀ r, r ∈ R ↔
      ∀ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup, johnson c s r.1 = johnson c t r.2 :=
    ⟨⨅ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup,
      LinearMap.eqLocus (johnson c s ∘ₗ .fst _ _ _) (johnson c t ∘ₗ .snd _ _ _), by simp⟩
  obtain ⟨N, hN⟩ := exists_openNormal_subset
    (Filter.inter_mem O.mem_nhds_one (s.eventually_act_eq.and t.eventually_act_eq))
  have key (a b : ZMod p) (H : ∀ η, (a • η, b • η) ∈ R) : a = 0 ∧ b = 0 := by
    refine hst.eq_zero_of_pair' (by_contra fun hn => ?_)
    obtain ⟨c, hc, hn⟩ := exists_johnson_ne_zero h O (sub_ne_zero.2 hn)
    exact hn (LinearMap.ext fun η => by simpa [sub_eq_zero] using (mem _).1 (H η) c hc)
  refine (finite_of_stable_relation h N.toOpenSubgroup (R := R) (fun e he r hr => (mem _).2 fun c hc => ?_)
    (by simpa using key 1 0) fun c => by simpa using key c 1).subset fun η => .imp fun η' => (mem (η', η)).2
  obtain ⟨hO, hs, ht⟩ := hN he
  have hC := (magnusKernel_normal Φ).conj_mem' c hc.1 e
  have := congrArg (act e) ((mem r).1 hr _ ⟨hC, O.mul_mem (O.mul_mem (O.inv_mem hO) hc.2) hO⟩)
  rw [← johnson_conj hC, ← johnson_conj hC, hs, ht] at this
  simpa [mul_assoc] using this

end MainClauses.AnabelianReciprocity.Tower.Exact
