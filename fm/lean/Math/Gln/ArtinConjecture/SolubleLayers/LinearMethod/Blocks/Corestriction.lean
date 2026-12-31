import Mathlib
open Topology
namespace ArtinSoluble.L.Blk.Corestriction₃
variable {R G U M N : Type} [CommRing R] [Group G] [Group U] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (a : Representation R G M) (φ : U →* G)

theorem exists_out (x : G) : ∃ u, (x : G ⧸ φ.range).out = x * φ u := by
  obtain ⟨⟨_, u, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul φ.range x
  exact ⟨u, e⟩

variable [Fintype (G ⧸ φ.range)]

theorem sum_mul (f : G → M) (h : ∀ x u, f (x * φ u) = f x) (g : G) : ∑ q : G ⧸ φ.range, f (g * q.out) = ∑ q : G ⧸ φ.range, f q.out :=
  Fintype.sum_bijective _ (MulAction.bijective g) _ _ fun q => (exists_out φ (g * q.out)).elim fun u e => by
    rw [← h _ u, ← e]; exact congrArg (f ·.out) (MulAction.Quotient.mk_smul_out _ g q)

theorem sum_one (f : G → M) (h : ∀ x ∉ φ.range, f x = 0) {m} (e : ∀ u, f (φ u) = m) : ∑ q : G ⧸ φ.range, f q.out = m := by
  obtain ⟨u, k⟩ := exists_out φ 1
  rw [Fintype.sum_eq_single ((1 : G) : G ⧸ φ.range) fun q n => h _ fun m => n (q.out_eq'.symm.trans (QuotientGroup.eq.2 (by rwa [mul_one, inv_mem_iff]))),
    k, one_mul, e]

theorem trace_cob (e : M →+ M) (eq : ∀ u m, e (a (φ u) m) = a (φ u) (e m)) {z : G → M} (hz : ∀ g h, z (g * h) = z g + a g (z h)) (m : M)
    (hm : ∀ u, e (z (φ u)) = a (φ u) m - m) : ∃ y, ∀ g, a g y - y = ∑ q : G ⧸ φ.range, a q.out (e (a q.out⁻¹ (z g))) := by
  refine ⟨∑ q : G ⧸ φ.range, a q.out (e (z q.out⁻¹) + m), fun g => ?_⟩
  nth_rw 1 [← sum_mul φ (fun x => a x (e (z x⁻¹) + m)) (fun x u => by
    rw [mul_inv_rev, ← map_inv, hz, map_add e, hm, eq]; simp; abel) g⁻¹]
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by simp [hz]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace U] [TopologicalSpace M] [IsTopologicalAddGroup M] [TopologicalSpace N]
  (o : IsOpenEmbedding φ) (ct : ∀ g, Continuous (a g))
include o ct

theorem exists_cor {c : U → M} (cc : Continuous c) (hc : ∀ u v, c (u * v) = c u + a (φ u) (c v)) : ∃ (r : G → U) (z : G → M),
    (Continuous z ∧ ∀ g h, z (g * h) = z g + a g (z h)) ∧ (∀ u g, r (φ u * g) = u * r g) ∧
      ∀ g, z g = ∑ q : G ⧸ φ.range, a q.out (c (r (q.out⁻¹ * g)) - c (r q.out⁻¹)) := by
  choose r e using fun g : G => exists_out φ g⁻¹
  have e := fun g => (eq_inv_mul_iff_mul_eq.1 (e g)).symm
  have := QuotientGroup.discreteTopology (N := φ.range) o.isOpen_range
  have cr : Continuous r := o.continuous_iff.2 ((continuous_id.mul ((continuous_of_discreteTopology (f := fun q : G ⧸ φ.range => q.out)).comp
    (continuous_quot_mk.comp continuous_inv))).congr fun g => (e g).symm)
  have mul : ∀ u g, r (φ u * g) = u * r g := fun u g => o.injective (by
    rw [map_mul, e, e, mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (φ.range.inv_mem ⟨u, rfl⟩), mul_assoc])
  refine ⟨r, fun g => ∑ q : G ⧸ φ.range, a q.out (c (r (q.out⁻¹ * g)) - c (r q.out⁻¹)),
    ⟨continuous_finsetSum _ fun q _ => (ct _).comp (by fun_prop), fun g h => ?_⟩, mul, fun _ => rfl⟩
  dsimp only
  rw [← sum_mul φ (fun x => a x (c (r (x⁻¹ * h)) - c (r x⁻¹))) (fun x u => by
    rw [mul_inv_rev, ← map_inv, mul_assoc, mul, mul]; simp [hc]) g⁻¹, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by simp [mul_assoc]

theorem res_cor {c : U → M} (cc : Continuous c) (hc : ∀ u v, c (u * v) = c u + a (φ u) (c v)) (k : G → U → U)
    (hk : ∀ x u, x⁻¹ * φ u = φ (k x u) * x⁻¹) : ∃ (z : G → M) (m : M), (Continuous z ∧ ∀ g h, z (g * h) = z g + a g (z h)) ∧
      ∀ u, a (φ u) m - m = z (φ u) - ∑ q : G ⧸ φ.range, a q.out (c (k q.out u)) := by
  obtain ⟨r, z, h, mul, e⟩ := exists_cor a φ o ct cc hc
  refine ⟨z, ∑ q : G ⧸ φ.range, a q.out (c (r q.out⁻¹)), h, fun u => ?_⟩
  rw [e, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hk, mul, hc, ← eq_mul_inv_iff_mul_eq.1 (hk _ _)]; simp; abel

theorem shapiro (b : Representation R U N) (π : M →+ N) (eq : ∀ u m, π (a (φ u) m) = b u (π m)) (inj : ∀ m, (∀ g, π (a g m) = 0) → m = 0)
    (Θ : (G ⧸ φ.range → N) → M) (cΘ : Continuous Θ) (hΘ : ∀ y q, π (a q.out⁻¹ (Θ y)) = y q) :
    (∀ z : G → M, (∀ g h, z (g * h) = z g + a g (z h)) → ∀ n, (∀ u, b u n - n = π (z (φ u))) → ∃ m, ∀ g, a g m - m = z g) ∧
    ∀ c : U → N, Continuous c → (∀ u v, c (u * v) = c u + b u (c v)) →
      ∃ (z : G → M) (n : N), (Continuous z ∧ ∀ g h, z (g * h) = z g + a g (z h)) ∧ ∀ u, b u n - n = π (z (φ u)) - c u := by
  classical
  have ext : ∀ {m m'}, (∀ g, π (a g m) = π (a g m')) → m = m' := fun h => sub_eq_zero.1 (inj _ (by simp [h]))
  obtain ⟨ι, cι, i1, i0⟩ : ∃ ι : N → M, Continuous ι ∧ (∀ n, π (ι n) = n) ∧ ∀ g ∉ φ.range, ∀ n, π (a g (ι n)) = 0 := by
    have q : G ⧸ φ.range := default
    refine ⟨fun n => a q.out⁻¹ (Θ (Pi.single q n)), (ct _).comp (cΘ.comp (continuous_single (A := fun _ => N) q)), by simp [hΘ], fun g h n => ?_⟩
    obtain ⟨u, e⟩ := exists_out φ (q.out * g⁻¹)
    have := congrArg (b u) (hΘ (Pi.single q n) (q.out * g⁻¹ : G))
    rw [Pi.single_eq_of_ne fun e => h (by simpa using QuotientGroup.eq.1 (e.trans q.out_eq'.symm)), ← eq, e] at this
    simpa using this
  obtain ⟨ι, rfl⟩ : ∃ j : N →+ M, j = ι := ⟨.mk' ι fun x y => ext fun g => by
    obtain ⟨u, rfl⟩ | h := em (g ∈ φ.range); exacts [by simp [eq, i1], by simp [i0 g h]], rfl⟩
  have ie : ∀ u n, ι (b u n) = a (φ u) (ι n) := fun u n => ext fun g => by
    obtain ⟨u, rfl⟩ | h := em (g ∈ φ.range)
    · simp [eq, i1]
    · simpa [i0 g h] using (i0 (g * φ u) (mt (φ.range.mul_mem_cancel_right ⟨u, rfl⟩).1 h) n).symm
  refine ⟨fun z hz n h => ?_, fun c cc hc => ?_⟩
  · refine (trace_cob a φ (ι.comp π) (by simp [eq, ie]) hz (ι n) (by simp [← h, ie])).imp fun y h g => (h g).trans (ext fun k => ?_)
    rw [← sum_mul φ (fun x => a x (ι.comp π (a x⁻¹ (z g)))) (fun x u => by
      simp only [mul_inv_rev, ← map_inv, map_mul, Module.End.mul_apply, AddMonoidHom.comp_apply, eq, ie]; simp) k⁻¹]
    simpa using sum_one φ (fun x => π (a x (ι (π (a x⁻¹ (a k (z g))))))) (fun x h => i0 x h _) (m := π (a k (z g))) fun u => by
      rw [eq, i1, ← eq]; simp
  obtain ⟨r, z, h, mul, e⟩ := exists_cor a φ o ct (cι.comp cc) (by simp [hc, ie])
  refine ⟨z, c (r 1), h, fun u => ?_⟩
  have m1 : ∀ u, r (φ u) = u * r 1 := fun u => by simpa using mul u 1
  rw [e, map_sum, eq_sub_iff_add_eq]
  refine (sum_one φ (fun x => π (a x (ι (c (r (x⁻¹ * φ u))) - ι (c (r x⁻¹))))) (fun x h => by simp [i0 x h]) fun v => ?_).symm
  rw [← map_inv, mul, m1, m1, eq]; simp [i1, hc]; abel

end ArtinSoluble.L.Blk.Corestriction₃
