import Gln.GaussianModel.Cohomology.Weil.Frobenius
import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusFlat
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Rank

namespace RamanujanBound.Variety.Map.IsFrobenius

variable {k : Type} [Field k] {X : Variety k} {q d : ℕ} {Φ : Map X X} (h : Φ.IsFrobenius q)
include h

theorem deg_injective : Function.Injective Φ.deg := fun _ _ e => nsmul_right_injective h.primePow.ne_zero (by simpa only [h.deg_eq] using e)

theorem exists_eq_pow (a : X.A) : ∃ b, Φ.ring b = a ^ q := by
  have add (a a' : X.A) : (∃ b, Φ.ring b = a ^ q) → (∃ b, Φ.ring b = a' ^ q) → ∃ b, Φ.ring b = (a + a') ^ q :=
    fun ⟨b, e⟩ ⟨b', e'⟩ => ⟨b + b', by rw [map_add, e, e', h.add_pow]⟩
  refine X.O.induction (fun g a m => ?_) add a
  refine Submodule.span_induction (fun a m => ⟨a, m.2⟩) ⟨0, by simp [h.primePow.ne_zero]⟩ (fun a b _ _ => add a b) ?_ (h.le_span g m)
  rintro c a - ⟨b, e⟩
  exact ⟨algebraMap k _ c ^ q * b, by simp [h.linear.commutes, e, Algebra.smul_def, mul_pow]⟩

variable [X.Projective]

theorem mem_of_map_mem {a : X.A} (m : ∀ y : X.Point, Φ.ring a ∈ y.ideal) (x : X.Point) : a ∈ x.ideal := by
  let N := X.vanishing .univ
  have mono : Monotone fun n : ℕ => N.comap (Φ.ring ^ n) := monotone_nat_of_le_succ fun n a m => by
    rw [Ideal.mem_comap, pow_succ']
    exact mem_vanishing.2 fun y _ => core_le (I := y.ideal.comap Φ.ring) (mem_vanishing.1 m (Φ.pt y) trivial)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherianRing X.A) ⟨_, mono⟩
  obtain ⟨b, e⟩ := (h.iter n.succ_ne_zero).exists_eq_pow a
  rw [iter_ring] at e
  have : b ∈ N.comap (Φ.ring ^ (n + 1 + 1)) := by
    rw [Ideal.mem_comap, pow_succ', RingHom.coe_mul, Function.comp_apply, e, map_pow]
    exact N.pow_mem_of_mem (mem_vanishing.2 fun y _ => m y) _ (pow_pos h.primePow.pos _)
  exact x.isPrime.mem_of_pow_mem _ (e ▸ mem_vanishing.1 (((hn (n + 1 + 1) (by omega)).symm.trans (hn (n + 1) (by omega))).le this) x trivial)

theorem surjective : Function.Surjective Φ.pt := fun x => have := h.linear; Φ.mem_range_pt.2 fun _ m => h.mem_of_map_mem m x

theorem finite : Φ.ring.Finite := by
  refine RingHom.IsIntegral.to_finite (fun a => ?_) (.of_comp_finiteType (f := algebraMap k X.A) ?_)
  · obtain ⟨b, e⟩ := h.exists_eq_pow a
    exact ⟨_, Polynomial.monic_X_pow_sub_C b h.primePow.ne_zero, by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, e, sub_self]⟩
  · rw [show Φ.ring.comp (algebraMap k X.A) = algebraMap k X.A from RingHom.ext h.linear.commutes]
    exact RingHom.finiteType_algebraMap.2 inferInstance

theorem affine : Φ.Affine :=
  let ⟨_, p, gen⟩ := X.exists_polarises_generated; Φ.affine_of_polarises gen (h.deg_eq _ ▸ p.nsmul h.primePow.ne_zero)

theorem finite_push : Module.Finite X.A (Φ.push X.O) := by
  have {Y : Variety k} (f : Map Y X) (F : f.ring.Finite) (i : Function.Injective f.deg) : Module.Finite X.A (f.push Y.O) := by
    algebraize [f.ring]
    exact .of_injective (⟨(f.fromPush Y.O).toAddHom, (f.fromPush Y.O).map_smulₛₗ⟩ : f.push Y.O →ₗ[X.A] Y.A) (f.fromPush_injective _ i)
  exact this Φ h.finite h.deg_injective

variable [PerfectField k] [sm : X.IsSmooth]

theorem bundleOfRank (pure : X.PureDim d) : X.BundleOfRank (Φ.push X.O) (q ^ d) := by
  suffices ∀ x : X.Point, Module.Flat x.Ring (x.Stalk (Φ.push X.O)) ∧ x.freeRank (Φ.push X.O) = q ^ d from
    ⟨⟨h.finite_push, fun x _ => (this x).1⟩, fun x => (this x).2⟩
  refine h.surjective.forall.2 fun y => ?_
  obtain ⟨p, n, _, _, rfl⟩ := h.exists_char
  have reg := sm.out.regular
  obtain ⟨d', B, hs, -⟩ := y.exists_pBasis p (reg y (by simp))
  obtain rfl : d' = d := let ⟨η, l, m⟩ := y.exists_isMin_le; (B.eq_dim_of_isMin m (hs <| l ·)).trans (pure η m)
  choose τ hτ using h.exists_eq_pow
  have root (a : X.A) : ∃ b, b ^ p ^ n = Φ.ring a := by
    have add (a a' : X.A) : (∃ b, b ^ p ^ n = Φ.ring a) → (∃ b, b ^ p ^ n = Φ.ring a') → ∃ b, b ^ p ^ n = Φ.ring (a + a') :=
      fun ⟨b, e⟩ ⟨b', e'⟩ => ⟨b + b', by rw [map_add, h.add_pow, e, e']⟩
    refine X.O.induction (fun g a m => ?_) add a
    refine Submodule.span_induction (fun a m => ⟨a, m.2.symm⟩) ⟨0, by simp only [zero_pow h.primePow.ne_zero, map_zero]⟩ (fun a b _ _ => add a b) ?_
      (h.le_span g m)
    rintro c a - ⟨b, e⟩
    obtain ⟨c, rfl⟩ := (bijective_iterateFrobenius k p n).2 c
    exact ⟨algebraMap k _ c * b, by simp [h.linear.commutes, e, Algebra.smul_def, mul_pow, iterateFrobenius_def]⟩
  choose σ hσ using root
  have out : τ (B.s.val ^ (B.b + d')) ∉ (Φ.pt y).ideal := fun m =>
    hs (y.isPrime.mem_of_pow_mem _ (y.isPrime.mem_of_pow_mem _ (hτ _ ▸ Ideal.mem_comap.1 (core_le m))))
  let u := Finsupp.linearCombination X.A fun α : Fin d' → Fin (p ^ n) => Φ.toPush X.O (d' • B.s.deg) ⟨_, h.deg_eq _ ▸ B.monomial_mem α⟩
  have hu (c) : Φ.fromPush X.O (u c) = ∑ α, Φ.ring (c α) * B.s.monomial B.u α := by simp [u, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have inj : Function.Injective ((Φ.pt y).stalkMap u) := Point.injective_iff.2 fun c e => by
    have := reg.isDomain (x := Φ.pt y) (by simp) le_rfl
    obtain ⟨t, ti, nt⟩ := (Φ.pt y).exists_form
    have : ∀ α, c α ∈ (Φ.pt y).killed X.A := fun α => by
      have : σ (c α) * B.s.val ^ (B.b + d') = 0 := by simpa [hu, ← hσ, B.θ_mul, B.θ_monomial] using congr(B.θ α (Φ.fromPush X.O $e))
      have : τ (B.s.val ^ (B.b + d')) * c α ∈ X.vanishing .univ := mem_vanishing.2 fun x _ => h.mem_of_map_mem (fun _ => by
        rw [map_mul, hτ, ← hσ, ← mul_pow, mul_comm, this, zero_pow h.primePow.ne_zero]; exact zero_mem _) x
      have : IsNilpotent _ := (zeros_subset_iff (I := ⊥)).1 (by simp [zeros_vanishing]) (Ideal.mul_mem_mul this ti)
      obtain ⟨a, e⟩ := (IsLocalization.map_eq_zero_iff (Φ.pt y).ideal.primeCompl _ _).1 (this.map (algebraMap X.A (Φ.pt y).Ring)).eq_zero
      exact Point.killed_of_smul out (Point.killed_of_smul nt ⟨a, a.2, by simp only [smul_eq_mul]; linear_combination e⟩)
    rw [← Point.mem_killed, ← c.sum_single]
    exact Submodule.sum_mem _ fun α _ => Point.map_killed (Finsupp.lsingle α) (this α)
  have surj : Function.Surjective ((Φ.pt y).stalkMap u) := Point.surjective_iff.2 fun f => ⟨_, out, by
    induction f using Mod.induction with
    | mem g f m =>
      refine ⟨Finsupp.equivFunOnFinite.symm fun α => τ (B.θ α (Φ.fromPush X.O f)), Φ.fromPush_injective _ h.deg_injective ?_⟩
      simpa [hu, hτ] using B.sum_θ n (g := g) (h.deg_eq g ▸ Φ.fromPush_mem m)
    | add f f' a b => rw [smul_add]; exact u.range.add_mem a b⟩
  have F := X.bundleOfRank_free (Fin d' → Fin (p ^ n))
  have := F.flat (Φ.pt y) trivial
  let e := (LinearEquiv.ofBijective _ ⟨inj, surj⟩).symm
  exact ⟨.of_linearEquiv e, e.finrank_eq.trans ((F.rank _).trans (by simp))⟩

end RamanujanBound.Variety.Map.IsFrobenius
