import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
namespace ArtinSoluble.D
open IsLocalRing R

theorem isCont_jet {O T A X : Type} [CommRing O] [IsLocalRing O] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [CommRing A]
    [Algebra O T] [Algebra O A] [TopologicalSpace X] (o : T →ₐ[O] O) (f : T →ₐ[O] A) (nil : ∀ t, o t = 0 → IsNilpotent (f t))
    (hk : ∀ t, f t = 0 → o t = 0) {h : X → T} (c : IsCont T h) : IsCont O fun x => f (h x) := by
  have s := Ideal.Quotient.mk_surjective (I := RingHom.ker f)
  have os : Function.Surjective o := fun a => ⟨_, o.commutes a⟩
  have : Module.Finite O (T ⧸ RingHom.ker f) := Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.liftₐ (RingHom.ker f) o hk)
    (fun a => ⟨_, AlgHom.commutes _ a⟩) (s.forall.2 fun t ht => (nil t ht).imp fun n e =>
      (Ideal.Quotient.eq_zero_iff_mem (a := t ^ n)).2 ((map_pow f t n).trans e)) (IsNoetherian.noetherian _)
  have fg : (LinearMap.range f.toLinearMap).FG := Module.Finite.iff_fg.1 (Module.Finite.equiv (Ideal.quotientKerEquivRange f).toLinearEquiv)
  refine ⟨_, fg, fun _ => ⟨_, rfl⟩, fun n x => ?_⟩
  obtain ⟨k, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal T) (J := (Ring.jacobson O ^ n).map (algebraMap O T) ⊔ RingHom.ker f)
    (fun t ht => by
      have := IsLocalHom.of_surjective o.toRingHom os
      obtain ⟨m, e⟩ := nil (t - algebraMap O T (o t)) (by simp)
      rw [← sub_add_cancel t (algebraMap O T (o t))]
      refine add_mem ⟨m, Ideal.mem_sup_right ((map_pow f _ m).trans e)⟩ ⟨n, Ideal.mem_sup_left ?_⟩
      rw [← map_pow, ringJacobson_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow (map_nonunit o.toRingHom t ht) n)) (IsNoetherian.noetherian _)
  refine (isCont_self_iff.1 c k x).mono fun y hy => ?_
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (le hy)
  rw [← map_sub, ← e, map_add, RingHom.mem_ker.1 hb, add_zero, ← Submodule.map_top, ← Submodule.map_smul'', Ideal.smul_top_eq_map]
  exact ⟨a, ha, rfl⟩

theorem trace_eq {p : ℕ} [Fact p.Prime] (S : Setting p) {O A : Type} [CommRing O] [IsNoetherianRing O] [CommRing A] [IsLocalRing A] [Algebra O A]
    {ρ ρ' : Det S.GK (ZMod p) A} (c : IsCont O ρ.trace) (c' : IsCont O ρ'.trace) (h : ∀ g, ρ.trace (S.cK g) = ρ.trace g⁻¹)
    (h' : ∀ g, ρ'.trace (S.cK g) = ρ'.trace g⁻¹) (hi : ρ.IrreducibleAt S.cyclotomicCharacterK.ker (maximalIdeal A))
    (fr : ∀ w φ, HeckeFamilyGluing.GoodFrob S w φ → ρ'.trace φ = ρ.trace φ) (g) : ρ'.trace g = ρ.trace g := by
  have h0 : ∀ g, S.cyclotomicCharacterK g = 1 → ρ'.trace g = ρ.trace g := fun g e => (c'.isClosed_eq c).closure_subset (HeckeFamilyGluing.mem_closure S fr e)
  obtain ⟨e, he, hΔ⟩ := hi
  obtain ⟨x, y, hxy, rfl⟩ := (HeckeFamilyGluing.cyc S).split g
  have := Rigid.formula_map (HeckeFamilyGluing.cyc S) (.id A) (t := ρ.trace) h0 he hxy
  rw [Rigid.formula_eq _ h, Rigid.formula_eq _ h', show ρ'.gram e = ρ.gram e from Rigid.gram_map (.id A) h0 he] at this
  exact ((notMem_maximalIdeal.1 hΔ).pow 2).mul_left_cancel this

end ArtinSoluble.D
