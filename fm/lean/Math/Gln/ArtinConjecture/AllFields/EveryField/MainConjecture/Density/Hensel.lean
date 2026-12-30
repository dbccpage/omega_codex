import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Flag.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Hensel.Newton
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Hensel.Order
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev}

theorem hensel {σ κ O O' : Type} [Fintype σ] [Fintype κ] [CommRing O] [IsCNL O] [IsDomain O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    [CommRing O'] [IsCNL O'] [IsDomain O'] (ι : O →+* O') [IsLocalHom ι] (inj : Function.Injective ι) (z : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] O) [IsLocalHom z]
    {f : κ → MvPowerSeries σ ℤ_[p]} {f' : ℕ → κ → MvPowerSeries σ ℤ_[p]} (lim : ∀ k, Conv (f' · k) (f k)) (zero : ∀ k, z (f k) = 0)
    (indep : ∀ a : κ → O', (∀ d, Flag.Der (ι.comp z.toRingHom) d → ∑ k, a k * d (f k) = 0) → a = 0) :
    ∃ z' : ℕ → MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] O, (∀ m, IsLocalHom (z' m)) ∧ (∀ᶠ m in NatHyperfilter, ∀ k, z' m (f' m k) = 0) ∧ ∀ a, Conv (z' · a) (z a) := by
  classical
  have : IsLocalHom z.toRingHom := ⟨fun a u => isUnit_of_map_unit z a u⟩
  let J : Matrix κ σ O := fun k i => z (CompatibilityTheory.MvPowerSeries.pderiv ℤ_[p] i (f k))
  obtain ⟨P, c, c0, JP⟩ := HenselNewtonIteration.right_inverse J fun a ha => by
    have := indep (fun k => ι (a k)) fun d hd => by
      simp only [HenselNewtonIteration.der_eq (ι.comp z.toRingHom) hd (f _), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [RingHom.comp_apply, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
      rw [show ∑ k, a k * z.toRingHom (CompatibilityTheory.MvPowerSeries.pderiv ℤ_[p] i (f k)) = 0 from congrFun ha i, map_zero, zero_mul]
    exact funext fun k => inj ((congrFun this k).trans (map_zero ι).symm)
  obtain ⟨N, hN⟩ := HenselNewtonIteration.pow_le_span p (mul_ne_zero c0 c0)
  have : Nonempty {v : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] O // IsLocalHom v} := ⟨⟨z, ‹_›⟩⟩
  obtain ⟨v, hv⟩ := HenselNewtonIteration.diagonal (fun e m (v : {v : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] O // IsLocalHom v}) =>
      (∀ k, v.1 (f' m k) = 0) ∧ ∀ a, v.1 a - z a ∈ maximalIdeal O ^ e)
    (fun e e' m v le h => ⟨h.1, fun a => Ideal.pow_le_pow_right le (h.2 a)⟩) fun e =>
      (eventually_all.2 fun k => lim k (N + (e + 1) + 1)).mono fun m hm => by
        have hJ : ∀ k i, z (CompatibilityTheory.MvPowerSeries.pderiv ℤ_[p] i (f' m k)) - J k i ∈ Ideal.span {c} * maximalIdeal O := fun k i => by
          have a := HenselNewtonIteration.pderiv_pow_mem z i _ _ (hm k)
          rw [map_sub, map_sub] at a
          refine Ideal.mul_mono (hN.trans ((Ideal.span_singleton_le_span_singleton).2 (dvd_mul_right c c)))
            (Ideal.pow_le_self (Nat.succ_ne_zero e)) ?_
          rwa [← pow_add]
        have res : ∀ k, z (f' m k) ∈ Ideal.span {c * c} * maximalIdeal O ^ (e + 1) := fun k => by
          have a := HenselNewtonIteration.map_pow_mem z _ _ (hm k)
          rw [map_sub, zero, sub_zero] at a
          refine Ideal.mul_mono hN le_rfl ?_
          rw [← pow_add]
          exact Ideal.pow_le_pow_right (Nat.le_succ _) a
        obtain ⟨w, hw, root, close⟩ := HenselNewtonIteration.newton z (f' m) J P c JP hJ res
        exact ⟨⟨w, hw⟩, root, fun a => Ideal.pow_le_pow_right (Nat.le_succ e) (close a)⟩
  exact ⟨fun m => (v m).1, fun m => (v m).2, (hv 0).mono fun m h => h.1, fun a e => (hv e).mono fun m h => h.2 a⟩

end ArtinAllFields.EF.MC.ParallelDensity
