import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.EtaleFibreStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.FixedPointFactorization

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointTrace

open Polynomial PadicSections.G.TrFibA PadicSections.G.TrFibB PadicSections.G.TrFibC PadicSections.G.TrFib2B PadicSections.G.TrFib2C

theorem fixedPointFibreTrace_holds : PadicSections.G.GeoOfTrU.TrFib2 := by
  intro R _ _ _ p f e hp hf he hm hQ G hG hu φ hφ b
  classical
  have : Module.Free R (AdjoinRoot G) := Module.Free.of_basis (AdjoinRoot.powerBasis' hG).basis
  have : Module.Finite R (AdjoinRoot G) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hG).basis
  have : Finite (AdjoinRoot G →ₐ[R] R) :=
    Finite.of_injective (fun x => rt x) (fun x y h => hom_ext x y h)
  let : Fintype (AdjoinRoot G →ₐ[R] R) := Fintype.ofFinite _
  set Fx := Finset.univ.filter (fun x : AdjoinRoot G →ₐ[R] R => x.comp φ.toAlgHom = x) with hFx
  set Nx := Finset.univ.filter (fun x : AdjoinRoot G →ₐ[R] R => ¬ x.comp φ.toAlgHom = x)
  have hset : {x : AdjoinRoot G →ₐ[R] R | x.comp φ.toAlgHom = x} = (Fx : Set _) := by
    ext x; simp [Fx]
  rw [hset, finsum_mem_coe_finset, ← twistedTraceMap_apply]
  set θ := AdjoinRoot.root G
  set s := ∑ x ∈ Fx, idem x
  set t := ∑ x ∈ Nx, idem x
  have hfix : ∀ x ∈ Fx, ∀ c, x (φ c) = x c := fun x hx c =>
    congrArg (fun y => y c) (Finset.mem_filter.mp hx).2
  have hs : twistedTraceMap φ (b * s) = ∑ x ∈ Fx, x b := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl
      (fun x hx => tau_idem φ x (idem x) (mul_idem x) (pt_idem x hu) (hfix x hx) b)
  have ht : twistedTraceMap φ (b * t) = 0 := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero (fun x hx => tau_other hu φ x (Finset.mem_filter.mp hx).2 b)
  have hst : s + t = ∑ x : AdjoinRoot G →ₐ[R] R, idem x :=
    Finset.sum_filter_add_sum_filter_not Finset.univ _ idem
  have hprod : ∏ x : AdjoinRoot G →ₐ[R] R, (1 - idem x) = 1 - ∑ x, idem x :=
    PadicSections.G.FibreTraceIdempotents.one_sub_sum idem
      (fun x y hxy => idem_mul_other x y (unit_diff hu x y hxy)) Finset.univ
  set fe := 1 - ∑ x : AdjoinRoot G →ₐ[R] R, idem x with hfedef
  have hfid : fe * fe = fe := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    have h := idem_sq x hu
    linear_combination h
  choose k hk using fun x : AdjoinRoot G →ₐ[R] R => one_sub_idem x hu
  set M := ∏ x : AdjoinRoot G →ₐ[R] R, k x
  set Pf := ∏ x ∈ Fx, (θ - algebraMap R (AdjoinRoot G) (rt x))
  set Pn := ∏ x ∈ Nx, (θ - algebraMap R (AdjoinRoot G) (rt x))
  have hPM : fe = Pf * Pn * M := by
    rw [← hprod, Finset.prod_filter_mul_prod_filter_not, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun x _ => hk x)
  obtain ⟨W, hWu, d, hd⟩ := frob_factor2 hu p f e hp hf he hm hQ φ hφ
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨Wi, hWi⟩ := hWu.exists_right_inv
  set A := Wi * (Pn * M)
  set D := -(Wi * (Pn * M) * (d + c))
  have hf1 : fe = A * (φ θ - θ) + (p : AdjoinRoot G) * D := by
    rw [hPM]
    linear_combination (-(Pf * Pn * M)) * hWi - (Wi * (Pn * M)) * hc - (Wi * (Pn * M)) * hd
  have hpm : (p : R) ∈ IsLocalRing.maximalIdeal R := by rw [hm]; exact Ideal.subset_span rfl
  have hnil : IsNilpotent ((p : AdjoinRoot G) * D) := by
    obtain ⟨n, hn⟩ := nil_of_mem hpm
    refine ⟨n, ?_⟩
    rw [mul_pow, ← map_natCast (algebraMap R (AdjoinRoot G)), ← map_pow, hn, map_zero, zero_mul]
  obtain ⟨v, hv⟩ := hnil.isUnit_one_sub.exists_left_inv
  have h5 : fe * (1 - (p : AdjoinRoot G) * D) = fe * A * (φ θ - θ) := by
    linear_combination fe * hf1 - hfid
  have hf2 : fe = (v * fe * A) * (φ θ - θ) := by
    calc fe = v * (1 - (p : AdjoinRoot G) * D) * fe := by rw [hv, one_mul]
      _ = v * (fe * (1 - (p : AdjoinRoot G) * D)) := by ring
      _ = (v * fe * A) * (φ θ - θ) := by rw [h5]; ring
  have hb : b = b * s + b * t + b * fe := by
    rw [hfedef, ← hst]; ring
  calc twistedTraceMap φ b = twistedTraceMap φ (b * s) + twistedTraceMap φ (b * t) + twistedTraceMap φ (b * fe) := by
        rw [← map_add, ← map_add, ← hb]
    _ = ∑ x ∈ Fx, x b + 0 + 0 := by rw [hs, ht, hf2, ← mul_assoc, tau_kill]
    _ = ∑ x ∈ Fx, x b := by rw [add_zero, add_zero]

end FixedPointTrace
end G
end PadicSections
