import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationFiniteFibres
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

variable {k : Type} [Field k] [NumberField k]

def cut (T : Finset (Pl k)) (x : ℝ × Sys k) : ℝ × Sys k := (x.1, fun v => if v ∈ T then 0 else x.2 v)

theorem ev_cut (T : Finset (Pl k)) (x : ℝ × Sys k) {v : Pl k} (hv : v ∉ T) : ev {cut T x} v = ev {x} v := by
  simp [ev, cut, hv]

theorem isSum_cut {S T : Finset (Pl k)} (hST : S ⊆ T) {x : ℝ × Sys k} (hx : IsSum satakeSystemTheory S {x}) : IsSum satakeSystemTheory T {cut T x} := by
  intro y hy
  rw [Multiset.mem_singleton] at hy
  subst hy
  obtain ⟨⟨f, hf⟩, -⟩ := hx x (Multiset.mem_singleton_self x)
  refine ⟨⟨f, fun v hv => ?_⟩, fun v hv => by simp [cut, hv]⟩
  have := hf v (fun h => hv (hST h))
  simpa [cut, hv] using this

theorem main : SatakeSystems.SatakeSystemAnalyticProperties → IsobaricUniqueness.St_uniq → ProductsFromTransfers.St_fib → RecurrencesAndSeparation.FiniteFibresOfLift := by
  intro hok huq exists_place_above₆ k K _ _ _ _ _ S T T' b hST hst hov hb
  have hfin := exists_place_above₆ k K T T' b hst hov hb
  let Φ : ShiftedCuspidalTerm S → ShiftedCuspidalTerm T := fun x => ⟨cut T x.1, isSum_cut hST x.2⟩
  have hinj : Function.Injective Φ := by
    intro x x' h
    have h1 : cut T x.1 = cut T x'.1 := congrArg Subtype.val h
    have h0 : ∀ᶠ v in cofinite, v ∉ T := T.finite_toSet.compl_mem_cofinite
    have h2 : ({x.1} : Multiset (ℝ × Sys k)) = {x'.1} := huq satakeSystemTheory hok.1 k S _ _ x.2 x'.2
      (h0.mono fun v hv => by rw [← ev_cut T x.1 hv, ← ev_cut T x'.1 hv, h1])
    exact Subtype.ext (Multiset.singleton_inj.mp h2)
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro x ⟨m, hm, hev, hbm⟩
  refine ⟨m, hm, fun w hw => ?_, hbm⟩
  have hv : w.under (𝓞 k) ∉ T := fun h => hw ((hov w).mpr h)
  rw [hev w hw]
  simp only [res]
  rw [show (Φ x).1 = cut T x.1 from rfl, ev_cut T x.1 hv]

end GeneralLinearForms.Proofs₂.SeparationFiniteFibres
