import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem s_loc : St_loc := by
  intro dg K _ _ c e v E hv e0 h y hy
  choose T _ hT using (dg K).fib
  have f1 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := hv
  have r1 : ∀ z : ℂ, Polynomial.nthRoots 1 z = {z} := fun z => by
    rw [Polynomial.nthRoots, pow_one, Polynomial.roots_X_sub_C]
  have own : ((tw c e v).bind (Polynomial.nthRoots 1)).map (· * (e v)⁻¹) = c v := by
    rw [show Polynomial.nthRoots 1 = fun z : ℂ => {id z} from funext r1, Multiset.bind_singleton, Multiset.map_id, tw, Multiset.map_map]
    exact (Multiset.map_congr rfl fun z _ => mul_inv_cancel_right₀ e0 z).trans (Multiset.map_id' _)
  have s : sX c e v = (inductionToRat (tw c e) (v.under (𝓞 ℚ))).map (· * (e v)⁻¹) := by
    rw [sX, tw, res, f1]
    simp only [pow_one, Multiset.map_id', Pi.inv_apply]
  rw [s, inductionToRat_eq_sum_nthRoots hT, ← Finset.add_sum_erase _ _ ((hT _ v).2 rfl), Multiset.map_add, f1, own, add_right_inj] at h
  rw [← h] at hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨w, hw, hx⟩ := Multiset.mem_sum.1 hx
  obtain ⟨u, hu, hx⟩ := Multiset.mem_bind.1 hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hu
  refine ⟨w, Finset.ne_of_mem_erase hw, (hT _ w).1 (Finset.mem_of_mem_erase hw), z, hz, ?_⟩
  rw [inv_mul_cancel_right₀ e0]
  exact (Polynomial.mem_nthRoots ((numberFieldPlaces_aux_holds ℚ K).2.2 w).1).1 hx

end GeneralLinearForms.LanglandsGroupStatements
