import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField Filter Complex
noncomputable section
namespace ArtinGaloisProofs.entRank
open ArtinGalois.Pair

theorem ps_map_mul (a : Multiset ℂ) (c : ℂ) (m : ℕ) : ps (a.map (· * c)) m = ps a m * c ^ m := by
  simp only [ps, Multiset.map_map, Function.comp_def, mul_pow]
  rw [Multiset.sum_map_mul_right]

theorem not_tw {F : Type} [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) (hg : ArtinGalois.Aut.Sph g.φ) (hn : f.n ≠ g.n)
    (y : ℝ) : ¬ ArtinGalois.AutomorphicAnalyticInputs.Tw f g y := by
  intro h
  have : Infinite (RamanujanSelberg.Pl F) := ArtinGaloisProofs.e_e51.infinite_places₄ F
  unfold ArtinGalois.AutomorphicAnalyticInputs.Tw ArtinGalois.Pair.EqAtAlmostAllPlaces at h
  obtain ⟨v, hv, hgv⟩ := (h.and hg).exists
  set c : ℂ := ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((y : ℂ) * I)) with hcdef
  have hc : c ≠ 0 := by
    have hq : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ArtinGaloisProofs.WeakTransferDataEquality.q_pos v).ne'
    intro e
    exact hq ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have hb := ArtinGaloisProofs.WeakTransferDataEquality.sat_spec hgv
  have hb0 := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hb
  have key : ∀ m, 0 < m → ps (sat g.φ v) m = ps ((sat f.φ v).map (· * c)) m := by
    intro m hm
    have e := hv m hm
    rw [ps_map_mul]
    simp only [cuspFormDatum] at e
    rw [e, hcdef, ← Complex.cpow_nat_mul]
    congr 2
    ring
  by_cases hf : ∃ a, RamanujanSelberg.Sat v f.φ a
  · have ha := ArtinGaloisProofs.WeakTransferDataEquality.sat_spec hf
    have ha0 := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha
    have h0 : (0 : ℂ) ∉ (sat f.φ v).map (· * c) := by
      intro hm
      obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 hm
      rcases mul_eq_zero.1 hz0 with h1 | h1
      · exact ha0 (h1 ▸ hz)
      · exact hc h1
    have e := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps hb0 h0 key
    apply hn
    rw [← ha.1, ← hb.1, e, Multiset.card_map]
  · have hz : sat f.φ v = 0 := by
      unfold sat
      rw [dif_neg hf]
    rw [hz] at key
    have e := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps hb0 (by simp) key
    have hcard := hb.1
    rw [e] at hcard
    simp at hcard
    exact g.pos.ne' hcard.symm

end ArtinGaloisProofs.entRank
