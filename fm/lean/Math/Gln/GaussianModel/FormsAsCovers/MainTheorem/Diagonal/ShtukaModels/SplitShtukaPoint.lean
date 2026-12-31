import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Points

namespace FormsAsCovers.Powers.Canonical

open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology
open Grand.Far Grand.𝔸 Matrix Points Shtuka Joint
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {B : Base} {x : B.Point L n}

theorem IsExact.exists_canonical (h : IsExact x) (s : Stretches x) : ∃ p : Dense L n, (p.𝒲 = s.𝒲 ∧ ∀ X : Lin.Sub _ Unit,
    (rankOne L n B).emb.upow p.𝒲 (p.emb X) = ulim p.𝒲 fun ω => ulim B.𝒰 fun i => val X (s.pt ω i)) ∧ IsCanonical p := by
  obtain ⟨p, same, spec⟩ := s.exists_dense
  let y := rankOne L n B
  have values {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : ∃ Z : ℕ → _, ulim p.𝒲 Z = p.emb X ∧ ∀ ε > 0, ∀ᶠ ω in p.𝒲, ∀ Y, rk (x.emb X ⊓ y.emb Y) ≤ rk (Z ω ⊓ Y) + ε := by
    obtain ⟨Z, _, eq⟩ := exists_ultralimit_eq (p.emb X)
    have lim := (spec X).1
    rw [← eq, ultrapower_ultralimit, ← dist_eq_zero] at lim
    refine ⟨Z, eq, fun ε pos => ?_⟩
    filter_upwards [same ▸ h.eventually_le s X (half_pos pos), (lim ▸ tendsto_dist_ultralimit p.𝒲 _ _).eventually_le_const (half_pos pos)] with ω le near Y
    rw [← y.emb.toEmb.rk_eq (Z ω ⊓ Y)]
    simp only [Hom.map_inf]
    have := neg_le_of_abs_le ((abs_rk_sub_le _ _).trans (dist_inf_inf (y.emb (Z ω)) (y.emb Y) (ulim B.𝒰 fun i => val X (s.pt ω i)) (y.emb Y)))
    linarith [le Y, dist_self (y.emb Y)]
  have eq {ι : Type} [Finite ι] (X : Lin.Sub _ ι) (Y) : rk (p.emb X ⊓ udiag p.𝒲 _ Y) = rk (x.emb X ⊓ y.emb Y) :=
    ((spec X).2 Y).antisymm <| le_of_forall_pos_le_add fun ε pos => by
      obtain ⟨Z, eq, le⟩ := values X
      rw [← eq, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
      exact ge_of_tendsto ((tendsto_rk_ultralimit ..).add_const ε) ((le ε pos).mono fun _ h => h Y)
  have gen : IsGeneric (matrices L) x.generic.const y.generic.model := y.generic.isGeneric
  refine ⟨p, ⟨same, (spec · |>.1)⟩, fun ι _ X => by simpa only [IsValue, eq] using values X, fun g ι _ X Y => ?_, fun {B'} x' Y => ?_⟩
  · rw [eq, eq, rk_emb_inf, rk_emb_inf, IsGeneric.emb_act _ (restrictScalarsGL_mem ..), IsGeneric.emb_act _ (detGL_mem _)]
    exact (rk_le_of_value_le _ (gen.act (detGL_mem g)) _ gen (fun t => ((h.pair.act g t).trans (h.pair t).symm).le) X Y).antisymm
      (rk_le_of_value_le _ gen _ (gen.act (detGL_mem g)) (fun t => ((h.pair.act g t).trans (h.pair t).symm).ge) X Y)
  · obtain ⟨c, mem, le⟩ := exists_twist x'
    refine ⟨_, base_rankOne (Sht.act _ c Y), by simp, fun X => ?_⟩
    rw [eq, rk_emb_inf, rk_emb_inf, IsGeneric.emb_act _ mem]
    exact rk_le_of_value_le _ gen x'.generic.isGeneric ((rankOne L n B').generic.isGeneric.act mem) (fun t => (h.pair t).trans_le (le t)) X Y

end FormsAsCovers.Powers.Canonical
