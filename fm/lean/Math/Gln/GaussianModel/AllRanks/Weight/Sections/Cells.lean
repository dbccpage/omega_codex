import Gln.GaussianModel.AllRanks.Weight.Sections.ThickCell
import Gln.GaussianModel.AllRanks.Weight.Points.Basic
import Gln.GaussianModel.AllRanks.Line.PointAtInfinity

noncomputable section

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Sections Filter
open Maass (HaarGroup Profile thin)

variable {E : Type} [VField E] {G : HaarGroup} {F : FunField (lin E) G} {T U : Maass.Frame F.K G F.P} {ψ ψ' φ α β : Profile G} {y y' : F.P} {ε : ℝ}
  (t : T ∈ F.var.frames) (p : 0 < β.mass) (l : β.mass ≤ T.width) (u : U ∈ F.var.frames) (p' : 0 < α.mass) (l' : α.mass ≤ U.width)
  (j : Disjoint T.sites U.sites)

theorem deg_cell_eq [F.curve.IsAdditive] : (cell t p l).deg = T.width - β.mass := by
  have := T.unit_pos
  rw [System.deg, cell_unit, cell_B, F.var.ht_K t, max_eq_left (sub_nonneg.2 l)]; field

theorem exists_zeros_cell (r : F.var.Rational y) (w : ψ.mass + β.mass ≤ T.width) (e : 0 < ε) :
    ∃ D, (cell t p l).Zeros (F.down (T.K (ψ.about y))) (ψ.mass - ε) D :=
  (stableZeros_thick (fun _ _ => F.field) t r p w e).imp fun _ h => by
    simpa only [System.Zeros, cell_N, cell_B, F.emb_down (r T t ψ), F.emb_down (F.var.const_K_zero t)] using h.self (r T t ψ) (T.K_le _)

@[simps] def cellPair : F.System := ⟨F.down (T.K 0 ⊓ U.K 0), T.box U (β.about F.var.pt) (α.about F.var.pt),
  Class.sup _ (Class.inf _ (F.var.subbundle_kernel t β) (bundle_of_const (F.var.const_K_zero u))) (Class.inf _ (bundle_of_const (F.var.const_K_zero t)) (F.var.subbundle_kernel u α)), by
    rw [F.emb_down (Class.inf _ (F.var.const_K_zero t) (F.var.const_K_zero u))]
    exact box_lt j (K_lt (by simpa) (by simpa)) (K_lt (by simpa) (by simpa))⟩

theorem emb_cellPair : F.emb (cellPair t p l u p' l' j).N = T.K 0 ⊓ U.K 0 := F.emb_down (Class.inf _ (F.var.const_K_zero t) (F.var.const_K_zero u))

theorem exists_zeros_inf [F.curve.IsAdditive] (r : F.var.Rational y) (r' : F.var.Rational y') (w : ψ.mass + β.mass = T.width) (w' : ψ'.mass + α.mass = U.width)
    (e : 0 < ε) : (cellPair t p l u p' l' j).deg = ψ.mass + ψ'.mass ∧
      ∃ D, (cellPair t p l u p' l' j).Zeros (F.down (T.K (ψ.about y) ⊓ U.K (ψ'.about y'))) (ψ.mass + ψ'.mass - ε) D := by
  obtain ⟨D, h⟩ := stableZeros_thick (fun _ _ => F.field) t r p w.le (half_pos e)
  obtain ⟨D', h'⟩ := stableZeros_thick (fun _ _ => F.field) u r' p' w'.le (half_pos e)
  obtain ⟨z, d⟩ := (h.self (r T t ψ) (T.K_le _)).box (h'.self (r' U u ψ') (U.K_le _)) (F.var.subbundle_kernel t β) (F.var.subbundle_kernel u α) (F.var.const_K_zero t)
    (F.var.const_K_zero u) (K_lt (by simpa) (by simpa)) (K_lt (by simpa) (by simpa)) T.countable U.countable j (by simp [T.on_K]) (by simp [U.on_K])
  have deg (S : F.System) : S.deg = F.var.ht S.B / (rk (F.emb S.N) - rk S.B) := by simp [System.deg, System.unit]
  have a := deg_cell_eq t p l
  have b := deg_cell_eq u p' l'
  rw [deg, cell_N, cell_B, F.emb_down (F.var.const_K_zero ‹_›)] at a b
  refine ⟨by rw [deg, emb_cellPair]; exact d.trans (by linarith), D + D', ?_⟩
  rw [System.Zeros, emb_cellPair, F.emb_down (Class.inf _ (r T t ψ) (r' U u ψ')), show ψ.mass + ψ'.mass - ε = ψ.mass - ε / 2 + (ψ'.mass - ε / 2) by ring]
  exact z

theorem exists_zeros_part (r : F.var.Rational y) (w : ψ.mass + β.mass ≤ T.width) (s : ∀ g, φ g ≤ ∫ u, ψ (u * g) * β u) (e : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ᶠ α in thin G, ∀ U (u : U ∈ F.var.frames) (p' : 0 < α.mass) l' j,
      ∃ D, (cellPair t p l u p' l' j).Zeros (F.down (T.box U (ψ.about y) ((M • φ).about y))) (φ.mass / β.mass - ε) D := by
  obtain ⟨M, q, h⟩ := stableZeros_part (fun _ _ => F.field) t r p w (Maass.Divisor.le_def.2 s) e
  refine ⟨M, q, h.mono fun α h U u p' l' j => (h U u j l').imp fun D h => ?_⟩
  have c : F.var.const (T.box U (ψ.about y) ((M • φ).about y)) :=
    Class.sup _ (Class.inf _ (r T t _) (F.var.const_K_zero u)) (Class.inf _ (F.var.const_K_zero t) (r U u _))
  rw [System.Zeros, emb_cellPair, F.emb_down c]
  exact h.self c (box_le ..)

end Grand.FunField
