import Gln.ArtinConjecture.AllFields.GaloisPoints.AccidentCodimension
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.RootLocus
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

structure GeneralRoot (α : Root F n) (z : Point (Y n b S)) : Prop where
  corank : ∀ i l, i < l → z.corank i l = if i.1 + 1 = l.1 then if i.1 = α.j.1 then 2 else 1 else 0
  sigma : finrank z.k (z.arrowsWith α.k α.i (Function.update (fun _ g => z.pt.ratio α.k α.i g - 1) α.v (sigma F z.k))) ≤ 2
  hilbert : finrank z.k (z.arrowsWith α.k α.i (Function.update (fun _ g => z.pt.ratio α.k α.i g - 1) α.v (z.pt.entry α.i α.k))) ≤ 2

theorem eventually_generalRoot (h : F.IsBase (n + 1) b.A) (α : Root F n) :
    ∀ᶠ T in big F, ∀ z : Point (Y n b T), z.ker = (upt n b T).rootIdeal α ⊔ I0 n b T → GeneralRoot α z := by
  filter_upwards [eventually_clean h, GaloisCoincidences.rk_root α h, GaloisCoincidences.rk_sigma α h, GaloisCoincidences.rk_hilbert α h,
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun ne : i ≠ l =>
      Filter.eventually_all.2 (GaloisCoincidences.rk_other α h ne)] with T cl root sg hb other z hz
  have g : GaloisCoincidences.IsGen z α := ⟨hz ▸ le_sup_right, hz ▸ le_sup_left, by
    have := (cl.nice_root α).dim_eq .univ (z := z) (by simpa using hz)
    simp at this; omega⟩
  refine ⟨fun i l lt => ?_, sg z g, hb z g⟩
  have two : z.corank α.k α.i = 2 := by rw [GaloisCoincidences.corank_eq, (root z g).antisymm (g.three cl).1]
  have iff : i = α.i ∧ l = α.k ∨ i = α.k ∧ l = α.i ↔ i.1 + 1 = l.1 ∧ i.1 = α.j.1 := by
    unfold Root.i Root.k; split_ifs <;> simp [Fin.ext_iff] <;> omega
  by_cases c : i.1 + 1 = l.1 ∧ i.1 = α.j.1
  · rw [if_pos c.1, if_pos c.2]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := iff.2 c
    exacts [(corank_symm g.zero cl.deep _ _).trans two, two]
  have le : z.corank i l ≤ GaloisCoincidences.adj i l := Nat.sub_le_iff_le_add'.2 (other i l lt.ne (mt iff.1 c) z g)
  have pos := corank_pos (i := i) (l := l) g.zero cl.toOk
  clear two iff
  unfold GaloisCoincidences.adj at le
  split_ifs at le ⊢ <;> omega

end ArtinAllFields.Gal
