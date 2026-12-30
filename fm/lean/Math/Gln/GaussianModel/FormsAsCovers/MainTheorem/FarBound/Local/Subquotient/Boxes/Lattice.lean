import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BlockSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.TotalSpaceLattice

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal.LatticeTranslates Submodule
open Bound.Flat (Values)

variable {K F P Q N J : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} [Divisors Q] {d : ℕ} {X : Model Q d} {V : Values} [AddCommGroup N] [Module V.R N]
  {D₀ : S.Offset} {f : P → ℝ} {T : Total N X V} {π : Link S X} {C : Cross S f}

variable (J D₀ T π C) in
structure BoxBlockData where
  (a g b : J → Q → ℝ)
  Z : J → Submodule V.R N
  u : J → ℝ
  κ : Q → ℝ
  G : P → ℝ
  m : ℕ
  convex (j : J) : IsConvex (g j)
  fits (j : J) : D₀.Fits (fun D => X.vol (T.a + g j + π.pull D)) (u j)
  sub (j : J) : Z j ≤ T.row (b j) ∧ Room (a j - b j) κ (π.pull C.A)
  flat : G ∈ C.flat
  le (j : J) : ∃ n : ℕ, a j ≤ g j + π.pull G + n • π.pull C.A
  room (j : J) : Room (a j) κ (π.pull C.A)

theorem Total.loc_mono {Z Y : Submodule V.R N} {A a b : Q → ℝ} (k : Z ≤ Y) (n : ℕ) (l : a ≤ b + n • A) : T.loc Z A a ≤ T.loc Y A b :=
  le_trans (by simpa [Module.End.one_eq_id] using T.map_loc (Z := Z) (X.self.wide.one le_rfl) n ((add_zero a).trans_le l))
    (show T.loc Z A b ≤ _ from iSup_mono fun _ => spanned_le fun _ m _ i => mem_spanned m (k i))

theorem Total.span_le {Z : Submodule V.R N} {a b c : Q → ℝ} (k : Z ≤ T.row b) (e : b + a = c := by module) : T.span Z a ≤ T.row c :=
  e ▸ spanned_le fun _ m v i => T.map_le m ⟨v, k i, rfl⟩

namespace BoxBlockData
variable (B : BoxBlockData J D₀ T π C) (j : J)

def killed : Submodule V.R N := T.loc T.Z (π.pull C.A) (B.a j - B.κ)

def blocks : Blocks J d D₀ C (T.w.comp π.j) where
  rows j := T.rows π (B.convex j) (B.fits j)
  G := B.G
  flat := B.flat
  m := B.m
  Z j := T.loc (B.Z j) (π.pull C.A) (B.a j - B.b j) ⊔ B.killed j
  Z' := B.killed
  le _ := le_sup_right
  top j := let ⟨n, l⟩ := B.le j
    (sup_le ((show T.loc (B.Z j) (π.pull C.A) (B.a j - B.b j) ≤ T.loc T.Z (π.pull C.A) (B.a j) from iSup_mono fun _ => T.span_le (B.sub j).1).trans (T.loc_mono le_rfl n l))
      (T.loc_mono le_rfl n ((sub_le_self _ ((B.room j).apart.ge.trans inf_le_right)).trans l))).trans (T.hi_eq C _).ge
  stable j c _ s :=
    have one Z a := T.map_loc (Z := Z) (a := a) (W := a) (A := π.pull C.A) (π.sec (nsmul_mem C.mem c) s) c (by rw [map_nsmul])
    ⟨(Submodule.map_sup ..).trans_le (sup_le_sup (one ..) (one ..)), one ..⟩

abbrev hi : Submodule V.R N := B.blocks.Z j ⊔ B.blocks.rel j
abbrev lo : Submodule V.R N := B.blocks.Z' j ⊔ B.blocks.rel j

theorem rank : (B.blocks.rows j).u = T.ρ * B.u j := rfl

theorem le_lo : T.row (B.a j - B.κ) ≤ B.lo j := le_sup_of_le_left T.le_loc

theorem hi_eq : B.hi j = T.span (B.Z j) (B.a j - B.b j) ⊔ B.lo j := by
  have : T.loc (B.Z j) (π.pull C.A) (B.a j - B.b j) ⊔ B.killed j = T.span (B.Z j) (B.a j - B.b j) ⊔ B.killed j := by
    unfold killed; exact le_antisymm (sup_le ((T.loc_le (B.sub j).2).trans (sup_le_sup_left (iSup_mono fun _ => T.span_le (B.sub j).1) _)) le_sup_right) (sup_le_sup_right T.le_loc _)
  rw [hi, lo, show B.blocks.Z j = _ from this, sup_assoc]; rfl

theorem kernel {ν} (cv : IsConvex ν) (pos : 0 ≤ ν) (le : B.a j ⊓ (B.g j + π.pull (B.G - B.m • (C.U ⊓ C.z))) ≤ B.a j - B.κ + ν) :
    Words.length V (T.row (B.a j) ⊓ B.lo j) (T.row (B.a j - B.κ + ν)) = 0 := T.kernel (cv := B.convex j) (h := B.fits j) C (B.room j) B.flat cv pos le

theorem wild {j k D s} (m : s ∈ X.self.wideSec D) (whole : B.Z k = T.Z ∧ B.b k = 0) (a : B.a j + D ≤ B.a k) (g : B.g j + D ≤ B.g k) :
    (B.hi j).map (T.w s) ≤ B.hi k ∧ (B.lo j).map (T.w s) ≤ B.lo k := by
  have one {Z x y} (l : x + D ≤ y) : (T.loc Z (π.pull C.A) x).map (T.w s) ≤ T.loc Z (π.pull C.A) y := T.map_loc m 0 (by simpa)
  have box G : (C.hi (B.blocks.rows j).bundle G).map (T.w s) ≤ C.hi (B.blocks.rows k).bundle G :=
    (Submodule.map_mono (T.hi_eq (cv := B.convex j) (h := B.fits j) C G).le).trans ((one (by grw [add_right_comm, g])).trans (T.hi_eq (cv := B.convex k) (h := B.fits k) C G).ge)
  have low : (B.lo j).map (T.w s) ≤ B.lo k :=
    (Submodule.map_sup ..).trans_le (sup_le_sup (one (by grw [sub_add_eq_add_sub, a])) ((Submodule.map_sup ..).trans_le (sup_le_sup (box _) (box _))))
  rw [hi_eq, hi_eq, Submodule.map_sup, whole.1, whole.2, sub_zero]
  exact ⟨sup_le_sup (((T.map_le m).trans (T.span_le (c := B.a j + D) (B.sub j).1)).trans (spanned_mono a)) low, low⟩

end BoxBlockData
end FormsAsCovers.Summit.Far.Boxes
