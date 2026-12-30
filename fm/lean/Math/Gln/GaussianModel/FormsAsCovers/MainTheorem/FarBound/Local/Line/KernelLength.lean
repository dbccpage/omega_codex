import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.RoundingRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Robustness.Ranks FormsAsCovers.Language
open GenericFibreTheory.Rational (Spaces)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Grand.GradedComplexes (Kills)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K N : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] {M M' Z : GrMod 𝒜 (Spaces R)} {X : Spaces R} {Q : 𝔸.Mod R} {a b h : G} {e η : ℝ}

def kerLen (M : GrMod 𝒜 (Spaces R)) (a b : G) (x : B) : ℝ := len (M.obj a) - rank (M.act a b x)

theorem kerLen_nonneg (M : GrMod 𝒜 (Spaces R)) (a b x) : 0 ≤ kerLen M a b x := sub_nonneg.2 (rank_le_src _)

theorem kerLen_near (u : M ⟶ M') (a b x) : |kerLen M a b x - kerLen M' a b x| ≤ isoError (u.app a) + isoError (u.app b) := by
  rw [abs_le, kerLen, kerLen, isoError_eq, isoError_eq]
  constructor <;> linarith [congrArg rank (u.comm a b x), rank_sylvester (M.act a b x) (u.app b), rank_sylvester (u.app a) (M'.act a b x),
    rank_comp_le_left (M.act a b x) (u.app b), rank_comp_le_right (u.app a) (M'.act a b x), rank_le_src (u.app a), rank_le_tgt (u.app a), rank_le_src (u.app b), rank_le_tgt (u.app b)]

theorem exists_fraction {s u : Form 𝒜} (deg : s.g = u.g) (inv : ∀ a, IsIso (M.act a (a + u.g) u.x)) : ∃ e : Submonoid.center (End M), IsFraction s u e.1 := by
  let T (y : Form 𝒜) := toTwistF 𝒜 (Spaces R) y.cen u.g
  have : IsIso ((T u).app M) := (GrMod.isIso_iff _).2 inv
  refine ⟨⟨(T s).app M ≫ CategoryTheory.inv ((T u).app M), Submonoid.mem_center_iff.2 fun f => (cancel_mono ((T u).app M)).1 ?_⟩, deg, fun a b => ?_⟩
  · have e y : f ≫ (T y).app M = _ := (T y).naturality f
    simp [End.mul_def, e]
  obtain rfl | n := eq_or_ne (a + u.g) b
  · exact GrMod.congr_app (show (_ ≫ CategoryTheory.inv ((T u).app M)) ≫ (T u).app M = (T s).app M by simp) a
  rw [add_comm] at n
  rw [M.act_of_ne u.mem n, M.act_of_ne s.mem (deg ▸ n), comp_zero]

variable [Module ℝ G] [NeZero r] {A : Rich 𝔸} {𝒰 : Set (Lift.Chart A)} {ω : Lift.Sym A → (X ⟶ X)}

variable (h 𝒰 ω M e) in
structure Carries where
  fst : X ⟶ M.obj ((r + 1) • h)
  snd : X ⟶ M.obj ((numbers r).b • h)
  row : ω .row ≫ snd = snd
  sec (x : B) : ω (.sec x) ≫ snd = fst ≫ M.act _ _ x
  frac (f : Frac A) : f.1 ∈ 𝒰 → ω (.frac f) ≫ fst ≫ M.act _ ((r + 1) • h + f.1.u.g) f.1.u.x = fst ≫ M.act _ _ (f.1.s f.2).x
  first : len (M.obj ((r + 1) • h)) ≤ rank fst + e
  second : len (M.obj ((numbers r).b • h)) ≤ rank snd + e
  inj : rank (ω .row) ≤ rank snd + e

namespace Carries
variable (c : Carries M h e 𝒰 ω)

def map (v : M ⟶ M') (p : isoError (v.app ((r + 1) • h)) ≤ η) (q : isoError (v.app ((numbers r).b • h)) ≤ η) : Carries M' h (e + η) 𝒰 ω := by
  refine ⟨c.fst ≫ v.app _, c.snd ≫ v.app _, (reassoc_of% c.row) _, fun x => by rw [reassoc_of% c.sec, v.comm, Category.assoc],
    fun f m => by simp only [Category.assoc, ← v.comm, reassoc_of% c.frac f m], ?_, ?_, ?_⟩ <;> rw [isoError_eq] at p q <;>
  linarith [c.first, c.second, c.inj, rank_sylvester c.fst (v.app _), rank_sylvester c.snd (v.app _), rank_le_tgt (v.app ((numbers r).b • h)),
    rank_le_src (v.app ((numbers r).b • h)), rank_le_src (v.app ((r + 1) • h))]

def comap (u : Z ⟶ M) [IsIso (u.app ((r + 1) • h))] [IsIso (u.app ((numbers r).b • h))] (k : ∀ c ∈ 𝒰, IsIso (u.app ((r + 1) • h + c.u.g))) : Carries Z h e 𝒰 ω where
  fst := c.fst ≫ inv (u.app _)
  snd := c.snd ≫ inv (u.app _)
  row := (reassoc_of% c.row) _
  sec x := by rw [← cancel_mono (u.app _)]; simp [c.sec, u.comm]
  frac f m := by have := k _ m; rw [← cancel_mono (u.app _)]; simp [c.frac f m, u.comm]
  first := by simpa [len_congr (asIso (u.app ((r + 1) • h)))] using c.first
  second := by simpa [len_congr (asIso (u.app ((numbers r).b • h)))] using c.second
  inj := by simpa using c.inj

def mono (l : e ≤ η) : Carries M h η 𝒰 ω := { c with first := by grw [c.first, l], second := by grw [c.second, l], inj := by grw [c.inj, l] }

def near {D : Lift.Support A} (c : Carries (coh 0 Q) D.h e 𝒰 ω) (l : D.charts ⊆ 𝒰) (has : D.Has Q) (reg : ∀ n ∈ Icc 1 (numbers r).N, irreg Q (n • D.h) ≤ e) : D.Near ω Q e :=
  ⟨c.fst, c.snd, has, reg, c.row, c.sec, fun f m => c.frac f (l m), by simp only [len_cokernel, sub_le_iff_le_add']; exact ⟨c.first, c.second⟩, c.inj⟩

end Carries

structure Shadows (𝒰 : Set (Lift.Chart A)) (h : G) (K : ℕ) (η : ℝ) (M : GrMod 𝒜 (Spaces R)) (Q : 𝔸.Mod R) : Prop where
  irreg : ∀ n ∈ Icc 1 K, irreg Q (n • h) ≤ η
  len : ∀ n ∈ Icc 1 K, |len (M.obj (n • h)) - len ((coh 0 Q).obj (n • h))| ≤ η
  ker (x : B) : ∀ n ∈ Ico 1 K, kerLen (coh 0 Q) (n • h) ((n + 1) • h) x ≤ kerLen M (n • h) ((n + 1) • h) x + 2 * η
  carries {X : Spaces R} {ω : Lift.Sym A → (X ⟶ X)} {e : ℝ} : Carries M h e 𝒰 ω → Nonempty (Carries (coh 0 Q) h (e + η) 𝒰 ω)

theorem shadows_of (u : Z ⟶ M) (v : Z ⟶ coh 0 Q) (nef : h ∈ A.nef) (far : r + 2 ≤ K ∧ (numbers r).b ∈ Icc 1 K) (small : ∀ c ∈ 𝒰, Dom A h c.u.g)
    (s : ∀ c ∈ A.nef, K • h - c ∈ A.nef → IsIso (u.app c)) (key : ∀ n ∈ Icc 1 K, isoError (v.app (n • h)) + irreg Q (n • h) ≤ η) : Shadows 𝒰 h K η M Q := by
  have iso {n} (k : n ≤ K) := s _ (nsmul_mem nef n) (nef_sub nef k)
  have near n m := le_of_add_le_of_nonneg_left (key n m) (Frame.irreg_nonneg ..)
  refine ⟨fun n m => le_of_add_le_of_nonneg_right (key n m) (isoError_nonneg _), fun n m => le_trans ?_ (near n m), fun x n m => ?_, fun c => ?_⟩
  · have := iso (mem_Icc.1 m).2
    rw [← len_congr (asIso (u.app (n • h))), isoError_eq, abs_le]; constructor <;> linarith [rank_le_src (v.app (n • h)), rank_le_tgt (v.app (n • h))]
  · have := iso (mem_Ico.1 m).2.le; have := iso (n := n + 1) (mem_Ico.1 m).2
    linarith [le_of_abs_le (kerLen_near u (n • h) ((n + 1) • h) x), neg_le_of_abs_le (kerLen_near v (n • h) ((n + 1) • h) x), near n (by grind), near (n + 1) (by grind),
      isoError_of_isIso (u.app (n • h)), isoError_of_isIso (u.app ((n + 1) • h))]
  have := iso (n := r + 1) (by omega); have := iso (mem_Icc.1 far.2).2
  exact ⟨(c.comap u fun c m => s _ (add_mem (nsmul_mem nef _) c.nef) (nef_trans (nef_sub nef far.1) (by convert (small c m).2 using 1; module))).map v
    (near _ (by grind)) (near _ far.2)⟩

theorem HasSpan.on_ray {ℭ} (s : HasSpan A M ℭ K N Q) (nef : h ∈ A.nef) (le : ℭ.h - h ∈ A.nef) (l : ∀ n ≤ K, ∀ j ≤ N, 0 < n + j → koszulHomologyLength₃ ℭ M (n • h + j • ℭ.h) ≤ η) :
    ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), (∀ c ∈ A.nef, K • h - c ∈ A.nef → IsIso (u.app c)) ∧ ∀ n ∈ Icc 1 K, isoError (v.app (n • h)) + irreg Q (n • h) ≤ N * η := by
  obtain ⟨Z, u, v, s⟩ := s
  replace s c m (k : K • h - c ∈ A.nef) := s c m (nef_trans (smul_sub K ℭ.h h ▸ nsmul_mem le K) k)
  exact ⟨Z, u, v, (s · · · |>.1), fun n m => have k := mem_Icc.1 m; (s _ (nsmul_mem nef n) (nef_sub nef k.2)).2 η fun j lt =>
    ⟨by simpa using l 0 K.zero_le (j + 1) lt (by simp), l n k.2 j lt.le (by omega)⟩⟩

omit [NeZero r] in
theorem HasSpan.len_le {ℭ c} (s : HasSpan A M ℭ K N Q) (nef : c ∈ A.nef) (le : K • ℭ.h - c ∈ A.nef)
    (l : ∀ n < N, koszulHomologyLength₃ ℭ M ((n + 1) • ℭ.h) ≤ η ∧ koszulHomologyLength₃ ℭ M (c + n • ℭ.h) ≤ η) : len ((coh 0 Q).obj c) ≤ len (M.obj c) + N * η := by
  obtain ⟨Z, u, v, s⟩ := s
  obtain ⟨_, k⟩ := s c nef le
  linarith [k η l, isoError_eq (v.app c), len_congr (asIso (u.app c)), rank_le_src (v.app c), Frame.irreg_nonneg Q c]

theorem HasSpan.shadows {ℭ} (s : HasSpan A M ℭ K N Q) (nef : h ∈ A.nef) (le : ℭ.h - h ∈ A.nef) (far : r + 2 ≤ K ∧ (numbers r).b ∈ Icc 1 K) (small : ∀ c ∈ 𝒰, Dom A h c.u.g)
    (l : ∀ n ≤ K, ∀ j ≤ N, 0 < n + j → koszulHomologyLength₃ ℭ M (n • h + j • ℭ.h) ≤ η) : Shadows 𝒰 h K (N * η) M Q :=
  let ⟨_, u, v, a, b⟩ := s.on_ray nef le l; shadows_of u v nef far small a b

end FormsAsCovers.Summit.Far.Line
