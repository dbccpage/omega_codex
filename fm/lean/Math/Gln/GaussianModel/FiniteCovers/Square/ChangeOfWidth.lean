import Gln.GaussianModel.FiniteCovers.Square.Basic

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs Lin.Sub Set

variable {L : Lin} [World L]

namespace Widths
variable {j k k' : ℕ} (h : j ≤ k) (h' : j ≤ k') {Φ : L.Sub (_root_.Fin k ⊕ Unit)} {Φ' : L.Sub (_root_.Fin k' ⊕ Unit)} {S : Set Site} {X : L.Sub Unit}

def resize (U : L.Sub (_root_.Fin k)) : L.Sub (_root_.Fin k') := (U.comap (.widen h)).map (.widen h')

variable (Φ Φ') in
def carry (X : L.Sub Unit) : L.Sub Unit := pack Φ ((pack Φ' (resize h h' (unpack Φ X))).pow _)

theorem comap_map_widen' (U : L.Sub (_root_.Fin j)) : (U.map (.widen h)).comap (.widen h) = U := by
  rw [Lin.Sub.comap_map, sup_eq_left]; intro x m
  convert zero_mem U; ext i
  simpa using congrFun (mem_bot.1 (mem_comap.1 m)) (i.castLE h)

theorem comap_widen_pow (Q : L.Sub Unit) : (Q.pow _).comap (.widen h) = Q.pow _ := by
  ext x; simp only [mem_comap, Lin.Sub.mem_pow, Mat.widen_app]
  exact ⟨fun m i => by simpa using m (i.castLE h), fun m i => by split <;> simp [m]⟩

theorem resize_inf_pow (U) (Q : L.Sub Unit) : resize h h' (U ⊓ Q.pow _) = resize h h' U ⊓ Q.pow _ := by
  rw [resize, comap_inf, comap_widen_pow, ← comap_widen_pow h', map_inf_comap, resize]

theorem widen_scales (U : L.Sub (_root_.Fin j)) : rk (U.map (.widen h)) = rk U ∧ (Bdl U → ht (U.map (.widen h)) = ht U) := by
  have e : (U.map (.widen h)).map (.pull (Fin.castLE h)) = U := by rw [map_map]; ext; simp
  exact ⟨(rk_map_le ..).antisymm ((congrArg rk e).ge.trans (rk_map_le ..)),
    fun b => (ht_map_le _ b).antisymm ((congrArg ht e).ge.trans (ht_map_le _ (Bdl.map b)))⟩

theorem mem_carry {C : GaussianFoundations.Class L} (a : C Φ) (b : C Φ') (x : C X) : C (carry h h' Φ Φ' X) := C.pack a (C.pow (C.pack b (C.map (C.comap (C.unpack a x)))))

theorem inf_pow' (A B : L.Sub Unit) : (A ⊓ B).pow (_root_.Fin k) = A.pow _ ⊓ B.pow _ := by ext; simp [forall_and]

variable (p : IsPacking Φ) (p' : IsPacking Φ')
include p p'

theorem carry_inf (X Y) : carry h h' Φ Φ' (X ⊓ Y) = carry h h' Φ Φ' X ⊓ carry h h' Φ Φ' Y := by
  have (U V : L.Sub _) : resize h h' (U ⊓ V) = resize h h' U ⊓ resize h h' V := by
    rw [resize, resize, resize, ← map_inf_comap, comap_map_widen', comap_inf]
  simp only [carry, p.packs.unpack_inf, this, p'.packs.pack_inf, inf_pow', p.packs.pack_inf]

variable (o : On Sᶜ Φ) (o' : On S Φ')
include o o'

theorem carry_pack {A} (i : Indep Φ (pack Φ' (resize h h' A))) : carry h h' Φ Φ' (pack Φ A) = pack Φ' (resize h h' A) := by
  rw [carry, p.packs.unpack_pack, resize_inf_pow, p'.packs.pack_inf_pow ⟨S, o', Class.packBase _ o⟩, inf_pow']
  simpa [p.packs.pack_inf_base] using p.packs.pack_pow i

theorem carry_scales (n : Neutral Φ) (n' : Neutral Φ') (x : On Sᶜ X) (l : X ≤ pack Φ (map (.widen h) ⊤)) :
    k' * rk (carry h h' Φ Φ' X) = k * rk X ∧ (Bdl X → k' * ht (carry h h' Φ Φ' X) = k * ht X) := by
  have := p.nonempty
  have pos : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos_iff_nonempty.2 p'.nonempty).ne'
  have a := widen_scales h ((unpack Φ X).comap (.widen h))
  have b := widen_scales h' ((unpack Φ X).comap (.widen h))
  rw [show ((unpack Φ X).comap (.widen h)).map (.widen h) = unpack Φ X by
    rw [← top_inf_eq (comap ..), map_inf_comap, inf_eq_right.2 (p.packs.gc.l_le l)]] at a
  have i : Indep (resize h h' (unpack Φ X)) Φ' := Indep.symm ⟨S, o', Class.map _ (Class.comap _ (Class.unpack _ o x))⟩
  have le : (pack Φ' (resize h h' (unpack Φ X))).pow (_root_.Fin k) ≤ (packBase Φ).pow _ := by
    rw [← inf_eq_left.2 (p.packs.unpack_le X), resize_inf_pow, p'.packs.pack_inf_pow ⟨S, o', Class.packBase _ o⟩, inf_pow']; simp
  refine ⟨?_, fun f => ?_⟩
  · rw [carry, ← p.packs.rk_unpack, p.packs.unpack_pack, inf_eq_left.2 le, rk_pow, p'.rk_pack i, resize, b.1, ← a.1, p.packs.rk_unpack]
    simp only [Nat.card_fin]; field_simp
  · have u : Bdl ((unpack Φ X).comap (.widen h)) := Bdl.comap (Bdl.unpack n.1 f)
    have v : Bdl (resize h h' (unpack Φ X)) := Bdl.map u
    rw [carry, p.packs.ht_pack_of_le n (Bdl.pow (Bdl.pack n'.1 v)) le, ht_pow (Bdl.pack n'.1 v), p'.ht_pack n' v i, resize, b.2 u, ← a.2 u,
      p.packs.ht_unpack n f]
    simp only [Nat.card_fin]; field_simp

end Widths

open Widths
variable [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {w w' : ℕ} {R : Set Site}

structure Below (w : ℕ) (x : ℝ) (R : Set Site) (X : L.Sub Unit) : Prop where
  le : X ≤ P.T w x
  on : On ((P.F w).sites ∪ R) X

structure IsWidthChange (w w' : ℕ) (x : ℝ) (R : Set Site) (e : L.Sub Unit → L.Sub Unit) : Prop where
  map_inf {X Y} : P.Below w x R X → P.Below w x R Y → e (X ⊓ Y) = e X ⊓ e Y
  map_sup {X Y} : P.Below w x R X → P.Below w x R Y → e (X ⊔ Y) = e X ⊔ e Y
  rk_eq {X} : P.Below w x R X → w' * rk (e X) = w * rk X
  bdl {X} : P.Below w x R X → Bdl X → Bdl (e X) ∧ w' * ht (e X) = w * ht X
  rat {X} : P.Below w x R X → P.Rat X → P.Rat (e X)
  const {X} : P.Below w x R X → P.Const X → P.Const (e X)
  on {X} : P.Below w x R X → On ((P.F w').sites ∪ P.sitesᶜ) (e X)
  map_T {N y} : On R N → y ≤ x → e (N ⊓ P.T w y) = N ⊓ P.T w' y
  map_K (ψ) : e (P.K w ψ ⊓ P.T w x) = P.K w' ψ ⊓ P.T w' x
  map_van (J) : e (P.van w J ⊓ P.T w x) = P.van w' J ⊓ P.T w' x
  map_Γ {B} : P.Rat B → On R B → e (P.Γ w B ⊓ P.T w x) = P.Γ w' B ⊓ P.T w' x

theorem exists_isWidthChange {x : ℝ} (n : 0 < w) (n' : 0 < w') (l : x ≤ w) (l' : x ≤ w') (c : R.Countable) (d : R ⊆ P.sitesᶜ) :
    ∃ e, P.IsWidthChange w w' x R e := by
  let f := P.frame w; let f' := P.frame w'
  have h : ⌈x⌉₊ ≤ f.k := Nat.ceil_le.2 (P.le_width n l)
  have h' : ⌈x⌉₊ ≤ f'.k := Nat.ceil_le.2 (P.le_width n' l')
  have s : P.c.σ.sites ∪ f.S ⊆ P.sites := P.sites_le w
  have s' : P.c.σ.sites ∪ f'.S ⊆ P.sites := P.sites_le w'
  have d₁ := disjoint_left.1 f.disjoint; have d₂ := disjoint_left.1 f'.disjoint
  obtain ⟨g, fix, new⟩ := GaussianFoundations.exists_copy (P.c.σ.countable.union c) f.countable (P.countable_sites.union c) (by grind)
  rw [disjoint_left] at new
  have on {X} (b : P.Below w x R X) : On (P.c.σ.sites ∪ R ∪ g '' f.S) (perm g X) := On.mono (On.image b.on g) <| by
    rintro _ ⟨t, (m | m) | m, rfl⟩
    exacts [.inl (.inl ((fix t (.inl m)).symm ▸ m)), .inr ⟨t, m, rfl⟩, .inl (.inr ((fix t (.inr m)).symm ▸ m))]
  have o := On.image f.on g
  generalize g '' f.S = S at new on o
  have p := f.packing.perm g
  have k := P.c.C.perm g f.const
  have o' : On f'.Sᶜ (perm g f.Φ) := On.mono o (by grind)
  let e (X : L.Sub Unit) := carry h h' (perm g f.Φ) f'.Φ (perm g X)
  have inf X Y : e (X ⊓ Y) = e X ⊓ e Y := by simp only [e, Hom.map_inf, carry_inf h h' p f'.packing]
  have scale {X} (b : P.Below w x R X) : w' * rk (e X) = w * rk X ∧ (Bdl X → w' * ht (e X) = w * ht X) := by
    have := carry_scales h h' p f'.packing o' f'.on (P.c.C.neutral k) (P.c.C.neutral f'.const) (On.mono (on b) (by grind)) <| by
      simpa using (perm g).mono (b.le.trans (pack_mono (Ψ := f.Φ) ((P.c.σ.T_mono f.k (Nat.le_ceil x)).trans_eq (P.c.σ.T_nat h))))
    rw [show (f.k : ℝ) = w from P.width n, show (f'.k : ℝ) = w' from P.width n'] at this
    exact ⟨by simpa using this.1, fun b => Invariant.ht_perm g b ▸ this.2 (Invariant.bdl_perm g b)⟩
  have same {A} (a : On (P.c.σ.sites ∪ R) A) : e (pack f.Φ A) = pack f'.Φ (resize h h' A) := by
    obtain ⟨T, sub, -, fx⟩ := id a
    simp only [e, Hom.map_pack, fx g fun t m => fix t (sub m)]
    exact carry_pack h h' p f'.packing o' f'.on ⟨S, o, Class.pack _ (On.mono f'.on (by grind)) (Class.map _ (Class.comap _ (On.mono a (by grind))))⟩
  have family {y} (le : y ≤ x) (A : ∀ k, L.Sub (_root_.Fin k)) (a : On (P.c.σ.sites ∪ R) (A f.k)) (c : ∀ {j k} (h : j ≤ k), (A k).comap (.widen h) = A j) :
      e (pack f.Φ (A f.k) ⊓ P.T w y) = pack f'.Φ (A f'.k) ⊓ P.T w' y := by
    replace le := le.trans (Nat.le_ceil x)
    change e (_ ⊓ pack f.Φ (P.c.σ.T f.k y)) = _ ⊓ pack f'.Φ (P.c.σ.T f'.k y)
    rw [← f.packing.packs.pack_inf, ← f'.packing.packs.pack_inf, same (Class.inf _ a (On.mono (P.c.σ.on_T ..) subset_union_left)), resize, comap_inf,
      c, ← c h', ← P.c.σ.map_T h le, comap_map_widen', inf_comm, map_inf_comap, P.c.σ.map_T h' le, inf_comm]
  refine ⟨e, fun _ _ => inf .., fun {X Y} a b => ?_, fun b => (scale b).1,
    fun b t => ⟨mem_carry h h' (P.c.C.bundle_of_constant k) (P.c.C.bundle_of_constant f'.const) (Invariant.bdl_perm g t), (scale b).2 t⟩,
    fun _ r => mem_carry h h' (P.rat_of_const k) (P.rat_of_const f'.const) (P.c.alg_perm.2 r), fun _ r => mem_carry h h' k f'.const (P.c.C.perm g r),
    fun b => mem_carry (C := On (P.c.σ.sites ∪ f'.S ∪ P.sitesᶜ)) h h' (On.mono o (by grind)) (On.mono f'.on (by grind)) (On.mono (on b) (by grind)),
    fun {N y} a le => ?_, fun ψ => family le_rfl (P.c.K · ψ) (On.mono (P.c.on_K ..) subset_union_left) (P.c.comap_widen_K · ψ),
    fun J => family le_rfl (P.c.σ.van · J) (On.mono (P.c.σ.vanLaws.on ..) subset_union_left) (P.c.σ.vanLaws.comap_widen · J), fun {B} r a => ?_⟩
  · have mono : Monotone e := .of_map_inf inf
    refine (eq_of_le_of_rk_le (mono.le_map_sup X Y) (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 n'))).symm
    have := (scale ⟨inf_le_left.trans a.le, Class.inf _ a.on b.on⟩).1
    rw [inf] at this
    linarith [(scale a).1, (scale b).1, (scale ⟨sup_le a.le b.le, Class.sup _ a.on b.on⟩).1, congrArg ((w : ℝ) * ·) (rk_sup_add_inf X Y),
      congrArg ((w' : ℝ) * ·) (rk_sup_add_inf (e X) (e Y))]
  · have := family le (fun _ => N.pow _) (Class.pow _ (On.mono a subset_union_right)) (comap_widen_pow · N)
    rw [f.packing.packs.pack_pow ⟨_, f.on, On.mono a (by grind)⟩, f'.packing.packs.pack_pow ⟨_, f'.on, On.mono a (by grind)⟩] at this
    simpa using this
  · have sec {v : ℕ} (n : 0 < v) (l : v ≤ w + w') : P.Γ v B = P.sec v (Sheaf.sheaf (peak B (w + w'))) := (P.frame v).Γ_eq
      ((P.frame v).good_peak (P.c.reg_of_alg r) (P.off v r (On.mono a d)).on _) (peak_le ..) (h0_peak _ (by rw [P.frame_k n]; exact mod_cast l))
    rw [sec n (by simp), sec n' (by simp)]
    refine family le_rfl (fun k => (P.c.σ.Γ k (Sheaf.sheaf (peak B (w + w')))).reindex (.prodPUnit _))
      (Class.reindex _ (P.c.σ.on_Γ (Sheaf.lies_sheaf (on_peak a _)))) fun h => ?_
    rw [← P.c.σ.comap_widen h]; ext; simp

end FiniteCoverTheory.Plane
