import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.WeightSeries

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Jet
variable {k : Type} [Field k] {X : Variety k} {T : Cone k} {y z : T.B.Point} {F : T.Formal} {s m : T.B.A} {n : ℕ}

namespace Cone
variable (hy : y ∈ T.B.zeros T.core)

include hy in
theorem exists_value : ∃ ψ : Jet T.core 1 →+* y.ideal.ResidueField, ∀ a, ψ (of T.core 1 a) = algebraMap _ _ a :=
  exists_eval _ y (by simp) fun _ h => Ideal.algebraMap_residueField_eq_zero.2 (hy ((pow_one T.core).le h))

@[irreducible] def value : T.Formal →+* y.ideal.ResidueField := (exists_value hy).choose.comp (tr T.core 1)

@[simp] theorem value_algebraMap (a : T.B.A) : value hy (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [value, RingHom.comp_apply, tr_algebraMap]; exact (exists_value hy).choose_spec a

theorem value_congr {G : T.Formal} (e : tr T.core n F = tr T.core n G) (l : 0 < n := by omega) : value hy F = value hy G := by
  rw [value]; exact congrArg (exists_value hy).choose (tr_mono e l)

theorem value_frac (e : of T.core n s * tr T.core n F = of T.core n m) (l : 0 < n := by omega) : algebraMap _ _ s * value hy F = algebraMap _ _ m := by
  rw [← value_algebraMap hy, ← value_algebraMap hy, ← map_mul]
  exact value_congr hy (by rwa [map_mul, tr_algebraMap, tr_algebraMap]) l

theorem value_eq_zero (h : s ∉ y.ideal) (e : of T.core n s * tr T.core n F = of T.core n m) (l : 0 < n := by omega) : value hy F = 0 ↔ m ∈ y.ideal := by
  rw [← Ideal.algebraMap_residueField_eq_zero, ← value_frac hy e]; simp [h]

theorem value_germ {y : T.Pt} (c : y.Core) {u : T.Sec} : value c (T.germ u) = 0 ↔ u ∈ y.ideal := by
  obtain ⟨s, a, n, e⟩ : ∃ s a, s ∉ y.base.ideal ∧ T.toSec s * u = T.toSec a := let ⟨s, n, a, e⟩ := Sat.exists_den u y.off; ⟨s.val, a, n, e⟩
  rw [Pt.mem_iff n e, ← Ideal.algebraMap_residueField_eq_zero, ← value_algebraMap c, ← germ_toSec, ← e, map_mul, map_mul, germ_toSec, value_algebraMap]
  simp [n]

end Cone

namespace Chart
open Cone
variable (ψ : Chart X T) {a : X.A} {g : X.G} {x : X.Point}

def hom : X.A →ₐ[k] T.Formal := (Germs.mk T.core).toAlgHom.comp ψ.ring

theorem hom_apply (a : X.A) : ψ.hom a = Germs.mk T.core (ψ.ring a) := (rfl)
theorem hom_mem (h : a ∈ X.deg g) : ψ.hom a ∈ T.formalDegree (ψ.deg g) := Germs.mk_mem.2 (ψ.map_mem h)
theorem vanishes_iff : ψ.Vanishes n a ↔ tr T.core n (ψ.hom a) = 0 := tr_eq_zero.symm

theorem mem_pt' {a : X.Form} {s : T.B.Form} (hy : y ∈ T.B.zeros T.core) (h : s.val ∉ y.ideal) (e : Frac (ψ.hom a.val) 1 s.val m) :
    a.val ∈ (ψ.pt y).ideal ↔ m ∈ y.ideal := ψ.mem_pt hy h (approx_mk.2 e)

attribute [irreducible] hom

theorem mem_pt_iff (hy : y ∈ T.B.zeros T.core) (h : a ∈ X.deg g) : a ∈ (ψ.pt y).ideal ↔ value hy (ψ.hom a) = 0 :=
  let ⟨_, n, _, e⟩ := exists_frac' (ψ.hom a) 1 y; (ψ.mem_pt' (a := ⟨g, a, h⟩) hy n e).trans (value_eq_zero hy n (approx_iff.1 e)).symm

theorem exists_frac (h : a ∈ X.deg g) (n : ℕ) (z : T.B.Point) : ∃ s : T.B.Form, s.val ∉ z.ideal ∧ ∃ m ∈ T.B.deg (s.deg + ψ.deg g),
    of T.core n s.val * tr T.core n (ψ.hom a) = of T.core n m ∧ ∀ y ∈ T.B.zeros T.core, s.val ∉ y.ideal → (a ∈ (ψ.pt y).ideal ↔ m ∈ y.ideal) :=
  let ⟨s, p, m, q, e⟩ := exists_frac'' (ψ.hom_mem h) (n + 1) z
  ⟨s, p, m, q, approx_iff.1 (e.mono n.le_succ), fun _ hy r => (ψ.mem_pt_iff hy h).trans (value_eq_zero hy r (approx_iff.1 e))⟩

theorem pt_mono (hy : y ∈ T.B.zeros T.core) (l : y ≤ z) : ψ.pt y ≤ ψ.pt z := le_of_forms fun a h =>
  let ⟨_, n, _, _, _, e⟩ := ψ.exists_frac a.mem 0 z; (e z (mem_zeros_of_le hy l) n).2 (l ((e y hy (mt (@l _) n)).1 h))

variable [X.Projective]

theorem exists_ge (hy : y ∈ T.B.zeros T.core) (l : ψ.pt y ≤ x) : ∃ z, y ≤ z ∧ ψ.pt z = x := by
  let φ := (value hy).comp ψ.hom.toRingHom
  obtain ⟨V, c⟩ := Dim.exists_valuation X.deg φ x.ideal fun g a h e => l ((ψ.mem_pt_iff hy h).2 e)
  obtain ⟨z, le, c'⟩ := y.exists_centre V.valuation fun r => by
    have := (c (SetLike.algebraMap_mem_graded X.deg r) X.one_mem x.ideal.one_notMem).1
    rwa [map_one, map_one, show φ (algebraMap k _ r) = _ from (congrArg (value hy) ((ψ.hom.commutes r).trans (IsScalarTower.algebraMap_apply k T.B.A _ r))).trans (value_algebraMap hy (algebraMap k _ r))] at this
  refine ⟨z, le, Point.IsCentre.unique (v := V.valuation.comap φ) (fun g a b ha hb n => ?_) c⟩
  obtain ⟨⟨s, hs, m, hm, e, p⟩, t, ht, m', hm', e', q⟩ := And.intro (ψ.exists_frac ha 1 z) (ψ.exists_frac hb 1 z)
  have hz := mem_zeros_of_le hy le
  have := c' (T.B.mul_mem t.mem hm (add_left_comm ..)) (T.B.mul_mem s.mem hm' rfl) (z.isPrime.mul_notMem hs (mt (q z hz ht).2 n))
  simp only [Valuation.comap_apply, map_mul (algebraMap T.B.A _), ← value_frac hy e, ← value_frac hy e'] at this
  have pos {s} (h : s ∉ z.ideal) : 0 < V.valuation (algebraMap _ _ s) := by simpa [zero_lt_iff] using mt (@le _) h
  rw [mul_left_comm] at this
  simp only [map_mul, mul_le_mul_iff_right₀ (pos hs), mul_le_mul_iff_right₀ (pos ht), mul_lt_mul_iff_right₀ (pos hs), mul_lt_mul_iff_right₀ (pos ht)] at this
  exact ⟨this.1, fun h => this.2 (z.ideal.mul_mem_left _ ((p z hz hs).1 h))⟩

theorem isMax_pt (hy : y ∈ T.B.zeros T.core) (m : IsMax y) : IsMax (ψ.pt y) := fun _ l =>
  let ⟨_, p, e⟩ := ψ.exists_ge hy l; (m.eq_of_le p ▸ e).ge

theorem pt_le_pt (hy : y ∈ T.B.zeros T.core) (hz : z ∈ T.B.zeros T.core) : ψ.pt y ≤ ψ.pt z ↔ y ≤ z := by
  refine ⟨fun l a h => by_contra fun n => ?_, ψ.pt_mono hy⟩
  obtain ⟨w, p, m, n⟩ := z.exists_isMax_notMem n
  have hw := mem_zeros_of_le hz p
  obtain ⟨u, q, e⟩ := ψ.exists_ge hy (l.trans (ψ.pt_mono hz p))
  obtain ⟨v, r, m'⟩ := u.exists_isMax
  obtain rfl := ψ.injOn ⟨hw, m⟩ ⟨mem_zeros_of_le hy (q.trans r), m'⟩ ((ψ.isMax_pt hw m).eq_of_le (e ▸ ψ.pt_mono (mem_zeros_of_le hy q) r))
  exact n (r (q h))

theorem pt_injOn : Set.InjOn ψ.pt (T.B.zeros T.core) := fun _ p _ q e => le_antisymm ((ψ.pt_le_pt p q).1 e.le) ((ψ.pt_le_pt q p).1 e.ge)

theorem isUpperSet_core : IsUpperSet ψ.core := by
  rintro _ x l ⟨y, hy, rfl⟩
  exact (ψ.exists_ge hy l).imp fun z h => ⟨mem_zeros_of_le hy h.1, h.2⟩

theorem isMax_of_pt (hy : y ∈ T.B.zeros T.core) (m : IsMax (ψ.pt y)) : IsMax y := fun _ l => (ψ.pt_le_pt (mem_zeros_of_le hy l) hy).1 (m (ψ.pt_mono hy l))

theorem exists_isMax (h : x ∈ ψ.core) : ∃ y ∈ T.B.zeros T.core, IsMax y ∧ x ≤ ψ.pt y :=
  let ⟨y, hy, e⟩ := h; let ⟨z, l, m⟩ := y.exists_isMax; ⟨z, mem_zeros_of_le hy l, m, e ▸ ψ.pt_mono hy l⟩

theorem isClosed_image {Z : Set T.B.Point} (c : IsClosed Z) (l : Z ⊆ T.B.zeros T.core) : IsClosed (ψ.pt '' Z) := by
  obtain ⟨t, e⟩ := exists_finset_generic c
  have m {y} (h : y ∈ t) := l ((e y).2 ⟨y, h, le_rfl⟩)
  convert isClosed_biUnion_finset (s := t) fun y _ => isClosed_Ici (a := ψ.pt y)
  refine subset_antisymm (Set.image_subset_iff.2 fun z h => let ⟨y, p, q⟩ := (e z).1 h; Set.mem_biUnion p (ψ.pt_mono (m p) q)) ?_
  exact Set.iUnion₂_subset fun y p x q => (ψ.exists_ge (m p) q).imp fun z h => ⟨(e z).2 ⟨y, p, h.1⟩, h.2⟩

theorem isClosed_core : IsClosed ψ.core := ψ.isClosed_image (isClosed_zeros _) subset_rfl

theorem dim_pt (hy : y ∈ T.B.zeros T.core) : (ψ.pt y).dim = y.dim := by
  refine congrArg ENat.toNat ((Order.coheight_eq_of_strictMono (fun y : T.B.zeros T.core => ψ.pt y) ?_ (fun y x l => ?_) ⟨y, hy⟩).symm.trans
    (Order.coheight_eq_of_strictMono _ (Subtype.strictMono_coe _) (fun y z l => ⟨⟨z, mem_zeros_of_le y.2 l.le⟩, l, rfl⟩) _))
  · exact strictMono_of_le_iff_le fun y z => (ψ.pt_le_pt y.2 z.2).symm
  · obtain ⟨z, p, rfl⟩ := ψ.exists_ge y.2 l.le
    exact ⟨⟨z, mem_zeros_of_le y.2 p⟩, p.lt_of_ne fun e => l.ne (congrArg _ e), rfl⟩

end Chart
end ArthurParameters.Cut
