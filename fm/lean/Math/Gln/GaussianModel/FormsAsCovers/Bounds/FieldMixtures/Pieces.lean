import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.ExactPairRanks
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.StablePiece

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Hall Filter
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)
open QuaternionForms (NRing lies_mul lies_add lies_one lies_zero)

variable {K 𝔄 : Type} [OpField K] [NRing 𝔄] {C : Type*} [Category C] [Abelian C] [SemiLength C] {X : C} {S T : Set Site} {γ : Type*}
  [MulAction GaussianFoundations.Laurent.Sym γ] [Nominal γ] {ε : ℝ}

theorem eventually_off (c : S.Countable) : ∀ᶠ p in fresh 𝔄, Lies Sᶜ p := mem_iInf_of_mem S (mem_iInf_of_mem c (mem_principal_self _))

theorem eventually_apart (z : γ) : ∀ᶠ p in fresh 𝔄, p ⫫ z :=
  let ⟨_, c, o⟩ := exists_lies z; (eventually_off c).mono fun _ h => h.apart o disjoint_compl_left

theorem Words.exists_units (W : Words K 𝔄) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : S.Countable) (z : γ) :
    ∃ E : ι → ι → 𝔄, IsUnits E ∧ (∀ i j, Lies Sᶜ (E i j)) ∧ ∀ i j, z ⫫ E i j := by
  obtain ⟨U, u, o⟩ := exists_lies z
  obtain ⟨E, T, h, -, d, l⟩ := Hall.exists_units (R := K) (ι := ι) (c.union u)
  replace l (i j) : Lies T (W.const (E i j)) := (l i j).of fun g e => by rw [← W.const_smul, e]
  rw [Set.disjoint_union_left] at d
  exact ⟨_, h.map W.const, fun i j => (l i j).mono d.1.subset_compl_left, fun i j => o.apart (l i j) d.2⟩

variable (ρ : 𝔄 →+* End X)

theorem commute_map {x y : 𝔄} (h : x ⫫ y) : Commute (ρ x) (ρ y) := (NRing.commute h).map ρ

def ExactOff (S : Set Site) (w : End X) : Prop := ∀ ⦃x⦄, Lies Sᶜ x → Commute w (ρ x) ∧ RightExact (ρ x) w

def part (x a : 𝔄) (w : End X) : ℝ := size (ρ x * w) - size (ρ x * ρ a * w)

def mean (p : 𝔄 × 𝔄) (w : End X) : ℝ := rank (w.asHom ≫ piece ρ p) / rank (piece ρ p)

variable {ρ} {x y z a : 𝔄} {w : End X}

theorem IsMixture.exactOff (h : IsMixture ρ) (o : Lies S y) : ExactOff ρ S (ρ y) := fun _ l =>
  have d := l.apart o disjoint_compl_left; ⟨commute_map ρ d.symm, h.right d⟩

theorem IsMixture.exactOff_one (h : IsMixture ρ) : ExactOff ρ S 1 := ρ.map_one ▸ h.exactOff lies_one

theorem IsMixture.part_smul (h : IsMixture ρ) {g : GaussianFoundations.Laurent.Sym} (e : g • (x, a) = (x, a)) : part ρ x a (ρ (g • y)) = part ρ x a (ρ y) := by
  have s (u) : size (ρ (g • u)) = size (ρ u) := h.symm g u
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  simp only [part, ← map_mul]
  rw [← s (x * y), ← s (x * a * y)]; simp only [smul_mul', e]

namespace ExactOff

theorem mono (h : ExactOff ρ S w) (l : S ⊆ T) : ExactOff ρ T w := fun _ o => h (o.mono (Set.compl_subset_compl.2 l))

variable (h : ExactOff ρ S w) (ox : Lies Sᶜ x) (oa : Lies Sᶜ a)
include h ox oa

theorem rank_piece : rank (w.asHom ≫ piece ρ (x, x * a)) = part ρ x a w := by
  rw [part, ← map_mul]
  exact (h (lies_mul ox oa)).2.rank_piece (act_comp ρ x a) (h ox).1.eq (h oa).1.eq

end ExactOff

theorem IsMixture.rank_piece (h : IsMixture ρ) (ox : Lies Sᶜ x) (oa : Lies Sᶜ a) : rank (piece ρ (x, x * a)) = part ρ x a 1 :=
  (congrArg rank (Category.id_comp _)).symm.trans (h.exactOff_one.rank_piece ox oa)

theorem IsMixture.part_cut (h : IsMixture ρ) {E : Bool → Bool → 𝔄} (u : IsUnits E) (o : ∀ i j, Lies Sᶜ (E i j)) (d : ∀ i j, (x, a, z) ⫫ E i j)
    (ox : Lies Sᶜ x) (oa : Lies Sᶜ a) (oz : Lies Sᶜ z) (dx : x ⫫ z) (da : a ⫫ z) (k : ExactOff ρ S w) :
    part ρ x a w = part ρ (x * z) a w + 2 * part ρ (E true true * x) (E true true * a + E true false * z) w := by
  simp only [prod_apart, forall_and] at d
  have cx (i j) := commute_map ρ (d.1 i j); have ca (i j) := commute_map ρ (d.2.1 i j); have cz (i j) := commute_map ρ (d.2.2 i j)
  have cw (i j) := (k (o i j)).1
  have wa := (k oa).1; have wz := (k oz).1; have az := commute_map ρ da
  have e : RightExact (ρ (x * a) * w : End X) (ρ z) := .mul (h.right (QuaternionForms.mul_apart dx da)) (ρ.map_mul .. ▸ (k (lies_mul (lies_mul ox oa) oz)).2)
    (commute_map ρ (QuaternionForms.mul_apart dx da)) (k (lies_mul ox oa)).1 wz
  rw [map_mul, wa.symm.right_comm] at e
  have p := e.row_mul ((commute_map ρ dx).mul_left wz).symm az.symm
  have q := row_units (u.map ρ) (fun i j => ((cx i j).mul_left (cw i j)).mul_left (ca i j)) fun i j => ((cx i j).mul_left (cw i j)).mul_left (cz i j)
  have r := size_corner (u.map ρ) fun i j => (cx i j).mul_left (cw i j)
  have m (j v) : ρ (E true true) * (ρ x * w) * (ρ (E true j) * v) = ρ (E true j) * (ρ x * w * v) := by
    rw [((cx ..).mul_left (cw ..)).mul_mul_mul_comm, ← map_mul, u.mul, ite_eq_left rfl]
  simp only [part, map_mul, map_add]
  rw [(((cw ..).mul_right wa).add_right ((cw ..).mul_right wz)).symm.right_comm, mul_assoc (ρ (E ..)) _ w, mul_add, m, m, az.symm.right_comm]
  simp only [wz.symm.right_comm, wa.symm.right_comm]
  linarith

theorem IsMixture.exists_cut (h : IsMixture ρ) (W : Words K 𝔄) (c : S.Countable) (ox : Lies Sᶜ x) (oa : Lies Sᶜ a) (oz : Lies Sᶜ z) (dx : x ⫫ z) (da : a ⫫ z) :
    ∃ x' a', Lies Sᶜ x' ∧ Lies Sᶜ a' ∧ ∀ w, ExactOff ρ S w → part ρ x a w = part ρ (x * z) a w + 2 * part ρ x' a' w :=
  let ⟨_, u, o, d⟩ := W.exists_units Bool c (x, a, z)
  ⟨_, _, lies_mul (o ..) ox, lies_add (lies_mul (o ..) oa) (lies_mul (o ..) oz), fun _ => h.part_cut u o d ox oa oz dx da⟩

theorem IsMixture.exists_piece (h : IsMixture ρ) (W : Words K 𝔄) (big : 0 < len X) {κ ι : Type} [Fintype κ] [Fintype ι] (t : T.Countable) {w : κ → End X}
    (ex : ∀ k, ExactOff ρ T (w k)) (c : κ → ℝ) (z y : ι → 𝔄) (pos : 0 < ε) :
    ∃ p, Lies Tᶜ p ∧ p.1 ∣ p.2 ∧ 0 < rank (piece ρ p) ∧ (∑ k, c k * size (w k)) / len X - ε ≤ ∑ k, c k * mean ρ p (w k) ∧
      ∀ i, z i ⫫ y i → |mean ρ p (ρ (z i * y i)) - mean ρ p (ρ (z i)) * mean ρ p (ρ (y i))| ≤ ε := by
  obtain ⟨S, s, sub, oz, oy⟩ : ∃ S : Set Site, S.Countable ∧ T ⊆ S ∧ Lies S z ∧ Lies S y :=
    let ⟨S, s, o⟩ := exists_lies (z, y); ⟨_, t.union s, Set.subset_union_left, lies_prod.1 (o.mono Set.subset_union_right)⟩
  replace ex (k) := (ex k).mono sub
  let P := {x : 𝔄 // Lies Sᶜ x} × {x : 𝔄 // Lies Sᶜ x}
  have le {w} (k : ExactOff ρ S w) (p : P) : |part ρ p.1 p.2 w| ≤ part ρ p.1 p.2 1 := by
    rw [← k.rank_piece p.1.2 p.2.2, ← h.rank_piece p.1.2 p.2.2, abs_of_nonneg (RamanujanBound.rank_nonneg _)]; exact RamanujanBound.rank_comp_le_right ..
  have top (w) : part ρ 1 0 w = size w := by
    simp only [part, map_one, map_zero, one_mul, zero_mul, sub_eq_self]; exact RamanujanBound.rank_zero
  obtain ⟨⟨⟨x, ox⟩, a, oa⟩, p0, bad, even⟩ := exists_even (m := fun p : P => part ρ p.1 p.2 1) (b := fun p => ∑ k, c k * part ρ p.1 p.2 (w k)) (B := ∑ k, |c k|)
    (fun p => (abs_nonneg _).trans (le h.exactOff_one p))
    (fun p => by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact le (ex k) p))
    (fun i => le (h.exactOff (oy.apply i))) (o := (⟨1, lies_one⟩, ⟨0, lies_zero⟩)) (by rwa [top, size_one]) pos
  simp only [top, size_one] at p0 bad even
  have e {w} (k : ExactOff ρ S w) : mean ρ (x, x * a) w = part ρ x a w / part ρ x a 1 := by rw [mean, k.rank_piece ox oa, h.rank_piece ox oa]
  refine ⟨(x, x * a), (lies_prod.2 ⟨ox, lies_mul ox oa⟩).mono (Set.compl_subset_compl.2 sub), dvd_mul_right .., by rwa [h.rank_piece ox oa],
    by simpa only [e (ex _), Finset.sum_div, mul_div_assoc] using bad, fun i d => ?_⟩
  obtain ⟨U, u, o, k⟩ := (Apart.prod ((lies_prod.2 ⟨ox, oa⟩).apart (oz.apply i) disjoint_compl_left) d.symm).symm.exists_countable
  obtain ⟨g, fix, o⟩ : ∃ g : GaussianFoundations.Laurent.Sym, g • ((x, a), y i) = ((x, a), y i) ∧ Lies Sᶜ (g • z i) := by
    obtain ⟨A, dA, oA⟩ := (o.apart k disjoint_compl_left).exists_frame
    obtain ⟨g', l⟩ := exists_smul_off A (s.union u)
    obtain ⟨g, fix, e⟩ := Frame.exists_perm₁ dA (l.apart k (disjoint_compl_left.mono_right Set.subset_union_right))
    refine ⟨g, fix, ((oA.image g).mono ?_).mono (Set.compl_subset_compl.2 (Set.subset_union_left (t := U)))⟩
    rw [← Set.range_comp]; exact Frame.lies_iff.1 (e ▸ l)
  have dz : (x, a) ⫫ g • z i := by
    have := ((lies_prod.2 ⟨ox, oa⟩).apart (oz.apply i) disjoint_compl_left).smul g
    rwa [show g • (x, a) = (x, a) from congrArg Prod.fst fix] at this
  rw [prod_apart] at dz
  obtain ⟨x', a', ox', oa', cut⟩ := h.exists_cut W s ox oa o dz.1 dz.2
  have := even (⟨_, lies_mul ox o⟩, ⟨a, oa⟩) (⟨_, ox'⟩, ⟨_, oa'⟩) (cut _ h.exactOff_one)
    (by rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [cut _ (ex k)]; ring)
    (fun i => cut _ (h.exactOff (oy.apply i))) i
  have m (v) (f : g • v = v) : part ρ (x * g • z i) a (ρ v) = part ρ x a (ρ (z i * v)) := by
    rw [← h.part_smul (y := z i * v) (congrArg Prod.fst fix), smul_mul', f]
    simp only [part, map_mul, mul_assoc, (commute_map ρ dz.2).left_comm]
  have m1 := m 1 (smul_one g)
  rw [map_one, mul_one] at m1
  rwa [e (h.exactOff (lies_mul (oz.apply i) (oy.apply i))), e (h.exactOff (oz.apply i)), e (h.exactOff (oy.apply i)), ← m _ (congrArg Prod.snd fix), ← m1]

end FormsAsCovers.Bound.Field
