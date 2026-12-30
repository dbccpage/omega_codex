import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Brauer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
namespace ArtinSoluble.PoitouTate₃
open scoped Pointwise

structure ALevel (p : ℕ) (U : Subgroup GQ) {ι : Type} (v : ι → QPlace) : Prop where
  isOpen : IsOpen (U : Set GQ)
  complex : (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U) ∨ p ≠ 2
  inj : ∀ i j, ∀ g ∈ U, g • v i = v j → i = j
  over_p : ∀ w : QPlace, w.char = p → ∃ i, ∃ g ∈ U, g • v i = w

variable {p : ℕ} {U : Subgroup GQ} {ι A : Type} [AddCommGroup A]

theorem QLevel.any {v : ι → QPlace} (h : QLevel p U v) : ALevel p U v := ⟨h.1, .inl h.2, h.3, h.4⟩

open Polynomial in
theorem exists_quadratic (v : QPlace) :
    ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ N) ∧ v.D ≤ N ∧ N.index = 2 := by
  suffices ∃ N : Subgroup GQ, (∀ a ∉ N, ∀ b ∉ N, b * a ∈ N) ∧ IsOpen (N : Set GQ) ∧ (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ N) ∧ v.D ≤ N from
    this.imp fun N ⟨h, o, c, l⟩ => ⟨o, c, l, Subgroup.index_eq_two_iff_exists_notMem_and.2 ⟨_, c 1, fun b => or_iff_not_imp_right.2 (h _ (c 1) b)⟩⟩
  obtain ⟨y, hy, e⟩ : ∃ y ∈ v.ideal, y * (1 - y) = v.char := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero Qb (X ^ 2 - X + C (v.char : ℤ))
      (ne_of_eq_of_ne (b := 2) (by compute_degree!) (by decide))
    obtain ⟨z, rfl⟩ : ∃ z : AlgebraicIntegers₃, (z : Qb) = y := ⟨⟨y, _, by monicity!, hy⟩, rfl⟩
    have e : z * (1 - z) = v.char := by ext; simp at hy ⊢; linear_combination -hy
    exact (v.isMaximal.isPrime.mem_or_mem (e ▸ v.char_mem)).elim (⟨_, ·, e⟩) (⟨_, ·, by linear_combination e⟩)
  have e' : ∀ g : GQ, g y * (1 - g y) = v.char := fun g => by simpa using congrArg (fun z : AlgebraicIntegers₃ => g z) e
  refine ⟨MulAction.stabilizer GQ (y : Qb), fun a ha b hb => ?_, (GQ.isLocallyConstant_apply _).isOpen_fiber _, fun g h => ?_, fun g hg => ?_⟩
  · have k : ∀ g : GQ, g y ≠ y → g y = 1 - y := fun g n => mul_left_cancel₀ (sub_ne_zero.2 n) (by
      have : (y : Qb) * (1 - y) = v.char := e' 1
      linear_combination this - e' g)
    show b (a y) = y
    rw [k a ha, map_sub, map_one, k b hb, sub_sub_cancel]
  · have h1 : (Qb.toC (g.symm y)).im = 0 :=
      Complex.conj_eq_iff_im.1 ((Qb.toComplex_conj _).symm.trans (congrArg Qb.toC (g.eq_symm_apply.2 h)))
    have h2 := congrArg (fun z => (Qb.toC z).re) (e' g.symm)
    have h3 : (1 : ℝ) ≤ v.char := Nat.one_le_cast.2 v.char_prime.pos
    simp [h1] at h2
    nlinarith [sq_nonneg ((Qb.toC (g.symm y)).re - 1 / 2)]
  have h1 : g • y * (1 - g • y) = v.char := NumberField.RingOfIntegers.ext (e' g)
  have h2 : g • y ∈ (g • v).ideal := Ideal.smul_mem_pointwise_smul _ _ _ hy
  rw [QPlace.mem_D.1 hg] at h2
  obtain h | h := mul_eq_zero.1 (show (g • y - y) * (g • y + y - 1) = 0 by linear_combination e - h1)
  · exact congrArg (fun z : AlgebraicIntegers₃ => (z : Qb)) (sub_eq_zero.1 h)
  · exact (v.ideal.one_notMem (sub_eq_zero.1 h ▸ add_mem h2 hy)).elim

theorem IsBrauer.sum_any [hp : Fact p.Prime] {inv} (b : IsBrauer p inv) (hU : IsOpen (U : Set GQ))
    (ok : (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U) ∨ p ≠ 2) (t : IsTorsionKilledByPow p A) {c} (z : Z2 (tw (ratCyclotomicCharacter p) A) U c) [Fintype ι] (v : ι → QPlace)
    (inj : ∀ i j, ∀ g ∈ U, g • v i = v j → i = j) (h0 : ∀ w, (∀ i, ∀ g ∈ U, g • v i ≠ w) → inv U w A c = 0) :
    ∑ i, inv U (v i) A c = 0 := by
  classical
  by_cases cx : ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U
  · exact b.sum hU cx t z v inj h0
  have half : ∀ a : A, 2 • a = 0 → a = 0 := fun a h => by
    obtain ⟨n, hn⟩ := t
    obtain ⟨k, hk⟩ := (hp.1.odd_of_ne_two (ok.resolve_left cx)).pow (n := n)
    simpa [hk, add_smul, mul_nsmul, h] using hn a
  have res : ∀ {N : Subgroup GQ}, IsOpen (N : Set GQ) → N.index = 2 → ∀ w : QPlace,
      inv (N ⊓ U) w A c = if w.D ⊓ U ≤ N then inv U w A c else 2 • inv U w A c := fun {N} o i w => by
    have := Subgroup.normal_of_index_eq_two i
    rw [b.res (U' := N ⊓ U) (o.inter hU) inf_le_right w t (z.mono inf_le_right), ← Subgroup.inf_relIndex_right, inf_assoc,
      inf_of_le_right (inf_le_right : w.D ⊓ U ≤ U), Subgroup.inf_relIndex_right]
    obtain h | h := (Nat.dvd_prime Nat.prime_two).1 (i ▸ N.relIndex_dvd_index_of_normal (w.D ⊓ U)) <;>
      simp only [← Subgroup.relIndex_eq_one, h] <;> simp
  have split : ∀ {N : Subgroup GQ}, N.index = 2 → ∀ g ∈ U, ∀ w : QPlace, (g • w).D ⊓ U ≤ N ↔ w.D ⊓ U ≤ N := fun {N} i => by
    have : ∀ g ∈ U, ∀ w : QPlace, (g • w).D ⊓ U ≤ N → w.D ⊓ U ≤ N := fun g hg w h x hx => by
      simpa using (Subgroup.normal_of_index_eq_two i).mem_comm (@h (g * x * g⁻¹)
        ⟨QPlace.mem_D.2 (by simp [mul_smul, QPlace.mem_D.1 hx.1]), U.mul_mem (U.mul_mem hg hx.2) (U.inv_mem hg)⟩)
    exact fun g hg w => ⟨this g hg w, fun h => this _ (inv_mem hg) _ (by rwa [inv_smul_smul])⟩
  have sm₀ : ∀ {N : Subgroup GQ}, IsOpen (N : Set GQ) → (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ N) → N.index = 2 → ∀ g ∈ N ⊓ U, ∀ w,
      inv U (g • w) A c = inv U w A c := fun {N} o cx i g hg w => by
    have := b.smul (U := N ⊓ U) (o.inter hU) (fun g h => cx g h.1) t (z.mono inf_le_right) g hg w
    simp only [res o i, split i g hg.2] at this
    split_ifs at this
    exacts [this, sub_eq_zero.1 (half _ (by rw [smul_sub, this, sub_self]))]
  obtain ⟨N, o, cN, -, i⟩ := exists_quadratic (QPlace.exists_char_eq hp.1).choose
  have sm : ∀ g ∈ U, ∀ w, inv U (g • w) A c = inv U w A c := fun g hg w => by
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter hU) ⟨N.one_mem, U.one_mem⟩
    obtain ⟨x, -, φ, f, m⟩ := ClassicalResults.chebotarev W.toSubgroup W.isOpen g 0
    obtain ⟨N', o', c', l, i'⟩ := exists_quadratic x
    rw [← mul_inv_cancel_left φ g, mul_smul, sm₀ o' c' i' φ ⟨l f.mem_D, U.inv_mem_iff.1 ((U.mul_mem_cancel_right hg).1 (hW m).2)⟩,
      sm₀ o cN i _ (hW m)]
  obtain ⟨s, sU, sN⟩ : ∃ s ∈ U, s ∉ N := (not_forall_not.1 cx).elim fun g h => ⟨_, h, cN g⟩
  have ne : ∀ (k : {k // (v k).D ⊓ U ≤ N}) j, ∀ g ∈ N ⊓ U, g • s • v k ≠ v j := fun k j g hg e => by
    rw [smul_smul] at e
    obtain rfl := inj _ _ _ (U.mul_mem hg.2 sU) e
    exact sN ((N.mul_mem_cancel_left hg.1).1 (k.2 ⟨QPlace.mem_D.2 e, U.mul_mem hg.2 sU⟩))
  refine half _ (Eq.trans ?_ (b.sum (U := N ⊓ U) (o.inter hU) (fun g h => cN g h.1) t (z.mono inf_le_right)
    (Sum.elim v fun k : {k // (v k).D ⊓ U ≤ N} => s • v k) ?_ fun w hw => ?_))
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_subtype {k | (v k).D ⊓ U ≤ N} (by simp) fun k => inv (N ⊓ U) (s • v k) A c, Finset.sum_filter,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [res o i, split i s sU, sm s sU]
    split_ifs <;> simp [two_smul]
  · rintro (j | j) (k | k) g hg e
    · rw [inj j k g hg.2 e]
    · exact (ne k j _ (inv_mem hg) (inv_smul_eq_iff.2 e.symm)).elim
    · exact (ne j k g hg e).elim
    · rw [Subtype.ext (inj j k (s⁻¹ * (g * s)) (U.mul_mem (inv_mem sU) (U.mul_mem hg.2 sU)) (by
        rw [mul_smul, mul_smul, inv_smul_eq_iff]; exact e))]
  suffices inv U w A c = 0 by simp [res o i, this]
  refine h0 w fun k g hg e => ?_
  have gN : g ∉ N := fun h => hw (.inl k) g ⟨h, hg⟩ e
  refine hw (.inr ⟨k, fun d hd => by_contra fun n => ?_⟩) (g * s⁻¹)
    ⟨(Subgroup.mul_mem_iff_of_index_two i).2 (by simp [gN, sN]), U.mul_mem hg (inv_mem sU)⟩ (by simpa [mul_smul] using e)
  exact hw (.inl k) (g * d) ⟨(Subgroup.mul_mem_iff_of_index_two i).2 (iff_of_false gN n), U.mul_mem hg hd.2⟩
    (by simpa [mul_smul, QPlace.mem_D.1 hd.1] using e)

end ArtinSoluble.PoitouTate₃
