import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.CocycleCoordinates
namespace ArtinAllFields.EF.Sh.Meta
open _root_.ArtinAllFields.Cx Lc MetaplecticWeights
open scoped Classical
variable {p q n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {σ ζ : K}

namespace MetaplecticWeights
noncomputable def blockStart (B : Blk (n + 1) M K) (v : Pl K) (i : Fin (n + 1)) : ℤ := if B.Has v i then B.o v else i

variable {B : Blk (n + 1) M K} {v : Pl K} {i j : Fin (n + 1)}

theorem has_or_eq_of_blockStart_eq (e : blockStart B v i = blockStart B v j) : (B.Has v i ∧ B.Has v j) ∨ i = j ∧ ¬ B.Has v i := by unfold blockStart Blk.Has at *; grind
theorem lt_and_not_has_of_wts_lt (e : blockStart B v j < blockStart B v i) : j < i ∧ ¬ (B.Has v i ∧ B.Has v j) := by unfold blockStart Blk.Has at *; grind

theorem exists_idx : B.Has v i → ∃ k, B.idx v k = i := fun ⟨_, a, b⟩ => ⟨⟨i - B.o v, by omega⟩, Fin.ext (by simp only [Blk.idx]; omega)⟩

theorem inJ_of_tri {X : Side p K} (q0 : q ≠ 0) (hV : B.V ⊆ wild p K) {b g t} (h : B.IsTri X b g t) (m : g ∈ cong (p * q ^ 2) K M)
    (pw : ∀ i : Fin n, ∃ s, s ^ q = evU v (t i.castSucc)) : ∃ t, InJ q (blockStart B v) t (evG v b).val := by
  obtain ⟨s, pw, one, tri⟩ : ∃ s : Fin (n + 1) → (v.adicCompletion K)ˣ, (∀ i : Fin n, ∃ r, r ^ q = s i.castSucc) ∧ (∀ i : Fin (n + 1), B.Has v i → s i = 1) ∧
      ∀ i j : Fin (n + 1), j ≤ i → ¬ (B.Has v i ∧ B.Has v j) → (evG v b).val i j = Matrix.diagonal (fun i => (s i).val) i j := by
    refine ⟨fun i => evU v (mix X.P ((t i)⁻¹, t i)), fun i => ?_, fun i k => by simp [show evU v (t i) = 1 from Units.ext (h.one v i k)],
      fun i j l k => (h.tri v i j l k).trans (by rw [nat_diag]; exact congrFun₂ (map_diag v _) i j)⟩
    obtain ⟨r, e⟩ := pw i
    by_cases k : v ∈ X.P
    exacts [⟨r⁻¹, by simp [k, e]⟩, ⟨r, by simp [k, e]⟩]
  have pos := MetaplecticWeights.sq_pos q0 v
  refine ⟨s, fun i j e => ?_, pw, fun i j l => (tri i j (lt_and_not_has_of_wts_lt l).1.le (lt_and_not_has_of_wts_lt l).2).trans (Matrix.diagonal_apply_ne _ (lt_and_not_has_of_wts_lt l).1.ne'), fun i j e => ?_⟩ <;>
    obtain ⟨a, c⟩ | ⟨rfl, a⟩ := has_or_eq_of_blockStart_eq e
  · rw [one i a, one j c]
  · rfl
  · obtain ⟨i, rfl⟩ := exists_idx a
    obtain ⟨j, rfl⟩ := exists_idx c
    have lt : ‖algebraMap K (v.adicCompletion K) p‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2 ((Tm.val_alg _).trans_lt (mem_wild.1 (hV a.1)))
    have le := (ArtinSoluble.Z.K.Ad.v_le (z := ev v _)).1 ((mem_cong.1 m).2 i j v)
    rw [one _ a, show (evG v b).val (B.idx v i) (B.idx v j) = _ from h.block v a.1 i j]
    refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left pos lt)
    simpa [Matrix.one_apply, Blk.idx, Fin.val_inj] using le
  · simpa [tri i i le_rfl fun k => a k.1] using pos

theorem lg_eq_mul_lg_val {r i : ℕ} (h : Ok (p * r) σ S) (h' : Ok p ζ S) (e : ζ ^ i = σ ^ r) (n : v ∉ S) {u : Kˣ} (hu : v.valuation K u = 1) :
    lg p ζ v u = (i * (lg (p * r) σ v u).val : ℕ) := by
  have k := (h.powerResidue_discreteLog_eq_iff n hu).1 rfl
  obtain ⟨c, hc⟩ := h.dvd n
  rw [hc, Nat.mul_div_cancel_left _ h.odd.pos] at k
  rw [h'.powerResidue_discreteLog_eq_iff n hu, hc, mul_assoc, Nat.mul_div_cancel_left _ h'.odd.pos, ZMod.val_natCast, ← pow_eq_pow_mod _ h'.root.pow_eq_one, pow_mul ζ, e, pow_right_comm, pow_mul']
  have hσ : v.valuation K σ ≤ 1 := (pow_le_one_iff h.odd.pos.ne').1 (by rw [← map_pow, h.root.pow_eq_one, map_one])
  obtain ⟨y, hy⟩ := sub_dvd_pow_sub_pow ((⟨u.1, hu.le⟩ : (v.valuation K).integer) ^ c) (⟨σ, hσ⟩ ^ (lg (p * r) σ v u).val) r
  replace hy := congrArg Subtype.val hy
  push_cast at hy
  rw [hy, map_mul]
  exact (mul_le_of_le_one_right' y.2).trans_lt k
end MetaplecticWeights

theorem exists_cocycle (rec : Recip K) (X : Side p K) (lev : IsLev p S) (hq : ∃ e, q = p ^ (e + 1)) (hσ : IsPrimitiveRoot σ q) (hζ : IsPrimitiveRoot ζ p)
    (B : Blk (n + 1) M K) (hV : B.V ⊆ wild p K) (hB : ∀ v, ¬ B.Has v n) : ∃ k, IsCocycle (q := q) X S B ζ k := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, hq⟩ := hq
  have h' : Ok p ζ S := ⟨hp.odd_of_ne_two X.odd, hζ, lev⟩
  have h : Ok q σ S := ⟨hq ▸ h'.odd.pow, hσ, lev.finite, fun v m => lev.wild (v.isPrime.mem_of_pow_mem (e + 1) (by rwa [← Nat.cast_pow, ← hq]))⟩
  have ne : S.Nonempty := by
    obtain ⟨P, mx, m⟩ := exists_max_ideal_of_mem_nonunits (a := (p : NumberField.RingOfIntegers K)) fun k =>
      hp.not_isUnit (Int.ofNat_isUnit.1 (.of_map (algebraMap ℤ (NumberField.RingOfIntegers K)) _ (by rwa [map_natCast])))
    exact ⟨⟨P, mx.isPrime, by rintro rfl; simp [hp.ne_zero] at m⟩, lev.wild m⟩
  obtain ⟨k, mul, sm, off, tri, unit⟩ := exists_plain rec h ne (fun v => if v ∈ X.P then -blockStart B v else blockStart B v) fun v i e =>
    ((has_or_eq_of_blockStart_eq (B := B) (v := v) (j := .last n) (by split_ifs at e; exacts [neg_injective e, e])).resolve_left fun k => hB v k.2).1
  rw [pow_succ'] at hq
  subst hq
  have : NeZero (p * p ^ e) := ⟨h.odd.pos.ne'⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ^ p ^ e) (by rw [← pow_mul', hσ.pow_eq_one])
  refine ⟨fun γ a => i * k γ (X.nat a), fun γ γ' a => by simp only [mul, mul_add, map_mul, Side.emb, MonoidHom.comp_apply, X.nat_nat],
    fun γ => ((sm γ).comp_continuous (continuous_nat X)).comp _, fun u m γ a => by rw [map_mul, X.nat_part, off (X.nat u) (mix_mem_cong _ (contra_mem_cong m) m)],
    fun b g t tr m pw γ a => ?_, fun u ψ su cl res a => ?_⟩
  · rw [map_mul, X.nat_part, tri _ fun v k => ?_]
    obtain ⟨s, j⟩ := inJ_of_tri (v := v) h.odd.pos.ne' hV tr m fun i => (pw i).imp' (evU v) fun s e => by simpa [k] using congrArg (evU v) e.symm
    rw [evalGL_nat]; split_ifs
    exacts [⟨s, .inr (by rw [← map_inv, val_inverseTranspose, inv_inv]; exact j.transpose)⟩, ⟨s, .inl j⟩]
  · rw [nat_levi]
    refine unit (ZMod p) ((ZMod.castHom (dvd_mul_right p _) (ZMod p)).toAddMonoidHom.comp (.mulLeft i)) u ψ
      (fun x => Multiplicative.toAdd.injective (by simp)) su cl (fun v n => ?_) (X.nat a.1, X.nat a.2)
    have hu := (IdeleCharacterComponents.val_princ _).symm.trans (su v n)
    rw [← (h'.powerResidue_discreteLog_eq_iff n hu).2 (res v n), lg_eq_mul_lg_val h h' hi n hu]
    simp

end ArtinAllFields.EF.Sh.Meta
