import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Basic
import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Basic

noncomputable section
namespace FormsAsCovers.Powers.Fraction
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Volume MulOpposite
open QuaternionForms
open Submodule (span subset_span)
open scoped Pointwise

section
variable {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {A B U : Finset F} {Λ θ : ℝ} {z p : F}

theorem tail_split (l : 0 < Λ) (a : sp K A ≤ sp K U) (d : ∀ a ∈ A, z ∣ a) (s : Sep {z} B) (s' : Sep {p} B) (b : p • B ⊆ U) :
    tail K Λ A + (‖p‖ - ‖z‖) * tail K Λ B ≤ tail K Λ U := by
  obtain ⟨q, ker, rank⟩ := exists_cokernel z
  obtain ⟨g, f, off⟩ := s.exists_copy {q}
  have zero : g • q * z = 0 := by rw [← f z (by simp), ← smul_mul', (ker z).2 dvd_rfl, smul_zero]
  grw [← tail_add_le (q := g • q) l a fun a m => by obtain ⟨t, rfl⟩ := d a m; simp [← mul_assoc, zero],
    ← tail_mono (S := (g • q * p) • B) (T := (g • q) • U) (finsetSpan_mono (by rw [mul_smul]; gcongr)), ← le_tail_smul l (by simpa using off.mul s')]
  gcongr
  · simp
  · linarith [rank_sylvester (g • q) p, rank_smul g q]

theorem exists_sample_lt (l : 0 < Λ) (h : tail K Λ U < θ) : ∃ y ∈ sp K U, corank K U (ideal K y) / Λ + ‖y‖ < θ := by
  obtain ⟨y, lt⟩ := exists_tail_lt l h
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) Λ⁻¹
  obtain ⟨_, le, ⟨T, rfl⟩, near⟩ := Rk.exists_fg_near (X := sp K U ⊓ ideal K y) (Y := ⊥) (ne_top_of_le_ne_top Rk_finsetSpan_ne_top (Rk.mono_left inf_le_left))
    (ENNReal.ofReal_pos.2 e).ne'
  replace near : corank K U (sp K T) ≤ corank K U (ideal K y) + ε := ENNReal.toReal_le_of_le_ofReal (add_nonneg corank_nonneg e.le) <| by
    grw [ENNReal.ofReal_add corank_nonneg e.le, ← near, Rk.triangle _ (sp K U ⊓ ideal K y)]; simp [corank]
  obtain ⟨z, m, d⟩ := exists_sample K T.finite_toSet
  refine ⟨z, (le m).1, ?_⟩
  grw [corank_mono le_rfl (show sp K T ≤ ideal K z from finsetSpan_le.2 d), near]
  obtain ⟨t, rfl⟩ := (le m).2
  linear_combination small + rank_mul_le_left y t

theorem smul_mul_set (a : F) (A B : Finset F) : a • A * B = a • (A * B) := smul_mul_assoc ..

theorem sep_smul (h : Sep {z} B) (a : Sep A B) : Sep (z • A) B := Finset.singleton_mul z (s := A) ▸ h.mul a

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {X Y X' Y' T W C : Sys Ω} {ε ε' Λ c : ℝ}

theorem hull_zero (x : X.Over k ⊤) : X.hull k 0 = 0 := (x.hull_le le_rfl).antisymm (Sys.hull_nonneg le_rfl)

theorem covers_pow (r : k.Rich) (x : X.Over k ⊤) (t : T.Over k ⊤) (z : 0 ≤ c) (o : c ≤ 1) (e : 0 ≤ ε)
    (h : ∀ C : Sys Ω, C.Over k ⊤ → ∀ Λ > 0, c * (X * C).hull k Λ + (1 - c) * (W * C).hull k Λ ≤ (T * W * C).hull k Λ + ε * Λ) (m : ℕ) :
    Sys.Covers k ((1 - c) ^ m + m * ε) (T ^ m * W) X := fun C v Λ l => by
  obtain rfl | p := l.eq_or_lt
  · simpa [hull_zero (x.mul v)] using Sys.hull_nonneg le_rfl
  induction m with
  | zero => simp; linarith [(x.mul v).hull_le l, Sys.hull_nonneg (X := W * C) (k := k) l]
  | succ m ih =>
    have a := h _ (v.mul (t.pow m)) Λ p
    have b := Sys.hull_le_mul r (x.mul v).source (t.pow m) l
    rw [← mul_assoc, show W * (C * T ^ m) = T ^ m * W * C by ac_rfl, show T * W * (C * T ^ m) = T ^ (m + 1) * W * C by rw [pow_succ]; ac_rfl] at a
    have : 0 ≤ c * (m * ε * Λ) := by positivity
    have o := sub_nonneg.2 o
    push_cast; linear_combination a + c * b + (1 - c) * ih + this

variable [Products Ω] [Exact k] {S N M : Finset (Op Ω)}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

variable (k) in
structure Row (X : Sys Ω) (S : Finset (Op Ω)) : Prop where
  «over» : X.Over k ⊤
  rep : ∃ Q : Sys Ω, Q.Over k k ∧ Rep k (X * Q) S

namespace Row

theorem of_rep (r : Rep k X S) (o : 1 ∈ S) : Row k X S := ⟨r.over o, 1, .one, by simpa⟩

theorem copy (g : 𝔖) : Row k X S → Row k X (g • S) | ⟨x, Q, q, r⟩ => ⟨x, Q, q, r.copy g⟩

theorem mul : Row k X S → Row k Y N → Sep S N → Row k (X * Y) (S * N)
  | ⟨x, Q, q, r⟩, ⟨y, Q', q', r'⟩, a => ⟨x.mul y, _, q.mul q', mul_mul_mul_comm X Q Y Q' ▸ r.mul r' a⟩

theorem tail_eq (p : 0 < Λ) : Row k X S → Λ * tail K Λ S = tail K 1 S * X.hull k Λ
  | ⟨x, Q, q, r⟩ => by rw [r.tail_eq p, Sys.hull_mul_const (Exact.rich k) x.source q p.le]; field_simp

theorem exists_sub (h : Row k X S) (o : 1 ∈ S) (s : Y.IsSub k X) (y : Y.Over k ⊤) :
    ∃ (z : Op Ω) (p : K), p ≠ 0 ∧ Row k Y {z} ∧ Sep S {ι p} ∧ z ∈ sp K (S * {ι p}) ∧ ‖z‖ = ‖p‖ * (Y.rank / X.rank) := by
  obtain ⟨v, Q, q, z, p, n, r, a, span⟩ := h
  have rank : (X * Q).rank = ‖p‖ := by
    rw [r.rank, ← tail_one_eq (k := k) (z := z) (S := {z}) (subset_span (by simp)) (by simp), (tail_mono span.le).antisymm (tail_mono span.ge),
      tail_mul_const one_pos a, tail_one o, mul_one]
  obtain ⟨e, real⟩ : ∃ e, Realises k (Y * Q) (z * ι e) := by
    obtain ⟨x, c, eq, ker⟩ := r
    obtain ⟨C, N, A, m, le, e, e'⟩ := s.mul_right q.source
    obtain ⟨g, n, a⟩ := sys_eq_iff.1 (e'.trans eq)
    obtain ⟨d, range⟩ := exists_range k (k.perm_mem g m)
    obtain ⟨w, reg⟩ := OpField.regular c
    have : ι (c * (w * d)) = ι d := by
      rw [← mul_assoc, map_mul, ← Op.range_le_iff (by rw [← map_mul, ← mul_assoc, reg]), range]
      exact ((perm g).le_iff.2 le).trans (n.trans_le (le_trans (b := (ι (c * w) * ι c).range) (by rw [← map_mul, reg]) Op.range_mul_le))
    exact ⟨w * d, x, c * (w * d), by rw [this, range, ← a, sys_perm, e], by ext v; simpa using SetLike.ext_iff.1 ker fun _ => ι (w * d) (v ())⟩
  refine ⟨_, p, n, ⟨y, Q, q, _, 1, one_ne_zero, real, by simp [Volume.Sep, Apart.one.symm], by simp⟩, a, span ▸ (mem_finsetSpan_singleton k).2 ⟨e, rfl⟩, ?_⟩
  have := v.pos
  rw [← real.rank, ← rank, Sys.rank_mul, Sys.rank_mul]; field_simp

end Row

theorem exists_row (x : X.Over k ⊤) (R : Finset (Op Ω)) : ∃ S, Row k X S ∧ 1 ∈ S ∧ Sep R S :=
  let ⟨Q, S, q, r, o⟩ := exists_rep x
  let ⟨g, a⟩ := exists_sep S R
  ⟨_, ⟨x, Q, q, r.copy g⟩, Finset.mem_smul_finset.2 ⟨1, o, smul_one g⟩, a.symm⟩

theorem exists_sys_row (p : 0 < tail K 1 S) : ∃ X, Row k X S := (exists_sys k S).imp fun _ r =>
  ⟨by_contra fun o => p.not_ge ((tail_le_norm (y := 0) fun _ m => zero_dvd_iff.2 (by_contra fun z => o (r.over m z))).trans norm_zero.le), 1, .one, by simpa⟩

variable (k) in
def Ratio (ε : ℝ) (X Y : Sys Ω) : Prop :=
  ∃ (N M : Finset (Op Ω)) (g : 𝔖), Row k X N ∧ 1 ∈ N ∧ Row k Y M ∧ 1 ∈ M ∧ Sep N (g • N) ∧ Frac K ε (N ∪ g • N) M

theorem frac_union {g h : 𝔖} (f : Frac K ε (N ∪ g • N) M) (a : Sep N (g • N)) (b : Sep N (h • N)) : Frac K ε (N ∪ h • N) M := by
  obtain ⟨j, e, e'⟩ := exists_fix (g := h * g⁻¹) a (by simpa only [mul_smul, inv_smul_smul])
  simpa only [Finset.smul_finset_union, e, e', mul_smul, inv_smul_smul] using f.copy_left j

namespace Ratio

theorem mono (l : ε ≤ ε') : Ratio k ε X Y → Ratio k ε' X Y | ⟨N, M, g, x, o, y, i, a, f⟩ => ⟨N, M, g, x, o, y, i, a, f.mono l⟩

theorem «over» : Ratio k ε X Y → X.Over k ⊤ ∧ Y.Over k ⊤ ∧ 0 ≤ ε | ⟨_, _, _, x, _, y, _, _, f⟩ => ⟨x.over, y.over, f.nonneg⟩

theorem one : Ratio k 0 1 1 :=
  have e : (1 : 𝔖) • (1 : Finset (Op Ω)) = 1 := one_smul ..
  ⟨1, 1, 1, .of_rep .one (by simp), by simp, .of_rep .one (by simp), by simp, by simp [Volume.Sep], by simpa using Frac.one⟩

theorem mul : Ratio k ε X Y → Ratio k ε' X' Y' → Ratio k (ε + ε') (X * X') (Y * Y') := by
  rintro ⟨N, M, g, x, o, y, i, a, f⟩ ⟨N', M', g', x', o', y', i', a', f'⟩
  obtain ⟨h, off⟩ := exists_sep (N' ∪ M') (N ∪ M)
  simp only [Finset.smul_finset_union, sep_union, sep_union'] at off
  obtain ⟨j, far⟩ := exists_sep (N ∪ h • N') (N ∪ h • N')
  simp only [Finset.smul_finset_union, sep_union, sep_union'] at far
  obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := far
  have one {A B : Finset (Op Ω)} (a : 1 ∈ A) (b : 1 ∈ B) : 1 ∈ A * h • B := by simpa using Finset.mul_mem_mul a (Finset.smul_mem_smul_finset (a := h) b)
  replace f' := (frac_union (h := h⁻¹ * j * h) f' a' (by simpa only [mul_smul, inv_smul_smul] using a₄.symm.copy h⁻¹)).copy_left h
  simp only [Finset.smul_finset_union, mul_smul, smul_inv_smul] at f'
  have s : Sep (N * h • N') (j • (N * h • N')) := by rw [copy_mul j N (h • N')]; exact (a₁.mul a₂).symm.mul (a₃.mul a₄).symm
  have s' : Sep (N ∪ j • N) (h • N' ∪ j • h • N') := sep_union.2 ⟨sep_union'.2 ⟨off.1.1.symm, a₂.symm⟩, sep_union'.2 ⟨a₃, off.1.1.symm.copy j⟩⟩
  refine ⟨N * h • N', M * h • M', j, x.mul (x'.copy h) off.1.1.symm, one o o', y.mul (y'.copy h) off.2.2.symm, one i i', s,
    ((frac_union f a a₁.symm).mul (f'.copy_right h) s' off.2.2.symm).subset ?_⟩
  rw [copy_mul]
  exact Finset.union_subset (Finset.mul_subset_mul Finset.subset_union_left Finset.subset_union_left)
    (Finset.mul_subset_mul Finset.subset_union_right Finset.subset_union_right)

theorem emb {F : Lin} [Tensor F] [Complete F] [Products F] {k₀ : SubField F} [Exact k₀] {σ : SitedFieldEmbedding F Ω} {X Y : Sys F}
    (c : ∀ {α : Type} [Finite α] {A : F.Sub α}, k₀ A → k (σ A)) : Ratio k₀ ε X Y → Ratio k ε (Count.sysMap σ X) (Count.sysMap σ Y) := by
  rintro ⟨N, M, g, x, o, y, i, a, f⟩
  have row {X S} : Row k₀ X S → Row k (Count.sysMap σ X) (S.image (OpHom.ofFEmb σ)) := fun ⟨x, Q, q, r⟩ =>
    ⟨over_emb c x, _, const_emb c q, map_mul (Count.sysMap σ) X Q ▸ rep_emb c r⟩
  have eq : g • N.image (OpHom.ofFEmb σ) = (g • N).image (OpHom.ofFEmb σ) := by simp [Finset.smul_finset_def, Finset.image_image, Function.comp_def, map_smul]
  exact ⟨_, _, g, row x, Finset.mem_image.2 ⟨1, o, map_one _⟩, row y, Finset.mem_image.2 ⟨1, i, map_one _⟩, eq ▸ sep_image _ a,
    by rw [eq, ← Finset.image_union]; exact f.emb c⟩

theorem covers (h : Ratio k ε X Y) : Sys.Covers k ε Y X := fun C v Λ l => by
  obtain ⟨N, M, g, x, o, y, i, -, f⟩ := h
  obtain rfl | p := l.eq_or_lt
  · simpa [hull_zero (x.over.mul v)] using Sys.hull_nonneg le_rfl
  obtain ⟨S, r, one, a⟩ := exists_row v (N ∪ M)
  rw [sep_union] at a
  have := mul_le_mul_of_nonneg_left ((f.subset Finset.subset_union_left).tail_le (Λ := Λ) a.1 a.2) l
  rw [mul_add, (x.mul r a.1).tail_eq p, (y.mul r a.2).tail_eq p, tail_one_mul one, tail_one_mul one, tail_one o, tail_one i] at this
  linarith

theorem part (h : Ratio k ε W Y) (t : T.Over k ⊤) (s : X.IsSub k (W * T)) (x : X.Over k ⊤) (v : C.Over k ⊤) (l : 0 < Λ) :
    X.rank / (W * T).rank * (X * C).hull k Λ + (1 - X.rank / (W * T).rank) * (W * C).hull k Λ ≤ (Y * (T * C)).hull k Λ + ε * Λ := by
  obtain ⟨N, M, g₀, w, o, y, i, a₀, f⟩ := h
  obtain ⟨S, r, one, a⟩ := exists_row t (N ∪ M)
  rw [sep_union] at a
  obtain ⟨z, p, ne, row, off, mem, rank⟩ := (w.mul r a.1).exists_sub (by simpa using Finset.mul_mem_mul o one) s x
  generalize X.rank / (W * T).rank = c at rank ⊢
  obtain ⟨g, b⟩ := exists_sep N (N ∪ S ∪ {z} ∪ {ι p})
  obtain ⟨R, r', one', d⟩ := exists_row v (N ∪ M ∪ S ∪ {z} ∪ {ι p} ∪ g • N)
  simp only [sep_union, sep_union', and_assoc] at b d
  obtain ⟨bN, bS, bz, bp⟩ := b
  obtain ⟨dN, dM, dS, dz, dp, dg⟩ := d
  have up := (frac_union f a₀ bN.symm).tail_le (Λ := Λ) (C := S * R) (sep_union.2 ⟨(a.1.symm.mul dN.symm).symm, (bS.symm.mul dg.symm).symm⟩) (a.2.symm.mul dM.symm).symm
  have sub : sp K ({z} * R) ≤ sp K ((N ∪ g • N) * (S * R) * {ι p}) := by
    refine (hull_mul_le_of_sep (S := {z}) (T := N * S * {ι p}) (finsetSpan_le.2 fun s m => Finset.mem_singleton.1 m ▸ mem) dz ((dN.mul dS).mul dp)).trans (finsetSpan_mono ?_)
    rw [dp.commute.right_comm (N * S), mul_assoc N S R]
    exact Finset.mul_subset_mul_right (Finset.mul_subset_mul_right Finset.subset_union_left)
  have sub' : ι p • (g • N * R) ⊆ (N ∪ g • N) * (S * R) * {ι p} :=
    ((bp.mul dp.symm).commute.eq.trans (Finset.singleton_mul _)).superset.trans
      (Finset.mul_subset_mul_right (Finset.mul_subset_mul Finset.subset_union_right (Finset.subset_mul_right _ one)))
  have low := tail_split (z := z) l sub (by simp [Finset.mem_mul]) (bz.mul dz.symm).symm (bp.mul dp.symm).symm sub'
  rw [tail_mul_const l ((sep_union.2 ⟨sep_mono off (Finset.subset_mul_left _ one) le_rfl, bp⟩).mul ((sep_mono off (Finset.subset_mul_right _ o) le_rfl).mul dp.symm)),
    OpHom.rank_map, rank] at low
  have e₁ := (row.mul r' dz).tail_eq l
  have e₂ := ((w.copy g).mul r' dg).tail_eq l
  have e₃ := (y.mul (r.mul r' dS) (a.2.symm.mul dM.symm).symm).tail_eq l
  rw [tail_one_mul one', tail_one_eq (z := z) (subset_span (by simp)) (by simp), rank] at e₁
  rw [tail_one_mul one', tail_copy, tail_one o] at e₂
  rw [tail_one (by simpa using Finset.mul_mem_mul i (Finset.mul_mem_mul one one'))] at e₃
  exact le_of_mul_le_mul_left (by linear_combination Λ * low + Λ * ‖p‖ * up - e₁ - ‖p‖ * (1 - c) * e₂ + ‖p‖ * e₃) (norm_pos_iff.2 ne)

theorem quotient {κ θ : ℝ} (h : Ratio k ε X Y) (t : T.Over k ⊤) (pos : 0 < κ) (small : θ ≤ 1 / 2) (few : (Y * T).hull k κ < θ * κ) :
    ∃ T' : Sys Ω, T'.Over k ⊤ ∧ (∀ Λ > 0, (T' * X).hull k Λ ≤ κ + 2 * ε * Λ) ∧ ∀ C : Sys Ω, C.Over k ⊤ → ∀ Λ > 0,
      (T * C).hull k Λ ≤ (T' * C).hull k Λ + θ * Λ ∧ (T' * C).hull k Λ ≤ 2 * (T * C).hull k Λ ∧
        1 / 2 * (T' * C).hull k Λ + (1 - 1 / 2) * C.hull k Λ ≤ (Y * T * C).hull k Λ + ε * Λ := by
  obtain ⟨N₀, M, _, x, o, y, i, -, f⟩ := h
  obtain ⟨S, r, one, a⟩ := exists_row t M
  have both : 1 ∈ M * S := by simpa using Finset.mul_mem_mul i one
  obtain ⟨z, mem, lt⟩ := exists_sample_lt («K» := K) (U := M * S) (θ := θ) pos <|
    lt_of_mul_lt_mul_left (by rw [(y.mul r a).tail_eq pos, tail_one both]; linarith) pos.le
  have zθ : ‖z‖ ≤ θ := by linarith [div_nonneg (corank_nonneg («K» := K) (S := M * S) (Y := ideal K z)) pos.le]
  obtain ⟨q, ker, rank⟩ := exists_cokernel z
  obtain ⟨N, x, o, f, bM, bS, bq⟩ : ∃ N, Row k X N ∧ 1 ∈ N ∧ Frac K ε N M ∧ Sep N M ∧ Sep N S ∧ Sep N {q} := (exists_sep N₀ (M ∪ (S ∪ {q}))).elim fun g b =>
    ⟨_, x.copy g, Finset.mem_smul_finset.2 ⟨1, o, smul_one g⟩, (f.subset Finset.subset_union_left).copy_left g, by simpa only [sep_union'] using b⟩
  obtain ⟨σ, e, le, d, sσ, se⟩ := f.spec bM (sep_union.2 ⟨bS, a⟩)
  have norm : ‖q * σ‖ = 1 - ‖z‖ := rank ▸ (rank_mul_le_left ..).antisymm (by linarith [rank_sylvester q σ, isUnit_iff_rank.1 d.unit])
  have share : tail K 1 ((q * σ) • S) = 1 - ‖z‖ :=
    norm ▸ tail_one_eq (subset_span (Finset.mem_smul_finset.2 ⟨1, one, mul_one _⟩)) (Finset.forall_mem_image.2 fun s _ => dvd_mul_right ..)
  replace le := (rank_mul_le_right q e).trans le
  obtain ⟨T', row⟩ := exists_sys_row (share.trans_gt (show 0 < _ by linarith))
  refine ⟨T', row.over, fun Λ l => ?_, fun C v Λ l => ?_⟩
  · have up := tail_le_norm_add (Λ := Λ) ((d.mul_right (C := S) (by simp only [sep_union, bS, a, sσ, se, and_self])).smul_le q)
    have eq := (row.mul x (sep_smul (by simpa using bq.symm.mul d.sep.symm) bS.symm)).tail_eq l
    rw [tail_one_mul o, share, smul_mul_set, ← bS.commute.eq] at eq
    have : Λ * tail K Λ (q • (M * S)) ≤ corank K (M * S) (ideal K z) := by
      grw [tail_le l _ 0, norm_zero, add_zero, mul_div_cancel₀ _ l.ne', ideal_zero]
      refine ENNReal.toReal_mono Rk_finsetSpan_ne_top (le_trans ?_ (Rk.map_le (lmul K q) ..))
      rw [finsetSpan_smul]; exact Rk.mono le_rfl (Submodule.map_le_iff_le_comap.2 fun x m => (ker x).2 m)
    have : corank K (M * S) (ideal K z) ≤ 1 / 2 * κ := (div_le_iff₀ pos).1 (by linarith [norm_nonneg z])
    nlinarith [Sys.hull_nonneg (X := T' * X) (k := k) l.le, mul_le_mul_of_nonneg_left (up.trans (add_le_add le le_rfl)) l.le]
  obtain ⟨R, r', one', b⟩ := exists_row v (N ∪ M ∪ S ∪ {z} ∪ {q} ∪ {σ} ∪ {e})
  simp only [sep_union, and_assoc] at b
  obtain ⟨dN, dM, dS, dz, dq, dσ, de⟩ := b
  have e₁ := (row.mul r' (sep_smul (by simpa using dq.mul dσ) dS)).tail_eq l
  have e₂ := (r.mul r' dS).tail_eq l
  have e₃ := ((y.mul r a).mul r' (dM.mul dS)).tail_eq l
  have e₄ := r'.tail_eq l
  rw [tail_one_mul one'] at e₁ e₂ e₃
  simp only [share, smul_mul_set, tail_one one, tail_one one', tail_one both, one_mul] at e₁ e₂ e₃ e₄
  have h₀ := Sys.hull_nonneg (X := T' * C) (k := k) l.le
  have z₀ := norm_nonneg z
  refine ⟨?_, by nlinarith [mul_le_mul_of_nonneg_left (tail_smul_le («K» := K) (Λ := Λ) (q * σ) (S * R)) l.le], ?_⟩
  · obtain ⟨c, n, unit⟩ := exists_isUnit_add K (q * σ)
    have := tail_add_smul_le («K» := K) (Λ := Λ) (q * σ) (ι c) (S * R)
    grw [tail_unit_smul unit, tail_le_norm (y := ι c) (S := ι c • _) (Finset.forall_mem_image.2 fun s _ => dvd_mul_right ..), OpHom.rank_map, n, norm] at this
    linear_combination Λ * this + e₁ - e₂ + Λ * zθ + ‖z‖ * h₀
  have up := tail_le_norm_add (Λ := Λ) (((d.mul_right (C := S) (by simp only [sep_union, bS, a, sσ, se, and_self])).mul_right (C := R)
    (by simp only [sep_union, dN.mul dS, dM.mul dS, dσ, de, and_self])).smul_le q)
  have mono := tail_mono («K» := K) (Λ := Λ) (S := (q * σ) • (S * R)) (T := (q * σ) • (N * S * R)) (by gcongr; exact Finset.subset_mul_right _ o)
  have split := tail_add_le (q := q) l (hull_mul_le_of_sep (S := {z}) (finsetSpan_le.2 (by simpa using mem)) dz (dM.mul dS)) fun s m => (ker s).2 (by revert s; simp [Finset.mem_mul])
  rw [Finset.singleton_mul] at split
  have : 0 ≤ 1 / 2 - ‖z‖ := by linarith
  linear_combination Λ * (up + mono + split + le + le_tail_smul («K» := K) l dz) - e₁ + e₃ - ‖z‖ * e₄ +
    (1 / 2 - ‖z‖) * Count.hull_le_mul_left (Exact.rich k) v row.over l.le

theorem exists_inside (h : Ratio k ε X Y) (small : ε ≤ 1 / 2) : ∃ R : Sys Ω, R.Over k ⊤ ∧ ∀ C : Sys Ω, C.Over k ⊤ → ∀ Λ > 0,
    (X * C).hull k Λ ≤ (R * C).hull k Λ + ε * Λ ∧ (R * C).hull k Λ ≤ (X * C).hull k Λ + 2 * ε * Λ ∧
      1 / 2 * (R * C).hull k Λ + (1 - 1 / 2) * C.hull k Λ ≤ (Y * C).hull k Λ := by
  obtain ⟨N, M, _, x, o, y, i, -, f⟩ := h
  obtain ⟨g, σ, e, -, le, d⟩ := f.subset Finset.subset_union_left
  choose! u mem dvd using d.mem
  replace dvd s (m : s ∈ N) : e ∣ σ * s - u s := (d.sep s m σ (by simp)).commute ▸ dvd s m
  have l₁ : sp K (σ • N) ≤ sp K (N.image u) ⊔ ideal K e := finsetSpan_le.2 <| Finset.forall_mem_image.2 fun s m =>
    Submodule.mem_sup.2 ⟨u s, subset_span (Finset.mem_image_of_mem u m), _, dvd s m, add_sub_cancel ..⟩
  have l₂ : sp K (N.image u) ≤ sp K (σ • N) ⊔ ideal K e := finsetSpan_le.2 <| Finset.forall_mem_image.2 fun s m =>
    Submodule.mem_sup.2 ⟨σ * s, subset_span (Finset.smul_mem_smul_finset m), _, neg_mem (show _ ∈ ideal K e from dvd s m), by simp⟩
  have l₃ : sp K (N.image u) ≤ sp K (g • M) := finsetSpan_le.2 (Finset.forall_mem_image.2 mem)
  generalize N.image u = A at l₁ l₂ l₃
  obtain ⟨z, m, gen⟩ := exists_sample K A.finite_toSet
  have share := tail_one_eq m gen
  have large := tail_le_norm_add (Λ := 1) l₁
  rw [tail_unit_smul d.unit, tail_one o, share] at large
  refine (exists_sys_row (share.trans_gt (show 0 < _ by linarith))).imp fun R row => ⟨row.over, fun C v Λ l => ?_⟩
  obtain ⟨S, r, one, b⟩ := exists_row v (N ∪ σ • N ∪ g • M ∪ A ∪ {z} ∪ {e})
  simp only [sep_union, and_assoc] at b
  obtain ⟨dN, dσ, dM, dA, dz, de⟩ := b
  have e₁ := (row.mul r dA).tail_eq l
  have e₂ := (x.mul r dN).tail_eq l
  have e₃ := ((y.copy g).mul r dM).tail_eq l
  have e₄ := r.tail_eq l
  simp only [tail_one_mul one, share, tail_copy, tail_one one, tail_one o, tail_one i, one_mul] at e₁ e₂ e₃ e₄
  have h₁ := tail_le_norm_add (Λ := Λ) (hull_mul_le_sup_ideal l₁ dσ dA de)
  have h₂ := tail_le_norm_add (Λ := Λ) (hull_mul_le_sup_ideal l₂ dA dσ de)
  have h₃ := tail_split (z := z) (p := 1) l (hull_mul_le_of_sep l₃ dA dM) (Finset.forall_mem_image₂.2 fun s m _ _ => (gen s m).mul_right _) dz (by simp [Volume.Sep])
    (by rw [one_smul]; exact Finset.subset_mul_right _ (Finset.mem_smul_finset.2 ⟨1, i, smul_one g⟩))
  rw [smul_mul_set, tail_unit_smul d.unit] at h₁ h₂
  rw [norm_one] at h₃
  have z₁ := sub_nonneg.2 (rank_le_one z)
  have z₂ : 0 ≤ ‖z‖ - 1 / 2 := by linarith
  exact ⟨by linear_combination Λ * (h₁ + le) + e₁ - e₂ + (1 - ‖z‖) * Sys.hull_nonneg (X := R * C) (k := k) l.le,
    by linear_combination Λ * (h₂ + 2 * le + large) - e₁ + e₂ + (1 - ‖z‖) * (row.over.mul v).hull_le l.le,
    by linear_combination Λ * h₃ - e₁ + e₃ - (1 - ‖z‖) * e₄ + (‖z‖ - 1 / 2) * Count.hull_le_mul_left (Exact.rich k) v row.over l.le⟩

end Ratio
end FormsAsCovers.Powers.Fraction
