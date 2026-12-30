import Gln.GaussianModel.MaassForms.Descent.Counting.Layers
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Descent.Counting
open Maass.Descent (hull degree)
open GaussianFoundations.Integers (constants)

variable {Ω Ω' : Lin} [World Ω] [World Ω'] {A B I K N X : Ω.Sub Unit} {c t D Λ u w m δ ε : ℝ}

theorem excess_top_unit₂ {L : Lin} [Ranked L] (K : L.Sub Unit) : exc ⊤ K = 1 - rk K := by simp [exc]

theorem hull_eq (A : Ω.Sub Unit) (Λ : ℝ) : hull A Λ = rawHull (constants Ω) Λ ⊤ A := by
  simp only [rawHull, excess_top_unit₂]; rfl

def IsEven (t D : ℝ) (I : Ω.Sub Unit) : Prop := ∃ I', IsSubbundlePair I' I ∧ (∀ S, On S I → On S I') ∧ SlopesGe 0 ⊥ I' (-t) ∧ h1 I' ⊤ (-D) ≤ t * (1 - rk I)

theorem isEven_of_isBlock (h : IsBlock t D I) (p : 0 < t) (l : c ≤ D) : IsEven t c I :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, (h1_anti (quotient h.1.1) (neg_le_neg l)).trans (h1_le_of_laplace h.1.1 p h.2.2.2)⟩

protected theorem IsEven.perm (h : IsEven t D I) (g : Equiv.Perm Site) : IsEven t D (perm g I) := by
  obtain ⟨I', q, o, s, l⟩ := h
  refine ⟨perm g I', ⟨by simpa using q.1, by simpa using q.2, by simpa using q.3⟩, fun S h => on_perm.2 (o _ (on_perm.1 h)),
    by simpa using (alike_perm g (subbundle q.1)).ge s, ?_⟩
  simpa [← h1_perm g (quotient q.1)] using l

theorem exists_cut (b : Bdl A) (h : IsEven t D I) (i : Indep A I) (iN : Indep N I) (p : 0 < t) (hD : 0 ≤ D)
    (k : IsMinimiser (constants Ω) Λ N (A ⊔ I) K) (x : Neutral X) (le : X ≤ N) : ∃ Y ≤ X, ∃ r, Neutral Y ∧ exc X A * (1 - rk I) - exc K (A ⊔ I) ≤ r ∧
      rk X - rk Y ≤ Λ * r ∧ potential t A Y + D * r ≤ potential t A X + t * (1 - rk (A ⊔ I)) := by
  obtain ⟨S, T, s, c, d, oA, oI⟩ := i.exists_countable
  obtain ⟨S', T', s', -, d', oN, oI'⟩ := iN.exists_countable
  obtain ⟨U, u, oX⟩ := exists_on X
  obtain ⟨g, f, d'⟩ := exists_copy (T := T ∩ T') (s.union s') (c.mono Set.inter_subset_left) u (by grind)
  have fA := On.fixed (On.inl oA) f
  have e : perm g (A ⊔ I) = A ⊔ perm g I := by simp [fA]
  have iA : Indep A (perm g I) := fA ▸ i.perm g
  have iX : Indep X (perm g I) := On.indep oX (On.image (On.inter oI oI') g) d'
  have k' := k.perm g
  rw [e, On.fixed (On.inr oN) f] at k'
  obtain ⟨I', q, o, s, l⟩ := h.perm g
  refine ⟨X ⊓ perm g K, inf_le_left, exc X (perm g K ⊔ (A ⊔ perm g I)), Neutral.inf x k'.mem, ?_, by rw [← excess_eq_rank_sub_rank_inf₂, sup_comm]; exact k'.exc_le_mul_exc_sup x le, ?_⟩
  · have a : rk (X ⊔ A ⊔ perm g I) ≤ rk (X ⊔ (perm g K ⊔ (A ⊔ perm g I))) := rk_mono (by order)
    rw [← (perm g).excess_hom_eq K, e, ← (perm g).rk_eq I]
    simp only [exc]; linarith [(iX.sup_left iA).rk_sup, iA.rk_sup]
  · have a := potential_inf b x k'.mem q.1 (indep_of_on iA o) (indep_of_on iX o) s p.le hD
    have r : exc X (perm g K ⊔ (A ⊔ perm g I)) ≤ exc X (perm g K ⊔ (A ⊔ I')) := by gcongr; exact q.3
    rw [(perm g).rk_eq] at l
    rw [target_sup i]
    linarith [mul_le_mul_of_nonneg_left r hD, mul_le_mul_of_nonneg_left l (sub_nonneg.2 (rk_le_one A))]

theorem exists_cuts (b : Bdl A) (h : IsEven t (D + t / δ) I) (i : Indep A I) (iN : Indep N I) (n : A ⊔ I ≠ ⊤) (p : 0 < t) (hD : 0 < D) (z : 0 < δ)
    (k : IsMinimiser (constants Ω) Λ N (A ⊔ I) K) (s : exc K (A ⊔ I) ≤ c * (1 - rk (A ⊔ I))) (x : Neutral X) (le : X ≤ N) :
    ∃ Y ≤ X, Neutral Y ∧ D * (rk X - rk Y) ≤ Λ * (potential t A X - potential t A Y) ∧ exc Y A ≤ (c + δ) * (1 - rk A) := by
  have e := target_pos.2 n
  obtain ⟨j, hj⟩ := exists_nat_gt (potential t A X / (D * (δ * (1 - rk (A ⊔ I)))))
  rw [div_lt_iff₀ (by positivity)] at hj
  induction j generalizing X with
  | zero => exact absurd (potential_nonneg b x p.le) (by simpa using hj)
  | succ j ih =>
    obtain ⟨Y, l₀, r, y, l₁, l₂, l₃⟩ := exists_cut b h i iN p (by positivity) k x le
    rcases le_total r (δ * (1 - rk (A ⊔ I))) with l | l
    · rw [target_sup i] at l s
      exact ⟨X, le_rfl, x, by simp, le_of_mul_le_mul_right (by linarith) (target_pos.2 (ne_top_of_le_ne_top n le_sup_right))⟩
    have a : t * (1 - rk (A ⊔ I)) ≤ t / δ * r := by field_simp; linarith
    have d : D * r ≤ potential t A X - potential t A Y := by linarith
    obtain ⟨Z, l, z, l₄, l₅⟩ := ih y (l₀.trans le) (by push_cast at hj; linarith [mul_le_mul_of_nonneg_left l hD.le])
    exact ⟨Z, l.trans l₀, z, by linarith [mul_le_mul_of_nonneg_left l₂ hD.le, mul_le_mul_of_nonneg_left d k.nonneg], l₅⟩

def Efficient (w m δ : ℝ) (A : Ω.Sub Unit) : Prop := ∃ t > 0, t ≤ δ * w ∧ ∃ D > 0, ∃ I K, Indep A I ∧ I ≠ ⊤ ∧ IsEven t (D + t / δ) I ∧
  IsMinimiser (constants Ω) ((1 + δ) * m / w * D) ⊤ (A ⊔ I) K ∧ exc K (A ⊔ I) ≤ δ * (1 - rk (A ⊔ I))

structure Keeps (σ : SitedFieldEmbedding Ω Ω') (c : ℝ) : Prop where
  pos : 0 < c
  bdl {X : Ω.Sub Unit} : Bdl X → Bdl (σ X)
  ht_eq {X : Ω.Sub Unit} : Bdl X → ht (σ X) = c * ht X
  sub {X : Ω.Sub Unit} (w) : Bdl X → h0 ⊥ (σ X) (c * w) ≤ c * h0 ⊥ X w
  quot {X : Ω.Sub Unit} (w) : Bdl X → h0 (σ X) ⊤ (c * w) ≤ c * h0 X ⊤ w
  minimiser {Λ : ℝ} {N A K : Ω.Sub Unit} : IsMinimiser (constants Ω) Λ N A K → IsMinimiser (constants Ω') Λ (σ N) (σ A) (σ K)

theorem indep_emb {L L' : Lin} [Sited L] [Sited L'] {ι κ : Type} [Finite ι] [Finite κ] {A : L.Sub ι} {B : L.Sub κ} (σ : SitedFieldEmbedding L L') (i : Indep A B) :
    Indep (σ A) (σ B) := i.imp fun _ o => ⟨σ.on o.1, σ.on o.2⟩

namespace Efficient
variable (h : Efficient w m δ A)
include h

protected theorem perm (g) : Efficient w m δ (perm g A) :=
  let ⟨t, p, l, D, d, I, K, i, n, e, k, s⟩ := h
  ⟨t, p, l, D, d, perm g I, perm g K, i.perm g, by simpa [← target_pos] using n, e.perm g, by simpa using k.perm g, by rwa [← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq]⟩

protected theorem map {σ : SitedFieldEmbedding Ω Ω'} (keeps : Keeps σ c) : Efficient (c * w) m δ (σ A) := by
  obtain ⟨t, p, l, D, d, I, K, i, n, ⟨I', q, o, a, b⟩, k, s⟩ := h
  have z := keeps.pos
  refine ⟨c * t, by positivity, by linear_combination c * l, c * D, by positivity, σ I, σ K, indep_emb σ i, by simpa [← target_pos] using n,
    ⟨σ I', ⟨keeps.bdl q.1, keeps.bdl q.2, by simpa using q.3⟩, by simpa using o, ?_, ?_⟩, ?_, by rwa [← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq]⟩
  · have := keeps.sub t q.1
    have e := h0_sub_h1 ⊥ (σ I') (c * t)
    rw [a.h0_eq (subbundle q.1) (by simp)] at this
    simp only [ht_bot, rk_bot, keeps.ht_eq q.1, Emb.rk_eq] at this e
    rw [slopesGe_iff (subbundle (keeps.bdl q.1)), neg_neg]; linarith
  · have e := h0_sub_h1 (σ I') ⊤ (c * -(D + t / δ))
    have e' := h0_sub_h1 I' ⊤ (-(D + t / δ))
    simp only [ht_top, rk_top, keeps.ht_eq q.1, Emb.rk_eq] at e e' ⊢
    rw [show -(c * D + c * t / δ) = c * -(D + t / δ) by ring]
    linear_combination keeps.quot (-(D + t / δ)) q.1 - e + c * (e' + b)
  · rw [show (1 + δ) * m / (c * w) * (c * D) = (1 + δ) * m / w * D by field_simp]
    simpa using keeps.minimiser k

theorem cuts (b : Bdl A) (w0 : 0 < w) (m0 : 0 < m) (z : 0 < δ) (x : Neutral X) :
    ∃ Y ≤ X, Neutral Y ∧ w * (rk X - rk Y) ≤ (1 + δ) * m * potential (δ * w) A X ∧ exc Y A ≤ 2 * δ * (1 - rk A) := by
  obtain rfl | a := eq_or_ne A ⊤
  · exact ⟨X, le_rfl, x, by simp [potential, exc]⟩
  obtain ⟨t, p, l, D, d, I, K, i, n, e, k, s⟩ := h
  obtain ⟨Y, le, y, r, s⟩ := exists_cuts b e i (by simp) (sup_ne_top i a n) p d z k s x le_top
  refine ⟨Y, le, y, le_of_mul_le_mul_left ?_ (div_pos d w0), by linarith⟩
  have : potential t A X - potential t A Y ≤ potential (δ * w) A X :=
    (sub_le_self _ (potential_nonneg b y p.le)).trans (by unfold potential; gcongr; simp)
  convert r.trans (mul_le_mul_of_nonneg_left this k.nonneg) using 1 <;> field_simp

end Efficient

theorem potential_le (b : Bdl A) (x : Neutral X) (t w : ℝ) : potential t A X ≤ h0 A ⊤ (-w) + (w + t) * exc X A := by
  have := le_h0 (quotient b) (Bdl.sup x.1 b) le_sup_right le_top (-w)
  rw [potential, exc]; linarith

structure Full (w m δ : ℝ) (A : Ω.Sub Unit) : Prop where
  width : 0 < w
  mult : 1 ≤ m
  pos : 0 < δ
  le_one : δ ≤ 1
  bdl : Bdl A
  slopes : h0 A ⊤ (-w) ≤ δ * w * (1 - rk A)
  efficient : Efficient w m δ A

namespace Full
variable (h : Full w m δ A)
include h

protected theorem map {σ : SitedFieldEmbedding Ω Ω'} (k : Keeps σ c) : Full (c * w) m δ (σ A) :=
  ⟨mul_pos k.pos h.width, h.mult, h.pos, h.le_one, k.bdl h.bdl,
    by have := k.pos; rw [← mul_neg, Emb.rk_eq]; linear_combination k.quot (-w) h.bdl + c * h.slopes, h.efficient.map k⟩

theorem share_le (k : IsMinimiser (constants Ω) ((1 + ε) * m) N A K) (l : ε ≤ 1) : ε * exc K A ≤ 9 * δ * (1 - rk A) := by
  have ⟨w0, m1, z, z1, b, s, e⟩ := h
  have m0 := one_pos.trans_le m1
  obtain ⟨Y, le, y, r, sY⟩ := e.cuts b w0 m0 z k.mem
  have c := k.cost_minimiser_excess_add_le y
  have n := k.nonneg
  have top : exc K A ≤ 1 - rk A := excess_top_unit₂ A ▸ excess_mono₃ le_top le_rfl
  have r0 := (exc_nonneg ..).trans top
  rw [excess_of_ge₂ k.le, excess_of_ge₂ (le.trans k.le)] at c
  refine le_of_mul_le_mul_left ?_ (mul_pos w0 m0)
  linear_combination w * c + r + w * ((1 + ε) * m) * sY + (1 + δ) * m * (potential_le b k.mem (δ * w) w + s) + w * m * (2 * δ + δ ^ 2) * top +
    2 * w * m * δ * (1 - rk A) * (l + z1)

theorem le_hull (lower : (1 - ε) * m * (1 - rk A) ≤ hull A m) {b : ℝ} (b0 : 0 ≤ b) (hB : Bdl B) (i : Indep A B) (sl : SlopesLe 0 B ⊤ (b * w)) :
    m * (1 - rk A) * (1 - h0 ⊥ B w / w - (ε + 7 * δ)) ≤ hull (A ⊔ B) (4 * (1 + b) * m) := Descent.le_hull fun X x => by
  have ⟨w0, m1, z, z1, hA, s, e⟩ := h
  have m0 := one_pos.trans_le m1
  have r0 := sub_nonneg.2 (rk_le_one A)
  have e0 := exc_nonneg X (A ⊔ B)
  have hM := Bdl.sup hA hB
  have hX := Bdl.sup x.1 hA
  obtain ⟨Y, -, y, r, sY⟩ := e.cuts hA w0 m0 z x
  have pot : potential (δ * w) A X ≤ (1 - rk A) * (h0 ⊥ B w + 2 * δ * w) + (1 + b + δ) * w * exc X (A ⊔ B) := by
    have a₁ := (adds_sup_pow (subbundle hB) hA).symm.h0_le_add w (δ * w)
    have a₂ := (adds_quot_quot hA hB).h0_le_add w (-((1 + b) * w))
    rw [sl.h0_eq (quotient hB) (by linarith)] at a₂
    simp only [show A.pow Unit = A by simp, bot_sup_eq, sup_comm B, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at a₁ a₂
    have l₁ := le_h0 ⟨hA, hM, le_sup_left⟩ (Bdl.inf hX hM) (le_inf le_sup_right le_sup_left) inf_le_right (δ * w)
    have l₂ := le_h0 (quotient hM) (Bdl.sup hX hM) le_sup_right le_top (-((1 + b) * w))
    rw [potential, exc, exc, show X ⊔ (A ⊔ B) = X ⊔ A ⊔ (A ⊔ B) by order]
    linear_combination a₁ + a₂ + l₁ + l₂ + s + ht_sup_add_inf hX hM - δ * w * rk_sup_add_inf (X ⊔ A) (A ⊔ B) +
      (1 - rk A) * (h0_le_add (subbundle hB) (le_add_of_nonneg_right (mul_pos z w0).le : w ≤ _) + δ * w * (rk_le_one B - rk_bot (α := Ω.Sub Unit)))
  have hw := (h0_bot_le hB w0.le).trans (mul_le_of_le_one_right w0.le (rk_le_one B))
  have cY := lower.trans (Descent.cost_hull_le_hullFunctional A m0.le y)
  rw [Descent.cost] at cY ⊢
  refine le_of_mul_le_mul_left ?_ w0
  linear_combination w * cY + r + w * m * sY + (1 + δ) * m * pot + δ * m * (1 - rk A) * (hw + 2 * w * z1) +
    m * w * exc X (A ⊔ B) * ((3 + b + δ) * z1 + 2 * b0) - m * (1 - rk A) * mul_div_cancel₀ (h0 ⊥ B w) w0.ne'

theorem exists_relations (hB : Bdl B) (i : Indep A B) (e : Efficient w m δ (A ⊔ B)) :
    ∃ Y, Neutral Y ∧ 1 - rk Y ≤ m * (1 - rk A) * ((1 + δ) * (1 - rk B + ht B / w) + 4 * δ) ∧ exc Y (A ⊔ B) ≤ 2 * δ * (1 - rk A) := by
  have ⟨w0, m1, z, z1, hA, s, _⟩ := h
  have m0 := one_pos.trans_le m1
  have r0 := sub_nonneg.2 (rk_le_one A)
  have r0' := sub_nonneg.2 (rk_le_one B)
  obtain ⟨Y, -, y, r, sY⟩ := e.cuts (Bdl.sup hA hB) w0 m0 z (Class.top _)
  have d := potential_le hA (Class.top _) (δ * w) w
  simp only [potential, top_sup_eq, ht_top, excess_top_unit₂, target_sup i, i.ht_sup hA hB, rk_top, Nat.card_unique, Nat.cast_one] at r d sY
  refine ⟨Y, y, le_of_mul_le_mul_left ?_ w0, by linear_combination sY + 2 * δ * (1 - rk A) * rk_nonneg B⟩
  linear_combination r + (1 + δ) * m * (1 - rk B) * (d + s) + 2 * δ * m * w * (1 - rk A) * ((1 + δ) * rk_nonneg B + z1) -
    m * (1 - rk A) * (1 + δ) * mul_div_cancel₀ (ht B) w0.ne'

end Full

theorem Full.le_rawHull {ν : ℝ} (h : Full w m δ (A ⊔ I)) (b : Bdl A) (a : Above ν A) (e : IsEven t ((1 - δ) * w + t / δ) I) (i : Indep A I)
    (n : A ⊔ I ≠ ⊤) (p : 0 < t) (ν0 : 0 < ν) (deg : m * (ht A + t * (1 - rk A)) ≤ ν * w * (1 - rk A)) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (small : 9 * δ ≤ ε ^ 4)
    (x : Neutral N) (iN : Indep N I) (large : 1 - rk N ≤ δ * ν * (1 - rk A)) :
    (1 - 5 * ε) * m * (1 - rk (A ⊔ I)) ≤ rawHull (constants Ω) m N (A ⊔ I) := by
  have ⟨w0, m1, z, z1, _, _, _⟩ := h
  have m0 := one_pos.trans_le m1
  have r0 := target_pos.2 n
  have σ0 := target_pos.2 (ne_top_of_le_ne_top n le_sup_left)
  have s₂ : 9 * δ ≤ ε ^ 2 := small.trans (pow_le_pow_of_le_one ε0.le ε1 (by simp))
  have s₁ : 9 * δ ≤ ε := by nlinarith
  have d0 : 0 < 1 - δ := by linarith
  have e0 : 0 ≤ 1 - ε := by linarith
  obtain ⟨K₁, k₁⟩ : ∃ K, IsMinimiser (constants Ω) ((1 - ε) * m) N (A ⊔ I) K := ⟨_, isMinimiser x (by positivity) _⟩
  obtain ⟨K₂, k₂⟩ : ∃ K, IsMinimiser (constants Ω) ((1 + ε ^ 2) * m) N (A ⊔ I) K := ⟨_, isMinimiser x (by positivity) _⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, exc K₁ (A ⊔ I) = ρ * (1 - rk (A ⊔ I)) := ⟨_, (div_mul_cancel₀ _ r0.ne').symm⟩
  have ρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left (hρ ▸ exc_nonneg ..) r0
  obtain ⟨Y₁, l₁, y₁, c₁, sh₁⟩ := exists_cuts b e i iN n p (by positivity) z k₁ hρ.le x le_rfl
  obtain ⟨Y₂, -, y₂, c₂, sh₂⟩ := exists_cuts (c := ε ^ 2) b e i iN n p (by positivity) z k₂ (le_of_mul_le_mul_left
    (by linear_combination h.share_le k₂ (pow_le_one₀ ε0.le ε1) + (1 - rk (A ⊔ I)) * small) (pow_pos ε0 2)) y₁ l₁
  have top : m * potential t A N ≤ ν * w * (1 - rk A) := by
    rw [potential, exc]; linear_combination deg + m * ht_nonneg (Bdl.sup x.1 b) + m * t * rk_le_one (N ⊔ A)
  have p₁ := potential_nonneg b y₁ p.le
  have p₂ := potential_nonneg b y₂ p.le
  rw [exc] at sh₁ sh₂
  have gain : ε * ((1 - δ) * (rk N - rk Y₁)) ≤ ε * (3 * ε * ν * (1 - rk A)) := by
    have mono := rk_mono l₁
    have big : 0 ≤ ε ^ 2 * δ + 2 * δ ^ 2 + 6 * δ := by positivity
    have lo : (1 - δ) * ((1 - ε ^ 2 - 2 * δ) * ν * (1 - rk A)) ≤ (1 - δ) * (rk N - rk Y₂) := by linear_combination (1 - δ) * (a _ y₂ + ν * sh₂ + large)
    refine le_of_mul_le_mul_left ?_ w0
    linear_combination (1 + ε ^ 2) * c₁ + (1 - ε) * (c₂ + (1 + ε ^ 2) * (top + m * p₂) + w * lo + w * ν * (1 - rk A) * (s₂ + big)) +
      w * ε ^ 2 * (1 - δ) * mono + 3 * w * ν * (1 - rk A) * (pow_pos ε0 3).le
  have : 1 - 4 * ε ≤ ρ := le_of_mul_le_mul_left (by
    linear_combination le_of_mul_le_mul_left gain ε0 + (1 - δ) * (a _ y₁ + ν * sh₁ + large) + ν * (1 - rk A) * (s₁ + δ * ρ0 + (6 + 2 * δ) * z.le)) (mul_pos ν0 σ0)
  refine le_trans ?_ (k₁.mul_share_le.trans (unnormalisedHull_mono k₁.nonneg (by nlinarith) le_rfl le_rfl))
  rw [hρ]; linear_combination m * (1 - rk (A ⊔ I)) * ((1 - ε) * this + 4 * sq_nonneg ε)

end Grand.Base
