import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.ModuleMixtures

noncomputable section
namespace FormsAsCovers.Bound.Flat
open Submodule Finset

variable {Λ : Type} [Ring Λ] {V : Values} {B X : Mod Λ V} {K K' : Submodule V.R B.M} {p q t u : Λ}

namespace Mod

variable (B K K') in
def step (u : Λ) : Submodule V.R B.M := K ⊔ K' ⊓ B.im u

variable (B K') in
def rise (t p : Λ) : ℝ := B.dim (K'.comap (B.act p) ⊔ B.im t)

theorem top_le (t g) : B.top t g ≤ B.corank g := sub_le_sub_left (B.dim_mono le_sup_right) _

theorem top_nonneg (t g) : 0 ≤ B.top t g := sub_nonneg.2 (B.dim_le _)

theorem map_im_le (c : Commute t u) : (B.im u).map (B.act t) ≤ B.im u := by rw [← im_mul, c.eq]; exact B.im_le (dvd_mul_right ..)

theorem top_pow_le {g} (c : Commute t g) (n : ℕ) : B.top (t ^ n) g ≤ n * B.top t g := by
  induction n with
  | zero => simp [top, Module.End.one_eq_id]
  | succ n h =>
    have := B.shrink (B.act (t ^ n)) (K := B.im t ⊔ B.im g) (S := B.im (t ^ (n + 1)) ⊔ B.im g) (T := B.im (t ^ n) ⊔ B.im g) le_top
      (by rw [Submodule.map_sup, pow_succ]; exact sup_le_sup (B.im_mul ..).ge (map_im_le (c.pow_left n)))
      (by rw [Submodule.map_top]; exact sup_le le_sup_right (le_sup_of_le_left le_sup_right))
    simp only [top, dim_top] at *; push_cast; linarith

theorem step_le (h : p ∣ q) : B.step K K' q ≤ B.step K K' p := sup_le_sup_left (inf_le_inf_left _ (B.im_le h)) _

theorem map_step (h : B.Stable K) (k : B.Stable K') (u p) : (B.step K K' p).map (B.act u) ≤ B.step K K' (u * p) := by
  rw [step, Submodule.map_sup]
  exact sup_le_sup (h.map_le u) ((map_inf_le _).trans (inf_le_inf (k.map_le u) (B.im_mul ..).ge))

theorem step_eq (p) : B.step K K' p = K ⊔ (K'.comap (B.act p)).map (B.act p) := by rw [map_comap_eq, inf_comm, step]

theorem dim_step (l : K ≤ K') (u) : B.dim (B.step K K' u) = B.dim K + B.dim (K' ⊓ B.im u) - B.dim (K ⊓ B.im u) := by
  rw [step, dim_sup, ← inf_assoc, inf_of_le_left l]

theorem comap_le (k : B.Stable K') (u p) : K'.comap (B.act p) ≤ K'.comap (B.act (u * p)) := fun x m => by simpa using k u _ m

theorem rise_le (k : B.Stable K') (t u p) : B.rise K' t p ≤ B.rise K' t (u * p) := B.dim_mono (sup_le_sup_right (comap_le k u p) _)

theorem dim_step_le (k : B.Stable K') (t u p) :
    B.dim (B.step K K' (u * p)) - B.dim (B.step K K' (u * p * t) ⊔ (B.step K K' p).map (B.act u)) ≤ B.rise K' t (u * p) - B.rise K' t p := by
  refine (B.shrink (B.act (u * p)) (K' := K'.comap (B.act (u * p))) (inf_le_left (b := K'.comap (B.act p) ⊔ B.im t)) ?_ ?_).trans ?_
  · rintro _ ⟨x, ⟨m, n⟩, rfl⟩
    obtain ⟨a, ha, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.1 n
    rw [map_add]
    refine add_mem (mem_sup_right ⟨B.act p a, mem_sup_right ⟨ha, a, rfl⟩, by simp⟩) (mem_sup_left (mem_sup_right ⟨?_, w, by simp⟩))
    exact (Submodule.add_mem_iff_right _ (comap_le k u p ha)).1 m
  · rw [step_eq (u * p)]; exact sup_le_sup_right (le_sup_of_le_left le_sup_left) _
  · have := B.dim_sup (K'.comap (B.act (u * p))) (K'.comap (B.act p) ⊔ B.im t)
    rw [← sup_assoc, sup_of_le_left (comap_le k u p)] at this
    simp only [rise]; linarith

theorem Piece.corank_le_top (k : B.Stable K') (cp : ∀ a, Commute p a) (ct : ∀ a, Commute t a)
    (x : B.Piece (B.step K K' (t * p)) (B.step K K' p) X) (g) : X.corank g ≤ B.top t g := by
  set J := K'.comap (B.act p)
  have st : J.map (B.act g) ≤ J := (k.comap cp).map_le g
  have a := B.shrink (B.act p) (K := J.map (B.act g) ⊔ B.im t ⊓ J) (K' := J) (T := B.step K K' p)
    (S := B.step K K' (t * p) ⊔ (B.step K K' p).map (B.act g)) (sup_le st inf_le_right) (by
      rw [Submodule.map_sup, sup_comm]
      refine sup_le_sup ?_ ?_
      · rintro _ ⟨_, ⟨⟨w, rfl⟩, m⟩, rfl⟩; exact mem_sup_right ⟨m, w, by simp [(ct p).eq]⟩
      · rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩; exact ⟨_, mem_sup_right ⟨m, w, rfl⟩, (act_comm (cp g) w).symm⟩)
    ((step_eq p).trans_le (sup_le_sup_right (le_sup_of_le_left le_sup_left) _))
  have b := B.shrink (B.act g) (K := J ⊔ B.im t) (S := J.map (B.act g) ⊔ B.im t) (T := B.im t ⊔ B.im g) le_top
    (by rw [Submodule.map_sup]; exact sup_le_sup_left (map_im_le (ct g).symm) _) (by rw [Submodule.map_top]; exact sup_le_sup_right le_sup_right _)
  have c := B.dim_sup (J.map (B.act g) ⊔ B.im t) J
  rw [sup_right_comm, sup_of_le_right st, sup_inf_assoc_of_le _ st] at c
  rw [x.corank, top]; linarith [B.dim_top]

theorem Piece.corank_add_le {A Q : Mod Λ V} {K''} (a : B.Piece K K' A) (x : B.Piece K K'' X) (q : B.Piece K' K'' Q) (g) :
    X.corank g ≤ A.corank g + Q.corank g := by
  have := B.dim_sup K' (K ⊔ K''.map (B.act g))
  rw [← sup_assoc, sup_of_le_left a.le] at this
  rw [a.corank, x.corank, q.corank]
  linarith [B.dim_mono (le_inf (sup_le a.le (a.hi.map_le g)) (sup_le_sup_left (map_mono q.le) K))]

theorem Piece.sup {S} (x : B.Piece K K' X) (s : B.Stable S) (l : S ⊓ K' ≤ K) : B.Piece (S ⊔ K) (S ⊔ K') X := by
  have e {N} (a : K ≤ N) (b : N ≤ K') : S ⊓ N = S ⊓ K' := (inf_le_inf_left _ b).antisymm (le_inf inf_le_left (l.trans a))
  refine ⟨s.sup x.lo, s.sup x.hi, sup_le_sup_left x.le _, x.zero, fun a => ?_⟩
  rw [x.corank, Submodule.map_sup, sup_sup_sup_comm, sup_of_le_left (s.map_le a), B.dim_sup S, B.dim_sup S,
    e le_sup_left (sup_le x.le (x.hi.map_le a))]; ring

theorem exists_layer (h : B.Stable K) (k : B.Stable K') (cp : ∀ a, Commute p a) (ct : ∀ a, Commute t a) :
    ∃ X, B.Piece (B.step K K' (t * p)) (B.step K K' p) X ∧ X.act t = 0 :=
  ⟨_, (h.sup (k.inf (.im fun a => (ct a).mul_left (cp a)))).piece (h.sup (k.inf (.im cp))) (step_le ⟨_, ct p⟩),
    LinearMap.ext <| (mkQ_surjective _).forall.2 fun z => (Quotient.mk_eq_zero _).2 (map_step h k _ _ ⟨_, z.2, rfl⟩)⟩

end Mod

namespace Band
open Flat.Mod
variable (𝔹 : Band Λ) {b c k : ℕ} {μ : ∀ ⦃V⦄, Mod Λ V → ℝ} {L : (Λ → ℝ) →L[ℝ] ℝ} {g : Λ} {η A C : ℝ}

theorem comm (n : ℕ) (a) : Commute (𝔹.y ^ n) a := (𝔹.central a).pow_left n

def Rigid (η : ℝ) (c : ℕ) (L : (Λ → ℝ) →L[ℝ] ℝ) (g : Λ) (A : ℝ) : Prop := ∀ ⦃V V'⦄ ⦃W : Mod Λ V⦄ ⦃W' : Mod Λ V'⦄, 𝔹.Depth c W → 𝔹.Depth c W' →
  W.len = W'.len → W.corank ≤ W'.corank → |L (W'.corank - W.corank)| ≤ η * W'.len + A * (W'.corank g + 𝔹.defect c W')

structure Fits (η : ℝ) (μ : ∀ ⦃V⦄, Mod Λ V → ℝ) (c : ℕ) (L : (Λ → ℝ) →L[ℝ] ℝ) (g : Λ) (A : ℝ) : Prop where
  pos : 0 < η
  mem : g ∈ 𝔹.G
  nonneg : 0 ≤ A
  norm {w d} : (∀ i, |w i| ≤ d) → |L w| ≤ A * d
  near {V : Values} {W : Mod Λ V} : 𝔹.Depth c W → |μ W - L W.corank| ≤ η * W.len + A * W.corank g
  rigid : 𝔹.Rigid η c L g A

variable (B) in
def share (c k : ℕ) (K : Submodule V.R B.M) (a : Λ) : ℝ := ∑ l ∈ range k,
  (B.dim (K ⊓ B.im ((𝔹.y ^ c) ^ l)) - B.dim (K ⊓ B.im (𝔹.y ^ c * (𝔹.y ^ c) ^ l) ⊔ (K ⊓ B.im ((𝔹.y ^ c) ^ l)).map (B.act a)))

variable (B K K') in
def drift (c : ℕ) (p : Λ) : ℝ := c * (2 * B.rise K' (𝔹.y ^ c) p - (B.dim (B.step K K' p) - B.dim (B.step K K' (𝔹.y * p))))

variable {𝔹}

theorem Depth.of_zero {V' : Values} {W : Mod Λ V'} (d : 𝔹.Depth b B) (h : ∀ a, B.act a = 0 → W.act a = 0) : 𝔹.Depth b W :=
  ⟨d.lies.of_zero h, h _ d.zero⟩

theorem defect_layer (c0 : c ≠ 0) (h : B.Stable K) (k : B.Stable K') (x : B.Piece (B.step K K' (𝔹.y ^ c * p)) (B.step K K' p) X) :
    𝔹.defect c X ≤ 𝔹.drift B K K' c (𝔹.y ^ c * p) - 𝔹.drift B K K' c p := by
  let n u := B.dim (B.step K K' u)
  rw [defect, x.len_eq, drift, drift]
  set t := 𝔹.y ^ c with ht
  set Δ := B.rise K' t (t * p) - B.rise K' t p
  have wt : X.corank 𝔹.y ≤ n p - n (𝔹.y * p) + Δ := by
    have r := rise_le k t (𝔹.y ^ (c - 1)) (𝔹.y * p)
    rw [← mul_assoc, pow_sub_one_mul c0] at r
    have m := B.dim_mono (sup_le_sup_right (step_le (K := K) (K' := K') (p := t * p) (q := 𝔹.y * p * t)
      ⟨𝔹.y, by rw [← (𝔹.comm c _).eq, (𝔹.central p).eq, mul_assoc]⟩) ((B.step K K' p).map (B.act 𝔹.y)))
    rw [x.corank]; linarith [dim_step_le (K := K) k t 𝔹.y p]
  have fall (s) (l : s ≤ c) : s * (n (t * p) - n (𝔹.y * (t * p)) - Δ) ≤ n p - n (𝔹.y ^ s * p) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have e : 𝔹.y ^ (c - s) * (𝔹.y ^ s * p) = t * p := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have a := dim_step_le (K := K) k t (𝔹.y ^ (c - s)) (𝔹.y ^ s * p)
      have m := map_step h k (𝔹.y ^ (c - s)) (𝔹.y * (𝔹.y ^ s * p))
      rw [(𝔹.comm _ _).left_comm] at m
      rw [e] at a m
      have b := B.shrink _ (step_le (q := 𝔹.y * (𝔹.y ^ s * p)) ⟨𝔹.y, 𝔹.central _⟩) m (sup_le_sup_right (step_le (q := t * p * t)
        (by rw [(𝔹.central (t * p)).eq]; exact mul_dvd_mul_left _ (dvd_pow_self _ c0))) _)
      rw [pow_succ', mul_assoc]; push_cast
      linarith [ih (by omega), rise_le k t (𝔹.y ^ s) p]
  have := fall c le_rfl
  simp only [n, Δ] at wt this
  linarith [mul_le_mul_of_nonneg_left wt c.cast_nonneg]

theorem drift_le (l : K ≤ K') (p) : 𝔹.drift B K K' c p - 𝔹.drift B K K' c 1 ≤ c * ((2 * c + 1) * B.corank 𝔹.y) := by
  rw [drift, drift, ← mul_sub]; gcongr
  have a := B.corank_pow_le 𝔹.y c
  have q : B.dim (K' ⊓ B.im 𝔹.y) ≤ B.dim (B.step K K' 𝔹.y) := B.dim_mono le_sup_right
  have r := B.dim_mono (step_le (K := K) (K' := K') ⟨_, 𝔹.central p⟩)
  have s : B.rise K' (𝔹.y ^ c) p ≤ B.len := B.dim_le _
  have t : B.dim (B.im (𝔹.y ^ c)) ≤ B.rise K' (𝔹.y ^ c) 1 := B.dim_mono le_sup_right
  simp only [corank, mul_one] at a ⊢
  rw [show B.step K K' 1 = K' by simp [step, l]]
  linarith [B.dim_sup K' (B.im 𝔹.y), B.dim_le (K' ⊔ B.im 𝔹.y)]

theorem Fits.layer (f : 𝔹.Fits η μ c L g A) (c0 : c ≠ 0) (lies : B.Lies 𝔹.Z) (h : B.Stable K) (h' : B.Stable K') (le : K ≤ K') (k : ℕ) :
    let e (k : ℕ) := L (𝔹.share B c k K') - L (𝔹.share B c k K) - 2 * η * B.dim (K' ⊓ B.im ((𝔹.y ^ c) ^ k)) +
      A * (3 * k * B.top (𝔹.y ^ c) g + 𝔹.drift B K K' c ((𝔹.y ^ c) ^ k) + 𝔹.drift B ⊥ K c ((𝔹.y ^ c) ^ k))
    ∃ X, B.Piece (B.step K K' ((𝔹.y ^ c) ^ (k + 1))) (B.step K K' ((𝔹.y ^ c) ^ k)) X ∧ μ X ≤ e (k + 1) - e k := by
  have ct := 𝔹.comm c
  have cp (a) := (ct a).pow_left k
  obtain ⟨X, x, dx⟩ := exists_layer h h' cp ct
  obtain ⟨Y, y, dy⟩ := exists_layer .bot h cp ct
  obtain ⟨Z, z, dz⟩ := exists_layer .bot h' cp ct
  obtain ⟨U, S, sum, zero⟩ := Y.exists_mix X one_pos one_pos
  simp only [one_mul] at sum
  have bad := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (defect_layer c0 h h' x) (defect_layer c0 .bot h y))
    (add_le_add (y.corank_le_top h cp ct g) (mul_le_mul_of_nonneg_left (x.corank_le_top h' cp ct g) zero_le_two))) f.nonneg
  simp only [step, bot_sup_eq] at y z
  have u := y.sup z.lo (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right))
  rw [sup_of_le_left (inf_le_inf_right _ le)] at u
  have v := u.hi.piece z.hi (sup_le z.le (inf_le_inf_right _ le))
  have w := v.sup h (le_sup_of_le_right (inf_le_inf_left _ inf_le_right))
  rw [← sup_assoc, sup_right_comm, sup_inf_self] at w
  have eq (a) := (w.corank a).trans (x.corank a).symm
  have len : S.len = Y.len + X.len := by simpa using sum 0
  have len' : Z.len = Y.len + X.len := by rw [← X.corank_zero, ← eq, corank_zero, v.len_eq, u.len_eq, z.len_eq]; ring
  have r := le_of_abs_le <| f.rigid ⟨lies.of_zero z.zero, dz⟩ ⟨lies.of_zero fun a e => zero a (y.zero a e) (x.zero a e), zero _ dy dx⟩
    (len'.trans len.symm) fun a => by rw [sum, ← eq]; exact u.corank_add_le z v a
  rw [defect, show S.corank = Y.corank + X.corank from funext sum, len, map_sub, map_add] at r
  refine ⟨X, by rwa [pow_succ'], ?_⟩
  have s : 𝔹.share B c (k + 1) K = 𝔹.share B c k K + Y.corank := funext fun a => (sum_range_succ ..).trans (congrArg _ (y.corank a).symm)
  have s' : 𝔹.share B c (k + 1) K' = 𝔹.share B c k K' + Z.corank := funext fun a => (sum_range_succ ..).trans (congrArg _ (z.corank a).symm)
  simp only [s, s', map_add, pow_succ', defect, Pi.add_apply, Nat.cast_succ] at bad r ⊢
  linarith [le_of_abs_le (f.near ⟨lies.of_zero x.zero, dx⟩), congrArg (η * ·) (z.len_eq.symm.trans len'), mul_nonneg f.pos.le Y.len_nonneg]

theorem Fits.le_share (f : 𝔹.Fits η μ c L g A) (h : IsGauge 𝔹.Z C μ) (c0 : c ≠ 0) (d : 𝔹.Depth b B) (l : b ≤ c * k) (x : B.Piece K K' X) :
    μ X ≤ L (𝔹.share B c k K') - L (𝔹.share B c k K) + 2 * η * B.len + A * (3 * k * (c * B.top 𝔹.y g) + 2 * c * (2 * c + 1) * B.corank 𝔹.y) := by
  have key {e : ℕ → ℝ} (lay : ∀ k, ∃ X, B.Piece (B.step K K' ((𝔹.y ^ c) ^ (k + 1))) (B.step K K' ((𝔹.y ^ c) ^ k)) X ∧ μ X ≤ e (k + 1) - e k)
      (k : ℕ) (Y) (y : B.Piece (B.step K K' ((𝔹.y ^ c) ^ k)) K' Y) : μ Y ≤ e k - e 0 := by
    induction k generalizing Y with
    | zero => simpa [y.len_eq, show B.step K K' 1 = K' by simp [step, x.le]] using h.le (d.lies.of_zero y.zero)
    | succ k ih =>
      obtain ⟨X, p, a⟩ := lay k
      have q := p.hi.piece x.hi (sup_le x.le inf_le_left)
      linarith [h.piece_le d.lies p y q, ih _ q]
  have a := key (e := fun k => L (𝔹.share B c k K') - L (𝔹.share B c k K) - 2 * η * B.dim (K' ⊓ B.im ((𝔹.y ^ c) ^ k)) +
      A * (3 * k * B.top (𝔹.y ^ c) g + 𝔹.drift B K K' c ((𝔹.y ^ c) ^ k) + 𝔹.drift B ⊥ K c ((𝔹.y ^ c) ^ k))) (f.layer c0 d.lies x.lo x.hi x.le) k X (by
    rwa [step, im, ← pow_mul, ← Nat.sub_add_cancel l, pow_add, map_mul, d.zero, mul_zero, LinearMap.range_zero, inf_bot_eq, sup_bot_eq])
  have b : 3 * k * B.top (𝔹.y ^ c) g ≤ 3 * k * (c * B.top 𝔹.y g) := by gcongr; exact top_pow_le (𝔹.central g) c
  simp only [pow_zero, Nat.cast_zero, show 𝔹.share B c 0 K' = 𝔹.share B c 0 K from rfl] at a
  linarith [mul_le_mul_of_nonneg_left (add_le_add b (add_le_add (drift_le (𝔹 := 𝔹) (c := c) x.le ((𝔹.y ^ c) ^ k))
    (drift_le (𝔹 := 𝔹) (c := c) (bot_le (a := K)) ((𝔹.y ^ c) ^ k)))) f.nonneg, mul_nonneg f.pos.le (B.dim_nonneg (K' ⊓ B.im ((𝔹.y ^ c) ^ k))),
    mul_le_mul_of_nonneg_left (B.dim_le (K' ⊓ B.im 1)) f.pos.le]

end Band
end FormsAsCovers.Bound.Flat
