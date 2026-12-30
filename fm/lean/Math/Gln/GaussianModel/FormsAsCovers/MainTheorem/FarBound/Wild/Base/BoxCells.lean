import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SmallStrips
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.FlagLayers

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule
open Filter (atTop)
open Tiles (gauge_sup_le map_comm cone)
open scoped ENNReal NNReal

variable {K F P κ : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {f D E G T V Z : P → ℝ} {a u z : F} {w : κ → F}

section
variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (𝔤 : Gauge R) (φ : F →+* Module.End R N) {X Y Y' : Submodule R N}

variable (X Y) in
def transporterSubgroupSender : AddSubgroup F where
  carrier := {a | ∀ v ∈ X, φ a v ∈ Y}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b v m := by simpa using add_mem (a v m) (b v m)

variable {φ} in
theorem transporterSubgroupSender_mono (l : Y ≤ Y') : transporterSubgroupSender φ X Y ≤ transporterSubgroupSender φ X Y' := fun _ h v m => l (h v m)

variable (u z w) in
structure Cells (J : AddSubgroup F) (top bot : Submodule R N) (m M : ℕ) (ε δ : ℝ≥0) where
  k : ℕ
  H : ℕ →o Submodule R N
  zero : H 0 = ⊥
  stable (i) : J ≤ transporterSubgroupSender φ (H i) (H i)
  finite (i) : 𝔤 (H i) bot ≠ ∞
  fills : 𝔤 top (H M ⊔ bot) ≤ ε
  mem : u ^ k ∈ J ∧ z ^ k ∈ J
  rel : ∀ i < M, letI I := J ⊓ transporterSubgroupSender φ (H (i + 1)) (H i ⊔ bot); (u ^ k * z ^ k) ^ m ∈ I ∧ u ^ k * (z ^ k) ^ m ∈ (⨆ j, J.map (.mulLeft (w j ^ k))) ⊔ I
  deep : ∑ i ∈ .range M, cone 𝔤 (φ (u ^ k)) (H (i + 1)) (H i ⊔ bot) ≤ ε
  long : ∑ i ∈ .range M, cone 𝔤 (φ (z ^ k)) (H (i + 1)) (H i ⊔ bot) ≤ δ

end

namespace Chart
variable (C : Chart S)

def sections (D : P → ℝ) : AddSubgroup F := ⨆ E ∈ {E | E ∈ S.cone ∧ E - D ∈ C.holo}, (S.sec E).toAddSubgroup

variable (E a) in
structure IsUnit : Prop where
  holo : E ∈ S.cone ⊓ C.holo
  neg : -E ∈ S.cone
  mem : a ∈ S.sec E
  inv : ∃ b ∈ S.sec (-E), a * b = 1

variable (V Z u z w) in
structure Certifies : Prop where
  band : V ∈ S.cone ⊓ C.holo
  thin : ∃ E, C.IsUnit E u
  long : C.IsUnit Z z
  apart (p) : V p < 0 → Z p < 0 → C.A p ≤ 0
  flat : ∃ n, ∀ j b : ℕ, ∃ y c : Fin n → F, (∀ i, y i ∈ C.sections (j • V) ∧ c i ∈ C.sections (-(j • V))) ∧ 1 - ∑ i, y i * c i ∈ C.sections (b • Z)
  dvd (n : ℕ) : ∃ m, ∀ k b : ℕ, (u ^ k * z ^ k) ^ m ∈ C.sections ((n * k) • V) ∧
    u ^ k * (z ^ k) ^ m ∈ (⨆ j, (C.sections 0).map (.mulLeft (w j ^ k))) ⊔ (C.sections ((n * k) • V) ⊔ C.sections (b • Z))

variable {C}

theorem mem_sections (c : E ∈ S.cone) (m : a ∈ S.sec E) (h : T ∈ C.holo) (l : E - D ≤ T := by exact le_of_eq (by module)) : a ∈ C.sections D :=
  AddSubgroup.mem_iSup_of_mem E (AddSubgroup.mem_iSup_of_mem ⟨c, holo_of_le h l⟩ m)

theorem sections_le (h : D ∈ C.holo) : C.sections D ≤ C.sections 0 := iSup₂_le fun _ k _ m => mem_sections k.1 m (add_mem k.2 h)

theorem sections_send (B : Bundle S r D₀) (G) : C.sections D ≤ transporterSubgroupSender B.φ (B.loc C G) (B.loc C (G + D)) :=
  iSup₂_le fun E k _ m _ i => (loc_holo k.2 : B.loc C (G + E) ≤ B.loc C (G + D)) (B.map_loc C k.1 m G (mem_map_of_mem i))

theorem IsUnit.pow (h : C.IsUnit E a) (k : ℕ) : C.IsUnit (k • E) (a ^ k) :=
  have pow {E a} (m : a ∈ S.sec E) : a ^ k ∈ S.sec (k • E) := k.rec (by simpa using S.one) fun k i => by rw [pow_succ, succ_nsmul]; exact S.mul i m
  let ⟨_, m, e⟩ := h.inv; ⟨nsmul_mem h.holo k, smul_neg k E ▸ nsmul_mem h.neg k, pow h.mem, _, smul_neg k E ▸ pow m, pow_mul_pow_eq_one k e⟩

theorem IsUnit.sections (h : C.IsUnit E a) : a ∈ C.sections 0 := mem_sections h.holo.1 h.mem h.holo.2

theorem IsUnit.le (h : C.IsUnit E a) (B : Bundle S r D₀) (G) : B.loc C (G + E) ≤ (B.loc C G).map (B.φ a) := fun v i => let ⟨b, m, e⟩ := h.inv
  ⟨B.φ b v, add_neg_cancel_right G E ▸ B.map_loc C h.neg m _ (mem_map_of_mem i), by rw [← Module.End.mul_apply, ← map_mul, e, map_one]; rfl⟩

namespace Certifies
variable (h : C.Certifies V Z u z w)
include h

variable (r D₀) in
theorem exists_strip (e : E ∈ S.cone ⊓ C.holo) : ∃ c ≥ (0 : ℝ), ∀ N : ℕ, ∀ᶠ b in atTop, ∀ (B : Bundle S r D₀) (j k : ℕ), b ≤ N * k →
    B.G (B.loc C (j • V)) (C.strip r D₀ B V Z E b k (j • V)) ≤ .ofReal (c * (k * ((b + k) * B.u))) := by
  obtain ⟨⟨c, c0, strip⟩, n, flat⟩ := And.intro (Chart.exists_strip r D₀ h.band h.long.holo e h.apart) h.flat
  refine ⟨n * c, by positivity, fun N => (strip N).mono fun b strip B j k wide => ?_⟩
  obtain ⟨y, x, mem, rest⟩ := flat j b
  have gens : B.loc C (j • V) ≤ (⨆ i, (B.loc C 0).map (B.φ (y i))) ⊔ B.loc C (j • V + b • Z) := fun v m => mem_sup.2
    ⟨_, sum_mem_iSup fun i => mem_map_of_mem (add_neg_cancel (j • V) ▸ sections_send B _ (mem i).2 v m), _, sections_send B _ rest v m, by simp⟩
  have send i (D) : (B.loc C (0 + D)).map (B.φ (y i)) ≤ B.loc C (j • V + D) := (map_le_iff_le_comap.2 (sections_send B (0 + D) (mem i).1)).trans (B.loc_le C 0)
  refine (B.G.mono_left gens).trans ((gauge_sup_le (le_sup_of_le_right le_sup_right)).trans ((B.G.iSup_le_sum ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (B.G.anti_right ?_).trans ((B.G.map_le ..).trans (strip B k wide))).trans_eq (by simp [mul_assoc]))))
  simp only [Submodule.map_sup]; exact sup_le_sup (send ..) (sup_le_sup (send ..) (send ..))

set_option maxHeartbeats 800000 in
variable (r D₀) in
theorem exists_cells {X : Cross S f} (on : X.Upon C) (nil : ∀ D ∈ ({V, Z} : Set _), ∃ c : ℕ, ∀ p, 0 < X.U p → 0 < X.z p → min (X.U p) (X.z p) + c * D p ≤ 0)
    {area : ℝ} (pos : 0 < area) : ∀ ε > 0, ∃ m, ∀ δ > 0, ∃ M, ∀ᶠ a : ℕ in atTop, ∀ B : Bundle S r D₀, ∀ G ∈ X.flat, a * (a * B.u) ≤ area →
      Nonempty (Cells u z w B.G B.φ (C.sections 0) (X.hi B G) (X.lo B a a G) m M ε δ) := fun ε ε0 => by
  obtain ⟨E, thin⟩ := h.thin
  obtain ⟨⟨c, c0, first⟩, c', c0', second⟩ := And.intro (h.exists_strip r D₀ thin.holo) (h.exists_strip r D₀ h.long.holo)
  obtain ⟨t, band, fibre⟩ := ((X.eventually_nil r D₀ (holo_le on.chart h.band.2) (nil V (by simp))).and (X.eventually_nil r D₀ (holo_le on.chart h.long.holo.2) (nil Z (by simp)))).exists
  obtain ⟨N, cover⟩ := on.exists_cover r D₀ (ε := ε / area) (by positivity)
  have large (c : ℝ) {ε : ℝ≥0} (p : 0 < ε) :=
    (((tendsto_const_div_atTop_nhds_zero_nat (N * (r + 1) * c * (4 * (t + 1) ^ 2) * area)).eventually_le_const (NNReal.coe_pos.2 p)).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨n, deep, n0⟩ := large c ε0
  refine (h.dvd n).imp fun m dvd δ δ0 => ?_
  obtain ⟨L, long, L0⟩ := large c' δ0
  obtain ⟨k₀, strips⟩ := Filter.eventually_atTop.1 ((first (L * n)).and (second n))
  refine ⟨L + 1, (cover.and (Filter.eventually_ge_atTop (L * n * (k₀ + 1)))).mono fun a ⟨cover, late⟩ B G flat size => ?_⟩
  obtain ⟨k, k0, far, big, small⟩ : ∃ k > 0, k₀ ≤ k ∧ t * a ≤ L * (n * k) ∧ L * (n * k) ≤ (t + 1) * a := ⟨t * a / (L * n) + 1 + k₀, by simp, le_add_self,
    by linarith only [Nat.lt_mul_div_succ (t * a) (Nat.mul_pos L0 n0), Nat.zero_le (L * n * k₀)], by linarith only [late, Nat.mul_div_le (t * a) (L * n)]⟩
  obtain ⟨x, central, keeps, fills⟩ := cover B G flat
  obtain ⟨Y, eq⟩ : ∃ Y : SupHom B.Sub B.Sub, ∀ H, Y H = ⨆ i, H.map (x i) :=
    ⟨⟨fun H => ⨆ i, H.map (x i), fun _ _ => by simp only [Submodule.map_sup, iSup_sup_eq]⟩, fun _ => rfl⟩
  have mono : Monotone Y := OrderHomClass.mono Y
  have swap H s : (Y H).map (B.φ s) = Y (H.map (B.φ s)) := by simp only [eq, Submodule.map_iSup, map_comm (central _ s)]
  have send {H H'} : transporterSubgroupSender B.φ H H' ≤ transporterSubgroupSender B.φ (Y H) (Y H') := fun s k => map_le_iff_le_comap.1 ((swap H s).trans_le (mono (map_le_iff_le_comap.2 k)))
  have gauge {H H' e} (l : B.G H H' ≤ .ofReal e) : B.G (Y H) (Y H') ≤ .ofReal ((N * (r + 1)) • e) := by
    rw [eq, eq, ENNReal.ofReal_nsmul]
    refine (B.G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal e) fun i _ => ?_).trans_eq (by simp))
    exact (B.G.anti_right (le_iSup (H'.map <| x ·) i)).trans ((B.G.map_le ..).trans l)
  have holo (j : ℕ) := nsmul_mem h.band.2 j
  have anti {i j : ℕ} (l : i ≤ j) : B.loc C (j • V) ≤ B.loc C (i • V) := by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l; exact loc_holo (holo j)
  have low {D} (l : X.hi B D ≤ X.lo B a a 0) (j : ℕ) : Y (B.loc C (j • V + D)) ≤ X.lo B a a G :=
    (mono ((loc_holo (holo j)).trans ((loc_chart on.chart).trans l))).trans ((eq _).trans_le (iSup_le keeps))
  obtain ⟨H, zero, succ⟩ : ∃ H : ℕ →o B.Sub, H 0 = ⊥ ∧ ∀ i, H (i + 1) = Y (B.loc C (((L - i) * (n * k)) • V)) :=
    ⟨⟨(·.casesOn ⊥ fun i => Y (B.loc C (((L - i) * (n * k)) • V))), monotone_nat_of_le_succ (·.casesOn bot_le fun _ => mono (anti (by gcongr; simp)))⟩, rfl, fun _ => rfl⟩
  have rel i (l : i < L + 1) : letI D := ((L - i) * (n * k)) • V; Y (B.loc C (D + (n * k) • V) ⊔ B.loc C (D + (L * (n * k)) • Z)) ≤ H i ⊔ X.lo B a a G := by
    refine (SupHomClass.map_sup Y ..).trans_le (sup_le ?_ (le_sup_of_le_right (low (fibre B big) _)))
    obtain _ | i := i
    · rw [add_comm]; exact le_sup_of_le_right (low (band B big) _)
    rw [succ, ← add_nsmul, ← add_one_mul, show L - (i + 1) + 1 = L - i by omega]; exact le_sup_left
  have cones {E y c b} {p : ℕ} {ε : ℝ≥0} (unit : C.IsUnit E y) (c0 : 0 ≤ c) (p0 : 0 < p) (thin : p * (k * (b + k)) ≤ L * (n * k) * (n * k) * 2)
      (strip : ∀ j : ℕ, B.G (B.loc C (j • V)) (B.loc C (j • V + k • E) ⊔ (B.loc C (j • V + (n * k) • V) ⊔ B.loc C (j • V + (L * (n * k)) • Z))) ≤ .ofReal (c * (k * (((b : ℕ) + k) * B.u))))
      (le : N * (r + 1) * c * (4 * (t + 1) ^ 2) * area / p ≤ ε) : ∑ i ∈ .range (L + 1), cone B.G (B.φ (y ^ k)) (H (i + 1)) (H i ⊔ X.lo B a a G) ≤ ε := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i m => le_trans ?_ (gauge (strip ((L - i) * (n * k))))).trans ?_
    · rw [succ, cone, swap, SupHomClass.map_sup Y]; exact B.G.anti_right (sup_le_sup (mono ((unit.pow k).le B _)) (rel i (Finset.mem_range.1 m)))
    have count : ((L + 1) * (p * (k * (b + k))) : ℝ) ≤ 4 * ((t + 1) * a) ^ 2 :=
      mod_cast (show (L + 1) * (p * (k * (b + k))) ≤ 4 * ((t + 1) * a) ^ 2 by grw [thin, ← small, show L + 1 ≤ L + L by omega]; exact le_of_eq (by ring))
    have := B.pos
    rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ le)
    calc _ = N * (r + 1) * c * B.u / p * ((L + 1) * (p * (k * (b + k)))) := by simp; field
      _ ≤ _ := by grw [count, ← size]; exact le_of_eq (by ring)
  have one := Nat.le_mul_of_pos_left k n0; have two := Nat.le_mul_of_pos_left (n * k) L0
  refine ⟨k, H, zero, ?_, ?_, ?_, ⟨(thin.pow k).sections, (h.long.pow k).sections⟩, fun i l => ?_,
    cones (b := L * (n * k)) thin c0 n0 (by nlinarith only [one.trans two, Nat.zero_le (n * k)]) (fun j => (B.G.anti_right ?_).trans ((strips _ (by omega)).1 B j k (mul_assoc ..).ge)) deep,
    cones (b := n * k) h.long c0' L0 (by rw [mul_assoc _ _ 2, mul_two, mul_assoc L]; gcongr) (fun j => (B.G.anti_right ?_).trans ((strips _ (by omega)).2 B j k le_rfl)) long⟩
  · rintro (_ | i)
    · rw [zero]; rintro _ _ _ rfl; exact map_zero _
    rw [succ]; exact (sections_send B _).trans ((transporterSubgroupSender_mono (B.loc_le C 0)).trans send)
  · rintro (_ | i)
    · simp [zero, B.G.eq_zero]
    rw [succ]
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((B.G.anti_right ?_).trans (gauge ((strips (L * (n * k)) (by omega)).2 B _ (L * (n * k)) (Nat.le_mul_of_pos_left _ n0))))
    simp only [SupHomClass.map_sup Y]; exact sup_le (low (fibre B big) _) (sup_le (low (band B big) _) (low (fibre B big) _))
  · rw [succ, Nat.sub_self, zero_mul, zero_nsmul, eq]
    grw [fills, size]; simp [pos.ne']
  · have all : C.sections ((n * k) • V) ⊔ C.sections ((L * (n * k)) • Z) ≤ C.sections 0 ⊓ transporterSubgroupSender B.φ (H (i + 1)) (H i ⊔ X.lo B a a G) := by
      rw [succ]
      exact le_inf (sup_le (sections_le (holo _)) (sections_le (nsmul_mem h.long.holo.2 _))) ((sup_le ((sections_send B _).trans (transporterSubgroupSender_mono le_sup_left))
        ((sections_send B _).trans (transporterSubgroupSender_mono le_sup_right))).trans (send.trans (transporterSubgroupSender_mono (rel i l))))
    exact (dvd k _).imp (le_sup_left.trans all ·) (sup_le_sup_left all _ ·)
  · exact sup_le_sup_left (sup_le_sup_right (by simp only [← add_nsmul]; exact anti (by gcongr)) _) _
  obtain ⟨e, eq⟩ := Nat.exists_eq_add_of_le one
  exact sup_le le_sup_left (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left (eq ▸ loc_holo (nsmul_mem h.long.holo.2 e))))

end Certifies
end Chart
end FormsAsCovers.Summit.Far.Boxes
