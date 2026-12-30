import Gln.GaussianModel.AllRanks.Units.Product
import Gln.GaussianModel.AllRanks.Units.Reduction

noncomputable section

namespace Grand.Jets
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ : Type} [Finite ι] [Finite κ] {H : General v L} {T : Frame Ω G P} {E : Divisor G P} {A Y : Ω.Sub ι} {B : Ω.Sub κ} {S : Set Site} {Λ s t p ε : ℝ}

theorem small (f : ℝ → ℝ) (b : ℝ) (q : 0 < ε) (h : f 0 ≤ b := by simp) (c : Continuous f := by fun_prop) : ∀ᶠ η in 𝓝[>] 0, f η ≤ b + ε :=
  ((c.tendsto 0).eventually_le_const (by linarith)).filter_mono nhdsWithin_le_nhds

variable (v T E) in
structure Fills : Prop where
  mem : T ∈ v.frames
  mass : E.mass = T.width
  top : T.K 0 = ⊤

namespace Fills
variable (h : Fills v T E)
include h

theorem unit_mul : T.unit * E.mass = 1 := by simpa [h.top, ← h.mass] using (T.rk_K 0).symm

theorem pos : 0 < E.mass := (pos_iff_pos_of_mul_pos (h.unit_mul ▸ one_pos)).1 T.unit_pos

def spec (h : Fills v T E) : PSpec (v.dom T) Ω :=
  ⟨fun A => v.reduce T E A, fun a => by rw [v.rk_reduce h.mem h.mass.le a, ← h.mass, sub_self, mul_zero, zero_add, ← mul_assoc, h.unit_mul, one_mul],
    fun a => v.reduce_le_comap h.mem h.mass.le a⟩

theorem spec_apply : h.spec A = v.reduce T E A := rfl

theorem const (c : v.const A) (o : On T.sitesᶜ A) : v.reduce T E A = A := by
  simp [v.reduce_const h.mem h.mass.le ⟨v.const_le c, o⟩ c, Frame.mark, h.top, T.K_eq_bot.2 h.mass.ge]

theorem excMod_eq (a : v.dom T A) (y : v.dom T Y) : v.excMod E A Y = E.mass * exc (v.reduce T E A) (v.reduce T E Y) := by
  rw [v.excess_reduce h.mem h.mass.le a y, mul_left_comm, ← mul_assoc, h.unit_mul, one_mul]

end Fills

variable (H E Λ p ε) in
structure IsParam (R : Ω.Sub (Unit ⊕ Unit)) : Prop where
  target : TargetLe v R (2 * E.mass)
  ht_le : v.ht R ≤ E.mass + ε
  rk_near : |rk R - 1| ≤ ε
  rk_ker : rk (R ⊓ ker .fst) ≤ ε
  poles : v.excMod E (ker .fst) R ≤ E.mass * ε
  tilt : H.Le (H.tilt Λ R) p

variable (H E Λ p) in
def HasParams : Prop := ∀ S : Set Site, S.Countable → ∀ ε > 0, ∃ R, On Sᶜ R ∧ IsParam H E Λ p ε R

variable (H E Y S Λ s t p ε) in
structure Expands (M : ℝ) (B : Ω.Sub κ) (e : Mat ι κ) : Prop where
  card : Nat.card κ = (M + 1) * Nat.card ι
  off : On Sᶜ B
  target : TargetLe v B (t + 2 * M * E.mass)
  corankLeAdd : corank₂ B ≤ corank₂ Y + ε
  ht_le : v.ht B ≤ v.ht Y + M * corank₂ Y * E.mass + ε
  tilt : H.Le (H.tilt Λ B) (s + 2 * M * corank₂ Y * p + ε)
  lead {T : Frame Ω G P} : Fills v T E → T.sites ⊆ S → exc ((v.reduce T E B).comap e) (v.reduce T E Y) ≤ ε
  share {T : Frame Ω G P} {X : Ω.Sub κ} : Fills v T E → T.sites ⊆ S → v.dom T X →
    (M + 1) * tiltHt Λ (H.emb (v.reduce T E Y)) + Λ * rk (v.Γ T X) ≤ tiltHt Λ (H.emb (v.Γ T X)) + Λ * ((M + 1) * (rk Y + 2 * exc X B) + ε)

theorem rk_ker_fst {Ω : Lin} [Ranked Ω] : rk (ker .fst : Ω.Sub (Unit ⊕ Unit)) = 1 := by rw [Lin.Sub.ker, comap_fst]; simp [rk_bot]

theorem dom_of_subset (f : v.field A) (o : On Sᶜ A) (l : T.sites ⊆ S) : v.dom T A := ⟨f, On.mono o (Set.compl_subset_compl.2 l)⟩

def horner (e : Mat ι κ) : Mat (ι ⊕ κ) ((Unit ⊕ Unit) × κ) := .tuple (Sum.elim (fun _ => e.comp .fst) fun _ => .snd)

theorem exc_horner_comap_inr_le {R : Ω.Sub (Unit ⊕ Unit)} (i : Indep R B) (e : Mat ι κ) :
    exc (((both R B).comap (horner e)).comap .inr) B ≤ Nat.card κ * rk (R ⊓ ker .fst) := by
  refine le_trans (excess_mono₃ ?_ ?_) ((excess_comap_le₄ ((horner e).comp .inr) (both (R ⊓ ker .fst) B) (B.right _)).trans ?_)
  · rw [both_inf i (Indep.of_apart (by in_class)), Lin.Sub.comap_inf, Lin.Sub.comap_comap]
    exact le_inf le_rfl (le_trans (fun x _ => by simp [horner, funext_iff]) (Lin.Sub.comap_mono _ (le_sup_left (a := left κ (ker .fst)))))
  · intro x h; simpa [horner] using mem_right.1 (mem_comap.1 h) (.inr ())
  · rw [both, Roch.excess_sup_of_le₂ le_rfl, ← rk_left]; exact excess_le_rk₂ ..

theorem exc_horner_comap_fst_le {Q : Class Ω} (φ : PSpec Q Ω) {R : Ω.Sub (Unit ⊕ Unit)} (r : Q R) (b : Q B) (i : Indep R B) (e : Mat ι κ) :
    exc (φ ((both R B).comap (horner e))) (((φ B).comap e).comap .fst) ≤ Nat.card κ * exc (ker .fst) (φ R) + corank₂ B * (rk R - 1) := by
  refine le_trans (excess_mono₃ (φ.comap_le _ (both_mem r b)) ?_) ((excess_comap_le₄ (horner e) (φ (both R B)) (both (ker .fst) (φ B))).trans ?_)
  · have l : both (ker .fst : Ω.Sub (Unit ⊕ Unit)) (φ B) ≤ (φ B).comap (.pull (.inl (), ·)) :=
      sup_le (fun x h => by simp_all [funext_iff]) fun x h => by simpa using mem_right.1 h _
    intro x h; simpa [horner] using l (mem_comap.1 h)
  have l := φ.sup_le (Class.left _ (κ := κ) r) (Class.right _ b)
  rw [φ.map_left r, φ.map_right b] at l
  have x := (excess_mono₃ le_rfl l).trans (excess_sup_right_le ((ker .fst).left κ) ((φ R).left κ) ((φ B).right _))
  have y := corank_both_eq_mul i
  have z := corank_both_eq_mul (X := (ker .fst : Ω.Sub (Unit ⊕ Unit))) (Y := φ B) (Indep.of_apart (by in_class))
  rw [excess_swap₂]; unfold corank₂ both at *; rw [rk_ker_fst, φ.rk_eq b] at z; rw [excess_left₂] at x
  rw [φ.rk_eq (X := _ ⊔ _) (by in_class)]; linarith

theorem exists_expands (h : HasParams H E Λ p) (d : v.Div E) (c : S.Countable) (l : 0 ≤ Λ) (y : TargetLe v Y t) (o : On Sᶜ Y) (z : H.Le (H.tilt Λ Y) s) (M : ℕ) :
    ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (B : Ω.Sub κ) (e : Mat ι κ), Expands H E Y S Λ s t p ε M B e := by
  have dY {T : Frame Ω G P} (u : T.sites ⊆ S) := dom_of_subset y.bdl.1 o u
  have near {T Z} (f : Fills v T E) (u : T.sites ⊆ S) (z : v.const Z) :
      tiltHt Λ (H.emb (v.reduce T E Y)) ≤ tiltHt Λ (H.emb Z) + Λ * (2 * exc Z (v.reduce T E Y) + rk Y - rk Z) := by
    have := tiltHt_le_add l (H.emb (v.reduce T E Y)) (H.emb Z)
    rwa [H.emb.dist_eq (v.const_reduce f.mem f.mass.le (dY u) d) z, dist_comm, dist_eq_two_mul_excess, show rk (v.reduce T E Y) = rk Y from f.spec.rk_eq (dY u)] at this
  induction M with
  | zero =>
    refine fun ε q => ⟨ι, ‹_›, Y, 1, by simp, o, by simpa, by linarith, by simp [q.le], z.trans (by simp [q.le]), by simp [q.le], fun {T X} f u x => ?_⟩
    have := (excess_mono₃ (v.Γ_le_reduce f.mem f.mass.le x) (le_refl (v.reduce T E Y))).trans (f.spec.exc_value_le₂ x (dY u))
    push_cast; linarith [near f u (v.const_Γ T X), mul_le_mul_of_nonneg_left this l, mul_nonneg l q.le]
  | succ M ih =>
    intro ε q
    obtain ⟨η, pos, h₁, h₂, h₃, h₄⟩ := (eventually_mem_nhdsWithin.and <| (small (fun η => (1 + η) * (corank₂ Y + η)) (corank₂ Y) q).and <|
      (small (fun η => (corank₂ Y + η) * (E.mass + η) + (1 + η) * (v.ht Y + M * corank₂ Y * E.mass + η)) (v.ht Y + (M + 1) * corank₂ Y * E.mass) q (by linarith)).and <|
      (small (fun η => 2 * (corank₂ Y + η) * p + (1 + η) * (s + 2 * M * corank₂ Y * p + η)) (s + 2 * (M + 1) * corank₂ Y * p) q (by linarith)).and <|
      small (fun η => (3 + (2 * M + 6) * ((M + 1) * Nat.card ι)) * η) 0 q).exists
    replace pos : 0 < η := pos
    obtain ⟨κ, _, B, e, b⟩ := ih η pos
    rw [← b.card] at h₄
    obtain ⟨U, cU, oB⟩ := exists_on B
    obtain ⟨R, oR, r⟩ := h _ (c.union cU) η pos
    have i : Indep R B := by sites
    replace oR : On Sᶜ R := by sites
    have fR := r.target.bdl.1; have fB := b.target.bdl.1
    have cR : corank₂ R ≤ 1 + η := by have := (abs_le.1 r.rk_near).1; simp [corank₂]; linarith
    have off : On Sᶜ ((both R B).comap (horner e)) := Class.comap _ (both_mem oR b.off)
    have k0 : (0 : ℝ) ≤ Nat.card κ := Nat.cast_nonneg _
    have lead {T} (f : Fills v T E) (u : T.sites ⊆ S) : exc (v.reduce T E ((both R B).comap (horner e))) ((v.reduce T E Y).comap .fst) ≤ (2 * Nat.card κ + 1) * η := by
      have x := exc_horner_comap_fst_le f.spec (dom_of_subset fR oR u) (dom_of_subset fB b.off u) i e
      have y := r.poles
      rw [f.excMod_eq (by in_class) (dom_of_subset fR oR u), f.const (by in_class) (by in_class), mul_le_mul_iff_right₀ f.pos] at y
      refine ((excess_triangle₄ _ _ _).trans (add_le_add x ((excess_comap_le₄ ..).trans (b.lead f u)))).trans ?_
      rw [Fills.spec_apply]
      linarith [mul_le_mul_of_nonneg_left y k0, mul_le_mul_of_nonneg_left (abs_le.1 r.rk_near).2 (corank_nonneg₂ B), mul_le_mul_of_nonneg_right (corank_le_card B) pos.le]
    push_cast
    refine ⟨ι ⊕ κ, inferInstance, (both R B).comap (horner e), .inl, by rw [Nat.card_sum, Nat.cast_add, b.card]; ring, off,
      (target_comap (target_both r.target b.target i) _).mono (by linarith), ?_, ?_, ?_, fun f u => ?_, fun {T X} f u x => ?_⟩
    · exact (corank_comap_le ..).trans ((corank_both_eq_mul i).trans_le ((mul_le_mul cR b.corankLeAdd (corank_nonneg₂ _) (by positivity)).trans h₁))
    · refine (v.ht_comap_le (both_mem r.target.bdl b.target.bdl) _).trans ((degree_both r.target.bdl b.target.bdl i).trans_le (le_trans ?_ h₂))
      exact add_le_add (mul_le_mul b.corankLeAdd r.ht_le (v.ht_nonneg r.target.bdl) ((corank_nonneg₂ _).trans b.corankLeAdd))
        (mul_le_mul cR b.ht_le (v.ht_nonneg b.target.bdl) (by positivity))
    · refine (le_comap (le_both r.tilt b.tilt l fR fB i) l (both_mem fR fB) _).trans (le_trans ?_ h₃)
      linarith [mul_le_mul_of_nonneg_right b.corankLeAdd (r.tilt.nonneg fun _ => tiltHt_nonneg l _), mul_le_mul_of_nonneg_right cR (b.tilt.nonneg fun _ => tiltHt_nonneg l _)]
    · have := (excess_comap_le₄ .inl ..).trans (lead f u)
      rw [comap_fst, comap_inl_prod] at this
      linarith [show 0 ≤ (2 + (2 * M + 4 : ℝ) * Nat.card κ) * η by positivity]
    have old := b.share f u (Class.comap _ (f := .inr) x)
    rw [v.Γ_comap f.mem x, f.top, pow_top, inf_top_eq] at old
    have g := v.const_Γ T X
    have s := tiltHt_exact l (H.emb (v.Γ T X))
    rw [← H.emb.map_map _ g, ← H.emb.map_comap _ g] at s
    have a₁ := (excess_triangle₄ _ _ _).trans (add_le_add (excess_comap_le₄ .inr X _) ((exc_horner_comap_inr_le i e).trans (mul_le_mul_of_nonneg_left r.rk_ker k0)))
    have a₂ := (excess_triangle₄ _ _ _).trans (add_le_add ((excess_mono₃ (v.Γ_le_reduce f.mem f.mass.le x) le_rfl).trans
      (f.spec.exc_value_le₂ x (dom_of_subset (Class.comap _ (both_mem fR fB)) off u))) (lead f u))
    rw [← Ideals.excess_map_eq_excess_comap₅] at a₂
    rw [← rk_map_fst_add (v.Γ T X)]
    linarith [near f u (Class.map _ (f := .fst) g), mul_le_mul_of_nonneg_left a₁ (show 0 ≤ Λ * (M + 1) by positivity), mul_le_mul_of_nonneg_left a₂ l,
      mul_le_mul_of_nonneg_left h₄ l]

variable {I : Type*} {l : Filter I} {T : I → Frame Ω G P} {c w : ℝ}

theorem _root_.Grand.IsBase.fills (b : IsBase H c E.mass l T) : ∀ᶠ i in l, Fills v (T i) E := b.frame.mono fun _ h => ⟨h.1, h.2.1.symm, h.2.2⟩

theorem _root_.Grand.IsBase.tilt_reduce (b : IsBase H c E.mass l T) (u : ∀ᶠ i in l, (T i).sites ⊆ S) (n : S.Countable) (h : HasParams H E Λ p) (d : v.Div E)
    (q : 0 < Λ) (a : v.field A) (o : On Sᶜ A) (z : H.Le (H.tilt Λ A) s) (y : v.Subbundle₃ Y) (M : ℕ) (e : 0 < ε) : ∀ᶠ i in l, tiltHt Λ (H.emb (v.reduce (T i) E A)) ≤
      3 * c * (s + Nat.card ι * (2 * M * p + (M * E.mass + E.mass))) + (3 * c + 1) * Λ * (v.ht Y / ((M + 1) * E.mass) + dist Y A) + ε := by
  have w := b.pos; have c0 := one_pos.trans_le b.one_le
  have m : 0 < (M + 1 : ℝ) := by positivity
  obtain ⟨Z, t, oZ, best⟩ := exists_target a (mul_pos m w).le
  obtain ⟨η, pos, small⟩ := (eventually_mem_nhdsWithin.and (small (fun η => (c * (3 * (M + 1)) * (1 + E.mass) + 1 + Λ * (2 + E.mass⁻¹)) * η) 0 (mul_pos m e))).exists
  obtain ⟨κ, _, B, f, x⟩ := exists_expands h d n q.le t (oZ _ o) (le_move z q.le a t.bdl.1) M η pos
  have p0 : 0 ≤ p := let ⟨_, _, r⟩ := h S n 1 one_pos; r.tilt.nonneg fun _ => tiltHt_nonneg q.le _
  filter_upwards [b.tilt (.shifts x.target.bdl) (t := 3 * (M + 1)) (by linarith [M.cast_nonneg (α := ℝ)]) q pos, b.fills, u] with i k f u
  have dB := dom_of_subset x.target.bdl.1 x.off u; have dA := dom_of_subset a o u; have dZ := dom_of_subset t.bdl.1 (oZ _ o) u
  replace k := k B (mem_shifts B) _ dB.2 (x.target.mono (by linarith)) x.tilt
  have sh := x.share f u dB
  have r : rk B - v.ht B / E.mass ≤ rk (v.Γ (T i) B) := by
    rw [v.rk_Γ f.mem dB, eq_inv_of_mul_eq_one_left f.unit_mul, inv_mul_eq_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ w, ← f.mass]
    linarith [v.le_ht x.target.bdl E.mass]
  obtain ⟨δ, eZ⟩ : ∃ δ, v.ht Z = δ * ((M + 1) * E.mass) := ⟨_, (div_mul_cancel₀ _ (mul_pos m w).ne').symm⟩
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (eZ ▸ v.ht_nonneg t.bdl) (mul_pos m w)
  have hB : v.ht B / E.mass ≤ δ * (M + 1) + M * corank₂ Z + E.mass⁻¹ * η := (div_le_div_of_nonneg_right x.ht_le w.le).trans_eq (by rw [eZ]; field_simp)
  replace best : δ + dist Z A ≤ v.ht Y / ((M + 1) * E.mass) + dist Y A := by rw [← sub_le_iff_le_add, le_div_iff₀ (mul_pos m w)]; linarith [best Y y]
  replace r : (M + 1) * (rk Z - δ) - (1 + E.mass⁻¹) * η ≤ rk (v.Γ (T i) B) := by have := x.corankLeAdd; unfold corank₂ at this hB; linarith [x.card]
  have main : tiltHt Λ (H.emb (v.reduce (T i) E Z)) ≤ 3 * c * (s + Λ * dist Z A + corank₂ Z * (2 * M * p) + Nat.card ι * ((M + 1) * E.mass)) + Λ * δ + ε := by
    rw [excess_self₃] at sh; rw [x.card] at k
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left r q.le, mul_nonneg (show 0 ≤ c * (M + 1) * E.mass by positivity) (le_of_lt pos)]) m
  have mv := tiltHt_le_add q.le (H.emb (v.reduce (T i) E A)) (H.emb (v.reduce (T i) E Z))
  rw [H.emb.dist_eq (v.const_reduce f.mem f.mass.le dA d) (v.const_reduce f.mem f.mass.le dZ d), dist_comm] at mv
  have dd : dist (v.reduce (T i) E Z) (v.reduce (T i) E A) ≤ dist Z A := f.spec.dist_le dZ dA
  linarith [mul_le_mul_of_nonneg_left dd q.le, mul_le_mul_of_nonneg_left best (show 0 ≤ (3 * c + 1) * Λ by positivity), show 0 ≤ c * Λ * δ by positivity,
    mul_le_mul_of_nonneg_left (corank_le_card Z) (show 0 ≤ c * (2 * M * p) by positivity)]

variable (ι) in
theorem exists_small (c p : ℝ) (q : 0 < Λ) (e : 0 < ε) : ∃ θ > 0, ∀ {S : Set Site} {E : Divisor G P} {l : Filter I} {T : I → Frame Ω G P} {A Y : Ω.Sub ι},
    IsBase H c E.mass l T → (∀ᶠ i in l, (T i).sites ⊆ S) → S.Countable → HasParams H E Λ (E.mass * p) → v.Div E → E.mass ≤ θ → v.field A → On Sᶜ A →
      H.Le (H.tilt Λ A) θ → v.Subbundle₃ Y → v.ht Y ≤ θ → dist Y A ≤ θ → ∀ᶠ i in l, tiltHt Λ (H.emb (v.reduce (T i) E A)) ≤ ε := by
  obtain ⟨τ, pos, small⟩ := (eventually_mem_nhdsWithin.and
    (small (fun τ => 3 * c * (τ ^ 2 + Nat.card ι * (2 * (τ * p) + (τ + τ ^ 2))) + (3 * c + 1) * Λ * (τ + τ ^ 2) + τ) 0 e)).exists
  replace pos : 0 < τ := pos
  refine ⟨τ ^ 2, by positivity, fun {S E l T A Y} b u n h d le a o z y hY dY => (b.tilt_reduce u n h d q a o z y ⌊τ / E.mass⌋₊ pos).mono fun i k =>
    k.trans (le_trans ?_ (small.trans_eq (zero_add ε)))⟩
  have w := b.pos; have c0 := one_pos.trans_le b.one_le
  have p0 : 0 ≤ p := let ⟨_, _, r⟩ := h S n 1 one_pos; nonneg_of_mul_nonneg_right (r.tilt.nonneg fun _ => tiltHt_nonneg q.le _) w
  have lo := (le_div_iff₀ w).1 (Nat.floor_le (div_pos pos w).le)
  have hi := (div_lt_iff₀ w).1 (Nat.lt_floor_add_one (τ / E.mass))
  rw [mul_assoc 2, ← mul_assoc _ E.mass p]; gcongr
  rw [div_le_iff₀ (pos.trans hi)]; nlinarith

end Grand.Jets
