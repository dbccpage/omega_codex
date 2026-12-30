import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.BoxSpans

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule
open Tiles (Space le_of_null null_mono null_sup null_map gauge_sup_le map_comm)
open Tiles.Space (gc mul_mono mul_map mul_null)
open scoped ENNReal

section
variable {R N ι : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {x : ι → Module.End R N} {M M' : ℕ → Submodule R N}

theorem gauge_split {X Y : Submodule R N} (l : X ≤ Y) (Z) : G Y Z = G X Z + G Y (X ⊔ Z) := by rw [← G.sup_left, sup_of_le_right l]

theorem macaulay (comm : ∀ i j, Commute (x i) (x j)) (s : Finset ι) (up : ∀ i t, (M t).map (x i) ≤ M (t + 1)) (rel : ∀ i t, (M' t).map (x i) ≤ M' (t + 1))
    (onto : ∀ t, G (M (t + 1)) ((⨆ i ∈ s, (M t).map (x i)) ⊔ M' (t + 1)) = 0) (j : ℕ) : (j + 1) * G (M (j + 1)) (M' (j + 1)) ≤ (j + s.card) * G (M j) (M' j) := by
  classical
  induction s using Finset.induction generalizing M' j with
  | empty => simp [show G (M (j + 1)) (M' (j + 1)) = 0 by simpa using onto j]
  | insert a s new fewer =>
  have rest {M' : ℕ → _} (rel : ∀ i t, (M' t).map (x i) ≤ M' (t + 1)) (onto : ∀ t, G (M (t + 1)) ((⨆ i ∈ insert a s, (M t).map (x i)) ⊔ M' (t + 1)) = 0) :=
    fewer (M' := fun t => t.casesOn (M' 0) fun t => (M t).map (x a) ⊔ M' (t + 1)) (fun i t => t.casesOn (le_sup_of_le_right (rel i 0)) fun t =>
      (Submodule.map_sup ..).trans_le (sup_le_sup ((map_comm (comm ..)).trans_le (map_mono (up ..))) (rel ..))) fun t => by
        simpa only [Finset.iSup_insert, sup_assoc, sup_left_comm] using onto t
  have less (t) (M' : ℕ → _) (rel : (M' t).map (x a) ≤ M' (t + 1)) : G ((M t).map (x a)) (M' (t + 1)) ≤ G (M t) (M' t) := (G.anti_right rel).trans (G.map_le ..)
  rw [Finset.card_insert_of_notMem new]
  induction j generalizing M' with
  | zero => rw [gauge_split G (up a 0)]; exact le_of_eq_of_le (by simp) ((add_le_add (less 0 M' (rel ..)) (rest rel onto 0)).trans_eq (by simp; ring))
  | succ j ih =>
  have first := ih (M' := fun t => (M' (t + 1)).comap (x a))
    (fun i t => map_le_iff_le_comap.1 ((map_comm (comm ..)).trans_le ((map_mono (map_comap_le ..)).trans (rel ..)))) fun t => by
      refine G.zero_trans ((G.map_left (x a) ..).symm.trans (null_map (onto t) _)) (G.eq_zero ?_)
      rw [comap_map_eq, sup_assoc]; exact sup_le_sup_left (sup_le (map_le_iff_le_comap.1 (rel ..)) (LinearMap.ker_le_comap _)) _
  simp only [← G.map_left] at first
  rw [gauge_split G (up a (j + 1)), gauge_split G (up a j)]
  refine le_of_eq_of_le ?_ ((add_le_add (add_le_add first (rest rel onto (j + 1))) ((less (j + 1) M' (rel ..)).trans (gauge_split G (up a j) _).le)).trans_eq ?_) <;>
    push_cast <;> ring

theorem le_of_ratios {a b : ℝ≥0∞} {r : ℕ} (h : ∀ j : ℕ, (j + 1) * a ≤ (j + (r + 1)) * b) : a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε pos fin => ?_
  obtain ⟨j, big⟩ := ENNReal.exists_nat_mul_gt (a := ε) (b := r * b) (by positivity) (by finiteness)
  refine (ENNReal.mul_le_mul_iff_right (a := j + 1) (by simp) (by simp)).1 ((h j).trans ?_)
  grw [show (j + (r + 1)) * b = (j + 1) * b + r * b by ring, big, mul_add]; gcongr; exact le_self_add

end

variable {K F P : Type} [OpField K] [OpField F] [Consts K F]

variable (K F P) in
structure Surface where
  cone : AddSubmonoid (P → ℝ)
  sup_mem {D E} : D ∈ cone → E ∈ cone → D ⊔ E ∈ cone
  sec : (P → ℝ) → Submodule Kᵐᵒᵖ F
  mono : Monotone sec
  one : 1 ∈ sec 0
  mul {D E a b} : a ∈ sec D → b ∈ sec E → a * b ∈ sec (D + E)
  copy (g : 𝔖) {D a} : a ∈ sec D → g • a ∈ sec D
  dot : (P → ℝ) →ₗ[ℝ] (P → ℝ) →ₗ[ℝ] ℝ
  comm (D E) : dot D E = dot E D
  nonneg {D E} : D ∈ cone → E ∈ cone → 0 ≤ dot D E

variable {S : Surface K F P}

variable (S) in
structure Surface.Offset where
  lin : (P → ℝ) →ₗ[ℝ] ℝ
  c : NNReal
  nonneg {D} : D ∈ S.cone → 0 ≤ lin D

instance : Zero S.Offset := ⟨0, 0, fun _ => le_rfl⟩

def Surface.Offset.square (D₀ : S.Offset) (D : P → ℝ) : ℝ := S.dot D D + 2 * D₀.lin D + D₀.c

variable (S) in
structure Surface.Excess where
  (square lower : (P → ℝ) → ℝ)
  le (D) : square D ≤ S.dot D D + 2 * lower D
  nonneg {D} : D ∈ S.cone → 0 ≤ lower D
  mono {D E} : D ∈ S.cone → E - D ∈ S.cone → lower D ≤ lower E
  near {ε : ℝ} : 0 < ε → ∃ D₀ : S.Offset, ∀ D ∈ S.cone, lower D ≤ ε * S.dot D D + (D₀.lin D + D₀.c)
  ge {D} : D ∈ S.cone → S.dot D D ≤ square D

@[coe] abbrev Surface.Offset.excess (D₀ : S.Offset) : S.Excess where
  square := D₀.square
  lower D := D₀.lin D + D₀.c
  le _ := by rw [square]; linarith [D₀.c.coe_nonneg]
  nonneg m := add_nonneg (D₀.nonneg m) D₀.c.2
  mono _ m := by simpa using D₀.nonneg m
  near pos := ⟨D₀, fun _ m => le_add_of_nonneg_left (mul_nonneg pos.le (S.nonneg m m))⟩
  ge m := by rw [square]; linarith [D₀.c.coe_nonneg, D₀.nonneg m]

instance : Coe S.Offset S.Excess := ⟨Surface.Offset.excess⟩

instance : Zero S.Excess := ⟨(0 : S.Offset)⟩

namespace Surface.Excess
variable (D₁ : S.Excess) {D : P → ℝ} {ε : ℝ}

theorem slow (m : D ∈ S.cone) (pos : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, D₁.lower (n • D) ≤ ε * n ^ 2 := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos pos) (S.dot D D)
  obtain ⟨D₀, le⟩ := D₁.near δ0
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos pos)).eventually_ge_atTop (D₀.lin D + D₀.c), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n a b
  grw [le _ (nsmul_mem m n)]; simp only [map_nsmul, LinearMap.smul_apply]; linear_combination (n : ℝ) * a + (D₀.c : ℝ) * b + (n : ℝ) ^ 2 * small.le

theorem exists_offset (one : 1 < ε) : ∃ D₀ : S.Offset, ∀ D ∈ S.cone, D₁.square D ≤ ε * D₀.square D := by
  obtain ⟨D₀, le⟩ := D₁.near (half_pos (sub_pos.2 one))
  refine ⟨{ D₀ with c := D₀.c + D₀.c }, fun D m => ?_⟩
  grw [D₁.le, le D m, Offset.square]; push_cast; linarith [le_mul_of_one_le_left (add_nonneg (D₀.nonneg m) D₀.c.coe_nonneg) one.le]

def shift (m : D ∈ S.cone) : S.Excess where
  square E := D₁.square (E + D)
  lower E := D₁.lower (E + D) + S.dot D E + S.dot D D
  le E := by grw [D₁.le]; simp only [map_add, LinearMap.add_apply, S.comm E D]; linarith [S.nonneg m m]
  nonneg k := add_nonneg (add_nonneg (D₁.nonneg (add_mem k m)) (S.nonneg m k)) (S.nonneg m m)
  mono {E E'} x y := by have := S.nonneg m y; rw [map_sub] at this; linarith [D₁.mono (E := E' + D) (add_mem x m) (by simpa using y)]
  near {ε} pos := by
    obtain ⟨D₀, le⟩ := D₁.near pos; have := S.nonneg m m; have := D₀.nonneg m
    refine ⟨⟨D₀.lin + (1 + 2 * ε) • S.dot D, .mk ((1 + ε) * S.dot D D + D₀.lin D + D₀.c) (by positivity), fun k => add_nonneg (D₀.nonneg k) (mul_nonneg (by positivity) (S.nonneg m k))⟩, fun E k => ?_⟩
    grw [le _ (add_mem k m)]; simp [S.comm E D]; linarith
  ge k := by grw [← D₁.ge (add_mem k m)]; simp only [map_add, LinearMap.add_apply]; linarith [S.nonneg m m, S.nonneg m k, S.nonneg k m]

end Surface.Excess

variable (S) in
structure Rows (r : ℕ) (D₀ : S.Excess) (𝔸 : Space F) where
  row : (P → ℝ) → 𝔸.Sub
  u : ℝ
  pos : 0 < u
  mono : Monotone row
  keeps {E a} (D) : E ∈ S.cone → a ∈ S.sec E → (row D).map (𝔸.φ a) ≤ row (D + E)
  large {D} : D ∈ S.cone → .ofReal (u * S.dot D D / 2) ≤ 𝔸.G (row D) ⊥
  small {D} : D ∈ S.cone → 𝔸.G (row D) ⊥ ≤ .ofReal (u * D₀.square D / 2)
  skoda {D U V} : D ∈ S.cone → U ∈ S.cone → V ∈ S.cone → letI E := D + r • (U ⊔ V); row (E + U ⊔ V) ≤ row (E + U) ⊔ row (E + V)
  axes {L} : L ∈ S.cone → ∃ x : Fin (r + 1) → Module.End 𝔸.R 𝔸.N, (∀ i j, Commute (x i) (x j)) ∧ (∀ i a, Commute (x i) (𝔸.φ a)) ∧ (∀ i D, (row D).map (x i) ≤ row (D + L)) ∧
    ∀ E ∈ S.cone, 0 ≤ E + (r + 1) • L → ∀ D ∈ S.cone, row D ≤ ⨆ i, (row (D + (E + r • L))).map (x i)

variable (S) in
structure Bundle (r : ℕ) (D₀ : S.Excess) : Type 1 extends Space F, Rows S r D₀ toSpace

variable (S) in
structure Chart where
  A : P → ℝ
  mem : A ∈ S.cone
  nonneg : 0 ≤ A

variable {r : ℕ} {D₀ : S.Excess} (B : Bundle S r D₀) (C : Chart S) {D E G U V W : P → ℝ} {𝓐 : Set F} {n t : ℕ}

theorem Surface.congr (h : D ∈ S.cone) (e : D = E := by module) : E ∈ S.cone := e ▸ h

namespace Chart

def Dom (t : ℕ) (G : P → ℝ) : Prop := t • C.A + G ∈ S.cone ∧ t • C.A - G ∈ S.cone

variable {C}

theorem Dom.add (h : C.Dom t G) (k : C.Dom n D) : C.Dom (t + n) (G + D) := ⟨S.congr (add_mem h.1 k.1), S.congr (add_mem h.2 k.2)⟩
theorem Dom.neg (h : C.Dom t G) : C.Dom t (-G) := ⟨S.congr h.2, S.congr h.1⟩
theorem Dom.smul (h : C.Dom 1 G) (n : ℕ) : C.Dom n (n • G) := ⟨S.congr (nsmul_mem h.1 n), S.congr (nsmul_mem h.2 n)⟩
theorem Dom.zero : C.Dom t 0 := by simpa [Dom] using nsmul_mem C.mem t
theorem Dom.mono (h : C.Dom t G) (l : t ≤ n) : C.Dom n G := by simpa [l] using h.add (.zero (t := n - t))

variable (C) in
def flat : AddSubgroup (P → ℝ) := ⟨⟨⟨{G | ∃ t, C.Dom t G}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩⟩, 0, .zero⟩, fun ⟨_, a⟩ => ⟨_, a.neg⟩⟩

end Chart

namespace Bundle

theorem congr (e : D = E := by module) : B.row D ≤ B.row E := e ▸ le_rfl

theorem ne_top (m : D ∈ S.cone) {Z} (l : Z ≤ B.row D) (Y) : B.G Z Y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((B.G.mono l bot_le).trans (B.small m))

theorem skoda₃ (mD : D ∈ S.cone) (mE : W - E ∈ S.cone) (mU : W - U ∈ S.cone) (mV : W - V ∈ S.cone) (apart : E ⊓ (U ⊓ V) = 0) :
    letI T := D + (r + 1) ^ 2 • W; B.row T ≤ B.row (T - E) ⊔ (B.row (T - U) ⊔ B.row (T - V)) := by
  have top : (W - E) ⊔ ((W - U) ⊔ (W - V)) = W := by rw [← sub_inf, ← sub_inf, apart, sub_zero]
  have low := le_sup_right.trans top.le
  have a := B.skoda mD (nsmul_mem mE (r + 1)) (nsmul_mem (S.sup_mem mU mV) (r + 1))
  rw [show (r + 1) • (W - E) ⊔ (r + 1) • ((W - U) ⊔ (W - V)) = (r + 1) • W from
    (funext fun _ => (nsmul_right_mono (r + 1)).map_max.symm).trans (congrArg ((r + 1) • ·) top)] at a
  have more : 0 ≤ r • E := nsmul_nonneg (apart.ge.trans inf_le_left) r
  refine B.congr.trans (a.trans (sup_le_sup ((B.mono (le_add_of_nonneg_right more)).trans B.congr) (B.congr.trans ((B.skoda (add_mem mD (nsmul_mem (nsmul_mem (top ▸ S.sup_mem mE (S.sup_mem mU mV) : W ∈ _) (r + 1)) r)) mU mV).trans
    (sup_le_sup (B.mono ?_) (B.mono ?_)))))) <;> grw [low] <;> exact le_of_eq (by module)

theorem spans (mD : D ∈ S.cone) (mA : W - C.A ∈ S.cone) (mU : W - U ∈ S.cone) (mV : W - V ∈ S.cone) (apart : C.A ⊓ (U ⊓ V) = 0) (n : ℕ) :
    letI T := (r + 1) ^ 2 • W + D; B.row (T + n • C.A) ≤ B.row T ⊔ (B.row (T + n • C.A - U) ⊔ B.row (T + n • C.A - V)) := by
  induction n with
  | zero => simp
  | succ n h =>
  refine B.congr.trans ((B.skoda₃ (add_mem mD (nsmul_mem C.mem (n + 1))) mA mU mV apart).trans (sup_le (B.congr.trans (h.trans ?_)) (le_sup_of_le_right (sup_le_sup B.congr B.congr))))
  have := nsmul_le_nsmul_left C.nonneg n.le_succ
  exact sup_le_sup_left (sup_le_sup (B.mono (by grw [this])) (B.mono (by grw [this]))) _

def Natural (Z : (P → ℝ) → B.Sub) : Prop := ∀ ⦃x : Module.End B.R B.N⦄ ⦃L⦄, (∀ a, Commute x (B.φ a)) → (∀ D, (B.row D).map x ≤ B.row (D + L)) → ∀ D, (Z D).map x ≤ Z (D + L)

def loc (D : P → ℝ) : B.Sub := ⨆ n : ℕ, B.row (D + n • C.A)

variable {B} {Z Y : (P → ℝ) → B.Sub}

namespace Natural

theorem row : B.Natural B.row := fun _ _ _ h => h
theorem iSup {ι : Sort*} {Z : ι → _} (h : ∀ i, B.Natural (Z i)) : B.Natural (⨆ i, Z i ·) := fun _ _ c k D => (Submodule.map_iSup ..).trans_le (iSup_mono (h · c k D))

variable (h : B.Natural Z)
include h

theorem add (E) : B.Natural (Z <| · + E) := fun _ _ c k _ => (h c k _).trans_eq (congrArg Z (add_right_comm ..))
theorem sub (E) : B.Natural (Z <| · - E) := by simpa only [sub_eq_add_neg] using h.add (-E)
theorem sup (i : B.Natural Y) : B.Natural fun D => Z D ⊔ Y D := fun _ _ c k D => (Submodule.map_sup ..).trans_le (sup_le_sup (h c k D) (i c k D))
theorem mul (𝓐) : B.Natural (B.mul 𝓐 <| Z ·) := fun _ _ c k D => (mul_map c).ge.trans (mul_mono (h c k D))
theorem map (a) : B.Natural (Z · |>.map (B.φ a)) := fun _ _ c k D => (map_comm (c a)).trans_le (map_mono (h c k D))

theorem mono : Monotone Z := fun D E l => by
  simpa using @h .id (E - D) (fun _ => .one_left _) (fun _ => (map_id _).trans_le (B.mono (by simpa))) D

end Natural

theorem natural_loc : B.Natural (B.loc C) := .iSup fun _ => Natural.row.add _

theorem Natural.twist (k : B.Natural Y) (mD : D ∈ S.cone) (spans : ∀ E ∈ S.cone, ∀ n : ℕ, B.mul 𝓐 (B.row (D + E + n • C.A)) ≤ B.mul 𝓐 (B.row (D + E)) ⊔ Y (D + E + n • C.A))
    (dom : C.Dom t G) {j : ℕ} (big : (2 * j + 2 * r + 3) * t ≤ n) :
    (j + 1) * B.G (B.mul 𝓐 (B.row (D + G + n • C.A))) (Y (D + G + n • C.A)) ≤ (j + (r + 1)) * B.G (B.mul 𝓐 (B.row D)) (Y D) := by
  obtain ⟨x, comm, central, keeps, onto⟩ := B.axes dom.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le big
  have h := Natural.row.mul (B := B) 𝓐
  have mem (i : ℕ) := add_mem (nsmul_mem dom.2 j) (nsmul_mem dom.1 i)
  have down {E} (m : E ∈ S.cone) (n : ℕ) {T T' T''} (e : T = D + E + n • C.A) (l : T ≤ T') (l' : T'' ≤ T') :
      B.G (B.mul 𝓐 (B.row T)) (Y T') ≤ B.G (B.mul 𝓐 (B.row (D + E))) (Y T'') := by
    subst e; exact (B.G.mono_left (spans E m n)).trans ((gauge_sup_le (k.mono l)).trans (B.G.anti_right (k.mono l')))
  have more {T T' : P → ℝ} (n : ℕ) (e : T + n • C.A = T') : T ≤ T' := e ▸ le_add_of_nonneg_right (nsmul_nonneg C.nonneg n)
  have := macaulay B.G (M := fun i => B.mul 𝓐 (B.row (D + (j • (t • C.A - G) + i • (t • C.A + G)))))
    (M' := fun i => Y (D + (j • (t • C.A - G) + i • (t • C.A + G)) + (2 * t * (r + 1)) • C.A)) comm .univ
    (fun i _ => (h (central i) (keeps i) _).trans (mul_mono B.congr)) (fun i _ => (k (central i) (keeps i) _).trans_eq (congrArg Y (by module))) (fun i => B.G.eq_zero ?_) j
  · rw [Finset.card_fin, Nat.cast_succ] at this
    refine le_trans (mul_le_mul' le_rfl (down (mem (j + 1)) (2 * t * (r + 1) + n) (by module) le_rfl (more n (by module)))) (this.trans (mul_le_mul' le_rfl ?_))
    exact (down (T'' := D) (zero_mem _) (2 * j * t) (by module) (more _ rfl) (more (2 * t * (j + r + 1)) (by module))).trans_eq (by rw [add_zero])
  refine (mul_mono (onto _ (nsmul_mem dom.2 (r + 1)) (more (2 * t * (r + 1)) (by module)) _ (add_mem mD (mem _)))).trans ((gc 𝓐).l_iSup.trans_le (iSup_le fun a => ?_))
  rw [mul_map (central a)]
  refine (map_mono ((mul_mono B.congr).trans (spans _ (mem i) (2 * t * (r + 1))))).trans ((Submodule.map_sup ..).trans_le (sup_le_sup ?_ ?_))
  exacts [le_iSup₂_of_le a (Finset.mem_univ a) le_rfl, (k (central a) (keeps a) _).trans_eq (congrArg Y (by module))]

variable (B)

theorem row_le_loc (n : ℕ) (l : D ≤ E + n • C.A := by exact le_of_eq (by module)) : B.row D ≤ B.loc C E := le_iSup_of_le n (B.mono l)

theorem loc_le (n : ℕ) (l : D ≤ E + n • C.A := by exact le_of_eq (by module)) : B.loc C D ≤ B.loc C E :=
  iSup_le fun t => B.row_le_loc C (n + t) (by grw [l, add_smul, add_assoc])

theorem map_loc {a} (m : E ∈ S.cone) (s : a ∈ S.sec E) (D) : (B.loc C D).map (B.φ a) ≤ B.loc C (D + E) :=
  (Submodule.map_iSup ..).trans_le (iSup_mono fun _ => (B.keeps _ m s).trans B.congr)
end Bundle
end FormsAsCovers.Summit.Far.Boxes
