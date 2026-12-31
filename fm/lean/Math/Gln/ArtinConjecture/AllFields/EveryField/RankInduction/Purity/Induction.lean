import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndCharacterCancellation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Reach
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GenericDiagonalPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Interior
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}

theorem Clear.P_mono {𝔞 : LevelAlphabet 𝔱 S} (h : Clear b 𝔶 S 𝔰) (r : Ready 𝔱 A 𝔶 S) {𝔠 : Cond D.K} (w : Btw (𝔠.all _ n S) 𝔭 𝔮) (q : 𝔮.IsPrime) (l : 𝔮 ≤ 𝔰) :
    𝔞.P 𝔶 𝔭 ≤ 𝔞.P 𝔶 𝔮 :=
  have g := h.locus_le r.unob std_sheet.valid ⟨w.prime, (sheet_le_all 𝔠).trans w.ge, w.le.trans l⟩
  LevelAlphabet.P_mono r (h.nice ⟨q, g.trans w.le, l⟩) ⟨w.prime, g, w.le⟩

theorem Clear.nice_block_locus (h : Clear b 𝔶 S 𝔰) (r : Ready 𝔱 A 𝔶 S) (w : Btw ((blk D b).all _ n S) 𝔭 𝔰) : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶 :=
  h.nice ⟨w.prime, h.locus_le r.unob std_blk.valid w, w.le⟩

theorem LevelAlphabet.bad_congr {𝔞 : LevelAlphabet 𝔱 S} {𝔶'} (e : Cond.locus {} 𝔶 S = Cond.locus {} 𝔶' S) : 𝔞.Bad 𝔶 b 𝔭 ↔ 𝔞.Bad 𝔶' b 𝔭 := by
  unfold Bad P val; rw [e]

structure Steps (𝔜 : Chain (OO W) A) (𝔞 : ∀ S, LevelAlphabet 𝔱 S) : Prop where
  ready : ∀ {a n} {𝔶 : Ideal (𝒰 (OO W) D.K n)}, Has 𝔜 a 𝔶 → ∀ᶠ S in high A, Ready 𝔱 A 𝔶 S
  seeds : ∀ {a n} {𝔶 : Ideal (𝒰 (OO W) D.K n)}, Has 𝔜 a 𝔶 → ∀ b, ∀ᶠ S in high A, (𝔞 S).AtSeeds 𝔶 b
  step : ∀ {a n} {𝔶 : Ideal (𝒰 (OO W) D.K n)}, Has 𝔜 a 𝔶 → ∀ {C : Cut n}, C.k' = 0 → ∀ b, ∀ᶠ S in high A, ∃ d, (𝔞 S).IsStep 𝔶 C d b

theorem LevelAlphabet.AtSeeds.le {𝔞 : LevelAlphabet 𝔱 S} (H : 𝔞.AtSeeds 𝔶 b) (r : Ready 𝔱 A 𝔶 S) (h : Clear b 𝔶 S 𝔰) (w : Btw ((blk D b).all _ n S) 𝔭 𝔰) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔭)
    (t : ∀ j, (uS _ _ n).t j ∉ 𝔭) {P} (c : 𝔞.Con true b P) (l : P ≤ 𝔞.P 𝔶 𝔭) {𝔰₀} (s : Seed b 𝔶 S 𝔰₀) (l' : P ≤ 𝔞.P 𝔶 𝔰₀) : 𝔞.P 𝔶 (Cond.locus {} 𝔶 S) ≤ P :=
  H.alone 𝔰₀ 𝔭 P s (h.inner ⟨w.prime, h.locus_le r.unob std_sheet.valid ⟨w.prime, (sheet_le_all _).trans w.ge, w.le⟩, w.le⟩ ch t) c l'
    ((Ideal.comap_mono l).trans (LevelAlphabet.centre_P).le)

theorem LevelAlphabet.AtSeeds.isAlone {𝔞 : LevelAlphabet 𝔱 S} (H : 𝔞.AtSeeds 𝔶 b) (r : Ready 𝔱 A 𝔶 S) (h : Seed b 𝔶 S 𝔰) (w : Btw ((blk D b).all _ n S) 𝔭 𝔰)
    (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔭) (t : ∀ j, (uS _ _ n).t j ∉ 𝔭) : 𝔞.Alone 𝔶 b 𝔭 := fun _ c l =>
  H.le r h.toClear w ch t c l h (l.trans (h.toClear.P_mono r w h.prime le_rfl))

namespace Steps

theorem cen {R L : Type} [CommRing R] (M : GeometricPointModule R L) : centre M.ker = RingHom.ker M.g := by ext z; simp [ev, MonoidAlgebra.liftNCRingHom]

theorem mem_centre {𝔞 : LevelAlphabet 𝔱 S} (l : (zer D b {C.edge}).all _ n S ≤ 𝔭) {τ} (h : C.in₀ (OO W) D.K τ ∈ ends₃ (OO W) C S) : τ ∈ centre (𝔞.P 𝔶 𝔭) := by
  rw [LevelAlphabet.centre_P, Ideal.mem_comap, ← (C.data₃_comp (O := OO W) (D := D)).1]; exact l (ends_le h)

theorem summand_sum (l : (zer D b {C.edge}).all _ n S ≤ 𝔭) : summand (sum C 𝔭) C.c C.k = summand 𝔭 C.c C.k := by
  have : tIdeal (OO W) D n {C.edge} ≤ 𝔭 := Ideal.span_le.2 (by rintro _ ⟨j, m, rfl⟩; exact (zero_condition_all_le_iff.1 l).2 j m)
  ext z
  simp only [Ideal.mem_comap]
  rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 (this (sumMap_sub_mem_tIdeal.1 z)), Ideal.Quotient.eq_zero_iff_mem]

variable {𝔜 : Chain (OO W) A} {𝔞 : ∀ S, LevelAlphabet 𝔱 S} (H : Steps 𝔜 𝔞) (hS : D.IsLevel A.set S) {a : ℕ}
include H hS

theorem alone (y : Has 𝔜 a 𝔶) (b) : ∀ᶠ T in high A, ∀ 𝔰 𝔭, Clear b 𝔶 S 𝔰 → Btw ((blk D b).all _ n T) 𝔭 𝔰 → codim ((blk D b).all _ n T) 𝔭 ≤ 1 →
    (p : 𝒰 (OO W) D.K n) ∉ 𝔭 → (∀ j, (uS _ _ n).t j ∉ 𝔭) → (𝔞 T).Alone 𝔶 b 𝔭 := by
  induction n using Nat.strong_induction_on generalizing a b with | _ n ih
  obtain rfl | pos := n.eq_zero_or_pos
  · filter_upwards [H.ready y, H.seeds y b, high_le (far_ge hS)] with T r sd le 𝔰 𝔭 h w _
    exact sd.isAlone r ((h.mono le).seed r.large) w
  obtain ⟨C, b, e, f, lt, ed, rfl⟩ : ∃ (C : Cut n) (b' : ℕ), C.k' = 0 ∧ C.first ∧ C.k < n ∧ C.c + C.k = C.edge ∧ C.c + b' = b :=
    ⟨⟨n - 1, 0, true, by omega⟩, b, rfl, rfl, Nat.sub_lt pos one_pos, zero_add _, zero_add _⟩
  have cl := (cut_le C).1
  have y' := y.summand cl
  filter_upwards [H.ready y, H.ready y', H.seeds y (C.c + b), H.step y e b, ih _ lt y' b, reach e y.base b hS, down 𝔱 e y.base b, interior y.base,
    high_le (far_ge hS), high_le (codim_summand_le_codim y.base C b), high_le (far_isLevel (A := A))] with T r r' sd ⟨d, st⟩ ih re dn' int le co ⟨_, dp⟩ 𝔰 𝔭 h₀ w c1 ch t P c l
  have h := h₀.mono le
  have dn := dn' _ d 𝔰 r r' st h
  obtain ⟨x, wx, px, cx⟩ := exists_codim_one (J := (zer D (C.c + b) {C.edge}).all _ n T) (h.regAt r.unob (Z := ∅) ⟨h.prime, h.zero_condition_all_le _, le_rfl⟩)
    (zero_condition_all_le_iff.1 le_rfl).1 (h.zero_condition_all_le _) w c1
  obtain ⟨𝔰₀, s, k | ⟨chx, tx, 𝔵, w𝔵, si, k⟩⟩ := re 𝔰 x h₀ wx cx
  · exact sd.isAlone r s ⟨w.prime, w.ge, px.trans k⟩ ch t P c l
  have w0 : Btw (Cond.all _ n {} T) 𝔭 𝔰 := ⟨w.prime, (sheet_le_all _).trans w.ge, w.le⟩
  obtain rfl | l₁ := l.eq_or_lt
  · have N := r.unob.nice (r.unob.at_of_std std_sheet)
    exact h.P_mono r ⟨N.prime, N.ge, h.locus_le r.unob std_sheet.valid w0⟩ w.prime w.le
  have := wx.prime
  have w𝔮 : Btw (sums _ C (C.c + b) T) (sum C x) (sum C 𝔰) := ⟨inferInstance, sums_le_sum wx.ge, Ideal.comap_mono wx.le⟩
  have lx : (𝔞 T).P 𝔶 x ≤ (𝔞 T).Q 𝔶 C d 𝔵 := (dn.eq x wx).ge.trans (dn.mono _ _ ⟨w𝔮.prime, w𝔮.ge, w𝔵.ge⟩ w𝔵)
  have off (M) (o : (𝔞 T).Occurs true (C.c + b) M) (l : M.ker ≤ (𝔞 T).P 𝔶 𝔭) : ¬ (𝔞 T).OnEnd C d true b M := by
    rintro ⟨g, -, eg, kg, -⟩
    have q : (RingHom.ker g).comap (C.in₀ _ _) = centre M.ker := by rw [cen, ← eg]; rfl
    refine not_interior e dp r.large (RingHom.ker_isPrime g) kg (by rw [q]; exact LevelAlphabet.Con.noeth dp ⟨M, o, rfl⟩) fun B _ _ _ g' δ lo k => ?_
    exact int 𝔭 ⟨w.prime, w0.ge, w.le.trans h.le⟩ t B g' δ lo (k.trans (q.le.trans ((Ideal.comap_mono l).trans (LevelAlphabet.centre_P).le)))
  obtain ⟨τ, hτ, bs⟩ := st.ord f 𝔰 𝔵 h ⟨w𝔵.prime, w𝔮.ge.trans w𝔵.ge, w𝔵.le⟩ (.inr si)
  have τx : τ ∈ centre ((𝔞 T).P 𝔶 x) := mem_centre wx.ge hτ
  have conx : (𝔞 T).Con true (C.c + b) _ := LevelAlphabet.con_P r (h.nice_block_locus r ⟨wx.prime, w.ge.trans px, wx.le⟩) chx
  have l₂ : (𝔞 T).P 𝔶 𝔭 < (𝔞 T).P 𝔶 x := (h.P_mono r ⟨w.prime, w.ge, px⟩ wx.prime wx.le).lt_of_ne fun q => by
    obtain ⟨M, o, m⟩ := conx
    exact off M o (m.trans q.symm).le (bs M o (m.le.trans lx) (.inr ((cen M).le (m.ge τx))))
  obtain ⟨_, ⟨M, o, rfl⟩, l₃, l₄, z⟩ := LevelAlphabet.Con.krull dp c (LevelAlphabet.con_P r (h.nice_block_locus r w) ch) conx l₁ l₂ τx
  have so := summand_sum wx.ge
  have t' (j) : (uS _ _ C.k).t j ∉ summand x C.c C.k := (t_mem_summand cl j).not.2 (tx _ (by have := j.2; dsimp only; omega))
  obtain ⟨g', c'⟩ := co x (h.nice wx)
  obtain ⟨𝔮, w', m⟩ := dn.lift _ M w𝔮 (by rwa [Ideal.mem_comap, map_natCast]) (by rwa [so])
    (by rw [so]; exact ih _ _ (h₀.summand cl) ⟨inferInstance, g', Ideal.comap_mono wx.le⟩ (c'.trans cx) (by rwa [Ideal.mem_comap, map_natCast]) t')
    o (bs M o (l₄.le.trans lx) (.inr ((cen M).le z))) (l₄.le.trans (dn.eq x wx).ge)
  obtain k | ⟨𝔵₁, w₁, ea⟩ := k 𝔮 w' fun q => l₄.ne (by rw [m, q, dn.eq x wx])
  · have dn₀ := dn' _ d 𝔰₀ r r' st s.toClear
    have := s.prime
    exact sd.le r h w ch t c l s (l₃.trans (m.le.trans ((dn₀.mono _ _ ⟨w'.prime, w'.ge, k⟩ ⟨inferInstance, k, le_rfl⟩).trans
      (dn₀.eq _ ⟨s.prime, s.toClear.zero_condition_all_le _, le_rfl⟩).le)))
  · obtain ⟨M₀, o₀, rfl⟩ := c
    have u := w₁.le.trans w𝔵.le
    obtain ⟨_, -, bs⟩ := st.ord f 𝔰 𝔵₁ h ⟨w₁.prime, w'.ge.trans w₁.ge, u⟩ (.inl ea)
    exact (off M₀ o₀ l (bs M₀ o₀ (l₃.trans (m.le.trans (dn.mono _ _ ⟨w'.prime, w'.ge, w₁.ge⟩ ⟨w₁.prime, w₁.ge, u⟩))) (.inl ea))).elim

theorem bad (y : Has 𝔜 a 𝔶) (hb : b + 2 * D.b ≤ n) : ∀ᶠ T in high A, ∀ 𝔰 𝔷 𝔭, Foot b 𝔶 S 𝔰 ∧ codim ((blk D b).all _ n T) 𝔭 ≤ 1 ∨ Seed b 𝔶 T 𝔰 →
    Btw ((blk D b).all _ n T) 𝔭 𝔷 → 𝔷.IsPrime → 𝔷 ≤ 𝔰 → (∀ j : Fin n, j < b ∨ b + 2 * D.b ≤ j → (uS _ _ n).t j ∈ 𝔷) → (p : 𝒰 (OO W) D.K n) ∉ 𝔷 →
    (𝔞 T).Bad 𝔶 b 𝔭 → (𝔞 T).Bad (𝔜.pt (a + b) _) 0 (summand 𝔷 b (2 * D.b)) := by
  induction n using Nat.strong_induction_on generalizing a b with | _ n ih
  have nice {T 𝔰 𝔷 I} {Φ : Prop} (h : Foot b 𝔶 S 𝔰 ∧ Φ ∨ Seed b 𝔶 T 𝔰) (w : Btw I 𝔷 𝔰) : Nice I 𝔷 𝔶 :=
    h.elim (fun ⟨f, _⟩ => ⟨w.prime, w.ge, w.le.trans f.le, fun v i j ne => (f.avoids v ne).imp fun _ h m => h (w.le m)⟩) (·.toClear.nice w)
  by_cases q : n = 2 * D.b
  · obtain rfl : b = 0 := by omega
    subst q
    obtain ⟨S', hS', ft⟩ := Foot.exists_clear (b := 0) y.base hS
    filter_upwards [H.ready y, y.locus_eq std_sheet, high_le ft, high_le (far_ge hS')] with T r e ft le 𝔰 𝔷 𝔭 h w q l _ ch B
    obtain ⟨𝔰₁, h₁, l₁⟩ : ∃ 𝔰₁, Clear 0 𝔶 T 𝔰₁ ∧ 𝔭 ≤ 𝔰₁ :=
      h.elim (fun h => (ft 𝔰 ∅ 𝔭 h.1 ⟨w.prime, w.ge, w.le.trans l⟩ h.2).imp fun _ k => k.imp_left (·.mono le)) fun s => ⟨_, s.toClear, w.le.trans l⟩
    rw [summand_self]
    exact (LevelAlphabet.bad_congr e).1 (LevelAlphabet.Bad.mono r (nice h ⟨q, (h₁.nice_block_locus r ⟨w.prime, w.ge, l₁⟩).ge.trans w.le, l⟩) ch w B)
  obtain ⟨C, b, e, f, lt, ed, rfl⟩ : ∃ (C : Cut n) (b' : ℕ), C.k' = 0 ∧ b' + 2 * D.b ≤ C.k ∧ C.k < n ∧ (C.edge < b ∨ b + 2 * D.b ≤ C.edge) ∧ C.c + b' = b := by
    by_cases b = 0
    · exact ⟨⟨n - 1, 0, true, by omega⟩, b, rfl, by simp only [Cut.c, Cut.edge, cond]; omega⟩
    · exact ⟨⟨n - 1, 0, false, by omega⟩, b - 1, rfl, by simp only [Cut.c, Cut.edge, cond]; omega⟩
  have cl := (cut_le C).1
  have y' := y.summand cl
  obtain ⟨S', hS', ft⟩ := Foot.exists_clear (b := C.c + b) y.base hS
  filter_upwards [H.ready y, H.ready y', H.step y e b, ih _ lt y' f, reach e y.base b hS', down 𝔱 e y.base b, high_le ft,
    high_le (far_ge hS'), high_le (codim_summand_le_codim y.base C b), high_le (far_isLevel (A := A))] with T r r' ⟨d, st⟩ ih re dn ft le co ⟨_, dp⟩ 𝔰 𝔷 𝔭 h₀ w q l t ch B
  have reg := r.unob.regAt_all (r.unob.at_of_std std_blk) (nice h₀ ⟨q, w.ge.trans w.le, l⟩)
  have V : (zer D (C.c + b) {C.edge}).all _ n T ≤ 𝔷 := zero_condition_all_le_iff.2 ⟨w.ge.trans w.le, fun j (m : _ = _) => t j (by omega)⟩
  have sd {x 𝔰₀} (s : Seed (C.c + b) 𝔶 T 𝔰₀) (k : x ≤ 𝔰₀) : ∃ 𝔰₁ 𝔵, Clear (C.c + b) 𝔶 T 𝔰₁ ∧ x ≤ 𝔰₁ ∧ Btw (sum C x) 𝔵 (sum C 𝔰₁) ∧ Simple C T 𝔵 :=
    ⟨_, _, s.toClear, k, ⟨s.prime.comap _, Ideal.comap_mono k, le_rfl⟩, Seed.simple e dp r.large s⟩
  obtain ⟨x, wx, px, k, 𝔰₁, 𝔵, h₁, l₁, w𝔵, si⟩ : ∃ x, Btw ((zer D (C.c + b) {C.edge}).all _ n T) x 𝔷 ∧ 𝔭 ≤ x ∧
      (Foot (C.c + b) 𝔶 S 𝔰 ∧ codim ((zer D (C.c + b) {C.edge}).all _ n T) x ≤ 1 ∨ Seed (C.c + b) 𝔶 T 𝔰) ∧
      ∃ 𝔰₁ 𝔵, Clear (C.c + b) 𝔶 T 𝔰₁ ∧ x ≤ 𝔰₁ ∧ Btw (sum C x) 𝔵 (sum C 𝔰₁) ∧ Simple C T 𝔵 := by
    obtain ⟨h₀, c1⟩ | s := h₀
    · obtain ⟨x, wx, px, cx⟩ := exists_codim_one (J := (zer D (C.c + b) {C.edge}).all _ n T) reg (zero_condition_all_le_iff.1 le_rfl).1 V w c1
      refine ⟨x, wx, px, .inl ⟨h₀, cx⟩, ?_⟩
      obtain ⟨𝔰₁, h₁, l₁⟩ := ft 𝔰 _ x h₀ ⟨wx.prime, wx.ge, wx.le.trans l⟩ cx
      obtain ⟨𝔰₀, s, k | ⟨-, -, 𝔵, w𝔵, si, -⟩⟩ := re 𝔰₁ x h₁ ⟨wx.prime, wx.ge, l₁⟩ cx
      exacts [sd s k, ⟨𝔰₁, 𝔵, h₁.mono le, l₁, w𝔵, si⟩]
    · exact ⟨𝔷, ⟨q, V, le_rfl⟩, w.le, .inr s, sd s l⟩
  replace dn := dn _ d 𝔰₁ r r' st h₁
  have := wx.prime
  have w₁ : Btw _ x 𝔰₁ := ⟨wx.prime, wx.ge, l₁⟩
  have chx : (p : 𝒰 (OO W) D.K n) ∉ x := fun m => ch (wx.le m)
  have w𝔮 : Btw (sums _ C (C.c + b) T) (sum C x) (sum C 𝔰₁) := ⟨inferInstance, sums_le_sum wx.ge, Ideal.comap_mono l₁⟩
  obtain ⟨M, o, m⟩ := LevelAlphabet.Bad.mono r (h₁.nice_block_locus r ⟨wx.prime, w.ge.trans px, l₁⟩) chx ⟨w.prime, w.ge, px⟩ B
  have m' := (m.trans (dn.eq x w₁).symm).le
  obtain ⟨τ, hτ, bs⟩ := st.comp f 𝔰₁ 𝔵 h₁ ⟨w𝔵.prime, w𝔮.ge.trans w𝔵.ge, w𝔵.le⟩ (.inr si)
  obtain ⟨g, ρ, eg, kg, o', eρ⟩ := bs M o (m'.trans (dn.mono _ _ ⟨w𝔮.prime, w𝔮.ge, w𝔵.ge⟩ w𝔵)) (.inr ((cen M).le (m.ge (mem_centre wx.ge hτ))))
  have low := dn.low false _ (M.on g ρ) w𝔮 (by rwa [Ideal.mem_comap, map_natCast]) kg o' (by dsimp only; rwa [eg, ← eρ])
  rw [summand_sum wx.ge] at low
  obtain ⟨g', c'⟩ := co x (h₁.nice w₁)
  obtain ⟨M', o₁, m₁⟩ : (𝔞 T).Con true b _ := LevelAlphabet.con_P r' ((h₁.summand cl).nice_block_locus r' ⟨inferInstance, g', Ideal.comap_mono l₁⟩) (by rwa [Ideal.mem_comap, map_natCast])
  rw [← summand_summand cl f t, ← add_assoc]
  exact ih (summand 𝔰 C.c C.k) _ (summand x C.c C.k) (k.imp (fun k => ⟨k.1.summand cl, c'.trans k.2⟩) (·.summand r.large cl)) ⟨inferInstance, g', Ideal.comap_mono wx.le⟩ inferInstance
    (Ideal.comap_mono l) (fun j m => (t_mem_summand cl j).2 (t _ (by dsimp only; omega))) (by rwa [Ideal.mem_comap, map_natCast])
    ⟨M', LevelAlphabet.Con.occurs dp ⟨_, o', rfl⟩ o₁.simple (low.trans m₁.ge), m₁⟩

end Steps
end ArtinAllFields.EF.RankInduction₂.Purity₃
