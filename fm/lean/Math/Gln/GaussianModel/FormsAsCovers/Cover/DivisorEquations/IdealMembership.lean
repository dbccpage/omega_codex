import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Units

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Rules Lin.Sub Graphs Filter Topology MeasureTheory FormsAsCovers.Powers.Bands
open Grand (link rel_link link_mem)
open Maass (GraphIso)

variable {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (Grand.thetaCode L) Z} {R : Realisation N L'}
  {D D₁ D₂ E E₁ E₂ : Triple L' Z} {s t w w' δ η ρ ρ' : ℝ} {J J' : L'.Place → ℝ} (𝓧 : Pencil R)

theorem Pencil.flip_poles : (𝓧.poles s t).flip = 𝓧.poles t s := by simp [poles, Triple.flip]

theorem Pencil.flip_cut : (𝓧.cut D).flip = 𝓧.cut D.flip :=
  (Triple.linear_flip.map_sub D (𝓧.poles _ _)).trans (by rw [flip_poles, cut, Triple.deg₁_flip, Triple.deg₂_flip]; rfl)

theorem Pencil.ae_min : ∀ᵐ v, 0 ≤ 𝓧.pole v ∧ min (𝓧.div v) 0 = -𝓧.pole v := by
  filter_upwards [𝓧.apart, 𝓧.stable_zero.nonneg, 𝓧.stable_pole.nonneg] with v h (a : 0 ≤ _) (b : 0 ≤ _)
  simp only [Pi.sub_apply]; grind

namespace Eqns
open Cells

theorem rel_relAdd {Ω : Lin} {A B : Ω.Sub (Unit ⊕ Unit)} {x y z} (a : A.Rel x y) (b : B.Rel x z) : (relAdd A B).Rel x (y + z) :=
  Lin.Sub.mem_map.2 ⟨Sum.elim x (Sum.elim y z), mem_inf.2 ⟨Lin.Sub.mem_comap.2 (by unfold Lin.Sub.Rel at a; convert a; ext (_ | _) <;> simp),
    Lin.Sub.mem_comap.2 (by unfold Lin.Sub.Rel at b; convert b; ext (_ | _) <;> simp)⟩, by ext (_ | _) <;> simp⟩

section
variable {Ω : Lin} {ι : Type} [Finite ι] {Φ : Ω.Sub (ι ⊕ Unit)} {A B : Ω.Sub ι}

def part (Φ : Ω.Sub (ι ⊕ Unit)) (A B : Ω.Sub ι) : Ω.Sub (ι ⊕ Unit) := Φ.relComp (link B A ⊤)

theorem rel_part {a x} : (part Φ A B).Rel a x ↔ a ∈ A ∧ ∃ b, a - b ∈ B ∧ Φ.Rel b x := by simp [part, rel_link, and_assoc]

theorem part_spec (iso : GraphIso Φ ⊥ (Φ.map .fst) ⊥ ⊤) (le : Φ.map .fst ≤ A ⊔ B) (bot : A ⊓ B = ⊥) :
    (part Φ A B).map .fst ≤ A ∧ (part Φ A B).comap .inl = ⊥ ∧ (part Φ A B).map .snd = ⊤ := by
  refine ⟨Lin.Sub.map_le_iff.2 fun _ m => by simpa using (rel_part.1 (mem_iff_rel.1 m)).1, le_bot_iff.1 fun a m => ?_, top_le_iff.1 fun _ m => ?_⟩
  · obtain ⟨k, b, n, h⟩ := rel_part.1 (show (part Φ A B).Rel a 0 by simpa [Lin.Sub.Rel] using m)
    obtain rfl : b = 0 := mem_bot.1 (iso.kernel.le (by simpa [Lin.Sub.Rel] using h))
    exact bot.le (mem_inf.2 ⟨k, by simpa using n⟩)
  obtain ⟨u, h, rfl⟩ := Lin.Sub.mem_map.1 (iso.target.ge m)
  obtain ⟨a, k, b, n, e⟩ := Lin.Sub.mem_sup.1 (le (Lin.Sub.mem_map.2 ⟨u, h, rfl⟩))
  exact Lin.Sub.mem_map.2 ⟨_, rel_part.2 ⟨k, _, by rw [show (fun i => u (.inl i)) = a + b by simp [e]]; simpa using n, mem_iff_rel.1 h⟩, by simp⟩

theorem excess_ratio_relAdd_le [Ranked Ω] (ker : Φ.comap .inl = ⊥) (K Ψ) :
    exc (ratio K Φ Ψ) (relAdd (ratio K (part Φ A B) Ψ) (ratio K (part Φ B A) Ψ)) ≤ 1 - rk ((ratio K (part Φ A B) Ψ).map .fst) := by
  have le : ratio K Φ Ψ ⊓ ((ratio K (part Φ A B) Ψ).map .fst).comap .fst ≤ relAdd (ratio K (part Φ A B) Ψ) (ratio K (part Φ B A) Ψ) := fun u m => by
    obtain ⟨v, n, e⟩ := Lin.Sub.mem_map.1 (Lin.Sub.mem_comap.1 m.2)
    replace n := mem_iff_rel.1 n
    rw [show (fun i => v (.inl i)) = fun i => u (.inl i) by simpa using e] at n
    obtain ⟨⟨a, b, h, i, k⟩, a₁, b₁, h₁, i₁, k₁⟩ := And.intro (rel_ratio.1 (mem_iff_rel.1 m.1)) (rel_ratio.1 n)
    obtain ⟨inA, a', inB, h'⟩ := rel_part.1 h₁
    obtain rfl : a = a' := sub_eq_zero.1 (mem_bot.1 (ker.le (by simpa [Lin.Sub.Rel] using h.sub h')))
    exact mem_iff_rel.2 (by
      simpa using rel_relAdd n (rel_ratio (Φ := part Φ B A).2 ⟨a - a₁, _, rel_part.2 ⟨by simpa using neg_mem inB, a, by simpa using inA, h⟩, i.sub i₁,
        sub_sub_sub_comm a b a₁ b₁ ▸ sub_mem k k₁⟩))
  grw [← le, excess_of_ge₂ inf_le_left, Reduction.rk_inf_comap, sub_sub_cancel, exc, rk_le_one (_ ⊔ _)]

end

theorem Cell.zeros_add_le (a : Cell R.curve) (j : Stable R J) (j' : Stable R J') (l : (∫ v, J v) + ∫ v, J' v ≤ a.width) : a.zeros (J + J') ≤ a.zeros J := by
  let i : R.curve.square.Div := ⟨J, j.regular⟩; let i' : R.curve.square.Div := ⟨J', j'.regular⟩
  have h := (a.excess_le_length (B := ⊤) (X := ⊥) (by member) (by member) (by member) (by member) (by member) i i').trans (excMod_le_exc_mul_integral j'.integrable j'.nonneg _ _)
  have r := a.rk_van i; have r' := a.rk_van (i + i'); have e : ∫ v, J' v = R.curve.square.degree i' := rfl
  change R.curve.square.degree i + R.curve.square.degree i' ≤ _ at l
  rw [map_add] at r'; rw [max_eq_left (by linarith [R.curve.square.degree_nonneg i'])] at r r'
  rw [a.Γ_top, top_inf_eq, bot_sup_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, excess_swap₂] at h
  rw [a.zeros_eq j.regular, a.zeros_eq (j.add j').regular]
  exact excess_eq_zero₂.1 (le_antisymm (nonpos_of_mul_nonpos_right (b := exc (a.van (i + i')) (a.van i)) (by linarith) a.width_pos) (exc_nonneg ..))

variable (R) in
def Spans (E E₁ E₂ : Triple L' Z) (ρ : ℝ) : Prop := ∃ w w', E.deg₁ + 1 ≤ w ∧ E.deg₂ + 1 ≤ w' ∧ ∀ᶠ ψ in below E.1, ∀ᶠ ψ₁ in below E₁.1, ∀ᶠ ψ₂ in below E₂.1,
  ∀ᶠ x in fine R.curve, x.vol * exc (x.ideal ψ E.2 w w') (x.ideal ψ₁ E₁.2 w w' ⊔ x.ideal ψ₂ E₂.2 w w') ≤ ρ

section
variable {𝓧} {x : Cells R.curve} {Φ Ψ : L'.Sub (Fin x.m ⊕ Unit)} (b : x.IsBasis w w' (𝓧.poles (w - η) (w' - η)) η Ψ) (p : R.curve.C Φ) (η0 : 0 ≤ η)
include b

theorem Cells.IsBasis.flip : x.flip.IsBasis w' w (𝓧.poles (w' - η) (w - η)) η Ψ := ⟨b.1, b.2, b.3.flip, by simpa only [𝓧.flip_poles] using b.4.symm⟩

include η0

theorem Cells.IsBasis.nearly (k : x.Kills w D η (Φ.map .fst)) (big : D.deg₁ + 5 ≤ s) :
    ∀ᶠ y in R.curve.generic, Nearly (D.slice y - (w - η) • 𝓧.pole) ((x.eqn p b.1).slice 1 1 y) (s * η) := by
  filter_upwards [slice_eqn p b.1 1, k.nearly b.kills.1 p b.1 b.iso b.onto η0 (by simp) big 0] with y e h
  rw [(Triple.linear_slice y).map_sub] at h
  simpa [e, Pencil.poles, Triple.slice] using h

theorem Cells.IsBasis.above (k : x.Kills w E η (Φ.map .fst)) (big : E.deg₁ + 5 ≤ s) (le : D ≤ E) (d : D.HasDegrees) {a : ℕ} (l : w - D.deg₁ ≤ a) (small : s * η ≤ δ / 2) :
    ∀ᶠ y in R.curve.generic, Above (Triple.slice (𝓧.cut D + a • (0, 𝓧.div ⊓ 0, 𝓧.div ⊓ 0)) y) ((x.eqn p b.1).slice 1 1 y) δ := by
  filter_upwards [b.nearly p η0 k big, Curve.fine] with y h f
  have i := 𝓧.stable_pole.integrable
  rw [show Triple.slice (𝓧.cut D + a • (0, 𝓧.div ⊓ 0, 𝓧.div ⊓ 0)) y = D.slice y - D.deg₁ • 𝓧.pole + (a : ℝ) • (𝓧.div ⊓ 0) by
    ext v; simp [Pencil.cut, Triple.slice]; ring, ← mul_div_cancel₀ δ two_ne_zero]
  refine (h.mono small).above (((d.integrable f).sub (i.smul _)).add (((𝓧.stable_zero.integrable.sub i).inf (integrable_zero ..)).smul _)) (𝓧.ae_min.mono fun v ⟨n, e⟩ => ?_)
  have : D.slice y v ≤ E.slice y v := add_le_add (y.graph_mono le.1 v) (le.2.1 v)
  change _ - D.deg₁ * _ + a * min (𝓧.div v) 0 ≤ _ - (w - η) * _
  rw [e]; nlinarith

theorem Cells.IsBasis.hasDiv (k : x.Kills w (E + 𝓧.poles (w - δ - E.deg₁) t) η (Φ.map .fst)) (d : E.HasDegrees) (big : w + 5 ≤ s) (l : η ≤ δ) (small : s * η ≤ δ) :
    ∀ᶠ y in R.curve.generic, HasDiv ((𝓧.cut E).slice y) ((x.eqn p b.1).slice 1 1 y) (8 * δ) := by
  filter_upwards [b.nearly (s := s) p η0 k (by rw [d.deg₁_add (hasDegrees_of_mem (𝓧.poles_mem _ t)), 𝓧.deg₁_poles]; linarith), Curve.fine] with y h f
  have i := 𝓧.stable_pole.integrable
  replace h := h.add (i.smul (δ - η))
  have e : (𝓧.cut E).slice y = E.slice y - E.deg₁ • 𝓧.pole := by simp [Pencil.cut, Triple.slice, add_sub_assoc]
  rw [integral_congr_ae ((𝓧.stable_pole.smul (sub_nonneg.2 l)).nonneg.mono fun _ => abs_of_nonneg),
    show (E + 𝓧.poles (w - δ - E.deg₁) t).slice y - (w - η) • 𝓧.pole + (δ - η) • 𝓧.pole = (𝓧.cut E).slice y by rw [e]; ext; simp [Pencil.poles, Triple.slice]; ring] at h
  refine (h.hasDiv ?_).mono (by simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, 𝓧.deg_pole]; linarith)
  rw [e, integral_sub' (d.integrable f) (i.smul _), d.integral f]; simp [integral_const_mul, 𝓧.deg_pole]

end

theorem Spans.member (h : Spans R E E₁ E₂ (δ / 2 * δ ^ 2)) (rich : (consts R.curve).Rich) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (e : Effective R E) (e₁ : Locus R E₁) (e₂ : Locus R E₂)
    (l₁ : D₁ ≤ E₁) (l₂ : D₂ ≤ E₂) (d₁ : D₁.HasDegrees) (d₂ : D₂.HasDegrees) : Member R.curve 𝓧.div (𝓧.cut E) (𝓧.cut D₁) (𝓧.cut D₂) (8 * δ) := by
  obtain ⟨w, w', l, l', h⟩ := h
  have w1 : 1 ≤ w := by linarith [e.deg_nonneg.1]
  have w1' : 1 ≤ w' := by linarith [e.deg_nonneg.2]
  obtain ⟨a, large⟩ := exists_nat_ge ((w - D₁.deg₁) ⊔ (w' - D₁.deg₂) ⊔ ((w - D₂.deg₁) ⊔ (w' - D₂.deg₂)))
  obtain ⟨s, big⟩ := exists_gt ((E₁.deg₁ + 5) ⊔ (E₁.deg₂ + 5) ⊔ ((E₂.deg₁ + 5) ⊔ (E₂.deg₂ + 5)) ⊔ ((w + 5) ⊔ (w' + 5)))
  replace big := big.le
  simp only [sup_le_iff] at large big
  refine ⟨a, fun ε ε0 => ?_⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (lt_min δ0 (half_pos ε0)) s
  rw [lt_min_iff] at small
  have ηδ : η ≤ δ := by nlinarith
  have pad := 𝓧.effective_poles (s := w - δ - E.deg₁) (t := w' - δ - E.deg₂) (by linarith) (by linarith)
  have onto := (e.add pad).exists_onto rich δ0 δ0 δ1
  have den := (𝓧.effective_poles (s := w - η) (t := w' - η) (by linarith) (by linarith)).exists_basis rich η0 (ηδ.trans δ1)
  have kills {D} (d : Locus R D) := d.kills rich η0 (one_pos.trans_le w1) (one_pos.trans_le w1')
  simp only [e.hasDegrees.deg₁_add pad.hasDegrees, e.hasDegrees.deg₂_add pad.hasDegrees, 𝓧.deg₁_poles, 𝓧.deg₂_poles, add_sub_cancel, sub_add_cancel] at onto den
  have := below_neBot e.1.nonneg; have := below_neBot e₁.1; have := below_neBot e₂.1
  obtain ⟨ψ, h, onto, k⟩ := (h.and ((onto.and (kills (e.add pad).locus)).filter_mono (congrArg below (add_zero E.1)).ge)).exists
  obtain ⟨ψ₁, h, k₁⟩ := (h.and (kills e₁)).exists
  obtain ⟨ψ₂, h, k₂⟩ := (h.and (kills e₂)).exists
  have anti {J J'} (j : Stable R J) (j' : Stable R J') := Cells.both ((Cell.eventually_wide _).mono fun a => a.zeros_add_le j j')
  obtain ⟨x, ⟨h, onto, Ψ, b⟩, ⟨k, k₁, k₂⟩, ⟨u, _⟩, _, v⟩ := ((h.and (onto.and den)).and ((k.and (k₁.and k₂)).and ((anti e.2 pad.2).and (anti e.3 pad.3)))).exists
  obtain ⟨Φ, p, iso, sub, o⟩ := onto _ (Class.sup _ (x.const_ideal ..) (x.const_ideal ..))
    (h.trans' (mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_inf_left _ (inf_le_inf u v)) le_rfl) x.vol_pos.le))
  rw [pow_inf, le_inf_iff, pow_sup] at sub
  replace k := k _ sub.1
  rw [Triple.linear_flip.map_add, 𝓧.flip_poles] at k
  have cA : R.curve.C ((x.ideal ψ₁ E₁.2 w w').pow (Fin x.m)) := Class.pow _ (x.const_ideal ..)
  generalize (x.ideal ψ₁ E₁.2 w w').pow (Fin x.m) = A at *
  obtain ⟨B, cB, le, bot, sum, -⟩ := rich.exists_compl_in (rich.swaps_iff_le_exchangeable.1 rich.swaps cA) (Class.pow R.curve.C.toClass (x.const_ideal ψ₂ E₂.2 w w'))
  replace sub : Φ.map .fst ≤ A ⊔ B := sub.2.trans (sup_le le_sup_left (sum.ge.trans (sup_le_sup_right inf_le_left _)))
  have const {A B : L'.Sub (Fin x.m)} (a : R.curve.C A) (b : R.curve.C B) : R.curve.C (part Φ A B) := Class.relComp _ p (link_mem b a (Class.top _))
  have vanish {A B D E} (c : R.curve.C (part Φ A B)) (sub : Φ.map .fst ≤ A ⊔ B) (bot : A ⊓ B = ⊥) (k : ∀ X ≤ A, x.Kills w E η X ∧ x.flip.Kills w' E.flip η X) (le : D ≤ E)
      (d : D.HasDegrees) (large : w - D.deg₁ ≤ a ∧ w' - D.deg₂ ≤ a) (big : E.deg₁ + 5 ≤ s ∧ E.deg₂ + 5 ≤ s) :
      (x.eqn c b.1).formula.Over (𝓧.cut D + a • (0, 𝓧.div ⊓ 0, 𝓧.div ⊓ 0)) ε := by
    obtain ⟨m, ker, top⟩ := part_spec iso sub bot
    filter_upwards [slice_eqn c b.1 1, x.eventually_ker 1, (b.onto.mono (ε := ε) (by nlinarith)).eventually 1, b.above c η0.le (k _ m).1 big.1 le d large.1 small.2.le,
      b.flip.above (D := D.flip) (a := a) c η0.le (k _ m).2 (by simpa using big.2) ⟨adj_mono le.1, le.2.2, le.2.1⟩ d.flip (by rw [Triple.deg₁_flip]; exact large.2) small.2.le]
      with y e r o u v
    rw [Eqn.formula_first, Eqn.formula_second, Triple.linear_flip.map_add, 𝓧.flip_cut]
    exact ⟨e ▸ (rk_ratio ker top b.iso r.2.1 o).imp_left (·.trans (rk_map_le ..)), u, by convert v using 3; simp [Triple.flip]; rfl⟩
  refine ⟨(x.eqn p b.1).formula, _, _, ?_, vanish (const cA cB) sub bot k₁ l₁ d₁ large.1 big.1.1,
    vanish (const cB cA) (sup_comm A B ▸ sub) (inf_comm A B ▸ bot) (fun X l => k₂ X (l.trans le)) l₂ d₂ large.2 big.1.2, ?_⟩
  · filter_upwards [slice_eqn p b.1 1, o.nearIso (b.onto.mono ηδ) iso b.iso 1, b.hasDiv p η0.le k.1 e.hasDegrees big.2.1 ηδ small.1.le,
      b.flip.hasDiv (E := E.flip) p η0.le (by rw [Triple.deg₁_flip]; exact k.2) e.hasDegrees.flip big.2.2 ηδ small.1.le] with y e n u v
    rw [Eqn.formula_first, Eqn.formula_second, 𝓧.flip_cut]
    exact ⟨e ▸ n.mono (by linarith), u, v⟩
  filter_upwards [slice_eqn p b.1 1, slice_eqn (const cA cB) b.1 1, slice_eqn (const cB cA) b.1 1, x.eventually_ker 1, b.onto.eventually 1] with y e e₁ e₂ r o
  obtain ⟨-, ker, top⟩ := part_spec iso sub bot
  simp only [Eqn.formula_first, e, e₁, e₂]
  exact (excess_ratio_relAdd_le iso.kernel ..).trans (by linarith [(rk_ratio ker top b.iso r.2.1 o).1])

end Eqns

open Eqns

theorem Pencil.Obeys.of_spans {𝓧 : Pencil R} {P ι : Type*} [Countable ι] {l : Filter P} {𝔼 o} (h : 𝓧.Obeys l 𝔼 o) (e : Effective R E) (m : 𝓧.HasEquationOf 𝔼 E)
    {D₁ D₂ : ι → Triple L' Z} (m₁ : ∀ i, 𝓧.HasEquationOf 𝔼 (D₁ i)) (m₂ : ∀ i, 𝓧.HasEquationOf 𝔼 (D₂ i))
    (k : ∀ ρ > 0, ∃ i E₁ E₂, Locus R E₁ ∧ Locus R E₂ ∧ D₁ i ≤ E₁ ∧ D₂ i ≤ E₂ ∧ Spans R E E₁ E₂ ρ) :
    ∀ᶠ p in l, 𝓧.IsFinite o p → ∀ ε > 0, ∃ i, min (𝓧.ord o (D₁ i) p) (𝓧.ord o (D₂ i) p) ≤ 𝓧.ord o E p + ε := by
  have : Nonempty ι := (k 1 one_pos).nonempty
  obtain ⟨f, onto⟩ := exists_surjective_nat ι
  refine (h.member (D := fun _ => 𝓧.cut E) h.first h.second (fun n => ⟨m.2, (m₁ (f n)).2, (m₂ (f n)).2⟩) fun δ p => ?_).mono
    fun _ h fin ε q => onto.exists.2 (h fin.1 fin.2 ε q)
  have q : 0 < min 1 (δ / 8) := by positivity
  obtain ⟨n, _, _, a, b, c, d, s⟩ := onto.exists.1 (k _ (mul_pos (half_pos q) (pow_pos q 2)))
  obtain ⟨a, mem⟩ := s.member 𝓧 h.rich q inf_le_left e a b c d (hasDegrees_of_mem (m₁ _).1) (hasDegrees_of_mem (m₂ _).1)
  have le : 8 * min 1 (δ / 8) ≤ δ := by linarith [min_le_right 1 (δ / 8)]
  exact ⟨n, a, fun ε q => let ⟨f, f₁, f₂, u, v, w, x⟩ := mem ε q
    ⟨f, f₁, f₂, Eventually.mono u fun _ h => ⟨h.1.mono le, h.2.1.mono le, h.2.2.mono le⟩, v, w, x.mono fun _ => le.trans'⟩⟩

end FormsAsCovers.Cover
