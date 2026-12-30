import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.DiagonalLimit
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.Sequences

open Filter Topology
noncomputable section
namespace HeightLimitLattices
open AbcFoundations Scale
variable {A : Arith} {dg : Degree A} {C : ℝ} {s : Scale} {k : s.Amb}

theorem diag_seq (M : MorLaws A) (Ln : LenLaws dg C) (a : ℕ → Seq A k) (ha : ∀ n, Adm (a n))
    (F : ℕ → ∀ j, Obj A (k.k j) → Obj A (k.k j))
    (hF : ∀ i (X : Seq A k), Adm X → Adm (k := k) fun j => F i j (X j)) {c : ℝ}
    (hc : Tendsto (fun n => limitLength dg (a n)) atTop (𝓝 c)) (g : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (hg : ∀ i, Tendsto (g i) atTop (𝓝 (d i)))
    (hle : ∀ i n, i ≤ n → limitLength dg (k := k) (fun j => F i j (a n j)) ≤ g i n) :
    ∃ b : Seq A k, Adm b ∧ limitLength dg b = c ∧ ∀ i, limitLength dg (k := k) (fun j => F i j (b j)) ≤ d i := by
  obtain ⟨m, hm, hok, h⟩ := diag_tendsto s.U s.le (fun n j => (a n j).IsAdmissibleObject) (fun n => (ha n).1)
    (fun i n j => match i with
      | 0 => er (s.et j) (a n j).n / (s.r j * s.w j)
      | 1 => (a n j).len dg (s.r j) / (s.r j * s.w j)
      | i + 2 => (F i j (a n j)).len dg (s.r j) / (s.r j * s.w j))
    (fun i n => match i with
      | 0 => 0
      | 1 => limitLength dg (a n)
      | i + 2 => limitLength dg (k := k) fun j => F i j (a n j))
    (fun i n => match i with
      | 0 => (ha n).2
      | 1 => (ha n).tendsto_sequenceLength M Ln
      | i + 2 => (hF i _ (ha n)).tendsto_sequenceLength M Ln)
  have hb : Adm (k := k) fun j => a (m j) j := ⟨hok, by simpa only [NormalizedTendsto, sub_zero] using h 0⟩
  refine ⟨fun j => a (m j) j, hb, ultralimit_eq_of_tendsto₂ ?_, fun i => ?_⟩
  · simpa using (h 1).add (hc.comp hm)
  · have h₁ := Tendsto.sub ((hF i _ hb).tendsto_sequenceLength M Ln) (h (i + 2))
    simp only [sub_sub_cancel, sub_zero] at h₁
    exact le_of_tendsto_of_tendsto h₁ ((hg i).comp hm) ((hm.eventually_ge_atTop i).mono fun j => hle i _)

def preLat (M : MorLaws A) (Ln : LenLaws dg C) (k : s.Amb) : PreLat {X : Seq A k // Adm X} where
  R X Y := Mor X.1 Y.1
  add X Y := ⟨_, X.2.add M Y.2⟩
  meet X Y := ⟨_, X.2.meet M Y.2⟩
  top := ⟨_, Adm.top M k⟩
  bot := ⟨_, Adm.bot M k⟩
  L X := limitLength dg X.1
  refl X := Mor.refl M X.2
  trans {X _ _} := Mor.trans M X.2
  inl X Y := Mor.inl M X.2 Y.1
  inr X Y := Mor.inr M X.1 Y.2
  sup {X Y Z} := Mor.sup M X.2 Y.2 Z.2
  fst X Y := Mor.fst M X.2 Y.2
  snd X Y := Mor.snd M X.2 Y.2
  inf {_ _ Z} := Mor.inf M Z.2
  le_top X := Mor.top M X.2
  bot_le X := Mor.bot M X.1
  mono {X Y} := sequenceLength_mono M Ln X.2 Y.2
  modular X Y := sequenceLength_modular M Ln X.2 Y.2
  L_bot := sequenceLength_bot M Ln
  up a h c hc := by
    obtain ⟨b, hb, e, l⟩ := diag_seq M Ln (fun n => (a n).1) (fun n => (a n).2) (fun i j Y => ((a i).1 j).add Y)
      (fun i _ hX => (a i).2.add M hX) hc (fun _ n => limitLength dg (a n).1) (fun _ => c) (fun _ => hc) h
    exact ⟨⟨b, hb⟩, fun n => (l n).trans e.ge, e⟩
  down a h c hc := by
    obtain ⟨b, hb, e, l⟩ := diag_seq M Ln (fun n => (a n).1) (fun n => (a n).2) (fun i j Y => Y.add ((a i).1 j))
      (fun i _ hX => hX.add M (a i).2) hc (fun i _ => limitLength dg (a i).1) (fun i => limitLength dg (a i).1)
      (fun _ => tendsto_const_nhds) h
    exact ⟨⟨b, hb⟩, l, e⟩

theorem exists_lim (M : MorLaws A) (Ln : LenLaws dg C) (s : Scale) (k : s.Amb) : Nonempty (Lim dg k) := by
  classical
  obtain ⟨W, _, cls, hs, hv, hR, ha, hm, ht, hb⟩ := (preLat M Ln k).exists_rkLat
  refine ⟨{
    W := W
    cls := fun X => if h : Adm X then cls ⟨X, h⟩ else ⊥
    rep := fun x => (Function.surjInv hs x).1
    rep_adm := fun x => (Function.surjInv hs x).2
    cls_rep := fun x => (dif_pos (Function.surjInv hs x).2).trans (Function.surjInv_eq hs x)
    val_cls := fun X h => ?_
    le_of_mor := fun X Y h h' m => ?_
    cls_add := fun X Y h h' => ?_
    cls_meet := fun X Y h h' => ?_
    cls_top := (dif_pos (Adm.top M k)).trans ht
    cls_bot := (dif_pos (Adm.bot M k)).trans hb }⟩
  · rw [dif_pos h, hv]; exact h.tendsto_sequenceLength M Ln
  · rw [dif_pos h, dif_pos h']; exact hR _ _ m
  · rw [dif_pos h, dif_pos h', dif_pos (h.add M h')]; exact ha ⟨X, h⟩ ⟨Y, h'⟩
  · rw [dif_pos h, dif_pos h', dif_pos (h.meet M h')]; exact hm ⟨X, h⟩ ⟨Y, h'⟩

end HeightLimitLattices
