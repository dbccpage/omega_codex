import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Statement
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Induction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InductionStep
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GenericDiagonalPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FlatPurity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.LevelChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Branch
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcGluing
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {a : ℕ}

theorem high_up {Φ : D.K.Lev → Prop} (h : ∀ᶠ T in high A, Φ T) : ∀ᶠ S in high A, ∀ T, D.IsLevel A.set T → T.Large → S ≤ T → Φ T := by
  obtain ⟨S₀, l, h⟩ := eventually_far.1 (eventually_inf_principal.1 h)
  exact high_le ((far_ge l).mono fun S k T a c e => h T a (k.trans e) c)

variable (D b) in
def cnd (Z : Set ℕ) (X : WildPrime D.K → Set ℕ) (m : Prop := False) : Cond D.K := { blk D b with zero := Z, cut := X, modp := m }

theorem cnd_std (Z X m) : (cnd D b Z X m).Std n b := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

theorem cnd_locus_mono {Z Z' X X'} {m m' : Prop} (U : IsUnobstructed₃ 𝔶 S) (U' : IsUnobstructed₃ 𝔶 T) (l : S ≤ T) (z : Z ⊆ Z') (x : ∀ v, X v ⊆ X' v) (k : m → m') :
    (cnd D b Z X m).locus 𝔶 T ≤ (cnd D b Z' X' m').locus 𝔶 S := by
  refine locus_mono (Ideal.span_mono fun r h => ?_) l U U' (cnd_std ..).valid (U.at_of_std (cnd_std ..))
  cases h with
  | w => exact .w
  | tri v g i j h => exact .tri v g i j h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h e e' => exact .wt v g i h e e'
  | zero j h => exact .zero j (z h)
  | cut v g i j h => exact .cut v g i j (h.imp fun _ h => h.imp_left (x v ·))
  | half _ _ _ _ h => exact h.elim
  | tie _ _ _ _ h => exact h.elim
  | modp c h e => exact .modp c (k h) e

theorem blk_locus_le_cnd_locus (U : IsUnobstructed₃ 𝔶 S) (U' : IsUnobstructed₃ 𝔶 T) (l : S ≤ T) (Z X) : (blk D b).locus 𝔶 T ≤ (cnd D b Z X).locus 𝔶 S :=
  cnd_locus_mono (X := fun _ => ∅) U U' l (Set.empty_subset _) (fun _ => Set.empty_subset _) id

theorem shift_outside {𝔶 : Ideal (𝒰 (OO W) D.K (2 * D.b))} : ((cnd D b (outside D b) fun _ => outside D b).shift b).locus 𝔶 S = (blk D 0).locus 𝔶 S := by
  have wt (v i) : (blk D b).wt v (b + i) = (blk D 0).wt v i := by classical exact if_congr (and_congr_right' (by omega)) (by congr 2; omega) rfl
  refine locus_congr (le_antisymm (Ideal.span_mono fun r h => ?_) (Ideal.span_mono fun r h => ?_)) <;> cases h with
  | w => exact .w
  | tri v g i j h => exact .tri v g i j h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h e e' => first | exact .wt v g i h ((wt ..).symm.trans e) e' | exact .wt v g i h ((wt ..).trans e) e'
  | zero j h => have := j.2; rcases h with h | h <;> (dsimp only at h; omega)
  | cut v g i j h => have := i.2; have := j.2; obtain ⟨_, h | h, _⟩ := h <;> (dsimp only at h; omega)
  | half _ _ _ _ h => exact h.elim
  | tie _ _ _ _ h => exact h.elim
  | modp c h e => exact h.elim

namespace Input
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {𝔜 : Chain (OO W) A} (h : Input 𝔜 𝔷)
include h

theorem simpleBase (y : Has 𝔜 a 𝔶) : MC.SimpleBase A 𝔶 := ⟨y.base, by filter_upwards [h.sheet a n, y.locus_eq std_sheet] with S s e; rwa [e]⟩

theorem simpleBases (y : Has 𝔜 a 𝔶) (c k) (l : c + k ≤ n) : MC.SimpleBase A (summand 𝔶 c k) := h.simpleBase (y.summand l)

theorem ready (y : Has 𝔜 a 𝔶) : ∀ᶠ S in high A, Ready 𝔱 A 𝔶 S := by
  filter_upwards [(h.simpleBase y).2, high_le (far_isLevel (A := A)), high_le y.base.eventually_isUnobstructed, show ∀ᶠ S in high A, S.Large from mem_inf_of_right (mem_principal_self _), y.1.unram] with S s l U L un
  exact ⟨y.base, l.1, L, U, isLine_of_simple (s _ _), un⟩

theorem steps : Steps 𝔜 (𝔷.zetaAlphabet true) := ⟨h.ready, fun y b => by
  filter_upwards [h.ready y, atSeeds 𝔷.𝒪 𝔱 y.base b, high_le (far_isLevel (A := A))] with S r s l
  exact s _ (𝔷.hasKatz l.2 r.large ⟨le_rfl, fun _ h k => (k h).elim⟩ (fun m => r.large.l2 (Ideal.mem_sup_left m)) _) r,
  fun y _ e => 𝔷.isStep e (h.simpleBases y) (h.simpleBase y)⟩

theorem leg (d : D.N ∣ a) : ∀ᶠ S in high A, ∀ T, D.IsLevel A.set T → T.Large → S ≤ T → ¬ (𝔷.zetaAlphabet true T).Bad (𝔜.pt a (2 * D.b)) 0 ((blk D 0).locus (𝔜.pt a _) S) := by
  have R := h.ready (has_pt 𝔜 a (2 * D.b))
  obtain ⟨S₀, ⟨𝔭, N, ch, g⟩, r₀, s⟩ := ((h.m0 a d).and_eventually (R.and (h.block a (2 * D.b) 0 ⟨d, dvd_rfl, dvd_zero _, by omega⟩))).exists
  filter_upwards [R, high_up R, high_le (far_ge r₀.level)] with S r r' l₀ T lv L l B
  replace r' := r' T lv L l
  have k : (blk D 0).locus _ S ≤ 𝔭 := (blk_locus_le_cnd_locus r₀.unob r.unob l₀ ∅ fun _ => ∅).trans N.ge
  have k' : (blk D 0).locus _ T ≤ (blk D 0).locus _ S := blk_locus_le_cnd_locus r.unob r'.unob l ∅ fun _ => ∅
  exact ZetaOperatorFamily.not_bad (le_trans l₀ l) r₀ r' (by omega) (isLine_of_simple s) N ch g (LevelAlphabet.Bad.mono r' ⟨N.prime, k'.trans k, N.le, N.avoids⟩ ch
    ⟨(r.unob.nice (r.unob.at_of_std std_blk)).prime, (r'.unob.nice (r'.unob.at_of_std std_blk)).ge.trans k', k⟩ B)

theorem under (sg : IsSeg D a n b) (Z X) (z : Z ⊆ outside D b) (x : ∀ v, X v ⊆ outside D b) : ∀ᶠ S in high A, ∀ T, D.IsLevel A.set T → T.Large → S ≤ T →
    ¬ (𝔷.zetaAlphabet true T).Bad (𝔜.pt a n) b ((cnd D b Z X).locus (𝔜.pt a n) S) ∧ (Z = ∅ → (𝔷.zetaAlphabet true T).IsPurePoint (𝔜.pt a n) b ((cnd D b Z X).locus (𝔜.pt a n) S) ∧
      (𝔱.fr n T).OrdPure ((𝔷.zetaAlphabet true T).set n) (hecke (Cond.locus {} (𝔜.pt a n) T)) (hecke ((cnd D b Z X).locus (𝔜.pt a n) S))) := by
  have y := has_pt 𝔜 a n
  obtain ⟨S₀, -⟩ := y.base.level
  filter_upwards [h.ready y, high_up ((h.ready y).and ((h.steps.seeds y b).and (h.steps.bad S₀.2 y sg.le))), seed_locus y.base b, h.leg (sg.start.add sg.block),
    high_le (y.base.summand_locus sg.le), (y.summand sg.le).locus_eq (std_blk (b := 0))] with S r k s leg su e T lv L l
  obtain ⟨r', sd, bad⟩ := k T lv L l
  replace s := s T lv L l
  have U := r.unob
  have at_ (Z X) := U.at_of_std (cnd_std (b := b) Z X False)
  have w (Z X) : Btw ((blk D b).all _ n T) ((cnd D b Z X).locus (𝔜.pt a n) S) ((zeroSetCondition D b .univ).diag.locus (𝔜.pt a n) S) := ⟨(U.nice (at_ Z X)).prime,
    (r'.unob.nice (r'.unob.at_of_std std_blk)).ge.trans (blk_locus_le_cnd_locus U r'.unob l Z X), cnd_locus_mono (m' := True) (X' := fun _ => .univ) U U le_rfl Z.subset_univ (fun _ => Set.subset_univ _) False.elim⟩
  have ch (Z X) : (p : 𝒰 (OO W) D.K n) ∉ (cnd D b Z X).locus (𝔜.pt a n) S := (U.p_mem (at_ Z X)).1
  have good : ¬ (𝔷.zetaAlphabet true T).Bad (𝔜.pt a n) b ((cnd D b Z X).locus (𝔜.pt a n) S) := fun B => leg T lv L l (by
    have := bad _ _ _ (.inr s) ⟨(w Z X).prime, (w Z X).ge, cnd_locus_mono (X' := fun _ => outside D b) U U le_rfl z x id⟩ (w ..).prime (w ..).le (fun j => (U.t_mem (at_ (outside D b) fun _ => outside D b) j).2) (ch _ _) B
    rwa [su _ (at_ (outside D b) fun _ => outside D b) rfl (fun j _ (m : _ ∨ _) => show _ ∨ _ by omega), shift_outside, e] at this)
  refine ⟨good, ?_⟩
  rintro rfl
  have t (j) : (uS _ _ n).t j ∉ (cnd D b ∅ X).locus (𝔜.pt a n) S := (U.t_mem (at_ ..) j).1
  exact ⟨⟨s.toClear.inner ⟨(w ..).prime, blk_locus_le_cnd_locus U r'.unob l .., (w ..).le⟩ (ch _ _) t, sd.isAlone r' s (w ..) (ch _ _) t, good⟩,
    sd.pure _ _ s ⟨(w ..).prime, (sheet_le_all _).trans (w ..).ge, (w ..).le⟩ (ch _ _) t⟩

theorem generic (y : Has 𝔜 a 𝔶) (sg : IsSeg D a n b) : ∀ᶠ S in high A, (𝔷.zetaAlphabet true S).Generic A 𝔶 b := by
  filter_upwards [h.ready y, h.block a n b sg, h.under sg ∅ (fun _ => ∅) (by simp) (by simp), y.locus_eq std_sheet, y.locus_eq (std_blk (b := b))] with S r s u e e'
  obtain ⟨g, u⟩ := u S r.level r.large le_rfl
  exact ⟨r, sg.le, by rw [e']; exact isLine_of_simple s, by rw [e, e']; exact (u rfl).2, by rw [LevelAlphabet.bad_congr e, e']; exact g⟩

theorem edge (C : Cut n) (sg : IsSeg D a n (C.c + b)) (sg' : IsSeg D (a + C.c) C.k b) : ∀ᶠ S in high A,
    (𝔷.zetaAlphabet true S).Edge A (𝔜.pt a n) b C ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) := by
  have y := has_pt 𝔜 a n
  have y₁ := y.summand (cut_le C).1
  have y₂ := y.summand (cut_le C).2.1
  have o : C.edge < C.c + b ∨ C.c + b + 2 * D.b ≤ C.edge := by have := sg'.le; unfold Cut.c Cut.edge; cases C.first <;> simp only [cond] <;> omega
  filter_upwards [h.generic y sg, h.generic y₁ sg', h.ready y₂, high_le (𝔜.edgeDivisor_summands a C sg'.le), y₁.locus_eq (std_blk (b := b)), y₂.locus_eq std_sheet,
    h.under sg {C.edge} (fun _ => ∅) (Set.singleton_subset_iff.2 o) (by simp)] with S G G' r e e₁ e₂ u
  exact ⟨rfl, G, G', r, e.1.trans e₁.symm, e.2.trans e₂.symm, (u S r.level r.large le_rfl).1⟩

theorem clear {𝔣} (hS : D.IsLevel A.set S) (f : Foot b (𝔜.pt a n) S 𝔣) : ∃ S', D.IsLevel A.set S' ∧ ∀ᶠ T in high A, InCodimOne ((blk D b).locus (𝔜.pt a n) T) 𝔣 fun 𝔮 =>
    ∃ 𝔰, Clear b (𝔜.pt a n) S' 𝔰 ∧ Btw ((blk D b).all _ n T) 𝔮 𝔰 ∧ codim ((blk D b).all _ n T) 𝔮 ≤ 1 := by
  obtain ⟨S', l, k⟩ := Foot.exists_clear (b := b) (𝔜.base a n) hS
  refine ⟨S', l, ?_⟩
  filter_upwards [high_le k, high_le (𝔜.base a n).eventually_isUnobstructed] with T k U 𝔮 q ge le c
  have at_ := U.at_of_std (std_blk (b := b))
  have g := (U.nice at_).ge.trans ge
  have c1 : codim ((blk D b).all _ n T) 𝔮 ≤ 1 := (codim_le_sat q g).trans (by
    rwa [U.sat_eq at_ ⟨q, ge, le.trans f.le, fun v i j ne => (f.avoids v ne).imp fun _ h m => h (le m)⟩])
  obtain ⟨𝔰, cl, l⟩ := k 𝔣 ∅ 𝔮 f ⟨q, g, le⟩ c1
  exact ⟨𝔰, cl, ⟨q, g, l⟩, c1⟩

theorem alone {𝔣} (hS : D.IsLevel A.set S) (f : Foot b (𝔜.pt a n) S 𝔣) : ∀ᶠ T in high A, InCodimOne ((blk D b).locus (𝔜.pt a n) T) 𝔣 fun 𝔮 =>
    (p : 𝒰 (OO W) D.K n) ∉ 𝔮 → (∀ j, (uS _ _ n).t j ∉ 𝔮) → ¬ (𝔷.zetaAlphabet true T).Bad (𝔜.pt a n) b 𝔮 → (𝔷.zetaAlphabet true T).IsPurePoint (𝔜.pt a n) b 𝔮 := by
  obtain ⟨S', l, k⟩ := h.clear hS f
  filter_upwards [k, h.steps.alone l (has_pt 𝔜 a n) b] with T k al 𝔮 q ge le c ch t g
  obtain ⟨𝔰, cl, w, c⟩ := k 𝔮 q ge le c
  exact ⟨cl.inner ⟨q, ge, w.le⟩ ch t, al 𝔰 𝔮 cl w c ch t, g⟩

theorem good {𝔣} (hb : b + 2 * D.b ≤ n) (hS : D.IsLevel A.set S) (f : Foot b (𝔜.pt a n) S 𝔣) : ∀ᶠ T in high A, ∀ z, Btw ((zer D b (outside D b)).all _ n T) z 𝔣 →
    (p : 𝒰 (OO W) D.K n) ∉ z → ¬ (𝔷.zetaAlphabet true T).Bad (𝔜.pt (a + b) _) 0 (summand z b (2 * D.b)) →
    InCodimOne ((blk D b).locus (𝔜.pt a n) T) z fun 𝔮 => ¬ (𝔷.zetaAlphabet true T).Bad (𝔜.pt a n) b 𝔮 := by
  obtain ⟨S', l, k⟩ := h.clear hS f
  filter_upwards [k, h.steps.bad hS (has_pt 𝔜 a n) hb] with T k bad z wz ch g 𝔮 q ge le c B
  obtain ⟨𝔰, cl, w, c⟩ := k 𝔮 q ge (le.trans wz.le) c
  exact g (bad 𝔣 z 𝔮 (.inl ⟨f, c⟩) ⟨q, w.ge, le⟩ wz.prime wz.le (zero_condition_all_le_iff.1 wz.ge).2 ch B)

theorem output : Output 𝔜 (𝔷.zetaAlphabet true) where
  generic := h.generic (has_pt 𝔜 _ _)
  alone := h.alone
  good := h.good
  edge := h.edge
  notBad {a n b j} sg o := by
    filter_upwards [h.generic (has_pt 𝔜 _ _) sg, h.under sg ∅ (fun v => {i | v ∈ DistinguishedWildPrimes D ∧ i = j}) (by simp) fun _ _ m => m.2 ▸ o] with S G u
    have P := ((u S G.level G.large le_rfl).2 rfl).1
    exact LevelAlphabet.notBad G.toReady P.inner G.lineY P.good
  level {a n b} sg := by
    have G := h.generic (has_pt 𝔜 _ _) sg
    filter_upwards [G, high_up G, h.under sg ∅ (fun _ => ∅) (by simp) (by simp)] with S G G' u T lv L l
    obtain ⟨P, o⟩ := (u T lv L l).2 rfl
    have f := (G' T lv L l).flat rfl P.inner P.alone P.good
    exact ⟨f, fun m => (family_level l G (G' T lv L l) o P.good f m).trans (congrArg _ (G.ribbon rfl).1.one.symm)⟩
  glue {a n b} C sg sg' := by
    have y := has_pt 𝔜 a n
    filter_upwards [h.edge C sg sg', h.block _ _ _ sg', (y.summand (cut_le C).1).locus_eq (std_blk (b := b)), (y.summand (cut_le C).2.1).locus_eq std_sheet,
      ZetaOperatorFamily.atEdge C 𝔷 (h.simpleBases y) (h.simpleBase y) b, ZetaOperatorFamily.exists_units C 𝔷 (h.simpleBases y) (h.simpleBase y) b,
      ZetaOperatorFamily.exists_arc C 𝔷 (h.simpleBases y) (h.simpleBase y) b] with S E s e₁ e₂ o ⟨u, hu⟩ arc
    rw [← e₁] at s
    have := E.branch (o _ s E) (arc _ u s E hu).choose
    rwa [e₁, e₂] at this
  pure {a k b} sg b' hb := by
    have le := sg.le
    have cs : b' = b ∨ b' = k + 1 + b := by simpa using hb
    have sg' : IsSeg D a (k + k + 1) b' := ⟨sg.start, (show k + 1 + (k + 1) = k + k + 1 + 1 by omega) ▸ sg.len.add sg.len, cs.elim (· ▸ sg.block) (· ▸ sg.len.add sg.block), by omega⟩
    obtain ⟨S₀, 𝔣, l, f, z⟩ := tied_foot 𝔜 a le hb
    filter_upwards [h.generic (has_pt 𝔜 _ _) sg', high_le z, h.alone l f, h.good sg'.le l f, h.leg (sg'.start.add sg'.block),
      h.under sg' ∅ (fun v => {i | v ∈ DistinguishedWildPrimes D ∧ i = k}) (by simp) fun _ i m => show _ ∨ _ by have := m.2; omega] with S G ⟨z, w, ch, lz, e⟩ al go leg u
    have P := ((u S G.level G.large le_rfl).2 rfl).1
    refine ⟨fun 𝔮 q ge l c t => ?_, G.flat rfl P.inner P.alone P.good⟩
    have P := al 𝔮 q ge (l.trans (lz.trans w.le)) c (fun m => ch (lz (l m))) t (go z w ch (e ▸ leg S G.level G.large le_rfl) 𝔮 q ge (l.trans lz) c)
    exact G.flat rfl P.inner P.alone P.good

end Input
end ArtinAllFields.EF.RankInduction₂.Purity₃
