import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ChangeOfRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.SlightDivisors

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Descent Transport FormsAsCovers.Language Finset PartialClassEmbedding
open FormsAsCovers.Tests.Mods (res ext_res Covers covers_ofFn)
open FormsAsCovers.Language.Thick (coh len_coh)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℝ G] [BigLength R] {ρ : B →+* Module.End R V} {b : ℕ} {N : G → Submodule R V}
  {η δ : ℝ≥0} {a c g : G} {X : 𝔸.Large R} {E : 𝔸.Mod R} {k : ℤ} {f : E.obj ⟶ (𝔸.of R).obj (amb 𝒜 ρ)}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

theorem hl_eq_zero_on_ray {l : List (Form 𝒜)} (no : Covers l X) (deg : ∀ y ∈ l, y.g = g) (z : ∀ n ≤ l.length, ∀ j < k + l.length, X.hl (n • g) j = 0) (n : ℕ) : ∀ j < k, X.hl (n • g) j = 0 := by
  induction l generalizing X n with
  | nil => exact fun _ _ => by simp [hl, no.isZero.eq_of_tgt (𝟙 X) 0]
  | cons y l ih =>
    obtain ⟨rfl, deg⟩ := List.forall_mem_cons.1 deg
    have t := tri_cone (X.times y.cen y.g)
    have cone := ih (no.tail (fun _ k => Nil.ext t.isExt.rot k.twist k.shift) (Nil.cone (y := y) (n := 1) t (pow_one _) (one_smul ..))) deg fun n p j q =>
      Robustness.Ranks.zero₃ t.isExt (z n (by grind) _ (by grind)) (by rw [cohomologyLength_twist₂, ← succ_nsmul]; exact z _ (by grind) _ (by grind))
    intro j p
    induction n with
    | zero => exact z 0 zero_le j (by omega)
    | succ n ih => rw [succ_nsmul, ← cohomologyLength_twist₂]; exact Robustness.Ranks.zero₂ t.isExt ih (cone n j p)

theorem hl_eq_zero_of_ray (A : Rich 𝔸) (z : ∀ n : ℕ, ∀ j < k, X.hl (n • 𝔸.h) j = 0) (a) : ∀ j < k, X.hl a j = 0 := fun j p => by
  obtain ⟨K, sat, ⟨e⟩⟩ := X.exists_saturated
  refine (cohomologyLength_congr₂ e ..).trans (cohomologyLength_Q_eq_zero_of_negligible a fun i _ l => negligible_of_imageLength fun v c => ?_)
  obtain ⟨n, -, m⟩ := (tendsto_natCast_atTop_atTop.eventually ((IsAmple.polar (A := A)).eventually c)).exists
  obtain ⟨y, deg, no⟩ := A.sections m
  refine (no v).imp fun q mem => ?_
  obtain ⟨u, eq⟩ := Ideal.mem_span_range_iff_exists_fun.1 mem
  rw [← eq, map_sum]
  refine sum_induction _ (erank · = 0) (fun _ _ x y => le_zero_iff.1 ((imageLength_add_le ..).trans (by simp [x, y]))) (by simp) fun w _ => le_zero_iff.1 ?_
  rw [← GrMod.act_comp _ (show (y w).x ∈ 𝒜 (n • 𝔸.h - c) by simpa [deg, Nat.cast_smul_eq_nsmul] using (y w).mem), ← z n i (by omega), cohomologyLength_congr₂ e, cohomologyLength_of_saturated₂ (sat _),
    objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ _) i).app K)]
  exact (imageLength_comp_le_left ..).trans (imageLength_le_tgt _)

theorem hl_neg_eq_zero_of_nef (A : Rich 𝔸) (z : ∀ n ≤ (r + 2) ^ (r + 1) * b + (r + 1), ∀ j < 0, X.hl (n • 𝔸.h) j = 0) (p : a ∈ A.nef) (q : b • 𝔸.h - a ∈ A.nef) : ∀ j < 0, X.hl a j = 0 := by
  suffices ∀ i ≤ r + 1, ∀ b' : ℕ, (r + 2) ^ i * b' ≤ (r + 2) ^ (r + 1) * b → ∀ a ∈ A.nef, b' • 𝔸.h - a ∈ A.nef → ∀ j < (i - (r + 1) : ℤ), X.hl a j = 0 by
    simpa using this _ le_rfl b le_rfl a p q
  intro i
  induction i with
  | zero =>
    obtain ⟨s, e, no⟩ := A.sections A.mem
    exact fun _ _ _ a _ _ => hl_eq_zero_of_ray A (hl_eq_zero_on_ray (covers_ofFn no _) (List.forall_mem_ofFn_iff.2 e) fun n x j y => z n (by grind) j (by grind)) a
  | succ i ih =>
    intro le n small a p q j lt
    obtain ⟨s, e, no⟩ := A.sections q
    have := hrank_earlier (a := a) (covers_ofFn no (X⟦j⟧)) (List.forall_mem_ofFn_iff.2 e) (fun m l j' neg => (cohomologyLength_shift₂ ..).trans <|
      ih (by omega) ((r + 2) * n) (by rwa [← mul_assoc]) _ (add_mem p (nsmul_mem q m)) (by
        rw [List.length_ofFn] at l
        obtain _ | m := m
        · convert add_mem q (nsmul_mem A.mem ((r + 1) * n)) using 1; module
        · convert add_mem (sub_mem_nef A (Nat.mul_le_mul_right n l)) (nsmul_mem p m) using 1; module) _ (by omega)) (𝟙 _) (η := 0) fun _ _ => by
      grw [hrank_le_tgt, cohomologyLength_twist₂, cohomologyLength_shift₂, add_sub_cancel, z n (le_add_right (small.trans' (Nat.le_mul_of_pos_left _ (by positivity)))) _ (by omega)]
    simpa using (cohomologyLength_shift₂ X j a 0).ge.trans this

structure Row (N : G → Submodule R V) (η : ℝ≥0) (f : E.obj ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) (a : G) : Prop where
  neg : ∀ j < 0, E.obj.hl a j = 0
  inj : E.obj.hl a 0 ≤ hrank f a 0
  pos : ∀ j > 0, E.obj.hl a j ≤ η
  le : 𝔤 (rng f a) ((N a).map (up 𝔸 ρ _)) ≤ η
  ge : 𝔤 ((N a).map (up 𝔸 ρ _)) (rng f a) ≤ η

theorem row_of_rounds {n} (h : Rounds b N η E f) (l : n ≤ b) : Row N η f (n • 𝔸.h) := ⟨h.neg l, h.inj l, h.pos l, h.le l, h.ge l⟩

theorem clean (A : Rich 𝔸) (h : Rounds ((r + 2) ^ (r + 1) * b + (r + 1)) N η E f) (p : a ∈ A.nef) (q : b • 𝔸.h - a ∈ A.nef) :
    (∀ j < 0, E.obj.hl a j = 0) ∧ E.obj.hl a 0 ≤ hrank f a 0 := by
  have zero := hl_neg_eq_zero_of_nef (X := cone f) A (fun n l j neg => le_zero_iff.1 ((homologyLength_cone_le₂ (tri_cone f) (by simp [Robustness.Ranks.cohomologyLength_eq]) (by
    obtain e | e : j + 1 < 0 ∨ j + 1 = 0 := by omega
    exacts [(h.neg l _ e).trans_le zero_le, e ▸ h.inj l])).trans (h.1.hl _ neg.ne).le)) p q
  obtain ⟨d, t⟩ := (tri_cone f).inv
  have inj {j} (o : j ≤ 0) : E.obj.hl a j ≤ hrank f a j := by grw [cohomologyLength_eq_hrank_add t, hrank_le_src d, cohomologyLength_shift₂, zero _ (by omega), zero_add]
  exact ⟨fun j o => le_zero_iff.1 (by grw [inj o.le, hrank_le_tgt, h.1.hl _ o.ne]), inj le_rfl⟩

theorem lossAt_le {n s} (h : Rounds b N η E f) (l : n ≤ b) (m : s ∈ 𝒜 g) (inj : Function.Injective (ρ s)) (t) :
    lossAt (n • 𝔸.h) (n • 𝔸.h + g) s E ≤ lossAt (n • 𝔸.h) (n • 𝔸.h + g) t E + 2 * ((r + 1) * η) := by
  have small : Robustness.Ranks.side {0}ᶜ E (n • 𝔸.h) ≤ (r + 1) * η := ENNReal.toReal_le_coe_of_le_coe (b := (r + 1) * η) (mod_cast h.tsum_le l (J := {0}ᶜ) (by simp))
  grw [← small]
  refine hasSum_le (fun j => ?_) (hasSum_lossAt ..) ((hasSum_lossAt ..).add ((Robustness.Ranks.hasSum_side ..).mul_left 2))
  have := rank_le_src ((coh j E).act (n • 𝔸.h) (n • 𝔸.h + g) t)
  simp only [isoError_eq]
  obtain rfl | ne := eq_or_ne j 0; swap
  · rw [Set.indicator_of_mem ne]; linarith [rank_nonneg ((coh j E).act (n • 𝔸.h) (n • 𝔸.h + g) s)]
  suffices len ((coh 0 E).obj (n • 𝔸.h)) ≤ rank ((coh 0 E).act (n • 𝔸.h) (n • 𝔸.h + g) s) by rw [Set.indicator_of_notMem (by simp)]; linarith
  obtain ⟨K, u, e, sat, w⟩ := h.1.exists_strict f
  have k := (shows_of sat).gives h.1 e w
  rw [len_coh, Thick.rank_model e.symm (sat _) (sat _)]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top (b := E.obj.hl (n • 𝔸.h + g) 0) (by simp [Robustness.Ranks.cohomologyLength_eq]) ((imageLength_le_tgt _).trans ?_)) ?_
  · rw [cohomologyLength_congr₂ e.symm, cohomologyLength_of_saturated₂ (sat _), objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ _) 0).app K)]; rfl
  grw [h.inj l, k.hrank, erank_act, ← (𝔤).map_le ((atZero u).app (n • 𝔸.h + g)).hom, ← gauge_map (φ := ρ s) (by simp [LinearMap.ker_eq_bot.2 inj]) _ ⊥]
  refine (𝔤).mono ?_ (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact Set.mem_of_eq_of_mem congr($(k.zero).app _ x) (zero_mem _))
  rintro _ ⟨_, ⟨x, i, rfl⟩, rfl⟩
  have := (atZero u).comm (n • 𝔸.h) (n • 𝔸.h + g) s
  rw [GrMod.mk'_act (by simpa using m)] at this
  exact ⟨_, ⟨x, i, rfl⟩, by first | exact congr($this x) | exact congr($this.symm x)⟩

theorem hl_add_le_of_row_le (y : Form 𝒜) (E : 𝔸.Mod R) (l : Tests.Mods.row (res y E) a ≤ δ) (j) : E.obj.hl (a + y.g) j ≤ E.obj.hl a j + δ ∧ E.obj.hl a j ≤ E.obj.hl (a + y.g) j + δ := by
  have small (j) : (res y E).obj.hl a j ≤ δ := (Robustness.Ranks.cohomologyLength_eq ..).trans_le (ENNReal.ofReal_le_of_le_toReal (l.trans' (le_hasSum (hasSum_row ..) j fun _ _ => len_nonneg _)))
  have t := FinPart.isExt_iff.1 (ext_res y E)
  rw [← cohomologyLength_twist₂]
  exact ⟨(cohomologyLength_le_add t a j).trans (add_le_add le_rfl (small j)), by grw [cohomologyLength_le_add t.inv, cohomologyLength_shift₂, small, add_comm]; rfl⟩

theorem Row.move {y z : Form 𝒜} (h : Row N η f a) (i : IsAmbient 𝔸 ρ) (one : ρ y.x = 1 ∧ ρ z.x = 1) (e : a + y.g = c + z.g) (u : Tests.Mods.row (res y E) a ≤ η)
    (v : Tests.Mods.row (res z E) c ≤ η) (near : 𝔤 (N a) (N c) ≤ η ∧ 𝔤 (N c) (N a) ≤ η) (clean : (∀ j < 0, E.obj.hl c j = 0) ∧ E.obj.hl c 0 ≤ hrank f c 0) : Row N (η + η + η) f c := by
  obtain ⟨K, w, -, k⟩ := i.exists_gives f
  obtain ⟨ψ, eq⟩ := k.exists_map
  have step {y : Form 𝒜} {a g} (e : a + y.g = g) (one : ρ y.x = 1) (u : Tests.Mods.row (res y E) a ≤ η) (inj : E.obj.hl a 0 ≤ hrank f a 0) :
      (ψ.app a).hom.range ≤ (ψ.app g).hom.range ∧ 𝔤 (ψ.app g).hom.range (ψ.app a).hom.range ≤ η := by
    subst e
    have le : (ψ.app a).hom.range ≤ (ψ.app (a + y.g)).hom.range := fun x m => by simpa only [one] using! Keeps.range ψ (b := a + y.g) (x := y.x) (by simpa using y.mem) x m
    refine ⟨le, ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (by simp [Robustness.Ranks.cohomologyLength_eq]) (hrank_le_src f a 0)) ?_⟩
    nth_rw 1 [k.hrank, eq, (𝔤).add_of_le le bot_le, ← eq, ← k.hrank]
    grw [hrank_le_src f (a + y.g), (hl_add_le_of_row_le y E u 0).1, inj, add_comm]
  obtain ⟨⟨p, q⟩, p', q'⟩ := And.intro (step e one.1 u h.inj) (step rfl one.2 v clean.2)
  obtain ⟨-, -, pos, le, ge⟩ := h
  rw [k.le, eq] at le; rw [k.ge, eq] at ge
  refine ⟨clean.1, clean.2, fun j l => ?_, ?_, ?_⟩ <;> push_cast
  · grw [(hl_add_le_of_row_le z E v j).2, ← e, (hl_add_le_of_row_le y E u j).1, pos j l]
  · rw [k.le, eq]; exact ((𝔤).triangle ..).trans (add_le_add (((𝔤).triangle ..).trans (add_le_add (((𝔤).mono_left p').trans q) le)) near.1)
  · rw [k.ge, eq]; exact ((𝔤).triangle ..).trans (add_le_add (((𝔤).triangle ..).trans (add_le_add near.2 ge)) (((𝔤).mono_left p).trans q'))

variable {G' B' S' : Type} [AddCommGroup G'] [Module ℝ G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {𝔹 : Axes 𝒜' r}

theorem saturated (φ : Grand.AxesMap 𝔹 𝔸) {K : GradedComplex 𝒜 R} (s : ∀ a, 𝔸.Saturated K a) (a) : 𝔹.Saturated ((φ.restrictComplex₂ R).obj K) a := by
  obtain ⟨L, u, i, x, y⟩ := φ.exists_local K
  have iso (a j) : IsIso ((PartCohomology 𝒜' R a j).map ((φ.restrictComplex₂ R).map u)) := (Grand.GradedComplexes.saturated_iff_of_isoMod i (x (φ.deg a))).1 (s _) j
  exact (Grand.GradedComplexes.saturated_iff_of_isoMod (fun j => 
    have : IsIso (HomologicalComplex.homologyMap ((φ.restrictComplex₂ R).map u) j) := (GrMod.isIso_iff _).2 fun a => (NatIso.isIso_map_iff (Serre.homologyIso (GrMod.eval 𝒜' _ a) j) _).1 (iso a j)
    ObjectProperty.isoModSerre_of_isIso ..) (y a)).2 (iso a)

theorem exists_push (φ : Grand.AxesMap 𝔹 𝔸) (h : Rounds 0 N δ E f) (rows : ∀ n ≤ b, Row N η f (φ.deg (n • 𝔹.h))) :
    ∃ (F : 𝔹.Mod R) (g : _), Rounds (ρ := ρ.comp φ.ring) b (N ∘ φ.deg) η F g ∧ (∀ a, F.obj.hl a = E.obj.hl (φ.deg a)) ∧
      ∀ (y : Form 𝒜') (z : Form 𝒜), φ.deg y.g = z.g → φ.ring y.x = z.x → ∀ a, Tests.Mods.row (res y F) a = Tests.Mods.row (res z E) (φ.deg a) := by
  obtain ⟨K, v, s, k⟩ := h.1.exists_gives f
  have i : IsAmbient 𝔹 (ρ.comp φ.ring) := ⟨fun a => (saturated φ h.1.good a).of_iso
    ((HomologicalComplex.singleMapHomologicalComplex (φ.res R) _ 0).app _ ≪≫ (HomologicalComplex.single _ _ 0).mapIso (resIso ρ φ.deg φ.ring φ.mem))⟩
  obtain ⟨g, o⟩ := (shows_of (saturated φ s)).exists_gives i (v := (φ.res R).map v ≫ (resIso ρ φ.deg φ.ring φ.mem).hom) (GrMod.hom_ext fun a => congr($(k.zero).app (φ.deg a)))
  have hl a := funext fun j => (o.hl a j).trans (k.hl (φ.deg a) j).symm
  refine ⟨⟨_, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => hl _ ▸ esum_cohomologyLength_lt_top E.2 _⟩, g, ⟨i, fun a => hl a ▸ h.high _, fun n l => hl _ ▸ (rows n l).neg, fun n l => hl _ ▸ (rows n l).pos,
    fun n l => ?_, fun n l => ?_, fun n l => ?_⟩, hl, fun y z d e a => (hasSum_row ..).unique ((hasSum_row ..).congr_fun fun j => ?_)⟩
  · have := (rows n l).inj
    rw [k.hl, k.hrank] at this; rwa [o.hl, o.hrank]
  · have := (rows n l).le
    rw [k.le] at this; rwa [o.le]
  · have := (rows n l).ge
    rw [k.ge] at this; rwa [o.ge]
  have same (j) : hrank (((𝔹.Q R).obj ((φ.restrictComplex₂ R).obj K)).times y.cen y.g) a j = hrank (E.obj.times z.cen z.g) (φ.deg a) j := by
    rw [o.times, k.times, ← d, ← map_add, show z.cen.1 = _ from e.symm, ← (K.X j).restrict_act φ.deg φ.ring φ.mem (a := a) (b := a + y.g) (by simpa using y.mem)]; rfl
  rw [len_coh, len_coh, Thick.homologyLength_restriction, Thick.homologyLength_restriction]
  simp only [Thick.timesRank, same, hl, map_add, d]

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
