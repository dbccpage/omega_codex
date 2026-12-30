import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.RegularTruncation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeIrregularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.StandardConditionCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Slicing Rate.Roof Transport FormsAsCovers.Language Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp coneObj)
open FormsAsCovers.Tests.Mods (res tw ext_res IsMild)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ρ : B →+* Module.End R V}
  [Module ℝ G] [BigLength R] {X Y : 𝔸.Large R} {a g : G} {b b' : ℕ} {N : G → Submodule R V} {η δ : ℝ≥0} {E : 𝔸.Mod R} {M : GrMod 𝒜 (ModuleCat.{0} R)}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

variable (𝔸 ρ) in
structure IsNearlyRegularLattice (b : ℕ) (N : G → Submodule R V) (η : ℝ≥0) : Prop where
  finite ⦃n : ℕ⦄ : n ≤ b → 𝔤 (N (n • 𝔸.h)) ⊥ ≠ ∞
  flaw (a : ℤ) : r < a → a ≤ b → koszulIrregularity (ρ.comp 𝔸.toSpace.ring) (N ∘ 𝔸.toSpace.deg) a ≤ η

theorem IsNearlyRegularLattice.mono (h : IsNearlyRegularLattice 𝔸 ρ b N η) (l : b' ≤ b) (k : η ≤ δ) : IsNearlyRegularLattice 𝔸 ρ b' N δ :=
  ⟨fun _ m => h.finite (m.trans l), fun a p m => (h.flaw a p (by omega)).trans (mod_cast k)⟩

theorem deg_nat (n : ℕ) : 𝔸.toSpace.deg n = n • 𝔸.h := natCast_zsmul ..

theorem on_rows {P : G → Prop} (h : ∀ n ≤ b, P (n • 𝔸.h)) {a : ℤ} (p : r < a) (l : a ≤ b) (n) (u : a - (r + 1) ≤ n) (v : n ≤ a) : P (𝔸.toSpace.deg n) := by
  lift n to ℕ using by omega
  rw [deg_nat]; exact h n (by omega)

theorem Rounds.isNearlyRegularLattice_of_rounds {f} (h : Rounds (ρ := ρ) b N η E f) (k : Keeps 𝒜 ρ N) : IsNearlyRegularLattice 𝔸 ρ b N (2 ^ (r + 1) * (3 * r + 5) * η) :=
  let ⟨_, _, o, _⟩ := h.restrict (𝔸' := space r) _ _ 𝔸.toSpace.mem 𝔸.toSpace.deg_h fun _ s _ => 𝔸.toSpace.saturated_res_iff.2 (s _)
  ⟨fun _ => h.finite, fun _ p l => (o.koszulIrregularity_le_of_rounds (k.toSpace 𝔸) p l).trans (by simp)⟩

omit [Module ℝ G] in
theorem null_toSec (h : 𝔸.Good M a) : 𝔤 ((toSec 𝔸 R a).app M).hom.ker ⊥ = 0 ∧ 𝔤 ⊤ ((toSec 𝔸 R a).app M).hom.range = 0 := null_of_isIso _ <| by
  have := (good_iff.1 h).1
  simp only [toSec, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp]; infer_instance

theorem mono_of_null {M N : ModuleCat.{0} R} {f : M ⟶ N} (z : 𝔤 f.hom.ker ⊥ = 0) : Mono ((GenericFibreTheory.Rational.toQuot R).map f) :=
  (ObjectProperty.SerreClassLocalization.mono_map_iff _ (BigLength.null R) f).2 ((objectLength_congr (ModuleCat.kernelIsoKer f)).trans ((Grand.ParametrisedFamilies.gauge_bot _).symm.trans z))

theorem IsAmbient.hrank_times (i : IsAmbient 𝔸 ρ) {y : Form 𝒜} (z : 𝔤 (ρ y.x).ker ⊥ = 0) (p : Y ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) :
    hrank (p ≫ times _ y.cen y.g) a 0 = hrank p a 0 := by
  obtain ⟨e, k⟩ := exists_row_twist ((𝔸.of R).obj (amb 𝒜 ρ)) a y.g 0
  let u := (GrMod.mapCoefficientsFunctor 𝒜 (GenericFibreTheory.Rational.toQuot R)).mapIso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (amb 𝒜 ρ)).symm ≪≫ rowsIso i.good 0
  have : Mono (((GrMod.mapCoefficientsFunctor 𝒜 (GenericFibreTheory.Rational.toQuot R)).obj (amb 𝒜 ρ)).act a (a + y.g) y.x) :=
    mono_of_null (f := (amb 𝒜 ρ).act a (a + y.g) y.x) (by rwa [GrMod.mk'_act (by simpa using y.mem)])
  have : Mono ((Row 𝔸 R a 0).map (((𝔸.of R).obj (amb 𝒜 ρ)).times y.cen y.g)) :=
    mono_of_mono_fac ((Category.assoc ..).symm.trans ((k y.cen =≫ _).trans (u.inv.comm a (a + y.g) y.x)))
  rw [hrank_eq, hrank_eq, Functor.map_comp, serreQuotientRank_comp_mono]

theorem sub_mem_nef (A : Rich 𝔸) (l : b' ≤ b) : b • 𝔸.h - b' • 𝔸.h ∈ A.nef := by simpa [sub_nsmul _ l, sub_eq_add_neg] using nsmul_mem A.mem (b - b')

variable [Algebra ℚ R] (A : Rich 𝔸)

include A in
variable (M b) in
theorem exists_cover : ∃ (F : _) (φ : F ⟶ M), 𝔸.Good F (b • 𝔸.h) ∧ ∀ n ≤ b, Function.Surjective (φ.app (n • 𝔸.h)) := by
  choose φ e using fun n : Fin (b + 1) => exists_desc (𝟙 (M.obj (n.1 • 𝔸.h)))
  refine ⟨_, biproduct.desc φ, good_biproduct fun n => good_free _ fun k => A.good (add_mem (sub_mem_nef A n.is_le) (nsmul_mem A.mem k)), fun n l v => ?_⟩
  let i : Fin (b + 1) := ⟨n, by omega⟩
  let s : 𝒜 (n • 𝔸.h + -(n • 𝔸.h)) := ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩
  exact ⟨_, congr(($(biproduct.ι_desc φ i)).app (n • 𝔸.h) (v ⊗ₜ s)).trans ((e i _ v s).trans congr($(M.act_one (n • 𝔸.h)) v))⟩

theorem IsNearlyRegularLattice.exists_hull (h : IsNearlyRegularLattice 𝔸 ρ (b + r) N η) (i : IsAmbient 𝔸 ρ) (k : Keeps 𝒜 ρ N) : ∃ (Y : _) (p : Y ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) (M : _),
    IsHull A (b • 𝔸.h) p ∧ Fills ((𝔸.toSpace.push R).obj Y) M b ((2 ^ (r + 1) + 1) ^ b * η : ℝ≥0) ∧ ∀ n ≤ b, (N (n • 𝔸.h)).map (up 𝔸 ρ _) ≤ rng p (n • 𝔸.h) ∧
      𝔤 (rng p (n • 𝔸.h)) ((N (n • 𝔸.h)).map (up 𝔸 ρ _)) ≤ ((2 ^ (r + 1) + 1) ^ b * η : ℝ≥0) := by
  obtain ⟨F, φ, good, onto⟩ := exists_cover b k.mod A
  let u := (𝔸.of R).map (φ ≫ k.ι)
  obtain ⟨Q, q, z, same⟩ := exists_kill (Γ := {c | b • 𝔸.h - c ∈ A.nef}) (b := b • 𝔸.h) (fun _ m n => A.good (add_mem m (nsmul_mem A.mem n))) (cone u)
  obtain ⟨Y, p, t⟩ := IsTri.cocone (toCone u ≫ q)
  have zero : u ≫ toCone u ≫ q = 0 := by rw [← Category.assoc, (tri_cone _).zero, zero_comp]
  obtain ⟨v, e⟩ := t.lift u zero
  obtain ⟨d, t₁⟩ := t.inv
  have le n (l : n ≤ b) : (N (n • 𝔸.h)).map (up 𝔸 ρ _) ≤ rng p (n • 𝔸.h) := by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨w, o⟩ := onto n l ⟨x, m⟩
    refine rng_comp_le v p (e ▸ ⟨(toSec 𝔸 R _).app F w, congr($((toSec 𝔸 R (n • 𝔸.h)).naturality (φ ≫ k.ι)) w).symm.trans congr(up 𝔸 ρ (n • 𝔸.h) ($o).1)⟩)
  have top : 𝔤 (rng p (b • 𝔸.h)) ((N (b • 𝔸.h)).map (up 𝔸 ρ _)) ≤ 0 := ENNReal.le_of_add_le_add_right (h.finite (n := b) (by simp)) <| by
    grw [← i.gauge_bot (a := b • 𝔸.h), (𝔤).add_of_le (le b le_rfl) bot_le, gauge_rng, hrank_le_comp_add (tri_cone u) p, ← same, Category.assoc, t.zero, hrank_zero,
      zero_add, ← gauge_rng, ← (null_toSec good).2, ← (𝔤).map_le ((Sec 𝔸 R _).map u).hom, Submodule.map_top]
    refine ((𝔤).triangle ..).trans (add_le_add le_rfl ((𝔤).mono_left ?_))
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, (φ.app _ w).2, congr($((toSec 𝔸 R (b • 𝔸.h)).naturality (φ ≫ k.ι)) w)⟩
  have gap n (l : n ≤ b) : 𝔤 (rng p (n • 𝔸.h)) ((N (n • 𝔸.h)).map (up 𝔸 ρ _)) ≤ ((2 ^ (r + 1) + 1) ^ b * η : ℝ≥0) := by
    obtain ⟨K, v, -, o⟩ := i.exists_gives p
    obtain ⟨ψ, e⟩ := o.exists_map
    rw [o.le, e, ← deg_nat] at top ⊢
    exact ((k.toSpace 𝔸).gap_le ((Keeps.range ψ).toSpace 𝔸) i.toSpace (le_zero_iff.1 top) h.flaw l).trans (by simp)
  have low : Keeps (spaceDeg r) (ρ.comp 𝔸.toSpace.ring) fun n => ⨆ _ : 0 ≤ n, N (𝔸.toSpace.deg n) := .of_vars fun j a => (Submodule.map_iSup ..).trans_le <|
    iSup_le fun l => le_iSup_of_le (by omega) ((k.toSpace 𝔸).map_le (by simpa using! (space r).mem j))
  have size (n : ℕ) : elen (low.mod.obj n) = 𝔤 (N (n • 𝔸.h)) ⊥ := (Grand.ParametrisedFamilies.gauge_bot _).symm.trans (by simp [deg_nat])
  let j := low.ι ≫ (resIso ρ _ _ 𝔸.toSpace.mem).inv
  refine ⟨Y, p, low.mod, fun c m j l _ w => by grw [hrank_le_comp_add t₁ w, hrank_le_src d, cohomologyLength_shift₂, z c m _ (by omega), add_zero],
    ⟨fun a l => (Grand.ParametrisedFamilies.gauge_bot _).symm.trans (by simp [l.not_ge]), fun a l => ?_, fun a p l => ?_, fun n l => ?_, _, _, _, _,
      ((space r).of R).map j ≫ (𝔸.toSpace.pushOf R).inv.app _, t.map (𝔸.toSpace.push R), fun n l => ⟨fun j o => ?_, ?_, (𝔤).eq_zero ?_⟩⟩, fun n l => ⟨le n l, gap n l⟩⟩
  · obtain p | p := lt_or_ge a 0
    · exact (Grand.ParametrisedFamilies.gauge_bot _).symm.trans_ne (by simp [p.not_ge])
    lift a to ℕ using p
    exact size a ▸ h.finite (by omega)
  · grw [← low.koszulIrregularity_eq_total, low.koszulIrregularity_le_add (k.toSpace 𝔸) (c := 0) fun n _ _ => by simp [show 0 ≤ n by omega], h.flaw a p (by omega), mul_zero, add_zero]
    exact ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' (one_le_pow₀ le_add_self))
  · grw [Hom.cohomologyLength_push₂, size, deg_nat, cohomologyLength_eq_hrank_add t₁, hrank_le_src d, cohomologyLength_shift₂, z _ (sub_mem_nef A l) _ (by simp), zero_add,
      ← gauge_rng, ← gap n l, ← i.gauge_bot (a := n • 𝔸.h), add_comm, ← (𝔤).triangle]
  · rw [Functor.comp_obj _ (𝔸.toSpace.push R), Hom.cohomologyLength_push₂, Hom.cohomologyLength_push₂, deg_nat]; exact ⟨i.hl _ o.ne, z _ (sub_mem_nef A l) j o⟩
  · rw [given, Functor.map_comp, ← Category.assoc, ← Functor.comp_map, ← NatTrans.naturality, ← erank_eq, ← serreQuotientRank_map, Functor.map_comp, serreQuotientRank_comp_mono, serreQuotientRank_map,
      erank_eq, ModuleCat.hom_comp, LinearMap.range_comp, ← Submodule.map_bot ((toSec ..).app _).hom, gauge_map (null_toSec ((Hom.good_res_iff 𝔸.toSpace).2 (i.good _))).1]
    exact (congrArg (𝔤 · ⊥) (Submodule.range_subtype _)).trans (Grand.ParametrisedFamilies.gauge_bot _)
  rintro _ ⟨x, rfl⟩
  obtain ⟨w, o⟩ := (deg_nat (𝔸 := 𝔸) n ▸ onto n l) ⟨x.1, iSup_const_le (a := N (𝔸.toSpace.deg n)) x.2⟩
  have e : (toSec (space r) R n).app _ ≫ (Sec (space r) R n).map (((space r).of R).map ((𝔸.toSpace.res R).map (φ ≫ k.ι)) ≫ (𝔸.toSpace.pushOf R).inv.app _ ≫
      (𝔸.toSpace.push R).map (toCone u ≫ q)) = 0 := by
    rw [← Functor.comp_map, NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp, zero]; simp
  rw [Functor.map_comp, ← Functor.comp_map _ (Sec ..), ← NatTrans.naturality_assoc] at e
  change ((toSec (space r) R n).app _ ≫ (Sec (space r) R n).map _ ≫ (Sec (space r) R n).map _) x = 0
  rw [← Functor.map_comp, Category.assoc, Functor.map_comp, ← Functor.comp_map _ (Sec ..), ← NatTrans.naturality_assoc, ModuleCat.comp_apply]
  exact .trans (congrArg _ congr(($o).1).symm) congr($e w)

variable [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} (st : Standard s σ) (mild : IsMild σ)
include A st mild

theorem hl_eq_zero_of_below (l : σ.below 3 E) (a) {j : ℤ} (p : r < j) : E.obj.hl a j = 0 := by
  have := s.le; have := pi_gt_d2
  have far {g} (m : g ∈ A.nef) {j} (p : 0 < j) : E.obj.hl (s.far • 𝔸.h + g) j = 0 := (cohomologyLength_twist₂ ..).symm.trans <| Robustness.Ranks.homologyLength_eq_zero_of_U_obj <| le_zero_iff.1 <| by
    obtain ⟨_, _, i, q, t, le, ge⟩ := exists_trunc s.far 0 ((𝔸.U R).obj ((tw g).obj E).obj)
    refine (cohomologyLength_eq_hrank_add t ..).trans_le ?_
    grw [hrank_le_src i, le _ (by simp [box]) j p, (s.upper_of_box ge (θ := 3 + s.ε / 8) (by norm_num; linarith)) _ (st.turns_U.below (A.toAmple.below mild m l)) q]; simp
  obtain ⟨K, sat, ⟨e⟩⟩ := E.obj.exists_saturated
  refine (cohomologyLength_congr₂ e ..).trans (cohomologyLength_Q_eq_zero_of_negligible a fun k _ _ => negligible_of_imageLength fun i c => ?_)
  obtain ⟨n, m, -⟩ := (tendsto_natCast_atTop_atTop.eventually ((IsAmple.polar (A := A)).eventually (c - s.far • 𝔸.h))).exists
  refine ⟨n, le_zero_iff.1 ((imageLength_le_tgt _).trans_eq ?_)⟩
  rw [← far m (j := k) (by omega), cohomologyLength_congr₂ e, cohomologyLength_of_saturated₂ (sat _), objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ _) k).app K)]
  exact congrArg (fun a => elen ((K.homology k).obj a)) (by module)

theorem norm_res_le {e : E.obj ⟶ Y} (l : σ.below (2 / 5) E) (u : σ.Upper (2 / 5) (cone e)) {y : Form 𝒜} {δ : ℝ} (p : 0 ≤ δ) (half : δ < 1 / 2)
    (d : Dom A (δ • 𝔸.h) y.g) (z : (cone (Y.times y.cen y.g)).hsum s (.Iio 0) = 0) : ‖res y E‖ ≤ 2 * s.C ^ 2 * Frame.slope r * (δ * ‖E‖) := by
  have := s.le; have := s.pos; have := pi_gt_d2; have := pi_le_four; have := s.one_le_C
  have raise {g} (m : 𝔸.h + g ∈ A.nef) : σ.Raises σ.toSlicing (tw g).obj (π / 8) := fun _ _ b =>
    (mild (A.toAmple.below mild m b)).of_iso (Tests.Mods.twAdd _ (c := g) (by abel))
  have one := (d.of_le A.mem (half.le.trans one_half_lt_one.le)).congr (a := 𝔸.h) (b := y.g)
  have v := (ext_cone ((cone e).times y.cen y.g)).upper₃ (θ := 2 / 5 - π) u (Descent.upper_twist (raise (g := -y.g) (sub_eq_add_neg 𝔸.h _ ▸ one.2)) (by simp) u).mono
  have above : σ.above (-s.ε / 8 - s.ε / 8) (res y E) := upper_obj.1 ((Tests.Mods.ext_times y (ext_cone e)).upper₁ (st.upper_of_U (upper_U s z)) v)
  have below := (ext_res y E).below₃ l (raise one.1 l)
  have k := σ.mass_mul_cos_le (θ := 0) (w := π / 3) (E := res y E) (by constructor <;> first | exact above.mono | exact below.mono) (by linarith)
  have t := Frame.abs_tw_le (IsAmple.polar (A := A)) (σ.proj_additive 0) (c := s.C) (by linarith)
    (fun X => by grw [σ.abs_proj_le, σ.norm_Z_le, st.mass_le, size_polar]) p (by linarith) d E
  rw [size_polar, show σ.proj 0 ((Shear.tw 𝔸 R y.g).obj E) = _ from σ.proj_additive 0 (ext_res y E)] at t
  rw [cos_pi_div_three] at k
  grw [st.norm_le (res y E)]; nlinarith [(abs_le.1 t).2]

omit A st mild

variable (r) in
theorem exists_rounds (b : ℕ) : ∃ m > b, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S}
    [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (A : Rich 𝔸) {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {N η},
    IsAmbient 𝔸 ρ → Keeps 𝒜 ρ N → IsNearlyRegularLattice 𝔸 ρ m N η → ∃ (E : 𝔸.Mod R) (f : _), Rounds (ρ := ρ) b N (m * η) E f ∧
      ∀ ⦃y : Form 𝒜⦄ ⦃δ : ℝ⦄, Grand.ParametrisedFamilies.gauge R (ρ y.x).ker ⊥ = 0 → 0 ≤ δ → δ < 1 / 2 → Dom A (δ • 𝔸.h) y.g → ‖res y E‖ ≤ m * (δ * ‖E‖) := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  obtain ⟨s, l, b₀⟩ : ∃ s : Scale r, v < s.v ∧ s.b₀ = b := ⟨⟨1 / 10, by simp, le_rfl, b, v + 1⟩, by simp, rfl⟩
  have := s.le_far; have := s.far_le; have := s.le; have := s.pos; have := pi_gt_d2
  obtain ⟨w, b₁⟩ := Int.eq_ofNat_of_zero_le (a := s.b₁) (by omega)
  obtain ⟨C, core⟩ := exists_core (b := w + 1) s (by omega) (by omega)
  obtain ⟨m, l₁, l₂, l₃⟩ := ((Filter.eventually_ge_atTop (w + 1 + r)).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop ((C + 1) * (2 ^ (r + 1) + 1) ^ (w + 1))).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * s.C ^ 2 * Frame.slope r)))).exists
  refine ⟨m, by omega, fun {G _ _ _ _ _ _ _ _ 𝒜 _ 𝔸} A R _ _ _ _ _ _ ρ N η i k h => ?_⟩
  obtain ⟨σ, st⟩ := std s l.le 𝔸 (fun n _ => A.good (nsmul_mem A.mem n)) R
  have mild : IsMild σ := by simpa [IsMild] using! ((st.turns_twist (n := -1) (by simp; omega)).mono (by linarith : _ ≤ π / 8)).below
  obtain ⟨Y, p, M, hull, fills, near⟩ := (h.mono l₁ le_rfl).exists_hull A i k
  have neg {c} (o : (w + 1) • 𝔸.h - c ∈ A.nef) {j} (l : j < 0) : Y.hl c j = 0 := le_zero_iff.1 (((hull o j l.le _).trans (hrank_le_tgt ..)).trans (i.hl c l.ne).le)
  have fin {n} (l : n ≤ w + 1) : Y.hl (n • 𝔸.h) 0 ≠ ∞ := by
    have := fills.size n l
    rw [Hom.cohomologyLength_push₂, deg_nat] at this
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨fills.finite n (by omega), ENNReal.coe_ne_top⟩) this
  have row {P : G → Prop} (h : ∀ n ≤ w, P (n • 𝔸.h)) (n) (o : n ∈ Finset.Icc s.b₀ s.b₁) : P (n • 𝔸.h) := by
    rw [Finset.mem_Icc] at o
    lift n to ℕ using by omega
    rw [natCast_zsmul]; exact h n (by omega)
  obtain ⟨a⟩ := Descent.Tame.nonempty_low (X := Y) ⟨Finset.sum_eq_zero (row (P := fun c => ∑' j : Set.Iio (0 : ℤ), Y.hl c j = 0) fun n l =>
    ENNReal.tsum_eq_zero.2 fun j => neg (sub_mem_nef A (by omega)) j.2), ENNReal.sum_ne_top.2 (row (P := fun c => ∑' j : ({0} : Set ℤ), Y.hl c j ≠ ∞) fun n l => by
      rw [tsum_singleton]; exact fin (by omega))⟩ st
  let e := (σ.loι (2 / 5) a.A).hom ≫ a.i
  have t : IsExt (σ.hi (2 / 5) a.A).obj (cone e) (cone a.i) := (ext_comp rfl).of_iso (FinPart.isTri_iff.1 (σ.isTri (2 / 5) a.A)).coneIso (.refl _) (.refl _)
  have left {n} (l : n ≤ b) {j} (p : j < 1) : (cone e).hl (n • 𝔸.h) j = 0 := le_zero_iff.1 <| by
    grw [cohomologyLength_le_add t, ← natCast_zsmul, Robustness.Ranks.low_left st a (by omega) p,
      Robustness.Ranks.homologyLength_eq_zero_of_U_obj (Y := (σ.hi (2 / 5) a.A).obj) (Robustness.Ranks.lines_left (s := s) (st.turns_U.above (σ.above_hi (2 / 5) a.A)).mono (by omega) p), add_zero]
  obtain ⟨d, td⟩ := (tri_cone e).inv
  have inj {n} (l : n ≤ b) {j} (o : j ≤ 0) : (σ.lo (2 / 5) a.A).obj.hl (n • 𝔸.h) j ≤ hrank (e ≫ p) (n • 𝔸.h) j := by
    grw [cohomologyLength_eq_hrank_add td, hrank_le_src d, cohomologyLength_shift₂, left l (by omega), hull (sub_mem_nef A (by omega)) j o, zero_add]
  have big := mul_le_mul_left l₂ η
  rw [mul_assoc, add_one_mul] at big
  refine ⟨σ.lo (2 / 5) a.A, e ≫ p, ⟨i, fun c j l => hl_eq_zero_of_below A st mild (σ.below_lo ..).mono c (by omega),
    fun n l j o => le_zero_iff.1 (by grw [inj l o.le, hrank_le_tgt, i.hl _ o.ne]), fun n l j o => (core st fills a n (by omega) j o).trans (ENNReal.coe_le_coe.2 (le_self_add.trans big)), fun n l => inj l le_rfl,
    fun n l => (((Grand.ParametrisedFamilies.gauge R).mono_left (rng_comp_le e p)).trans (near n (by omega)).2).trans (ENNReal.coe_le_coe.2 (le_add_self.trans big)), fun n l => ?_⟩, fun y δ z pos half dom => ?_⟩
  · refine (((Grand.ParametrisedFamilies.gauge R).mono_left (near n (by omega)).1).trans (ENNReal.le_of_add_le_add_right (c := 0) (fin (n := n) (by omega)) ?_)).trans zero_le
    grw [zero_add]; nth_grw 1 [cohomologyLength_eq_hrank_add (tri_cone e)]
    grw [hrank_le_tgt (toCone e), left l one_pos, add_zero, hull (sub_mem_nef A (by omega)) 0 le_rfl, ← gauge_rng, (Grand.ParametrisedFamilies.gauge R).add_of_le (rng_comp_le e p) bot_le, gauge_rng, hrank_le_src]
  have := (σ.lo (2 / 5) a.A).norm_nonneg
  grw [← l₃]
  refine norm_res_le A st mild (σ.below_lo ..) (t.upper₂ (upper_obj.2 (σ.above_hi ..)) a.upper.mono) pos half dom (Finset.sum_eq_zero
    (row (P := fun c => ∑' j : Set.Iio (0 : ℤ), (cone (Y.times y.cen y.g)).hl c j = 0) fun n l => ENNReal.tsum_eq_zero.2 fun ⟨j, (o : j < 0)⟩ => le_zero_iff.1 ?_))
  have nef := sub_mem_nef A (l.trans w.le_succ)
  have later : (w + 1) • 𝔸.h - (n • 𝔸.h + y.g) ∈ A.nef := by
    convert add_mem (sub_mem_nef A l) (dom.of_le A.mem (half.le.trans one_half_lt_one.le)).2 using 1; module
  refine le_trans ?_ ((cohomologyLength_twist₂ ..).trans (neg later o)).le
  obtain e | e : j + 1 < 0 ∨ j + 1 = 0 := by omega
  · exact homologyLength_cone_le₂ (tri_cone _) (by simp [neg nef e]) (by simp [neg nef e])
  refine homologyLength_cone_le₂ (tri_cone _) (by rw [e]; exact fin (by omega)) ?_
  grw [e, hl, hull nef 0 le_rfl, Category.id_comp, ← i.hrank_times z p, comp_times, hrank_comp_le_left]

variable (r) in
irreducible_def more (b : ℕ) : ℕ := (exists_rounds r b).choose

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
