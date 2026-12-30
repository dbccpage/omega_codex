import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.ThickComplexes

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Finset
open Language.Thick (coh actNat rank_model)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {β : Fin (r + 1) → B} {a b : G} {y ρ : B}

theorem pow_mem_step (i b) : 𝔸.x i ^ n ∈ 𝒜 (n • 𝔸.h + b - b) := by simpa using SetLike.pow_mem_graded n (𝔸.mem i)

theorem isIso_act_pow {N : GrMod 𝒜 (ModuleCat.{0} R)} {i} (h : Inverts 𝔸.h (𝔸.x i) N) (e : n • 𝔸.h + a = b) : IsIso (N.act a b (𝔸.x i ^ n)) := by
  induction n generalizing b with
  | zero => obtain rfl : a = b := by simpa using e
            rw [pow_zero, N.act_one]; infer_instance
  | succ n ih =>
    have := ih rfl
    have := h (n • 𝔸.h + a) b (by rw [← e]; module)
    rw [pow_succ', ← N.act_comp (pow_mem_step i a)]; infer_instance

theorem cech_ext (n : ℕ) {K : GradedComplex 𝒜 R} {j Z} {f g : Z ⟶ (((𝔸.cech R).obj K).X j).obj b}
    (e : ∀ i, f ≫ GrMod.act _ b (n • 𝔸.h + b) (𝔸.x i ^ n) = g ≫ GrMod.act _ b _ (𝔸.x i ^ n)) : f = g := by
  obtain ⟨ι, _, N, p, s, sum, inv⟩ := 𝔸.exists_charts K j
  have one : ∑ k, (p k).app b ≫ (s k).app b = 𝟙 _ := ((GrMod.eval 𝒜 _ b).map_sum (fun k => p k ≫ s k) _).symm.trans (congrArg _ sum)
  rw [← Category.comp_id f, ← Category.comp_id g, ← one, Preadditive.comp_sum, Preadditive.comp_sum]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨i, h⟩ := inv k
  have := isIso_act_pow (n := n) (a := b) h rfl
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono ((N k).act b (n • 𝔸.h + b) (𝔸.x i ^ n)), Category.assoc, Category.assoc, ← (p k).comm, reassoc_of% (e i)]

variable (cross : ∀ i j, 𝔸.x i ^ n * β j = 𝔸.x j ^ n * β i)
include cross

theorem exists_cech_quotient (K : GradedComplex 𝒜 R) (a b j) : letI M := ((𝔸.cech R).obj K).X j
    ∃ f : M.obj a ⟶ M.obj b, ∀ i, f ≫ M.act b (n • 𝔸.h + b) (𝔸.x i ^ n) = M.act a _ (β i) := by
  obtain ⟨ι, _, N, p, s, sum, inverts⟩ := 𝔸.exists_charts K j
  have chart (k) : ∃ f : (N k).obj a ⟶ (N k).obj b, ∀ i, f ≫ (N k).act b (n • 𝔸.h + b) (𝔸.x i ^ n) = (N k).act a _ (β i) := by
    obtain ⟨l, h⟩ := inverts k
    have iso (b) := isIso_act_pow (n := n) (a := b) h rfl
    refine ⟨(N k).act a _ (β l) ≫ inv ((N k).act b (n • 𝔸.h + b) (𝔸.x l ^ n)), fun i => ?_⟩
    rw [← cancel_mono ((N k).act (n • 𝔸.h + b) (n • 𝔸.h + (n • 𝔸.h + b)) (𝔸.x l ^ n)), Category.assoc, (N k).act_comp (pow_mem_step i b),
      ((𝔸.central l _).pow_left n).eq, ← (N k).act_comp (pow_mem_step l b), Category.assoc, IsIso.inv_hom_id_assoc, (N k).act_comp' (pow_mem_step i _),
      (N k).act_comp' (pow_mem_step l _), cross]
  choose f e using chart
  have one : ∑ k, (p k).app a ≫ (s k).app a = 𝟙 _ := ((GrMod.eval 𝒜 _ a).map_sum (fun k => p k ≫ s k) _).symm.trans (congrArg _ sum)
  refine ⟨∑ k, (p k).app a ≫ f k ≫ (s k).app b, fun i => .trans ?_ (Category.id_comp _)⟩
  rw [← one, Preadditive.sum_comp, Preadditive.sum_comp]
  exact sum_congr rfl fun k _ => by simp only [Category.assoc]; rw [← (s k).comm, ← (s k).comm, reassoc_of% (e k i)]

variable [BigLength R]

theorem lossAt_le_of_charts (m : y ∈ 𝒜 (b - a)) (cen : ∀ s, Commute y s) (eq : ∀ i, β i * y = 𝔸.x i ^ n * ρ) (a' b') (X : 𝔸.Mod R) :
    lossAt a b y X ≤ lossAt a b' ρ X + lossAt a' b ρ X := by
  obtain ⟨J, ⟨iso⟩⟩ : ∃ J, Nonempty (X.obj ≅ (𝔸.Q R).obj ((𝔸.cech R).obj J)) := ⟨_, ⟨X.obj.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))⟩⟩
  choose f e using exists_cech_quotient cross J
  have model a b := rank_model (a := a) (b := b) iso (𝔸.saturated_cech _ _) (𝔸.saturated_cech _ _)
  let K := (𝔸.cech R).obj J
  let act (a b x) := ((actNat 𝒜 R a b x).mapHomologicalComplex _).app K
  let φ (a b) : (part 𝒜 R a).obj K ⟶ (part 𝒜 R b).obj K := ⟨f a b, fun j k _ => cech_ext n fun i => by
    change (_ ≫ (K.d j k).app b) ≫ _ = ((K.d j k).app a ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, e, ← (K.d j k).comm, ← (K.d j k).comm]; exact (reassoc_of% (e a b j i)) _⟩
  have left : act a b y ≫ φ b b' = act a b' ρ := HomologicalComplex.hom_ext _ _ fun j => cech_ext n fun i => by
    change ((K.X j).act a b y ≫ f b b' j) ≫ _ = (K.X j).act a b' ρ ≫ _
    rw [Category.assoc, e, GrMod.act_comp _ m, GrMod.act_comp' _ (pow_mem_step i _), eq]
  have right : φ a' a ≫ act a b y = act a' b ρ := HomologicalComplex.hom_ext _ _ fun j => cech_ext n fun i => by
    change (f a' a j ≫ (K.X j).act a b y) ≫ _ = (K.X j).act a' b ρ ≫ _
    rw [Category.assoc, GrMod.act_comp _ m, ← (cen _).eq, ← GrMod.act_comp _ (pow_mem_step i a), reassoc_of% (e a' a j i), GrMod.act_comp' _ (by simpa using m),
      GrMod.act_comp' _ (pow_mem_step i _), (cen _).eq, eq]
  refine hasSum_le (fun j => ?_) (hasSum_lossAt ..) ((hasSum_lossAt ..).add (hasSum_lossAt ..))
  have same (a b x) : erank ((K.homology j).act a b x) = erank (HomologicalComplex.homologyMap (act a b x) j) :=
    (congrArg erank (NatTrans.app_homology (actNat 𝒜 R a b x) (K.sc j))).trans (by rw [imageLength_epi_comp, imageLength_comp_mono]; rfl)
  have fin : erank ((K.homology j).act a b y) ≠ ⊤ := ne_top_of_le_ne_top (Large.cohomologyLength_ne_top₂ X.2 a j)
    ((imageLength_le_src _).trans ((Large.cohomologyLength_congr₂ iso a j).trans ((Large.cohomologyLength_of_saturated₂ (𝔸.saturated_cech _ _) j).trans (objectLength_congr ((K.sc j).mapHomologyIso (GrMod.eval 𝒜 _ a))))).ge)
  have p : rank ((coh j X).act a b' ρ) ≤ rank ((coh j X).act a b y) := by
    rw [model, model]; exact ENNReal.toReal_mono fin (by rw [same, same, ← left, HomologicalComplex.homologyMap_comp]; exact imageLength_comp_le_left ..)
  have q : rank ((coh j X).act a' b ρ) ≤ rank ((coh j X).act a b y) := by
    rw [model, model]; exact ENNReal.toReal_mono fin (by rw [same, same, ← right, HomologicalComplex.homologyMap_comp]; exact imageLength_comp_le_right ..)
  simp only [isoError_eq]
  linarith [rank_le_tgt ((coh j X).act a b' ρ), rank_le_src ((coh j X).act a' b ρ)]

end

open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Filtration (of_mem of_mul)
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g v w : Deg H} {t : Y.Ring} {K θ : ℝ}

theorem along_le_of_broad (nef : IsConvex h.1) (pos : 0 ≤ w.1) (dom : Dom (Y.all.rich H) (K • h) (w - g)) (m : t ∈ Y.all.sec g) (k : Y.IsBroad ↑(g - w) t) (E : Y.Cx H) :
    along h w E ≤ (1 + cost d K) * loss h g (Y.all.of g t) E := by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (g - w)).exists
  choose x mem e using fun i => Tests.Filtration.exists_of (SetLike.pow_mem_graded n ((Y.all.axes H).mem i))
  have b (i) : x i * t ∈ Y.all.sec ↑(n • (Y.all.axes H).h + (g - w)) := k.mem c le_rfl (mem i)
  have comm (i j) : x i * x j = x j * x i := by
    simpa only [← e, map_mul, Tests.Filtration.value_of (mem _)] using congrArg Y.all.value (((Y.all.axes H).central i ((Y.all.axes H).x j ^ n)).pow_left n).eq
  grw [add_mul, one_mul, ← loss_tw nef dom, along, loss_eq_sum, loss_eq_sum, loss_eq_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [lossAt_tw, add_add_sub_cancel]
  refine lossAt_le_of_charts (n := n) (β := fun i => Y.all.of (n • (Y.all.axes H).h + (g - w)) (x i * t)) (fun i j => ?_) (by simpa using of_mem (F := Y.all) w 1)
    (fun s => by exact (Subring.mem_center_iff.1 (Y.all.cen w 1).2 s).symm) (fun i => ?_) ..
  · rw [← e, ← e, ← of_mul (mem i) (b j) rfl, ← of_mul (mem j) (b i) rfl, ← mul_assoc, comm, mul_assoc]
  · rw [← e, ← of_mul (mem i) m rfl, ← of_mul (b i) (Y.all.one pos) (g'' := n • (Y.all.axes H).h + g) (by abel), mul_one]

theorem along_le_of_effective (nef : IsConvex h.1) (pw : 0 ≤ w.1) (pv : 0 ≤ v.1) (dw : Dom (Y.all.rich H) h w) (dv : Dom (Y.all.rich H) h v) (p : 0 ≤ θ) (l : θ ≤ 1)
    (eff : X.Effective (θ • h.1 - (w.1 - v.1)⁺)) (E : Y.Cx H) : along h w E ≤ (1 + cost d 3) * (along h v E + cost d 1 * thinAt h θ E) := by
  obtain ⟨t, unit, k⟩ := eff Y
  have m : t ∈ Y.all.sec ↑(θ • h) := one_mul t ▸ k.mem (D := θ • h.1) (nef.const_mul p) (by simp [posPart_nonneg]) (Y.all.one le_rfl)
  have c {x : ℝ} (z : 0 ≤ x) := (Y.all.rich H).nef.smul_mem (x := h) z nef
  grw [along_le_of_broad (g := θ • h + v) (K := 3) nef pw ⟨?_, ?_⟩ (Y.all.mul m (Y.all.one pv)) ((mul_one t).symm ▸ k.mono ?_)]
  · have := cost_twist_constant_pos d 3; have := cost_twist_constant_pos d 1
    gcongr
    grw [of_mul m (Y.all.one pv) rfl, thinAt, ← loss_le_thin (U := injective Y H) ⟨_, _, m, unit, rfl⟩ (of_mem ..), ← loss_tw nef ((one_smul ℝ h).symm ▸ dv), along,
      loss_eq_sum, loss_eq_sum, loss_eq_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by rw [lossAt_tw, add_assoc]; exact lossAt_mul (by simpa using of_mem (F := Y.all) v 1) ..
  · convert add_mem (add_mem dw.1 dv.2) (c (sub_nonneg.2 l)) using 1; module
  · convert add_mem (add_mem dw.2 dv.1) (c (add_nonneg zero_le_one p)) using 1; module
  · grw [← le_posPart]; exact le_of_eq (by push_cast; abel)

end FormsAsCovers.Summit.Transport
