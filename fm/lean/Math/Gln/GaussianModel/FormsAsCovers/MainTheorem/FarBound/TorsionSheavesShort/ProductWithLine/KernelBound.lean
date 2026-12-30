import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.DenominatorBound

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Finset
open Language.Thick (coh actNat rank_model)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {β : Fin (r + 1) → B} {a b : G} {y ρ : B}

theorem rank_le_of_charts [BigLength R] (cross : ∀ i j, 𝔸.x i ^ n * β j = 𝔸.x j ^ n * β i) (m : y ∈ 𝒜 (b - a)) (eq : ∀ i, β i * y = 𝔸.x i ^ n * ρ) (b' j) (X : 𝔸.Mod R) :
    rank ((coh j X).act a b' ρ) ≤ rank ((coh j X).act a b y) := by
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
  have same (a b x) : erank ((K.homology j).act a b x) = erank (HomologicalComplex.homologyMap (act a b x) j) :=
    (congrArg erank (NatTrans.app_homology (actNat 𝒜 R a b x) (K.sc j))).trans (by rw [imageLength_epi_comp, imageLength_comp_mono]; rfl)
  have fin : erank ((K.homology j).act a b y) ≠ ⊤ := ne_top_of_le_ne_top (Large.cohomologyLength_ne_top₂ X.2 a j)
    ((imageLength_le_src _).trans ((Large.cohomologyLength_congr₂ iso a j).trans ((Large.cohomologyLength_of_saturated₂ (𝔸.saturated_cech _ _) j).trans (objectLength_congr ((K.sc j).mapHomologyIso (GrMod.eval 𝒜 _ a))))).ge)
  rw [model, model]; exact ENNReal.toReal_mono fin (by rw [same, same, ← left, HomologicalComplex.homologyMap_comp]; exact imageLength_comp_le_left ..)

end

open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Filtration (of_mem of_mul)
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g v w : Deg H} {t : Y.Ring} {K θ : ℝ}

theorem rank_le_of_broad (pos : 0 ≤ w.1) (m : t ∈ Y.all.sec g) (k : Y.IsBroad ↑(g - w) t) (E : Y.Cx H) (a) :
    rank ((coh 0 E).act a (a + g) (Y.all.of g t)) ≤ rank ((coh 0 E).act a (a + w) (Y.all.of w 1)) := by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (g - w)).exists
  choose x mem e using fun i => Tests.Filtration.exists_of (SetLike.pow_mem_graded n ((Y.all.axes H).mem i))
  have b (i) : x i * t ∈ Y.all.sec ↑(n • (Y.all.axes H).h + (g - w)) := k.mem c le_rfl (mem i)
  have comm (i j) : x i * x j = x j * x i := by
    simpa only [← e, map_mul, Tests.Filtration.value_of (mem _)] using congrArg Y.all.value (((Y.all.axes H).central i ((Y.all.axes H).x j ^ n)).pow_left n).eq
  refine rank_le_of_charts (n := n) (β := fun i => Y.all.of (n • (Y.all.axes H).h + (g - w)) (x i * t)) (fun i j => ?_) (by simpa using of_mem (F := Y.all) w 1) (fun i => ?_) ..
  · rw [← e, ← e, ← of_mul (mem i) (b j) rfl, ← of_mul (mem j) (b i) rfl, ← mul_assoc, comm, mul_assoc]
  · rw [← e, ← of_mul (mem i) m rfl, ← of_mul (b i) (Y.all.one pos) (g'' := n • (Y.all.axes H).h + g) (by abel), mul_one]

end FormsAsCovers.Summit.Transport
