import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.TwistedDefects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DirectImage

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational FormsAsCovers.Language Transport Grand Grand.GradedComplexes FormsAsCovers.Rate.Fast CochainComplex
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh)
open Tests.Mods (Avoids)
open RamanujanBound.Descent (cone coneCongr)
open Tests.Filtration Grand.GradedComplexes

variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  {R : Type} [Ring R] [BigLength R]

theorem kills_direct (f : AxesMap 𝔸' 𝔸) {X : 𝔸.Mod R} {y : Form 𝒜'} (c) (k : Kills ⟨f.deg y.g, f.ring y.x, f.mem _ _ y.mem, c⟩ (𝟙 X.obj)) :
    Kills y (𝟙 (direct f X).obj) := by
  obtain ⟨⟨F, η, i⟩, K, m⟩ := And.intro (exists_direct R f) (exists_models X)
  have u := Strict.toTwist (x := ⟨_, Subring.mem_center_iff.2 fun z => (c z).symm⟩) (a := f.deg y.g) m.1.some
  have v := Strict.toTwist (x := y.cen) (a := y.g) (models_direct f m).1.some
  have zero {w : K ⟶ (twistComplex 𝒜 R (f.deg y.g)).obj K} (z : (𝔸.Q R).map w = 0) : (𝔸'.Q R).map ((f.restrictComplex₂ R).map w) = 0 :=
    have := i _ (m.tw (f.deg y.g)).2
    ((cancel_mono (η.app _)).1 ((η.naturality w).trans (.trans (congrArg (_ ≫ F.map ·) (z.trans (Functor.map_zero ..).symm)) (η.naturality 0).symm))).trans (Functor.map_zero ..)
  replace u := zero_comp.symm.trans ((((Category.id_comp _).symm.trans k).symm =≫ _).trans u)
  refine (Category.id_comp _).trans (zero_of_comp_mono _ (v.trans (.trans (congrArg _ ?_) comp_zero)))
  refine .trans ?_ ((zero (zero_of_epi_comp _ u.symm) =≫ (𝔸'.Q R).map ((NatIso.mapHomologicalComplex (resTwist R f y.g) _).hom.app K)).trans zero_comp)
  refine .trans (congrArg _ (HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun g => ?_)) (Functor.map_comp ..)
  exact ((K.X n).restrict_act (a := g) (b := g + y.g) _ _ f.mem (by simpa using y.mem)).trans
    (((K.X n).act_comp (a := f.deg g) (b := f.deg g + f.deg y.g) (by simpa using f.mem _ _ y.mem) _ 1).trans (congrArg _ (one_mul _))).symm

variable {P P' ι : Type} [Grand.Limit.Divisors P] [Grand.Limit.Divisors P'] [Fintype ι] [DecidableEq ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {Y : X'.Over} {H : (convex P').Convex}

structure Restricts (φ : X'.self.all.Map Y.wide H H) (F : (Y.wide.axes H).Mod R → (X'.self.all.axes H).Mod R) : Prop where
  ext {A Q C} : IsExt A Q C → IsExt (F A) (F Q) (F C)
  rows (j Q) : Nonempty (coh j (F Q) ≅ φ.res (coh j Q))
  kills {Q y} {z : Form (Y.wide.deg H)} : z.g = φ.deg y.g → z.x = φ.alg y.x → Kills z (𝟙 Q.obj) → Kills y (𝟙 (F Q).obj)

variable {φ : X'.self.all.Map Y.wide H H}

theorem Restricts.hl {F} (h : Restricts (R := R) φ F) (Q a j) : (F Q).obj.hl a j = Q.obj.hl (φ.deg a) j := by
  rw [Robustness.Ranks.cohomologyLength_eq, Robustness.Ranks.cohomologyLength_eq]; exact congrArg _ (len_congr ((GrMod.eval _ _ a).mapIso (h.rows j Q).some))

theorem restricts_direct (p : φ.IsProper) : Restricts (R := R) φ (direct p.axes) :=
  ⟨direct_ext _, coh_direct _, by rintro _ _ ⟨_, _, _, c⟩ (rfl : _ = φ.deg _) (rfl : _ = φ.alg _); exact kills_direct p.axes c⟩

set_option maxHeartbeats 800000 in
variable (R H) in
theorem Moving.exists_restricts {f : Product ι X X'} {Z} (M : Moving (Y := f.hom.under Y) f Z (f.powerOn Y .univ)) :
    ∃ F, Restricts (R := R) (H := H) ⟨.id _, M.ring, M.mem_all⟩ F := by
  let h := (convex P').polar H
  obtain ⟨Q, x, x', y', near, p, first, ex, second, plain⟩ := M.exists_charts (D := h.1) H.2
  obtain ⟨𝔸, deg, same, eq⟩ := exists_wideAxes (Y := Y) (h := h) .polar second
  let T (g : Deg H) := Y.wideSec g ⊓ (Subring.centralizer (M.ring '' Subring.center X'.self.Ring)).toAddSubgroup
  have : SetLike.GradedMonoid T := {
    one_mem := ⟨Y.wide.one le_rfl, Subring.one_mem _⟩
    mul_mem _ _ _ _ a b := ⟨Y.wide.mul a.1 b.1, Subring.mul_mem _ a.2 b.2⟩ }
  obtain ⟨α, a, val⟩ : ∃ α : X'.self.all.Alg H →+* Rees T, (∀ g, ∀ z ∈ X'.self.all.deg H g, α z ∈ Rees.deg T g) ∧ ∀ z, Rees.val T (α z) = M.ring (X'.self.all.value z) :=
    have m g z (k : z ∈ X'.self.all.deg H g) : M.ring.comp X'.self.all.value z ∈ T (AddMonoidHom.id (Deg H) g) :=
      ⟨M.mem_all (value_mem k), Set.forall_mem_image.2 fun _ c => Commute.map (Subring.mem_center_iff.1 c _).symm M.ring⟩
    ⟨_, Rees.lift_mem T _ _ _ m, Rees.val_lift T _ _ _ m⟩
  obtain ⟨β, b, value⟩ : ∃ β : Rees T →+* Y.wide.Alg H, (∀ g, ∀ z ∈ Rees.deg T g, β z ∈ Y.wide.deg H g) ∧ ∀ z, Y.wide.value (β z) = Rees.val T z :=
    have m g z (k : z ∈ Rees.deg T g) : Rees.val T z ∈ Y.wide.part H (AddMonoidHom.id _ g) := (Rees.val_mem k).1
    ⟨(Ideal.Quotient.mk _).comp (Rees.lift _ _ _ _ m), fun g z k => ⟨_, Rees.lift_mem _ _ _ _ m g z k, rfl⟩, Rees.val_lift _ _ _ _ m⟩
  replace value {g z} (m : z ∈ Rees.deg T g) : β z = Y.wide.of g (Rees.val T z) := value z ▸ (of_value (b g z m)).symm
  have central (y : Form (X'.self.all.deg H)) := commute_rees (a _ _ y.mem) fun _ _ m => m.2 _ ⟨_, Transport.Frame.value_central y.central, (val _).symm⟩
  have cen j z := Subring.mem_center_iff.1 ((Y.isProper_flat H).central (y' j)) z
  let y j := Rees.of T h (Y.flat.fn (y' j)) ⟨Summit.Model.Over.fn_mem_wideSec (Summit.Model.Over.mem_of_isChart second j), fun _ _ => cen ..⟩
  have comm j : ∀ z, Commute (y j) z := Rees.central (Rees.of_mem ..) fun _ => by rw [Rees.val_of]; exact (cen ..).symm
  have none j : ∃ n : ℕ, y j ^ n ∈ Ideal.span (.range fun i => α ((X'.self.all.axes H).x i)) := by
    have pow n (k : ℕ) : (y' j).1 n ^ (k + 1) ∈ M.sums (Q n) (k + 1) := by
      induction k with | zero => simpa using plain j n | succ k ih => rw [pow_succ]; exact M.mul_mem_sums ih (plain j n)
    choose c m e using fun n => M.exists_sum (p n) (pow n d')
    have mem i : Y.flat.fn (c · i) ∈ T (d' • h) := ⟨natCast_zsmul h d' ▸ M.sums_mem near (m · i), Set.forall_mem_image.2 fun z o => Commute.map (.pi fun n =>
      M.commute_sums (Subring.mem_center_iff.2 fun s => congrFun (Subring.mem_center_iff.1 o fun _ => s) n) (m n i)) Y.flat.fn⟩
    let 𝔹 := axesOf (Y := X'.self) (g := h) .polar x'
    refine Summit.Model.pow_mem_trans (fun i => central (𝔹.form i)) (comm j) ⟨d' + 1, Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => .of T _ _ (mem i),
      Rees.ext (sum_mem fun i _ => SetLike.mul_mem_graded (Rees.of_mem ..) (a _ _ (𝔹.mem i))) (succ_nsmul h d' ▸ SetLike.pow_mem_graded _ (Rees.of_mem ..)) ?_⟩⟩ fun i => ?_
    · have k i : X'.self.all.value (𝔹.form i).x = _ := (value_of (g := h) (Summit.Model.Over.mem_of_isChart first i)).trans (ex i)
      simp only [map_sum, map_mul, map_pow, val, k, y, Rees.val_of]
      exact .trans (.trans (Finset.sum_congr rfl fun _ _ => (map_mul Y.flat.fn ..).symm) (map_sum ..).symm)
        ((congrArg _ (funext fun n => (Finset.sum_apply ..).trans (e n))).trans (map_pow Y.flat.fn (y' j).1 _))
    · refine ((X'.self.all.rich H).irrelevant 1 one_pos (𝔹.x i) (by rw [one_smul]; exact 𝔹.mem i)).imp fun n m => ?_
      simpa only [map_pow, Ideal.map_span, ← Set.range_comp] using! Ideal.mem_map_of_mem α m
  let 𝔹 : Axes (Rees.deg T) d' := ⟨h, y, fun _ => Rees.of_mem .., comm, fun g j => Summit.Model.pow_mem_trans (fun i => central ((X'.self.all.axes H).form i)) (comm j) (none j)
    fun i => ((X'.self.all.axes H).strong g i).imp fun n m => by
      replace m := Ideal.mem_map_of_mem α m
      rw [map_pow, Ideal.map_span] at m
      refine Ideal.span_mono ?_ m
      rintro _ ⟨z, m, rfl⟩; exact Set.mem_iUnion.2 ((Set.mem_iUnion.1 m).imp fun _ => a _ z)⟩
  let u : AxesMap (X'.self.all.axes H) 𝔹 := ⟨.id _, α, a, fun i => central ((X'.self.all.axes H).form i), none⟩
  have back j : β (𝔹.x j) = 𝔸.x j := by rw [value (𝔹.mem j), eq]; exact congrArg _ (Rees.val_of ..)
  let v : AxesMap 𝔹 (Y.wide.axes H) := ⟨.id _, β, b, fun j => back j ▸ 𝔸.central j, funext back ▸ same.1⟩
  have both {g z} (m : z ∈ X'.self.all.deg H g) : β (α z) = Map.alg (F := X'.self.all) (F' := Y.wide) (H := H) ⟨.id _, M.ring, M.mem_all⟩ z := by
    obtain ⟨s, n, rfl⟩ := exists_of m
    rw [value (a _ _ m), val, value_of n, Map.alg_of _ n]; rfl
  refine ⟨fun Q => direct u (direct v Q), fun t => direct_ext u (direct_ext v t), fun j Q => ⟨(coh_direct u j _).some ≪≫
    (GrMod.restrictF _ _ _ u.mem).mapIso (coh_direct v j Q).some ≪≫ Hom.isoMk' (fun _ => .refl _) fun c e z m => ?_⟩, ?_⟩
  · exact (Category.comp_id _).trans (((GrMod.restrict_act _ _ u.mem _ m).trans ((coh j Q).restrict_act (a := c) (b := e) _ _ v.mem (a _ _ m))).trans
      (((congrArg _ (both m)).trans ((coh j Q).restrict_act _ _ (Map.alg_mem ⟨.id _, M.ring, M.mem_all⟩) m).symm).trans (Category.id_comp _).symm))
  · rintro Q y ⟨g, z, _, c⟩ (rfl : g = y.g) e k
    obtain rfl : z = β (α y.x) := e.trans (both y.mem).symm
    exact kills_direct u (central y) (kills_direct v c k)

end FormsAsCovers.Summit.Far.Line
