import Gln.GaussianModel.AllRanks.Complexes.DerivedRestriction
import Gln.GaussianModel.AllRanks.Complexes.Devissage
import Gln.GaussianModel.Ramanujan.Descent.LargeModules

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing RamanujanBound.Descent Function Real Filter
open Polynomial (aeval)
open scoped ENNReal ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r : ℕ} (𝔸 : Axes 𝒜 r) {𝔸' : Axes 𝒜' r} {R : Type} [Ring R]

def rayFilt (n : ℤ) : AddSubgroup B where
  carrier := {x | x ∈ 𝒜 (n • 𝔸.h) ∧ (n < 0 → x = 0)}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  neg_mem' := by simp

instance : SetLike.GradedMonoid (rayFilt 𝔸) where
  one_mem := ⟨by simpa using SetLike.one_mem_graded 𝒜, by simp⟩
  mul_mem i j _ _ a b := ⟨add_smul i j 𝔸.h ▸ SetLike.mul_mem_graded a.1 b.1, fun l => (show i < 0 ∨ j < 0 by omega).elim
    (fun l => by simp [a.2 l]) fun l => by simp [b.2 l]⟩

abbrev rayDeg := Rees.deg (rayFilt 𝔸)

def rayCoords : Coords (rayDeg 𝔸) r :=
  ⟨fun i => .of _ 1 (𝔸.x i) ⟨by simpa using 𝔸.mem i, by simp⟩, fun _ => Rees.of_mem .., fun i => Rees.central (Rees.of_mem ..) fun y =>
    (congrArg (Commute · y) (Rees.val_of ..)).mpr (𝔸.central i y)⟩

abbrev rayHom : Hom (rayCoords 𝔸).axes 𝔸 := ⟨zmultiplesHom G 𝔸.h, Rees.val _, fun _ _ h => (Rees.val_mem h).1, one_zsmul _, fun _ => Rees.val_of ..⟩

theorem ray_onto {n : ℤ} (l : 0 ≤ n) (y) (h : y ∈ 𝒜 (n • 𝔸.h)) : ∃ x ∈ rayDeg 𝔸 n, Rees.val _ x = y :=
  ⟨.of _ n y ⟨h, fun _ => by omega⟩, Rees.of_mem .., Rees.val_of ..⟩

abbrev coneHom : Hom (rayCoords 𝔸).cone.axes 𝔸 :=
  ⟨zmultiplesHom G 𝔸.h, (Rees.val _).comp (leading _), fun _ _ h => (rayHom 𝔸).mem _ _ ((rayCoords 𝔸).top.mem _ _ h), one_zsmul _,
    fun i => (congrArg _ ((rayCoords 𝔸).top.ring_x i)).trans ((rayHom 𝔸).ring_x i)⟩

theorem ray_stable (k) (x) (h : x ∈ rayDeg 𝔸 k) (e) (l : e ∈ Set.Ici (0 : ℤ)) : x = 0 ∨ k + e ∈ Set.Ici (0 : ℤ) :=
  (lt_or_ge k 0).imp (fun l => Rees.ext h (zero_mem _) (((Rees.val_mem h).2 l).trans (map_zero _).symm)) (add_nonneg · l)

variable (R) in
abbrev coneF := (rayHom 𝔸).res R ⋙ windowF R (ray_stable 𝔸)

variable {𝔸}

theorem cone_zero (z : 𝔸.x 0 = 0) : (rayCoords 𝔸).cone.x 0 = horizon _ := by
  simp [Rees.ext ((rayCoords 𝔸).mem 0) (zero_mem _) (((rayHom 𝔸).ring_x 0).trans (by simp [z]))]

def selfMap (φ : Hom 𝔸' 𝔸) : selfMod 𝒜' ⟶ (φ.res ℤ).obj (selfMod 𝒜) :=
  GrMod.homMk (fun a => ModuleCat.ofHom <| AddMonoidHom.toIntLinearMap <|
    .mk' (fun x : 𝒜' a => (⟨_, φ.mem a _ x.2⟩ : 𝒜 _)) fun _ _ => Subtype.ext (map_add φ.ring ..)) fun a b x h => by
    rw [GrMod.restrict_act _ _ φ.mem _ h, GrMod.mk'_act h, GrMod.mk'_act (map_sub φ.deg b a ▸ φ.mem _ _ h)]
    ext; exact map_mul φ.ring ..

theorem isTop_self {𝒜 : ℤ → S} [GradedRing 𝒜] {N} (p : selfMod (coneDeg 𝒜) ⟶ N) (zero : ∀ {b} m, p.app b m = 0 ↔ leading 𝒜 m.1 = 0)
    (onto : ∀ {a : ℤ}, 0 ≤ a → Surjective (p.app a)) : IsTop (horizon 𝒜) p := by
  have act {a b : ℤ} (e : a + 1 = b) m : Rees.val _ ((selfMod (coneDeg 𝒜)).act a b (horizon _) m).1 = Rees.val _ m.1 := by
    rw [selfMod_act (horizon_mem e), map_mul, val_horizon, one_mul]
  refine ⟨fun e x y k => Subtype.ext (Rees.ext x.2 y.2 (by rw [← act e, k, act e])), fun {a b} e m => (zero m).trans ⟨fun z => ?_, ?_⟩, onto⟩
  · have : Rees.val _ m.1 - leading _ m.1 ∈ below 𝒜 a := by
      refine cone_induction m.2 ?_ fun _ _ a b => by rw [map_add, map_add, add_sub_add_comm]; exact add_mem a b
      rintro (_ | j) k _ y h
      · simp
      · simpa using mem_below h (show k ≤ a by omega)
    rw [z, sub_zero] at this
    exact ⟨⟨_, Rees.of_mem _ _ this⟩, Subtype.ext (Rees.ext (Subtype.prop _) m.2 ((act e _).trans (Rees.val_of ..)))⟩
  · rintro ⟨m, rfl⟩; rw [selfMod_act (horizon_mem e), map_mul, leading_horizon, zero_mul]

theorem Coords.fineAxes {𝒜' : ℤ → S'} [GradedRing 𝒜'] {c : Coords 𝒜' r} [FineAxes 𝔸] (φ : Hom c.axes 𝔸) (t : IsTop (c.x 0) (selfMap φ)) : FineAxes c.axes := by
  refine ⟨FineAxes.ne_zero 𝔸, fun g => ⟨g.natAbs, fun i => ⟨(g + g.natAbs).toNat, Ideal.subset_span ⟨(c.axes.form i).pow_mem _
    (by simp only [nsmul_one]; omega), fun y => (c.central i y).pow_left _⟩⟩⟩, (eventually_forall_ge_atTop.2 (FineAxes.regular (𝔸 := 𝔸))).mono fun n h => ?_⟩
  have g (b : ℤ) (l : b ≥ n • 1) : c.axes.Good ((φ.res ℤ).obj (selfMod 𝒜)) b := by
    rw [nsmul_one] at l
    lift b to ℕ using by omega
    exact (Hom.good_res_iff _).2 (by rw [← nsmul_one b, map_nsmul, show φ.deg 1 = _ from φ.deg_h]; exact h b (by omega))
  exact (t.good fun b l => have := (good_iff.1 (g b l)).1; inferInstance).2 (by simp) g

theorem fineAxes_cone [FineAxes 𝔸] (z : 𝔸.x 0 = 0) : FineAxes (rayCoords 𝔸).cone.axes := by
  refine Coords.fineAxes (coneHom 𝔸) ?_
  rw [cone_zero z]
  refine isTop_self _ (fun m => ⟨fun h => Rees.ext ((rayCoords 𝔸).top.mem _ _ m.2) (zero_mem _) ((congrArg Subtype.val h).trans (map_zero _).symm),
    fun h => Subtype.ext ((congrArg (Rees.val _) h).trans (map_zero _))⟩) fun l y => ?_
  obtain ⟨x, m, e⟩ := ray_onto 𝔸 l _ y.2
  exact ⟨⟨_, inCone_mem _ _ m⟩, Subtype.ext ((congrArg (Rees.val _) (leading_inCone x)).trans e)⟩

variable {K : Type} [Field K] [Algebra K R] {ι : Type} (p : Polynomial K) (x y : ι → Subring.center B) (g : G)

def SepMod (N : GrMod 𝒜 (ModuleCat.{0} R)) : Prop := ∃ τ : End N, aeval τ p = 0 ∧ ∀ k a b, a + g = b → τ.app a ≫ N.act a b (x k) = N.act a b (y k)

def Sep [BigLength R] (X : 𝔸.Large R) : Prop := ∃ τ : End X, aeval τ p = 0 ∧ ∀ k, τ ≫ X.times (x k) g = X.times (y k) g

variable {p x y g} {N : GrMod 𝒜 (ModuleCat.{0} R)}

theorem SepMod.cone {e : ℕ} (h : SepMod p x y (e • 𝔸.h) N) (mx : ∀ k, (x k).1 ∈ 𝒜 (e • 𝔸.h)) (my : ∀ k, (y k).1 ∈ 𝒜 (e • 𝔸.h)) :
    ∃ x' y', SepMod p x' y' (e : ℤ) ((coneF 𝔸 R).obj N) ∧
      ∀ k, ((x' k).1 ∈ coneDeg _ e ∧ (coneHom 𝔸).ring (x' k) = x k) ∧ (y' k).1 ∈ coneDeg _ e ∧ (coneHom 𝔸).ring (y' k) = y k := by
  have ex (x : Subring.center B) (m : x.1 ∈ 𝒜 (e • 𝔸.h)) : ∃ x' : Subring.center _, (x'.1 ∈ coneDeg (rayDeg 𝔸) e ∧ (coneHom 𝔸).ring x' = x) ∧
      ∀ (a : ℤ) m, Rees.val _ x'.1 • Tot.of (((rayHom 𝔸).res R).obj N) a m = Tot.of _ (e + a) (N.act (a • 𝔸.h) ((e + a) • 𝔸.h) x m) := by
    obtain ⟨u, m, v⟩ := ray_onto 𝔸 e.cast_nonneg x (by simpa)
    refine ⟨⟨inCone _ u, Subring.mem_center_iff.2 fun z => (Rees.central (inCone_mem _ _ m) ?_ z).symm⟩, ⟨inCone_mem _ _ m, by simpa⟩, fun a n => ?_⟩
    · rw [val_inCone]; exact Rees.central m fun z => v ▸ (Subring.mem_center_iff.1 x.2 z).symm
    · rw [val_inCone, Tot.smul_of _ m rfl, GrMod.restrict_act _ _ (rayHom 𝔸).mem _ (by simpa), ← v]; rfl
  choose x' a b using fun k => ex _ (mx k)
  choose y' c d using fun k => ex _ (my k)
  obtain ⟨τ, z, h⟩ := h
  have : (coneF 𝔸 R).Linear K := ⟨fun f c => GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
    LinearMap.congr_fun (Tot.hom_ext (f := Tot.map (((rayHom 𝔸).res R).map (c • f))) (g := (c • ModuleCat.ofHom (Tot.map (((rayHom 𝔸).res R).map f))).hom)
      fun a m => (Tot.map_of ..).trans (((Tot.of ..).map_smul (algebraMap K R c) _).trans (congrArg _ (Tot.map_of (((rayHom 𝔸).res R).map f) m).symm))) m.1⟩
  refine ⟨x', y', ⟨(coneF 𝔸 R).map τ, by rw [map_aeval, z]; exact Functor.map_zero .., fun k i j w => ?_⟩, fun k => ⟨a k, c k⟩⟩
  replace w := eq_sub_of_add_eq' w
  refine ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <| 
    (windowF_act (ray_stable 𝔸) (w ▸ (a k).1) _).trans (.trans ?_ (windowF_act (ray_stable 𝔸) (w ▸ (c k).1) m).symm)
  change _ • Tot.map (((rayHom 𝔸).res R).map τ) m.1 = _
  refine Tot.induction (fun i m => ?_) (fun _ _ a b => by simp only [map_add, smul_add, a, b]) m.1
  rw [Tot.map_of, b, d, ← h k _ _ (by module)]; rfl

variable [BigLength R] {X : 𝔸.Large R}

theorem SepMod.of (h : SepMod p x y g N) : Sep p x y g ((𝔸.of R).obj N) := by
  obtain ⟨τ, z, h⟩ := h
  have : (HomologicalComplex.single (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) 0).Linear K := inferInstanceAs ((CochainComplex.singleFunctor _ 0).Linear K)
  refine ⟨(𝔸.of R).map τ, by rw [map_aeval, z]; exact Functor.map_zero .., fun k => (cancel_mono ((𝔸.twistOf R g).app N).hom).1 ?_⟩
  exact (Category.assoc ..).trans ((_ ≫= 𝔸.toTwist_of R _ N).trans (((𝔸.of R).map_comp ..).symm.trans
    (((𝔸.of R).congr_map (GrMod.hom_ext fun a => h k a _ rfl)).trans (𝔸.toTwist_of R _ N).symm)))

theorem Sep.cut (h : Sep p x y g X) {σ : Stability (𝔸.Mod R)} {A : 𝔸.Mod R} {j : A.obj ⟶ X} {θ} (b : σ.below θ A) (u : σ.Upper θ (cone j))
    (t : σ.Raises σ.toSlicing (FinPart.map (𝔸.twist R (-g))).obj π) : Sep p x y g A.obj := by
  obtain ⟨τ, z, h⟩ := h
  obtain ⟨v, e⟩ := upper_lift u b (j ≫ τ)
  refine ⟨v.hom, congrArg InducedCategory.Hom.hom (upper_ext (u := ⟨_⟩) (v := 0) u b ((aeval_comm e.symm p).symm.trans ?_)), fun k => ?_⟩
  · rw [z]; exact comp_zero.trans zero_comp.symm
  refine ((tri_cone j).map (𝔸.twist R g)).cancel_left ((upper_twist t (neg_add_cancel g) u).shift (θ := θ) (-1) (by angles) A b) ?_
  rw [Category.assoc, ← Large.comp_times j, ← Large.comp_times j, reassoc_of% e, h]

theorem Sep.adjoint {φ : Hom 𝔸' 𝔸} {F} (adj : F ⊣ φ.push R) {x' y' g'} {X : 𝔸'.Large R} (h : Sep p x' y' g' X) (d : φ.deg g' = g)
    (m : ∀ k, ((x' k).1 ∈ 𝒜' g' ∧ φ.ring (x' k) = x k) ∧ (y' k).1 ∈ 𝒜' g' ∧ φ.ring (y' k) = y k) : Sep p x y g (F.obj X) := by
  obtain ⟨τ, z, h⟩ := h
  obtain ⟨η, bij⟩ : ∃ η : X ⟶ (φ.push R).obj (F.obj X), ∀ Y, Bijective fun f : _ ⟶ Y => η ≫ (φ.push R).map f :=
    ⟨adj.unit.app X, fun Y => (adj.homEquiv X Y).bijective⟩
  obtain ⟨v, e : _ ≫ _ = _⟩ := (bij _).2 (τ ≫ η)
  refine ⟨v, (bij _).1 ?_, fun k => (bij _).1 ?_⟩ <;> dsimp only
  · rw [← map_aeval, aeval_comm e, z]; exact zero_comp.trans (comp_zero.symm.trans (η ≫= (Functor.map_zero ..).symm))
  obtain ⟨i, w⟩ : ∃ i : _ ≅ _, ∀ {x : Subring.center _} {y : Subring.center B}, x.1 ∈ 𝒜' g' ∧ φ.ring x = y →
    (φ.push R).map ((F.obj X).times y g) ≫ i.hom = Large.times _ x g' := ⟨(φ.pushTwist R g' g d).app _, fun h => φ.push_toTwist R d h.1 h.2 _⟩
  rw [← cancel_mono i.hom, Functor.map_comp, reassoc_of% e]
  simp only [Category.assoc, w (m k).1, w (m k).2, Large.comp_times η, reassoc_of% h]

variable (𝔸) in
theorem exists_restrict : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R], ∃ Φ, Nonempty (Φ ⊣ (coneHom 𝔸).push R) ∧ (∀ X, esize (Φ.obj X) ≤ C * esize X) ∧
    ∀ N, Nonempty (Φ.obj (((rayCoords 𝔸).cone.axes.of R).obj ((coneF 𝔸 R).obj N)) ≅ (𝔸.of R).obj N) := by
  obtain ⟨C, h⟩ := (rayCoords 𝔸).cone.axes.exists_esize_twist_le (-1)
  refine ⟨C + 1, fun R _ _ => ?_⟩
  obtain ⟨Ψ, ⟨adj⟩, t, e⟩ := exists_reduce R (rayCoords 𝔸)
  have := SameSheaf.isEquivalence (φ := rayHom 𝔸) ⟨fun _ _ m z => Rees.ext m (zero_mem _) (z.trans (map_zero _).symm),
    fun g => ⟨g.natAbs, ray_onto 𝔸 (by rw [nsmul_one]; omega)⟩⟩ (R := R)
  let q := ((rayHom 𝔸).push R).asEquivalence
  refine ⟨Ψ ⋙ q.inverse, ⟨(adj.comp q.symm.toAdjunction).ofNatIsoRight ((rayHom 𝔸).pushComp R _ _ (fun _ => rfl) fun _ => rfl)⟩, fun X => ?_, fun N => ?_⟩
  · refine ((Hom.esize_push R (rayHom 𝔸) _).symm.trans (esize_iso (q.counitIso.app (Ψ.obj X)))).trans_le ((Hom.esize_push R (rayCoords 𝔸).top _).ge.trans ((t X).esize_right_le_add.trans ?_))
    grw [h]; simp [add_mul]
  · obtain ⟨p, t⟩ := exists_isTop (((rayHom 𝔸).res R).obj N) (ray_stable 𝔸) (rayCoords 𝔸)
    exact ⟨q.inverse.mapIso ((e _ _ p (t fun _ => id)).some ≪≫ (((rayHom 𝔸).pushOf R).app N).symm) ≪≫ (q.unitIso.app _).symm⟩

variable (𝔸 N) in
def NoSocle : Prop := ∀ (d : ℕ) u, (∀ i, N.act (d • 𝔸.h) ((d + 1) • 𝔸.h) (𝔸.x i) u = 0) → u = 0

theorem NoSocle.cone (h : NoSocle 𝔸 N) (z : 𝔸.x 0 = 0) {a : ℤ} (l : 0 ≤ a) : IsIso (((rayCoords 𝔸).cone.axes.toH₀ R a).app ((coneF 𝔸 R).obj N)) ∧
    ((∀ d : ℕ, 𝔸.Good N (d • 𝔸.h)) → (rayCoords 𝔸).cone.axes.Good ((coneF 𝔸 R).obj N) a) := by
  obtain ⟨p, top⟩ := exists_isTop (((rayHom 𝔸).res R).obj N) (ray_stable 𝔸) (rayCoords 𝔸)
  rw [← cone_zero z] at top
  refine ((top fun _ => id).good fun b _ => ?_).imp_right fun k g => k l fun b _ => (Hom.good_res_iff _).2 ((Hom.good_res_iff _).2 ?_)
  · refine ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff ((rayCoords 𝔸).top.toH₀ResIso b _)).2 ((rayCoords 𝔸).mono_toH₀ (a := b) fun d _ => ?_)
    lift d to ℕ using by omega
    have := h d
    rw [← natCast_zsmul, ← natCast_zsmul] at this
    refine fun u h => this u fun i => ?_
    rw [← (rayHom 𝔸).ring_x]
    exact congr($(N.restrict_act _ _ (rayHom 𝔸).mem (a := d) (b := d + 1) (by simpa using (rayCoords 𝔸).mem i)) u).symm.trans (h i)
  · lift b to ℕ using by omega
    simpa using g b

variable (𝔸 R) in
abbrev onCone := coneF 𝔸 R ⋙ (rayCoords 𝔸).cone.axes.of R

theorem NoSocle.hl (h : NoSocle 𝔸 N) (z : 𝔸.x 0 = 0) {a : ℤ} (l : 0 ≤ a) : ((onCone 𝔸 R).obj N).hl a 0 = moduleLength R (window (((rayHom 𝔸).res R).obj N) (.Ici 0) a) :=
  @Large.cohomologyLength_of_zero_eq_elen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a (h.cone z l).1

theorem NoSocle.tame (h : NoSocle 𝔸 N) (z : 𝔸.x 0 = 0) (fin : ∀ a, elen (N.obj a) ≠ ⊤) {s : Scale r} (b : s.b₀ = 0) : Descent.Tame s ((onCone 𝔸 R).obj N) := by
  refine ⟨Finset.sum_eq_zero fun a _ => ENNReal.tsum_eq_zero.2 fun j => Large.cohomologyLength_of_obj_eq_zero _ _ (.inl j.2), ENNReal.sum_ne_top.2 fun a m => ?_⟩
  rw [tsum_singleton, h.hl z (by simp_all)]
  exact window_ne_top (fun _ => fin _) _

theorem hrank_of_isIso {M : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) (_ : IsIso ((𝔸.toH₀ R g).app M)) (_ : IsIso ((𝔸.toH₀ R g).app N)) :
    Large.hrank ((𝔸.of R).map f) g 0 = erank (f.app g) := Large.hrank_of_map_eq_imageLength f g

theorem NoSocle.near {M : GrMod 𝒜 (ModuleCat.{0} R)} (h : NoSocle 𝔸 M) (k : NoSocle 𝔸 N) (z : 𝔸.x 0 = 0) (f : M ⟶ N) {b : ℕ} {η : ℝ}
    (near : ∀ d ≤ b, elen (M.obj (d • 𝔸.h)) + elen (N.obj (d • 𝔸.h)) ≤ 2 * erank (f.app (d • 𝔸.h)) + .ofReal (η / (b + 1 : ℕ))) {a : ℤ} (l : 0 ≤ a) (u : a ≤ b) :
    ((onCone 𝔸 R).obj M).hl a 0 + ((onCone 𝔸 R).obj N).hl a 0 ≤ 2 * Large.hrank ((onCone 𝔸 R).map f) a 0 + .ofReal η := by
  rw [h.hl z l, k.hl z l]
  refine (near_window (((rayHom 𝔸).res R).map f) (a.toNat + 1) (fun d _ => natCast_zsmul 𝔸.h d ▸ near d (by omega)) (by omega)).trans
    (add_le_add (mul_le_mul' le_rfl (le_trans ?_ (hrank_of_isIso ((coneF 𝔸 R).map f) (h.cone z l).1 (k.cone z l).1).ge)) ?_)
  · exact (moduleLength_mono (by rintro _ ⟨m, h, rfl⟩; exact ⟨_, ⟨⟨m, h⟩, rfl⟩, rfl⟩)).trans
      (moduleLength_map_le (window (((rayHom 𝔸).res R).obj N) (.Ici 0) a).subtype (((coneF 𝔸 R).map f).app a).hom.range)
  · grw [show a.toNat ≤ b by omega, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]

theorem isIso_cutoff [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} (st : Standard s σ) (b : s.b₀ = 0) (c : Cutoff s σ ((𝔸.of R).obj N))
    (h : ∀ a : ℤ, 0 ≤ a → 𝔸.Good N (a • 𝔸.h) ∧ elen (N.obj (a • 𝔸.h)) ≠ ⊤) : IsIso c.j := by
  let A : 𝔸.Mod R := ⟨_, fin_of_good (g := 0) fun d => by rw [zero_add, ← natCast_zsmul]; exact h d d.cast_nonneg⟩
  have b : σ.below s.ε A := σ.mass_hi_eq_zero.1 <| le_antisymm ((st.mass_hi_le A).trans <| by
    rw [show A.obj.hsum s _ = 0 from Finset.sum_eq_zero fun a m => ENNReal.tsum_eq_zero.2 fun j =>
      (Large.cohomologyLength_of_good₂ (h a (b ▸ (Finset.mem_Icc.1 m).1)).1 _).trans (ite_eq_right j.2.ne')]; simp) (σ.mass_nonneg _)
  let j : c.A ⟶ A := ObjectProperty.homMk c.j
  exact (ObjectProperty.isIso_hom_iff j).2 <| (tri_cone j).isIso_left.2 <|
    ((ext_cone j).below₃ (θ := c.t) c.below (b.mono (by linarith [c.mem.1, s.le]))).isZero (Slicing.upper_obj.1 (c.upper.of_iso (coneObj j)))

theorem exists_cuts [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} (st : Standard s σ) {n} (Y : Cube n ⥤ 𝔸.Large R) (tame : ∀ v, Descent.Tame s (Y.obj v))
    {η : Fin n → ℝ} (pos : ∀ i, 0 < η i)
    (near : ∀ i u v (f : u ⟶ v), Cube.Step i u v → Near s (Y.map f) (η i / (s.C * (30 * Nat.card (Steps n) + 1) * (16 * s.C ^ 5)))) :
    ∃ X : Cube n ⥤ 𝔸.Mod R, (∀ v, ∃ c : Cutoff s σ (Y.obj v), c.A = X.obj v) ∧ ∀ i u v (f : u ⟶ v), Cube.Step i u v → ‖cone (X.map f)‖ ≤ η i := by
  have low v := ((tame v).nonempty_low st).some
  have C := zero_lt_one.trans_le s.one_le_C
  obtain ⟨t, mem, tight⟩ := exists_tight (σ := σ) (lowDiagram Y low) (fun i => div_pos (pos i) C) fun i u v f k =>
    (Low.mass_lo_le st (low u) (low v) (by have := pos i; positivity) (near i u v f k)).trans_eq (by field_simp)
  exact ⟨lowDiagram Y low ⋙ σ.loFunctor t, fun v => ⟨(low v).cutoff st mem, rfl⟩, fun i u v f k => (st.norm_le _).trans ((le_div_iff₀' C).1 (tight i u v f k))⟩

theorem exists_round [FineAxes 𝔸] (z : 𝔸.x 0 = 0) (n m : ℕ) : ∃ b : ℕ, ∃ c > 0, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R]
    (N : Cube n ⥤ GrMod 𝒜 (ModuleCat.{0} R)) (η : Fin n → ℝ), (∀ i, 0 < η i) → (∀ v a, elen ((N.obj v).obj a) ≠ ⊤) →
    (∀ v, NoSocle 𝔸 (N.obj v)) → (∀ d : ℕ, 𝔸.Good (N.obj .corner) (d • 𝔸.h)) →
    (∀ i u v (f : u ⟶ v), Cube.Step i u v → ∀ d ≤ b,
      elen ((N.obj u).obj (d • 𝔸.h)) + elen ((N.obj v).obj (d • 𝔸.h)) ≤ 2 * erank ((N.map f).app (d • 𝔸.h)) + .ofReal (η i / c)) →
    ∃ X : Cube n ⥤ 𝔸.Mod R, Nonempty ((X.obj .corner).obj ≅ (𝔸.of R).obj (N.obj .corner)) ∧ (∀ i u v (f : u ⟶ v), Cube.Step i u v → ‖cone (X.map f)‖ ≤ η i) ∧
      ∀ {K ι : Type} [Field K] [Algebra K R] (p : Polynomial K) (x y : ι → Subring.center B) v, ∀ e ≤ m, (∀ k, (x k).1 ∈ 𝒜 (e • 𝔸.h)) →
        (∀ k, (y k).1 ∈ 𝒜 (e • 𝔸.h)) → SepMod p x y (e • 𝔸.h) (N.obj v) → Sep p x y (e • 𝔸.h) (X.obj v).obj := by
  have := fineAxes_cone z
  have : NeZero r := ⟨FineAxes.ne_zero 𝔸⟩
  obtain ⟨v, ex⟩ := eventually_standard (rayCoords 𝔸).cone.axes (.Icc (-m : ℤ) 0)
  obtain ⟨s, l, b₀⟩ : ∃ s : Scale r, v ≤ s.v ∧ s.b₀ = 0 := ⟨⟨1 / 10, by simp, le_rfl, 0, v⟩, le_rfl, rfl⟩
  obtain ⟨C, res⟩ := exists_restrict 𝔸
  have := s.one_le_C; have := s.le; have := two_le_pi
  refine ⟨s.b₁.toNat, (C + 1) * (s.C * (30 * Nat.card (Steps n) + 1) * (16 * s.C ^ 5)) * (s.b₁.toNat + 1 : ℕ), by positivity,
    fun R _ _ _ N η pos fin mono good near => ?_⟩
  obtain ⟨σ, st, turns⟩ := ex s l R
  obtain ⟨Φ, ⟨adj⟩, size, iso⟩ := res R
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have : KeepsFin Φ := ⟨fun h => (size _).trans_lt (ENNReal.mul_lt_top (by simp) h)⟩
  obtain ⟨X, cut, tight⟩ := exists_cuts st (N ⋙ onCone 𝔸 R) (fun v => (mono v).tame z (fin v) b₀) (fun i => div_pos (pos i) C.cast_add_one_pos)
    fun i u v f k a ⟨p, q⟩ => (mono u).near (mono v) z (N.map f) (b := s.b₁.toNat) (by rw [div_div (η i), div_div]; exact near i u v f k)
      (show 0 ≤ a * 1 by omega) (show a * 1 ≤ _ by omega)
  refine ⟨X ⋙ FinPart.map Φ, ?_, fun i u v f k => ?_, fun p x y v e l mx my h => ?_⟩
  · obtain ⟨c, w⟩ := cut .corner
    have := isIso_cutoff (N := (coneF 𝔸 R).obj (N.obj .corner)) st b₀ c fun a l =>
      ⟨((mono _).cone z (show 0 ≤ a * 1 by omega)).2 good, window_ne_top (fun _ => fin _ _) _⟩
    exact ⟨Φ.mapIso (eqToIso congr(($w).obj).symm ≪≫ @asIso _ _ _ _ _ this) ≪≫ (iso _).some⟩
  · have le X : ‖(FinPart.map Φ).obj X‖ ≤ (C + 1) * ‖X‖ :=
      (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) X.property.ne) (size X.obj)).trans (by simp [FinPart.norm_def, add_mul])
    exact (FinPart.isNorm.iso (coneMap (FinPart.map Φ) _)).trans_le ((le _).trans ((le_div_iff₀' C.cast_add_one_pos).1 (tight i u v f k)))
  · obtain ⟨x', y', h, k⟩ := h.cone mx my
    obtain ⟨c, w⟩ := cut v
    exact (w ▸ (SepMod.of h).cut c.below c.upper ((turns _ (by simpa)).mono (by linarith)).below).adjoint adj (natCast_zsmul ..) k

end Grand.GradedComplexes
