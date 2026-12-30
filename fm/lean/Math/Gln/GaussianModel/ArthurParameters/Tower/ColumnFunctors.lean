import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Defs
import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.Twist

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Axes Pairing Spectator Function

noncomputable section

set_option linter.unusedSectionVars false

variable {G B σ B₀ σ₀ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  [Ring B₀] [SetLike σ₀ B₀] [AddSubgroupClass σ₀ B₀] {𝒜₀ : G → σ₀} [GradedRing 𝒜₀] {R : Type} [Ring R] {ι κ ν : Type} [Fintype ι] [Fintype κ]

section

variable {F : Type} [AddCommGroup F] [Module B F]

theorem column_mul (f : Matrix ν κ B) (g : Matrix κ ι B) (x : ι → F) : column (f * g) x = column f (column g x) := by
  ext a; simp only [column, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

theorem column_smul {f : Matrix ν ι B} {y : B} (h : ∀ a b, Commute y (f a b)) (x : ι → F) : column f (y • x) = y • column f x := by
  ext a; simp only [column, Pi.smul_apply, Finset.smul_sum, ← mul_smul, (h _ _).eq]

theorem column_add (f : Matrix ν ι B) (x y : ι → F) : column f (x + y) = column f x + column f y := by ext; simp [column, Finset.sum_add_distrib]

@[simp] theorem column_zero (f : Matrix ν ι B) : column f (0 : ι → F) = 0 := by ext; simp [column]

theorem column_sum {α : Type} (s : Finset α) (f : Matrix ν ι B) (x : α → ι → F) : column f (∑ i ∈ s, x i) = ∑ i ∈ s, column f (x i) :=
  map_sum (AddMonoidHom.mk' (column (F := F) f) (column_add f)) x s

end

variable {M N : GrMod 𝒜 (ModuleCat.{0} R)} {a g w w' : G}

theorem column_map (f : Matrix ν ι B) (u : M ⟶ N) (x : ι → Tot M) : column f (Tot.map u ∘ x) = Tot.map u ∘ column f x := by ext; simp [column]

def HasDeg (a : G) (x : ν → Tot M) : Prop := ∀ b, x b ∈ (Tot.of M a).range

theorem HasDeg.column {x : ι → Tot M} (h : HasDeg (a + w) x) {f : Matrix ν ι B} (m : ∀ i j, f i j ∈ 𝒜 (w' - w)) : HasDeg (a + w') (column f x) :=
  fun _ => sum_mem fun _ _ => Tot.smul_mem (m ..) (h _) (by abel)

theorem HasDeg.map {x : ν → Tot M} (h : HasDeg a x) (u : M ⟶ N) : HasDeg a (Tot.map u ∘ x) := fun b => by
  obtain ⟨m, e⟩ := h b
  exact ⟨u.app a m, by simp [← e]⟩

structure Concrete (ψ : B₀ →+* B) (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜₀ (ModuleCat.{0} R)) (S : ∀ M : GrMod 𝒜 (ModuleCat.{0} R), Set (ι → Tot M)) (w : G) where
  val (M : GrMod 𝒜 _) (a : G) : (F.obj M).obj a →ₗ[R] ι → Tot M
  injective : ∀ M a, Injective (val M a)
  range : ∀ {M a x}, (∃ m, val M a m = x) ↔ HasDeg (a + w) x ∧ x ∈ S M
  act : ∀ {M a b y} (m), y ∈ 𝒜₀ (b - a) → val M b ((F.obj M).act a b y m) = ψ y • val M a m
  map : ∀ {M N a} (f : M ⟶ N) (m), val N a ((F.map f).app a m) = Tot.map f ∘ val M a m

namespace Concrete

variable {ψ : B₀ →+* B} {F F' : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜₀ (ModuleCat.{0} R)} {S : ∀ M : GrMod 𝒜 (ModuleCat.{0} R), Set (ι → Tot M)}
  {S' : ∀ M : GrMod 𝒜 (ModuleCat.{0} R), Set (κ → Tot M)} (c : Concrete ψ F S w) (c' : Concrete ψ F' S' w')

theorem mem (m) : HasDeg (a + w) (c.val M a m) ∧ c.val M a m ∈ S M := c.range.1 ⟨m, rfl⟩

theorem hom_ext {X} {f g : X ⟶ F.obj M} (h : ∀ a m, c.val M a (f.app a m) = c.val M a (g.app a m)) : f = g :=
  GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext fun m => c.injective M a (h a m))

include c in
theorem additive : F.Additive := ⟨c.hom_ext fun a m => by ext; simp [c.map]⟩

theorem exists_hom (f : Matrix κ ι B) (deg : ∀ i j, f i j ∈ 𝒜 (w' - w)) (comm : ∀ y i j, Commute (ψ y) (f i j)) (maps : Set.MapsTo (column f) (S M) (S' M)) :
    ∃ u : F.obj M ⟶ F'.obj M, ∀ a m, c'.val M a (u.app a m) = column f (c.val M a m) := by
  choose u h using fun a m => (c'.range (M := M) (a := a)).2 ⟨(c.mem m).1.column deg, maps (c.mem m).2⟩
  refine ⟨GrMod.homMk (fun a => ModuleCat.ofHom ⟨⟨u a, fun _ _ => c'.injective _ _ (by simp [h, column_add])⟩,
    fun t m => c'.injective _ _ (by ext; simp [h, column, Finset.smul_sum, smul_comm t])⟩) fun a b y hy => ?_, h⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun m => c'.injective _ _ ?_)
  change c'.val M b (u b ((F.obj M).act a b y m)) = c'.val M b ((F'.obj M).act a b y (u a m))
  rw [h, c.act _ hy, c'.act _ hy, h, column_smul (comm y)]

theorem exists_natTrans (f : Matrix κ ι B) (deg : ∀ i j, f i j ∈ 𝒜 (w' - w)) (comm : ∀ y i j, Commute (ψ y) (f i j))
    (maps : ∀ M, Set.MapsTo (column f) (S M) (S' M)) : ∃ u : F ⟶ F', ∀ M a m, c'.val M a ((u.app M).app a m) = column f (c.val M a m) := by
  choose u h using fun M => c.exists_hom c' f deg comm (maps M)
  exact ⟨⟨u, fun M N v => c'.hom_ext fun a m => by simp [h, c.map, c'.map, column_map]⟩, h⟩

theorem exists_iso (c' : Concrete ψ F' S w) : ∃ e : F ≅ F', ∀ M a m, c'.val M a ((e.hom.app M).app a m) = c.val M a m := by
  classical
  have one {M : GrMod 𝒜 (ModuleCat.{0} R)} (x : ι → Tot M) : column (1 : Matrix ι ι B) x = x := by ext; simp [column, Matrix.one_apply]
  have key {F F'} (c : Concrete (𝒜₀ := 𝒜₀) ψ F S w) (c' : Concrete ψ F' S w) := c.exists_natTrans c' 1
    (fun i j => by rw [sub_self, Matrix.one_apply]; split_ifs; exacts [SetLike.one_mem_graded 𝒜, zero_mem _])
    (fun y i j => by rw [Matrix.one_apply]; split_ifs <;> simp) fun M x h => (one x).symm ▸ h
  obtain ⟨⟨u, h⟩, v, h'⟩ := And.intro (key c c') (key c' c)
  exact ⟨⟨u, v, NatTrans.ext (funext fun M => c.hom_ext (by simp [h, h', one])), NatTrans.ext (funext fun M => c'.hom_ext (by simp [h, h', one]))⟩, by simp [h, one]⟩

@[simps] def twist (g : G) : Concrete ψ (F ⋙ GrMod.twistF 𝒜₀ _ g) S (g + w) where
  val M a := c.val M (a + g)
  injective _ _ := c.injective ..
  range := by intros; rw [← add_assoc]; exact c.range
  act m h := c.act m (by simpa)
  map := c.map

def twist' (g : G) (h : ∀ M x, Tot.untwist M g ∘ x ∈ S M ↔ x ∈ S (M.twist g)) : Concrete ψ (GrMod.twistF 𝒜 _ g ⋙ F) S (g + w) where
  val M a := (Tot.untwist M g).toLinearMap.compLeft ι ∘ₗ c.val (M.twist g) a
  injective M a := (Tot.untwist M g).injective.comp_left.comp (c.injective ..)
  range {M a x} := by
    obtain ⟨x, rfl⟩ := (Tot.untwist M g).surjective.comp_left x
    refine (exists_congr fun m => (Tot.untwist M g).injective.comp_left.eq_iff).trans (c.range.trans (and_congr (forall_congr' fun b => ?_) (h M x).symm))
    rw [add_comm g, ← add_assoc]
    exact exists_congr fun m => by rw [← (Tot.untwist M g).injective.eq_iff, Tot.untwist_of]; rfl
  act {M a b y} m hy := funext fun i => (congrArg (Tot.untwist M g) (congrFun (c.act m hy) i)).trans (Tot.untwist_smul ..)
  map {M N a} f m := funext fun i => (congrArg (Tot.untwist N g) (congrFun (c.map ((GrMod.twistF 𝒜 _ g).map f) m) i)).trans (Tot.untwist_map ..)

variable (R) in
def brick (mem : ∀ g, ∀ x ∈ 𝒜₀ g, ψ x ∈ 𝒜 g) (w : G) :
    Concrete (ι := Unit) ψ (GrMod.twistF 𝒜 _ w ⋙ GrMod.restrictF (ModuleCat.{0} R) (.id G) ψ mem) (fun _ => .univ) w where
  val M a := .pi fun _ => Tot.of M (a + w)
  injective M a _ _ e := Tot.of_injective M _ (congrFun e ())
  range := ⟨fun ⟨m, e⟩ => ⟨fun b => ⟨m, congrFun e b⟩, trivial⟩, fun h => (h.1 ()).imp fun _ e => funext fun _ => e⟩
  act {M a b y} m h := funext fun _ => congr(Tot.of M (b + w) ($((M.twist w).restrict_act (.id G) ψ mem h) m)).trans (Tot.of_act M (by simpa using mem _ _ h) m)
  map f m := funext fun _ => (Tot.map_of f m).symm

end Concrete

end

end ArthurParameters.Tower
