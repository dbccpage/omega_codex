import Gln.GaussianModel.ArthurParameters.Tower.ColumnFunctors
import Gln.GaussianModel.ArthurParameters.Tower.DirectImage
import Gln.GaussianModel.ArthurParameters.Tower.SubadditiveMass

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Axes Pairing Descent Spectator Function
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {G B σ B₀ σ₀ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  [Ring B₀] [SetLike σ₀ B₀] [AddSubgroupClass σ₀ B₀] {𝒜₀ : G → σ₀} [GradedRing 𝒜₀] {R : Type} [Ring R] {k : Type} [Field k] {q r : ℕ}

theorem coord_pow_mem (𝔅 : (base k q).Alg) (i) (n : ℕ) : coord 𝔅 i ^ n ∈ 𝔅.deg (n : ℤ) := by
  convert! SetLike.pow_mem_graded n (𝔅.algebraMap_mem (MvPolynomial.isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) i)) using 2
  exact (nsmul_one (A := ℤ) n).symm

theorem sum_app_apply {ι : Type} [Fintype ι] {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : ι → (M ⟶ N)) (a m) : (∑ i, f i).app a m = ∑ i, (f i).app a m := by simp

theorem tot_sum {ι : Type} [Fintype ι] {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : ι → (M ⟶ N)) (m) : Tot.map (∑ i, f i) m = ∑ i, Tot.map (f i) m :=
  map_sum (AddMonoidHom.mk' (fun f : M ⟶ N => Tot.map f m) (by simp)) f _

structure Acts (𝔅 : (base k q).Alg) (𝔸₀ : Axes 𝒜₀ r) (𝔸 : Axes 𝒜 r) where
  ring : B₀ →+* B
  mem (g) : ∀ x ∈ 𝒜₀ g, ring x ∈ 𝒜 g
  h_eq : 𝔸₀.h = 𝔸.h
  ring_x (i) : ring (𝔸₀.x i) = 𝔸.x i
  τ : ℤ →+ G
  β : 𝔅.B →+* B
  β_mem {j : ℤ} {x} : x ∈ 𝔅.deg j → β x ∈ 𝒜 (τ j)
  comm (x y) : Commute (ring x) (β y)
  divides (i) : ∃ (j : _) (y : Subring.center B₀), y.1 ∈ 𝒜₀ (𝔸₀.h - τ 1) ∧ 𝔸.x i = ring y * β (coord 𝔅 j)

namespace Acts

variable {𝔅 : (base k q).Alg} {𝔸₀ : Axes 𝒜₀ r} {𝔸 : Axes 𝒜 r} (S : Acts 𝔅 𝔸₀ 𝔸) (W : Bundle 𝔅) {M N : GrMod 𝒜 (ModuleCat.{0} R)}

abbrev hom : Axes.Hom 𝔸₀ 𝔸 := ⟨.id G, S.ring, S.mem, S.h_eq, S.ring_x⟩

def sections (M : GrMod 𝒜 (ModuleCat.{0} R)) : Submodule R (W.ι → Tot M) where
  carrier := {x | ∀ i, column ((W.e i).map S.β) x = S.β (coord 𝔅 i ^ W.c) • x}
  zero_mem' := by simp
  add_mem' a b i := by rw [column_add, a, b, smul_add]
  smul_mem' c x a i := by rw [smul_comm, ← a]; ext; simp [column, Finset.smul_sum, smul_comm c]

variable {S W} in
theorem map_mem {x} (h : x ∈ S.sections W M) (f : M ⟶ N) : Tot.map f ∘ x ∈ S.sections W N := fun i => by rw [column_map, h]; exact funext fun _ => Tot.map_smul ..

variable (R)

theorem exists_times : ∃ F : _ ⥤ GrMod 𝒜₀ (ModuleCat.{0} R), Nonempty (Concrete S.ring F (fun M : GrMod 𝒜 (ModuleCat.{0} R) => (S.sections W M : Set (W.ι → Tot M))) (S.τ W.twist)) := by
  let T (M : GrMod 𝒜 (ModuleCat.{0} R)) a := (Submodule.pi .univ fun _ => (Tot.of M (a + S.τ W.twist)).range) ⊓ S.sections W M
  have smul {M a b y} (h : y ∈ 𝒜₀ (b - a)) : ∀ x ∈ T M a, DistribSMul.toLinearMap R _ (S.ring y) x ∈ T M b := fun x m =>
    ⟨fun i t => Tot.smul_mem (S.mem _ _ h) (m.1 i t) (by abel), fun i => (column_smul (f := (W.e i).map S.β) (y := S.ring y) (fun _ _ => S.comm ..) x).trans (by
      rw [m.2 i, ← mul_smul, (S.comm ..).eq, mul_smul]; rfl)⟩
  let obj M : GrMod 𝒜₀ (ModuleCat.{0} R) := .mk' (fun a => .of R (T M a)) (fun _ _ _ h => ModuleCat.ofHom (LinearMap.restrict _ (smul h)))
    (fun _ _ x y _ _ => ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (show S.ring (x + y) • m.1 = S.ring x • m.1 + S.ring y • m.1 by rw [map_add, add_smul])))
    (fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (show S.ring 1 • m.1 = m.1 by simp)))
    fun _ _ _ x y _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (show S.ring (y * x) • m.1 = S.ring y • S.ring x • m.1 by rw [map_mul, mul_smul]))
  have map {M N} (f : M ⟶ N) a : ∀ x ∈ T M a, (Tot.map f).compLeft W.ι x ∈ T N a := fun x m =>
    ⟨fun i _ => HasDeg.map (fun i => m.1 i trivial) f i, map_mem m.2 f⟩
  refine ⟨⟨obj, fun f => ⟨fun a => ModuleCat.ofHom (LinearMap.restrict _ (map f a)), fun _ _ _ => ?_⟩, fun M => GrMod.hom_ext fun _ => ?_, fun f g => GrMod.hom_ext fun _ => ?_⟩,
    ⟨fun M a => (T M a).subtype, fun _ _ => Subtype.val_injective, ⟨fun h => h.elim fun m e => e ▸ ⟨fun i => m.2.1 i trivial, m.2.2⟩, fun h => ⟨⟨_, fun i _ => h.1 i, h.2⟩, rfl⟩⟩,
    fun m h => congrArg (S.ring · • m.1) (DirectSum.decompose_of_mem_same 𝒜₀ h), fun _ _ => rfl⟩⟩
  all_goals refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (funext fun i => ?_))
  exacts [Tot.map_smul f _ (m.1 i), LinearMap.congr_fun Tot.map_id (m.1 i), LinearMap.congr_fun (Tot.map_comp f g) (m.1 i)]

def timesF : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜₀ (ModuleCat.{0} R) := (S.exists_times R W).choose

def concrete : Concrete S.ring (S.timesF R W) (fun M : GrMod 𝒜 (ModuleCat.{0} R) => (S.sections W M : Set (W.ι → Tot M))) (S.τ W.twist) := (S.exists_times R W).choose_spec.some

instance : (S.timesF R W).Additive := (S.concrete R W).additive

abbrev twistRestrictFunctor (g : G) := GrMod.twistF 𝒜 _ g ⋙ S.hom.res R

theorem exists_factor {n : ℕ} (le : W.c ≤ n) (i) : ∃ (u : W.ι → (S.timesF R W ⟶ S.twistRestrictFunctor R (S.τ W.twist)))
    (v : W.ι → (_ ⟶ S.timesF R W ⋙ GrMod.twistF 𝒜₀ _ (n • 𝔸₀.h))),
    ∀ M, ∑ b, (u b).app M ≫ (v b).app M = (toTwistF 𝒜₀ _ (𝔸₀.cen i ^ n) (n • 𝔸₀.h)).app ((S.timesF R W).obj M) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  obtain ⟨j, y, hy, e⟩ := S.divides i
  obtain ⟨z, hz, e⟩ : ∃ z : Subring.center B₀, z.1 ∈ 𝒜₀ (n • 𝔸₀.h + W.c • (𝔸₀.h - S.τ 1)) ∧ S.ring (𝔸₀.x i ^ (n + W.c)) = S.ring z * S.β (coord 𝔅 j ^ W.c) :=
    ⟨𝔸₀.cen i ^ n * y ^ W.c, SetLike.mul_mem_graded (SetLike.pow_mem_graded n (𝔸₀.mem i)) (SetLike.pow_mem_graded _ hy), by
      simp only [Subring.coe_mul, SubmonoidClass.coe_pow, pow_add, map_mul, map_pow, mul_assoc, ← (S.comm ..).mul_pow, ← e, S.ring_x]⟩
  have c := Concrete.brick (𝒜 := 𝒜) R S.mem (S.τ W.twist)
  choose u hu using fun b : W.ι => (S.concrete R W).exists_natTrans c (.of fun _ a => if a = b then 1 else 0)
    (fun _ _ => by rw [sub_self, Matrix.of_apply]; split_ifs; exacts [SetLike.one_mem_graded 𝒜, zero_mem _])
    (fun _ _ _ => by rw [Matrix.of_apply]; split_ifs <;> simp) fun _ => Set.mapsTo_univ ..
  choose v hv using fun b : W.ι => c.exists_natTrans ((S.concrete R W).twist ((n + W.c) • 𝔸₀.h)) (.of fun a _ => S.β (W.e j a b) * S.ring z)
    (fun a _ => by
      convert! SetLike.mul_mem_graded (S.β_mem (W.mem j a b)) (S.mem _ _ hz) using 2
      rw [← nsmul_one W.c, map_nsmul]; module)
    (fun y _ _ => (S.comm ..).mul_right ((center_commute z y).symm.map _)) fun M x _ l => funext fun a => by
      have := congr(S.β ($(W.mul l j) a b) • S.ring z • x ())
      simpa [column, Matrix.mul_apply, Finset.sum_smul, mul_smul] using this
  refine ⟨u, v, fun M => ((S.concrete R W).twist _).hom_ext fun a m => ?_⟩
  refine .trans ?_ ((S.concrete R W).act (y := 𝔸₀.x i ^ (n + W.c)) m (by simpa using SetLike.pow_mem_graded _ (𝔸₀.mem i))).symm
  refine (congrArg _ (sum_app_apply (fun b => (u b).app M ≫ (v b).app M) a m)).trans ?_
  rw [map_sum, e, mul_smul, ← ((S.concrete R W).mem m).2 j]
  refine (Finset.sum_congr rfl fun b _ => (hv b M a _).trans (congrArg _ (hu b M a m))).trans (funext fun _ => ?_)
  simp [column, Finset.smul_sum, ← mul_smul, (S.comm ..).eq]

variable [BigLength R]

abbrev brick (g : G × G) : 𝔸.Large R ⥤ 𝔸₀.Large R := 𝔸.twist R g.1 ⋙ S.hom.push R ⋙ 𝔸₀.twist R g.2

theorem exists_brick_le (s : Finset (G × G)) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), ∑ g ∈ s, esize ((S.brick R g).obj E) ≤ C * esize E := by
  choose a ha using 𝔸.exists_esize_twist_le
  choose b hb using 𝔸₀.exists_esize_twist_le
  refine ⟨∑ g ∈ s, b g.2 * a g.1, fun R _ _ E => ?_⟩
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => (hb g.2 R ((S.hom.push R).obj ((𝔸.twist R g.1).obj E))).trans ?_
  grw [Hom.esize_push, ha, Nat.cast_mul, mul_assoc]

theorem exists_mass_Q_le (c : ℕ) : ∃ (C : ℕ) (s : Finset (G × G)), ∀ (R : Type) [Ring R] [BigLength R] {m : 𝔸₀.Large R → ℝ≥0∞}, IsMass m →
    ∀ W : Bundle 𝔅, W.twist ≤ c → W.c ≤ c → ∀ K, m ((𝔸₀.Q R).obj (((S.timesF R W).mapHomologicalComplex _).obj K)) ≤
      C * (Fintype.card W.ι * ∑ g ∈ s, m ((S.brick R g).obj ((𝔸.Q R).obj K))) := by
  obtain ⟨C, n, H⟩ := 𝔸₀.exists_rk_le c
  refine ⟨C, (Finset.Iic c).image (fun j : ℕ => S.τ j) ×ˢ (Finset.Icc (-n : ℤ) n).image (· • 𝔸₀.h), fun R _ _ m h W tw le K => ?_⟩
  obtain ⟨ρ, one, shift⟩ := h.exists_rank
  rw [← one]
  refine H R (fun _ => ρ) 1 (fun _ _ _ _ => shift ..) _ _ fun i => spread_le.2 fun _ j _ hj => ?_
  obtain ⟨u, v, e⟩ := S.exists_factor R W le i
  let L := ((S.timesF R W).mapHomologicalComplex (.up ℤ)).obj K
  let L' := ((S.twistRestrictFunctor R (S.τ W.twist)).mapHomologicalComplex (.up ℤ)).obj K
  obtain ⟨u, v, e⟩ : ∃ (u : W.ι → (L ⟶ L')) (v : W.ι → (L' ⟶ (twistComplex 𝒜₀ R (c • 𝔸₀.h)).obj L)),
      ((toTwistF 𝒜₀ _ (𝔸₀.cen i ^ c) (c • 𝔸₀.h)).mapHomologicalComplex _).app L = ∑ b, u b ≫ v b :=
    ⟨fun b => ((u b).mapHomologicalComplex _).app K, fun b => ((v b).mapHomologicalComplex _).app K, HomologicalComplex.hom_ext _ _ fun n =>
      (e (K.X n)).symm.trans ((HomologicalComplex.eval _ _ n).map_sum
        (fun b => ((u b).mapHomologicalComplex _).app K ≫ ((v b).mapHomologicalComplex _).app K) _).symm⟩
  let τ := ρ.comap (𝔸₀.twist R (j • 𝔸₀.h)) (·.map _)
  refine ((τ.comp_iso _ ((𝔸₀.twistQ R _).hom.app L)).symm.trans (congrArg τ.rk ((𝔸₀.toTwist_Q R _ L).trans
    (((𝔸₀.Q R).congr_map e).trans ((𝔸₀.Q R).map_sum ..))))).trans_le ((τ.sum_le ..).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ((congrArg τ.rk ((𝔸₀.Q R).map_comp (u b) (v b))).trans_le (τ.le_mid ..)).trans
    (((congrArg ρ.rk ((𝔸₀.twist R (j • 𝔸₀.h)).map_id ((𝔸₀.Q R).obj L'))).trans (one _)).trans_le ?_)
  exact le_trans (h.congr ((𝔸₀.twist R _).mapIso ((S.hom.model R).on ((Model.twist (S.τ W.twist)).on (.refl ((𝔸.Q R).obj K)))))).ge
    (Finset.single_le_sum_of_canonicallyOrdered (f := fun g => m ((S.brick R g).obj ((𝔸.Q R).obj K))) (i := (S.τ W.twist, j • 𝔸₀.h))
      (Finset.mk_mem_product (Finset.mem_image_of_mem (fun j : ℕ => S.τ j) (Finset.mem_Iic.2 tw)) (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 (abs_le.1 hj)))))

theorem exists_esize_le : ∃ C : ℕ, ∀ K, esize ((𝔸₀.Q R).obj (((S.timesF R W).mapHomologicalComplex _).obj K)) ≤ C * esize ((𝔸.Q R).obj K) := by
  obtain ⟨C, s, h⟩ := S.exists_mass_Q_le (W.twist + W.c)
  obtain ⟨C', h'⟩ := S.exists_brick_le s
  exact ⟨C * (Fintype.card W.ι * C'), fun K => by grw [h R isMass_esize W (by simp) (by simp), h']; simp [mul_assoc]⟩

instance : Derives 𝔸 𝔸₀ (S.timesF R W) := (derives_iff ..).2 fun K z => esize_eq_zero.1 <| nonpos_iff_eq_zero.1 <|
  ((S.exists_esize_le R W).choose_spec K).trans (by rw [esize_eq_zero.2 z, mul_zero])

abbrev times : 𝔸.Large R ⥤ 𝔸₀.Large R := derive 𝔸 𝔸₀ (S.timesF R W)

instance : KeepsFin (S.times R W) := ⟨fun {E} h => by
  obtain ⟨K, rfl⟩ := E.exists_Q
  exact isFin.of_iso (((S.exists_esize_le R W).choose_spec K).trans_lt (ENNReal.mul_lt_top (by simp) h)) ((deriveQ 𝔸 𝔸₀ (S.timesF R W)).app K).symm⟩

variable {R}

theorem commutes {g : G} {x : Subring.center B₀} {y : Subring.center B} (m : x.1 ∈ 𝒜₀ g) (e : S.ring x = y) : Commutes (S.timesF R W) y x g g := by
  obtain ⟨i, h⟩ := ((S.concrete R W).twist' g fun M x => forall_congr' fun i => by
    rw [← (Tot.untwist M g).injective.comp_left.eq_iff (a := column _ x), funext_iff, funext_iff]
    simp only [column, comp_apply, Pi.smul_apply, map_sum, Tot.untwist_smul]).exists_iso ((S.concrete R W).twist g)
  refine ⟨i, fun M => ((S.concrete R W).twist g).hom_ext fun a t => (h M a _).trans (.trans ?_ ((S.concrete R W).act (y := x.1) t (by simpa)).symm)⟩
  exact funext fun b => (congrArg (Tot.untwist M g) (congrFun ((S.concrete R W).map ((toTwistF 𝒜 _ y g).app M) t) b)).trans
    ((Tot.untwist_toTwist (e ▸ S.mem _ _ m) _).trans (by rw [e]; rfl))

theorem times_twist {g : G} {x : Subring.center B₀} {y : Subring.center B} (m : x.1 ∈ 𝒜₀ g) (e : S.ring x = y) (E : 𝔸.Large R) :
    Nonempty ((S.times R W).obj ((𝔸.twist R g).obj E) ≅ (𝔸₀.twist R g).obj ((S.times R W).obj E)) ∧
      (IsIso ((𝔸.toTwist R y g).app E) → IsIso ((𝔸₀.toTwist R x g).app ((S.times R W).obj E))) :=
  (S.commutes W m e).large (deriveQ ..).inv (fun _ _ => inferInstance) E

end Acts

end

end ArthurParameters.Tower
