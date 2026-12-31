import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Lattices

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound GaussianFoundations.Laurent QuaternionForms Submodule Grand Grand.Variety
open GenericFibreTheory.Rational (toQuot)
open Words (Pair length)

variable {𝒱 : FormsAsCovers.Bound.Flat.Values} {N N' N'' : Type} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup N'] [Module 𝒱.R N'] [AddCommGroup N''] [Module 𝒱.R N'']

section
variable (P : Pair N 𝒱) (Q : Pair N' 𝒱) {W : Pair N'' 𝒱} {f f' : N →ₗ[𝒱.R] N'} {g : N' →ₗ[𝒱.R] N''}

def spaceOf : GenericFibreTheory.Rational.Spaces 𝒱.R := ⟨(toQuot _).obj (.of _ P.space.M), P.finite⟩

structure Sends (f : N →ₗ[𝒱.R] N') : Prop where
  hi : P.hi ≤ Q.hi.comap f
  lo : P.lo ≤ Q.lo.comap f

open Classical in
def onPairs (f : N →ₗ[𝒱.R] N') : spaceOf P ⟶ spaceOf Q :=
  if h : Sends P Q f then ObjectProperty.homMk ((toQuot _).map (ModuleCat.ofHom (mapQ _ _ (f.restrict h.1) fun _ m => h.2 m))) else 0

variable {P Q}

theorem Sends.comp (h : Sends P Q f) (k : Sends Q W g) : Sends P W (g ∘ₗ f) := ⟨fun _ m => k.1 (h.1 m), fun _ m => k.2 (h.2 m)⟩

@[reassoc] theorem Sends.comp_eq (h : Sends P Q f) (k : Sends Q W g) : onPairs P Q f ≫ onPairs Q W g = onPairs P W (g ∘ₗ f) := by
  simp only [onPairs, h, k, h.comp k, dite_true]
  exact ObjectProperty.hom_ext _ (((toQuot _).map_comp ..).symm.trans (congrArg (toQuot 𝒱.R).map (ModuleCat.hom_ext (linearMap_qext _ rfl))))

def Sends.hom (h : Sends P Q f) : ModuleCat.of 𝒱.R P.space.M ⟶ .of _ Q.space.M := ModuleCat.ofHom (mapQ _ _ (f.restrict h.1) fun _ m => h.2 m)

theorem Sends.hom_eq (h : Sends P Q f) (u : ModuleCat.of 𝒱.R P.space.M ⟶ .of _ Q.space.M) (e : ∀ v : P.hi, Q.cls ⟨f v, h.1 v.2⟩ = u.hom (P.cls v)) :
    (onPairs P Q f).hom = (toQuot _).map u := by
  rw [show u = h.hom from ModuleCat.hom_ext (Words.Pair.ext fun v => (e v).symm), onPairs, dite_eq_left h]; rfl

theorem Sends.add_eq (h : Sends P Q f) (k : Sends P Q f') : onPairs P Q (f + f') = onPairs P Q f + onPairs P Q f' :=
  have : Sends P Q (f + f') := ⟨fun _ m => Q.hi.add_mem (h.1 m) (k.1 m), fun _ m => Q.lo.add_mem (h.2 m) (k.2 m)⟩
  ObjectProperty.hom_ext _ ((this.hom_eq (h.hom + k.hom) fun _ => rfl).trans
    ((toQuot _).map_add.trans (congrArg₂ (· + ·) (h.hom_eq h.hom fun _ => rfl) (k.hom_eq k.hom fun _ => rfl)).symm))

theorem onPairs_id {f : N →ₗ[𝒱.R] N} (h : Sends P P f) (e : ∀ v ∈ P.hi, f v - v ∈ P.lo) : onPairs P P f = 𝟙 _ :=
  ObjectProperty.hom_ext _ ((h.hom_eq (𝟙 _) fun v => sub_eq_zero.1 ((P.cls.map_sub ..).symm.trans (P.cls_eq_zero.2 (e v v.2)))).trans ((toQuot _).map_id _))

theorem onPairs_zero (h : Sends P Q f) (e : P.hi ≤ Q.lo.comap f) : onPairs P Q f = 0 :=
  ObjectProperty.hom_ext _ ((h.hom_eq 0 fun v => Q.cls_eq_zero.2 (e v.2)).trans ((toQuot _).map_zero ..))

theorem Sends.rank_eq (h : Sends P Q f) : RamanujanBound.rank (onPairs P Q f) = (length 𝒱).real (P.hi.map f) Q.lo := by
  rw [Language.Thick.rank_eq_erank _ h.hom (eqToIso (congrArg Arrow.mk (h.hom_eq h.hom fun _ => rfl))), Gauge.real, Gauge.map_left]
  let g := h.hom.hom ∘ₗ P.cls
  exact congrArg _ (objectLength_congr (quotEquivOfEq ((Q.lo.comap f).comap P.hi.subtype) g.ker (Submodule.ext fun v => (Q.cls_eq_zero (v := ⟨f v, h.1 v.2⟩)).symm) ≪≫ₗ
    g.quotKerEquivRange ≪≫ₗ .ofEq _ h.hom.hom.range (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 P.cls_surjective))).toModuleIso.symm)

end

variable {G V K Φ 𝔽 : Type} [AddCommGroup G] [Fintype V] [OpField K] [OpField Φ] [OpField 𝔽] [Consts K Φ] {Λ : Degrees K Φ} {S : G → AddSubgroup 𝔽} {deg : V → G}
  (F : Λ.Frame fun v w => S (deg w - deg v))

variable (S deg) in
structure Late where
  (top last : V)
  one : 1 ∈ S 0
  mul {a b c : G} {s t : 𝔽} : s ∈ S (b - a) → t ∈ S (c - b) → t * s ∈ S (c - a)
  scalar {a : G} {s : 𝔽} : s ∈ S a → s ≠ 0 → ∃ z ∈ S a, IsUnit z ∧ ∀ t, Commute z t
  le (v : V) : S (deg top - deg v) ≤ S (deg last - deg top)
  left {v w s} : s ∈ S (deg w - deg v) → IsUnit s → ∃ r, r * F.act v w s = F.act v v 1

variable {F} (T : Late S deg F) (φ : Φ →+* Module.End 𝒱.R N) {a b c : G} {Z : Submodule 𝒱.R N} {v w : V}

variable (𝔽 N 𝒱) in
def translate : 𝔽 →+* Module.End 𝒱.R (𝔽 →+ N) := .mk' ⟨⟨fun s => ⟨⟨(·.comp (.mulRight s)), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
  LinearMap.ext fun f => AddMonoidHom.ext fun t => congrArg f (mul_one t)⟩, fun _ _ => LinearMap.ext fun f => AddMonoidHom.ext fun t => congrArg f (mul_assoc t ..).symm⟩
  fun _ _ => LinearMap.ext fun f => AddMonoidHom.ext fun t => (congrArg f (mul_add t ..)).trans (f.map_add ..)

variable (N 𝒱) in
def valueAt (t : 𝔽) : (𝔽 →+ N) →ₗ[𝒱.R] N := ⟨⟨(· t), fun _ _ => rfl⟩, fun _ _ => rfl⟩

namespace Late

def vector (v : V) : N →ₗ[𝒱.R] 𝔽 →+ N :=
  ⟨⟨fun x => .mk' (fun t => φ (F.act v T.top t) x) (by simp), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

def span (Z : Submodule 𝒱.R N) (c : G) : Submodule 𝒱.R (𝔽 →+ N) := ⨆ v, ⨆ s ∈ S (c - deg v), Z.map (translate 𝒱 N 𝔽 s ∘ₗ T.vector φ v)

variable (N 𝒱) in
def null (c : G) : Submodule 𝒱.R (𝔽 →+ N) := ⨅ t ∈ S (deg T.top - c), (valueAt 𝒱 N t).ker

variable {T φ}

theorem vector_apply (v s x t) : translate 𝒱 N 𝔽 s (T.vector φ v x) t = φ (F.act v T.top (t * s)) x := rfl

theorem mem_null {f} : f ∈ T.null 𝒱 N c ↔ ∀ t ∈ S (deg T.top - c), f t = 0 := by simp only [null, mem_iInf]; rfl

theorem span_le {U} : T.span φ Z c ≤ U ↔ ∀ v, ∀ s ∈ S (c - deg v), ∀ x ∈ Z, translate 𝒱 N 𝔽 s (T.vector φ v x) ∈ U := by
  simp only [span, iSup_le_iff, map_le_iff_le_comap]; rfl

theorem span_act {s} (m : s ∈ S (b - a)) : T.span φ Z a ≤ (T.span φ Z b).comap (translate 𝒱 N 𝔽 s) :=
  span_le.2 fun v _ k x z => by simpa only [map_mul] using! span_le.1 (le_refl (T.span φ Z b)) v _ (T.mul k m) x z

theorem span_ker {z} (m : z ∈ S (deg T.top - c)) (u : IsUnit z) (cen : ∀ t, Commute z t) : T.span φ Z c ⊓ (valueAt 𝒱 N z).ker ≤ T.null 𝒱 N c := by
  by_cases! none : ∀ v, ∀ s ∈ S (c - deg v), s = 0
  · exact inf_le_left.trans (span_le.2 fun v s k _ _ => by simp [none v s k])
  obtain ⟨v, _, k, n⟩ := none
  obtain ⟨y, k, unit, comm⟩ := T.scalar k n
  obtain ⟨r, e⟩ := T.left (T.le v (T.mul k m)) (u.mul unit)
  refine fun f h => mem_null.2 fun t i => ?_
  have : T.span φ Z c ≤ LinearMap.eqLocus (valueAt 𝒱 N t) (φ (r * F.act T.top T.last (y * t)) ∘ₗ valueAt 𝒱 N z) := span_le.2 fun w s j x _ => by
    refine .trans (congrArg (φ · x) ?_) congr($(φ.map_mul _ (F.act w T.top (z * s))) x)
    rw [mul_assoc, F.mul _ _ (T.mul j m), ← (cen _).left_comm, mul_assoc, ← mul_assoc z, ← F.mul _ _ (T.mul j i), ← mul_assoc, e, F.mul _ _ (T.mul j i), one_mul]; rfl
  exact (this h.1).trans ((congrArg _ h.2).trans (LinearMap.map_zero _))

end Late

structure IsWord {sec : V → V → AddSubgroup 𝔽} (F : Λ.Frame sec) (φ : Φ →+* Module.End 𝒱.R N) (W : Pair N 𝒱) : Prop where
  keeps {x : Φ} : x ∈ F.ring → Sends W W (φ x)
  finite : ∃ Z, length 𝒱 (times φ F.ring Z) ⊥ ≠ ⊤ ∧ length 𝒱 W.hi (Z ⊔ W.lo) = 0

namespace IsWord
open Late
variable {φ} {W : Pair N 𝒱} (h : IsWord F φ W)

include h in
theorem ne_top (c : G) : length 𝒱 (T.span φ W.hi c) (T.span φ W.lo c ⊔ T.null 𝒱 N c) ≠ ⊤ := by
  by_cases! none : ∀ t ∈ S (deg T.top - c), t = 0
  · simp [show T.null 𝒱 N c = ⊤ from eq_top_iff'.2 fun _ => mem_null.2 fun t m => by simp [none t m]]
  obtain ⟨⟨_, m, n⟩, Z, fin, near⟩ := And.intro none h.finite
  obtain ⟨z, m, u, cen⟩ := T.scalar m n
  have : length 𝒱 (T.span φ W.hi c) (T.span φ Z c ⊔ T.span φ W.lo c) = 0 := (length 𝒱).le_closure_iff.1 <| Late.span_le.2 fun v s k x i =>
    closure_le_comap (f := translate 𝒱 N 𝔽 s ∘ₗ T.vector φ v) (Z := Z ⊔ W.lo) ((length 𝒱).eq_zero <| by
      rw [Submodule.map_sup]; exact sup_le_sup (le_iSup_of_le v (le_iSup₂_of_le s k le_rfl)) (le_iSup_of_le v (le_iSup₂_of_le s k le_rfl))) ((length 𝒱).le_closure_iff.2 near i)
  have small : length 𝒱 (T.span φ Z c) (T.null 𝒱 N c) ≤ length 𝒱 (times φ F.ring Z) ⊥ := by
    refine ((length 𝒱).anti_right (span_ker (T := T) (φ := φ) (Z := Z) m u cen)).trans ?_
    rw [Gauge.self_inf, ← Gauge.map_bot]
    exact Gauge.mono_left _ (map_le_iff_le_comap.2 (Late.span_le.2 fun v s k x i => mem_times (φ := φ) (F.mem (T.mul k m)) i))
  refine ne_top_of_le_ne_top fin (le_trans ?_ small)
  generalize T.span φ Z c = A, T.span φ W.lo c = B at this
  grw [Gauge.triangle _ _ (A ⊔ B), this, zero_add, sup_comm A, Gauge.sup_sup, Gauge.self, zero_add]

def pair (c : G) : Pair (𝔽 →+ N) 𝒱 := ⟨T.span φ W.hi c, T.span φ W.lo c ⊔ T.null 𝒱 N c, h.ne_top T c⟩

theorem sends ⦃a b s⦄ (m : s ∈ S (b - a)) : Sends (h.pair T a) (h.pair T b) (translate 𝒱 N 𝔽 s) :=
  ⟨span_act m, sup_le (fun _ k => mem_sup_left (span_act m k)) fun _ k => mem_sup_right (mem_null.2 fun _ i => mem_null.1 k _ (T.mul m i))⟩

theorem sends_vector (v) : Sends W (h.pair T (deg v)) (T.vector φ v) :=
  have key Z : Z ≤ (T.span φ Z (deg v)).comap (T.vector φ v) := fun x m => by simpa using Late.span_le.1 (le_refl (T.span φ Z (deg v))) v 1 ((sub_self (deg v)).symm ▸ T.one) x m
  ⟨key _, fun _ m => mem_sup_left (key _ m)⟩

def toRow (v : V) (c) : spaceOf W ⟶ spaceOf (h.pair T c) := onPairs _ _ (T.vector φ v)

theorem toRow_act {s} (x : deg v = a) (y : deg w = b) (m : s ∈ S (b - a)) : h.toRow T v a ≫ onPairs _ (h.pair T b) (translate 𝒱 N 𝔽 s) = onPairs W W (φ (F.act v w s)) ≫ h.toRow T w b := by
  subst x y; exact
    ((h.sends_vector T v).comp_eq (h.sends T m)).trans (.trans (congrArg _ <| LinearMap.ext fun x => AddMonoidHom.ext fun t =>
    show φ (F.act v T.top (t * s)) x = _ by rw [← F.mul _ _ m, φ.map_mul]; rfl) ((h.keeps (F.mem m)).comp_eq (h.sends_vector T w)).symm)

theorem exists_section (x : deg w = c) (one : 1 ∈ S (deg T.top - c)) : ∃ i, i ≫ h.toRow T w c = 𝟙 _ ∧ h.toRow T w c ≫ i = onPairs W W (φ (F.act w w 1)) := by
  subst x
  obtain ⟨r, e⟩ := T.left one isUnit_one
  let g := φ r ∘ₗ valueAt 𝒱 N (1 : 𝔽)
  have val {v s} (m : s ∈ S (deg w - deg v)) x : g (translate 𝒱 N 𝔽 s (T.vector φ v x)) = φ (F.act v w s) x := show (φ r * φ (F.act v T.top (1 * s))) x = _ by
    rw [← φ.map_mul, ← F.mul _ _ m, ← mul_assoc, e, F.mul _ _ m, one_mul]
  have back : Sends (h.pair T (deg w)) W g := ⟨Late.span_le.2 fun _ _ m x k => mem_comap.2 <| Set.mem_of_eq_of_mem (val m x) ((h.keeps (F.mem m)).1 k),
    sup_le (Late.span_le.2 fun _ _ m x k => mem_comap.2 <| Set.mem_of_eq_of_mem (val m x) ((h.keeps (F.mem m)).2 k)) fun f k => show φ r (f 1) ∈ W.lo by simp [mem_null.1 k 1 one]⟩
  refine ⟨_, (back.comp_eq (h.sends_vector T w)).trans (onPairs_id (back.comp (h.sends_vector T w)) fun f k => ?_),
    ((h.sends_vector T w).comp_eq back).trans (congrArg _ (by rw [← e, φ.map_mul]; rfl))⟩
  have : T.span φ W.hi (deg w) ≤ LinearMap.eqLocus (T.vector φ w ∘ₗ g) .id := Late.span_le.2 fun v s m x _ => (congrArg (T.vector φ w) (val m x)).trans <|
    AddMonoidHom.ext fun t => show _ = φ (F.act v T.top (t * s)) x by rw [← F.mul _ _ m, φ.map_mul]; rfl
  exact Set.mem_of_eq_of_mem (sub_eq_zero.2 (this k)) (zero_mem _)

variable (𝔽) in
def after : Module.End 𝒱.R N →* Module.End 𝒱.R (𝔽 →+ N) := ⟨⟨fun g => ⟨⟨g.toAddMonoidHom.comp, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, rfl⟩, fun _ _ => rfl⟩

variable (φ W) in
def scalars : Submonoid (Submonoid.center Φ) := ⟨⟨{x | Sends W W (φ x)}, fun {x y} a b => (congrArg _ (φ.map_mul x y)).mpr (b.comp a)⟩, by simp [Module.End.one_eq_id], by simp [Module.End.one_eq_id]⟩

theorem after_vector (x : Submonoid.center Φ) (v s y) : after 𝔽 (φ x) (translate 𝒱 N 𝔽 s (T.vector φ v y)) = translate 𝒱 N 𝔽 s (T.vector φ v (φ x y)) :=
  AddMonoidHom.ext fun t => congr($((Commute.map (Submonoid.mem_center_iff.1 x.2 (F.act v T.top (t * s))) φ).eq.symm) y)

theorem sends_after (x : scalars φ W) (c) : Sends (h.pair T c) (h.pair T c) (after 𝔽 (φ x.1)) :=
  have key {Z} (l : Z ≤ .comap (φ x.1) Z) : T.span φ Z c ≤ (T.span φ Z c).comap (after 𝔽 (φ x.1)) := Late.span_le.2 fun v s m y k =>
    mem_comap.2 <| Set.mem_of_eq_of_mem (after_vector T x.1 v s y) (Late.span_le.1 (le_refl (T.span φ Z c)) v s m _ (l k))
  ⟨key x.2.1, sup_le (fun _ m => mem_sup_left (key x.2.2 m)) fun f m => mem_sup_right (mem_null.2 fun t k => (congrArg (φ x.1) (mem_null.1 m t k)).trans (LinearMap.map_zero _))⟩

def ends (c : G) : scalars φ W →* End (spaceOf (h.pair T c)) := ⟨⟨fun x => onPairs _ _ (after 𝔽 (φ x.1)), onPairs_id (h.sends_after T 1 c) (by simp)⟩, fun x y =>
  .trans (congrArg (onPairs _ _) ((congrArg _ (φ.map_mul x.1 y.1)).trans ((after 𝔽).map_mul ..))) ((h.sends_after T y c).comp_eq (h.sends_after T x c)).symm⟩

theorem ends_comm {s} (m : s ∈ S (b - a)) (x) : onPairs _ _ (translate 𝒱 N 𝔽 s) ≫ h.ends T b x = h.ends T a x ≫ onPairs _ _ (translate 𝒱 N 𝔽 s) :=
  ((h.sends T m).comp_eq (h.sends_after T x b)).trans ((h.sends_after T x a).comp_eq (h.sends T m)).symm

theorem toRow_ends (e : deg v = c) (x : scalars φ W) : onPairs W W (φ x.1) ≫ h.toRow T v c = h.toRow T v c ≫ h.ends T c x :=
  e ▸ (x.2.comp_eq (h.sends_vector T v)).trans (.trans (congrArg _ (LinearMap.ext (g := after 𝔽 (φ x.1) ∘ₗ T.vector φ v) fun y => by simpa using (after_vector (φ := φ) T x.1 v 1 y).symm))
    ((h.sends_vector T v).comp_eq (h.sends_after T x _)).symm)

theorem ends_zero {x : scalars φ W} (z : W.hi ≤ W.lo.comap (φ x.1)) (c) : h.ends T c x = 0 := onPairs_zero (h.sends_after T x c) <| Late.span_le.2 fun v s m y k =>
  mem_sup_left (Set.mem_of_eq_of_mem (after_vector T x.1 v s y) (Late.span_le.1 (le_refl (T.span φ W.lo c)) v s m _ (z k)))

theorem ends_act {s u} (k : s ∈ S (b - a)) (m : u ∈ S (b - a)) {x : scalars φ W} (e : ∀ v w t t', F.act v w (t * s * t') = x.1 * F.act v w (t * u * t')) :
    h.ends T a x ≫ onPairs _ (h.pair T b) (translate 𝒱 N 𝔽 u) = onPairs _ _ (translate 𝒱 N 𝔽 s) := by
  have same : T.span φ W.hi a ≤ LinearMap.eqLocus (translate 𝒱 N 𝔽 s) (translate 𝒱 N 𝔽 u ∘ₗ after 𝔽 (φ x.1)) := Late.span_le.2 fun v t' _ y _ =>
    AddMonoidHom.ext fun t => congr($((congrArg φ (e v T.top t t')).trans (φ.map_mul ..)) y)
  exact ((h.sends_after T x a).comp_eq (h.sends T m)).trans (ObjectProperty.hom_ext _ ((((h.sends_after T x a).comp (h.sends T m)).hom_eq (h.sends T k).hom fun v =>
    congrArg (h.pair T b).cls (Subtype.ext (same v.2).symm)).trans ((h.sends T k).hom_eq _ fun _ => rfl).symm))

end IsWord
end FormsAsCovers.Summit.Far.Line
