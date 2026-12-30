import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.DisplaysOverOpen
import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs

noncomputable section
namespace ArthurParameters.Ambient.Setup.Base

open RamanujanBound.Tube (Test Locally)
open RamanujanBound Legs Legs.Gauge
open TopologicalSpace Gauge
variable {𝔖 : Setup} (𝔅 : 𝔖.Base) {S T : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] [CommRing T] [Algebra 𝔖.k T]
  [Algebra.FiniteType 𝔖.k T] (U : Opens 𝔅.Z)

structure Probe where
  S : Test 𝔖.k
  x : 𝔖.Display S
  above : 𝔅.Over U x

def natural (n : ℤ) : Submodule 𝔖.k (∀ P : 𝔅.Probe U, P.S) where
  carrier := {f | ∀ (S T : Test 𝔖.k) (x y o o') (a : S →ₐ[𝔖.k] T) (h : 𝔖.Gauge T), ∀ γ ∈ 𝔅.Γ,
    y = γ • h • Display.map a x → f ⟨T, y, o'⟩ = (char h ^ n).1 * a (f ⟨S, x, o⟩)}
  zero_mem' := by simp
  add_mem' f g S T x y o o' a h γ m e := by simp only [Pi.add_apply, f S T x y o o' a h γ m e, g S T x y o o' a h γ m e, map_add, mul_add]
  smul_mem' c _ f S T x y o o' a h γ m e := by simp only [Pi.smul_apply, f S T x y o o' a h γ m e, map_smul, mul_smul_comm]

instance : SetLike.GradedMonoid (𝔅.natural U) where
  one_mem _ := by simp
  mul_mem _ _ _ _ f g S T x y o o' a h γ m e := by simp only [Pi.mul_apply, f S T x y o o' a h γ m e, g S T x y o o' a h γ m e, map_mul, zpow_add, Units.val_mul]; ring

def large : Subalgebra 𝔖.k (∀ P : 𝔅.Probe U, P.S) := (DirectSum.coeAlgHom (𝔅.natural U)).range

theorem mem_large {f} : f ∈ 𝔅.large U ↔ f ∈ ⨆ n, 𝔅.natural U n := by rw [Submodule.iSup_eq_toSubmodule_range]; rfl

theorem large_natural (f : 𝔅.large U) (P Q) (a : P.S →ₐ[𝔖.k] Q.S) {γ} (m : γ ∈ 𝔅.Γ) (e : Q.x = γ • P.x.map a) : f.1 Q = a (f.1 P) :=
  Submodule.iSup_induction (motive := fun f => f Q = a (f P)) _ ((𝔅.mem_large U).1 f.2)
    (fun _ _ h => by simpa using h _ _ _ _ P.above Q.above a 1 γ m (by rwa [one_smul])) (by simp) (by simp +contextual)

instance : Small.{0} (𝔅.large U) := by
  refine small_of_injective (f := fun f (n : ℕ) (I : Ideal (MvPolynomial (Fin n) 𝔖.k)) x o => f.1 ⟨.of (_ ⧸ I), x, o⟩) fun f g e => ?_
  ext P
  obtain ⟨n, π, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 P.S.finiteType
  let i := Ideal.quotientKerAlgEquivOfSurjective s
  have h f := 𝔅.large_natural U f ⟨.of _, _, P.above.map i.symm.toAlgHom⟩ P i.toAlgHom 𝔅.Γ.one_mem (by simp)
  rw [h, h]; exact congr(i ($e n _ _ _))

def O : Type := Shrink (𝔅.large U)

instance : CommRing (𝔅.O U) := inferInstanceAs (CommRing (Shrink _))
instance : Algebra 𝔖.k (𝔅.O U) := inferInstanceAs (Algebra 𝔖.k (Shrink _))

@[irreducible] def equiv : 𝔅.O U ≃ₐ[𝔖.k] 𝔅.large U := Shrink.algEquiv ..

def deg (n : ℤ) : Submodule 𝔖.k (𝔅.O U) := (𝔅.natural U n).comap ((𝔅.large U).val.comp (𝔅.equiv U).toAlgHom).toLinearMap

variable {𝔅 U} {V W : Opens 𝔅.Z} {x : 𝔖.Display S} {f g : 𝔅.O U} {n : ℤ}

def val (x : 𝔖.Display S) (o : 𝔅.Over U x) : 𝔅.O U →ₐ[𝔖.k] S :=
  (Pi.evalAlgHom _ (fun P : 𝔅.Probe U => P.S) ⟨.of S, x, o⟩).comp ((𝔅.large U).val.comp (𝔅.equiv U).toAlgHom)

theorem val_map (o : 𝔅.Over U x) (a : S →ₐ[𝔖.k] T) (f : 𝔅.O U) : val (x.map a) (o.map a) f = a (val x o f) :=
  𝔅.large_natural U _ ⟨.of S, x, o⟩ ⟨.of T, _, _⟩ a 𝔅.Γ.one_mem (one_smul ..).symm

theorem val_sl (o : 𝔅.Over U x) {γ} (m : γ ∈ 𝔅.Γ) : val (γ • x) (o.sl m) = val x o :=
  AlgHom.ext fun _ => 𝔅.large_natural U _ ⟨.of S, x, o⟩ ⟨.of S, γ • x, o.sl m⟩ (.id _ _) m (by rw [Display.map_id])

theorem val_smul (o : 𝔅.Over U x) (m : f ∈ 𝔅.deg U n) (h : 𝔖.Gauge S) : val (h • x) (o.smul h) f = (char h ^ n).1 * val x o f :=
  m (.of S) (.of S) x (h • x) o (o.smul h) (.id _ _) h 1 𝔅.Γ.one_mem (by rw [Display.map_id, one_smul])

theorem ext_val (e : ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) o, val x o f = val x o g) : f = g :=
  (𝔅.equiv U).injective (Subtype.ext (funext fun P => e P.S P.x P.above))

theorem exists_val {φ} (m : φ ∈ 𝔅.natural U n) : ∃ f ∈ 𝔅.deg U n, ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) o, val x o f = φ ⟨S, x, o⟩ :=
  ⟨(𝔅.equiv U).symm ⟨φ, (𝔅.mem_large U).2 (Submodule.mem_iSup_of_mem n m)⟩, by simpa [deg], by simp [val]⟩

theorem mem_deg (e : ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) (o : 𝔅.Over U x) (h : 𝔖.Gauge S), val (h • x) (o.smul h) f = (char h ^ n).1 * val x o f) :
    f ∈ 𝔅.deg U n := by
  rintro S T x y o o' a h γ m rfl
  exact (show val _ o' f = _ * a (val _ o f) by rw [val_sl ((o.map a).smul h) m, e _ _ (o.map a), val_map])

theorem iSup_deg : ⨆ n, 𝔅.deg U n = ⊤ := by
  let i := ((𝔅.large U).val.comp (𝔅.equiv U).toAlgHom).toLinearMap
  refine top_unique ((Submodule.map_le_map_iff_of_injective (f := i) (Subtype.val_injective.comp (𝔅.equiv U).injective) ..).1 ?_)
  rintro _ ⟨f, -, rfl⟩
  refine (iSup_le fun n φ m => ?_ : ⨆ n, 𝔅.natural U n ≤ _) ((𝔅.mem_large U).1 (𝔅.equiv U f).2)
  obtain ⟨g, d, e⟩ := exists_val m
  exact ⟨g, Submodule.mem_iSup_of_mem n d, funext fun P => e P.S P.x P.above⟩

instance : SetLike.GradedMonoid (𝔅.deg U) where
  one_mem := mem_deg (by simp)
  mul_mem _ _ _ _ f g := mem_deg fun _ _ o _ => by simp only [map_mul, val_smul o f, val_smul o g, zpow_add, Units.val_mul]; ring

attribute [irreducible] val deg

theorem independent : iSupIndep (𝔅.deg U) := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun l f m z n i => ext_val fun S x o => ?_
  rw [map_zero, ← Module.forall_dual_apply_eq_zero_iff 𝔖.k]
  intro φ
  let χ (n : ℤ) : 𝔖.kˣ →* 𝔖.k := (Units.coeHom _).comp (zpowGroupHom n)
  have inj : χ.Injective := fun a b e => by_contra fun n => by
    have : NeZero (a - b).natAbs := ⟨by omega⟩
    have : Finite 𝔖.kˣ := .of_surjective (rootsOfUnity (a - b).natAbs 𝔖.k).subtype fun c =>
      ⟨⟨c, by simp [zpow_sub, show c ^ a = c ^ b from Units.ext congr($e c)]⟩, rfl⟩
    exact ((Set.finite_range (Units.val (α := 𝔖.k))).insert 0).not_infinite (Set.infinite_univ.mono fun c _ => (em _).imp_right Ne.isUnit)
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom _ _).comp χ inj) l (fun n => φ (val x o (f n))) ?_ n i
  ext c
  obtain ⟨h, rfl⟩ := char_surjective c
  have := congr(φ (val _ (o.smul (Gauge.map (Algebra.ofId _ S) h)) $z))
  simp only [map_sum, map_zero] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun n i => ?_
  rw [val_smul o (m n i), char_map_zpow, Algebra.ofId_apply, ← Algebra.smul_def, map_smul]; exact mul_comm ..

instance : GradedAlgebra (𝔅.deg U) := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top independent iSup_deg).gradedAlgebra

theorem exists_res (l : V ≤ U) (f : 𝔅.O U) : ∃ g, ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) (o : 𝔅.Over V x), val x o g = val x (o.mono l) f := by
  induction f using DirectSum.Decomposition.inductionOn (𝔅.deg U) with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h h' => obtain ⟨⟨f, h⟩, g, h'⟩ := And.intro h h'; exact ⟨f + g, by simp [h, h']⟩
  | @homogeneous n f =>
    refine (exists_val (n := n) (φ := fun P => val P.x (P.above.mono l) f) ?_).imp fun _ => And.right
    rintro S T x y o _ a h γ m rfl
    have o := o.mono l
    dsimp only; rw [val_sl ((o.map a).smul h) m, val_smul (o.map a) f.2, val_map]

def res (l : V ≤ U) : 𝔅.O U →ₐ[𝔖.k] 𝔅.O V := by
  choose r e using exists_res l
  refine ⟨⟨⟨⟨r, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> intros <;> exact ext_val (by simp [e])

@[simp] theorem val_res (o : 𝔅.Over V x) (l : V ≤ U) (f : 𝔅.O U) : val x o (res l f) = val x (o.mono l) f := (exists_res l f).choose_spec (.of S) x o

attribute [irreducible] res

@[simp] theorem res_self (f : 𝔅.O U) : res le_rfl f = f := ext_val (by simp)
@[simp] theorem res_res (l : V ≤ U) (l' : W ≤ V) (f : 𝔅.O U) : res l' (res l f) = res (l'.trans l) f := ext_val (by simp)
theorem res_mem (l : V ≤ U) (m : f ∈ 𝔅.deg U n) : res l f ∈ 𝔅.deg V n := mem_deg fun _ _ o _ => by rw [val_res, val_res, val_smul (o.mono l) m]

theorem extend (R : ∀ S : Test 𝔖.k, 𝔖.Display S → S → Prop) (unique : ∀ S x r r', R S x r → R S x r' → r = r')
    (map : ∀ (S T : Test 𝔖.k) x r (a : S →ₐ[𝔖.k] T), R S x r → R T (x.map a) (a r))
    (smul : ∀ (S : Test 𝔖.k) x r (h : 𝔖.Gauge S), ∀ γ ∈ 𝔅.Γ, R S x r → R S (γ • h • x) ((char h ^ n).1 * r))
    (loc : ∀ (S : Test 𝔖.k) (x : 𝔖.Display S), 𝔅.Over U x → Locally 𝔖.k S fun T a => ∃ r, R T (x.map a) r) :
    ∃ f ∈ 𝔅.deg U n, ∀ S x o r, R S x r → val x o f = r := by
  choose φ e using fun P : 𝔅.Probe U => Tube.descend (fun T a => R T (P.x.map a)) (fun _ _ => unique _ _)
    (fun _ _ a _ b h => P.x.map_map a b ▸ map _ _ _ _ b h) (loc _ _ P.above)
  obtain ⟨f, m, v⟩ := exists_val (n := n) (φ := φ) fun S S' x y o o' a h γ m k => Tube.Locally.eq <| (loc _ _ (o.map a)).mono fun T b ⟨r, c⟩ => by
    have := smul _ _ _ (Gauge.map b h) γ m c
    rw [← Display.map_smul, ← Display.map_sl, ← k] at this
    replace := e ⟨S', y, o'⟩ T b _ this
    rw [Display.map_map] at c
    rw [← this, e ⟨S, x, o⟩ T _ r c, char_map_zpow, map_mul]; rfl
  exact ⟨f, m, fun S x o r h => (v ..).trans (e ⟨S, x, o⟩ S (.id _ _) r (by rwa [Display.map_id])).symm⟩

theorem over_pick {z : 𝔅.Z} (m : z ∈ U) : 𝔅.Over U (𝔅.pick z) := over_iff.2 (by rwa [pt_pick])

theorem locality {ι : Type} {V : ι → Opens 𝔅.Z} (l : ∀ i, V i ≤ U) (c : ∀ x ∈ U, ∃ i, x ∈ V i) (z : ∀ i, res (l i) f = 0) : f = 0 :=
  ext_val fun _ _ o => Tube.Locally.eq <| (o.locally c).mono fun _ _ ⟨i, v⟩ => by simpa [val_map o] using congr(val _ v $(z i))

theorem glue {ι : Type} {V : ι → Opens 𝔅.Z} (l : ∀ i, V i ≤ U) {f : ∀ i, 𝔅.O (V i)} (c : ∀ x ∈ U, ∃ i, x ∈ V i) (m : ∀ i, f i ∈ 𝔅.deg (V i) n)
    (e : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ _) (f i) = res inf_le_right (f j)) : ∃ g ∈ 𝔅.deg U n, ∀ i, res (l i) g = f i := by
  obtain ⟨g, d, v⟩ := extend (U := U) (n := n) (fun _ x r => ∃ i o, val x o (f i) = r)
    (by rintro _ x _ _ ⟨i, o, rfl⟩ ⟨j, o', rfl⟩; have b : 𝔅.Over (V i ⊓ V j) x := fun s => ⟨o s, o' s⟩; simpa using congr(val x b $(e i j)))
    (by rintro _ _ _ _ a ⟨i, o, rfl⟩; exact ⟨i, _, val_map o a _⟩)
    (by rintro _ _ _ h γ g ⟨i, o, rfl⟩; exact ⟨i, (o.smul h).sl g, by rw [val_sl (o.smul h) g, val_smul o (m i)]⟩)
    fun _ _ o => (o.locally c).mono fun _ _ ⟨i, o⟩ => ⟨_, i, o, rfl⟩
  exact ⟨g, d, fun i => ext_val fun _ _ o => (val_res ..).trans (v _ _ _ _ ⟨i, o, rfl⟩)⟩

variable (𝔅) in
abbrev rings : Formal.Rings 𝔖.k where
  Z := 𝔅.Z
  O := 𝔅.O
  deg := 𝔅.deg
  res := res
  res_self := res_self
  res_res := res_res
  res_mem l _ _ := res_mem l
  locality l _ _ c _ := locality l c
  glue l _ _ := glue l
  ev m := val _ (over_pick m)
  ev_res _ _ _ _ := val_res ..

end ArthurParameters.Ambient.Setup.Base
