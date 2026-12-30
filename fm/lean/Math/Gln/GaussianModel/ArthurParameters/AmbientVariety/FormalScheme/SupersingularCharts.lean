import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.Foliation
import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.Defs

noncomputable section
namespace ArthurParameters.Ambient.Setup.Base

open RamanujanBound.Tube (Test Locally)
open RamanujanBound Legs Legs.Gauge
open TopologicalSpace Gauge
variable {𝔖 : Setup} {𝔅 : 𝔖.Base} {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] {U V : Opens 𝔅.Z} {x : 𝔖.Display S}
  {f : 𝔅.O U} {n : ℤ}

theorem val_ne_of_pt {x y : 𝔖.Display 𝔖.k} (o : 𝔅.Over U x) (o' : 𝔅.Over U y) (e : 𝔅.pt x.pair = 𝔅.pt y.pair) (m : f ∈ 𝔅.deg U n) :
    val x o f ≠ 0 ↔ val y o' f ≠ 0 := by
  obtain ⟨γ, g, h, rfl⟩ := 𝔅.exists_eq_of_pt e
  rw [val_sl (o.smul h) g, val_smul o m, mul_ne_zero_iff_left (Units.ne_zero _)]

theorem exists_zpow (m : f ∈ 𝔅.deg U n) (h : ∀ (x : 𝔖.Display 𝔖.k) o, val x o f ≠ 0) : ∃ u : (𝔅.O U)ˣ, u = f ∧ ∀ j : ℤ, (u ^ j).1 ∈ 𝔅.deg U (j * n) := by
  have u {S : Test 𝔖.k} {x : 𝔖.Display S} (o : 𝔅.Over U x) : IsUnit (val x o f) := isUnit_of_points fun s => val_map o s f ▸ h _ _
  obtain ⟨g, d, e⟩ := exists_val (U := U) (n := -n) (φ := fun P => (u P.above).unit⁻¹.1) (by
    rintro S T x _ o o' a h γ g rfl
    have : (u o').unit = char h ^ n * (u o).unit.map a.toMonoidHom := Units.ext (by simp [val_sl ((o.map a).smul h) g, val_smul (o.map a) m, val_map o])
    dsimp only; rw [this, mul_inv, zpow_neg]; rfl)
  refine ⟨.mkOfMulEqOne f g (ext_val (by simp [e])), rfl, fun j => ?_⟩
  obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using SetLike.pow_mem_graded j m
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, neg_mul_comm]; exact SetLike.pow_mem_graded j d

theorem exists_pow_le (C : 𝔅.Sheet U) (o : 𝔅.Over U x) : ∃ n : ℕ, vanishing U ^ n ≤ RingHom.ker (val₀ x o) :=
  Ideal.exists_pow_le_of_le_radical_of_fg (fun f m => (nil_of_points fun s => val_map o s f ▸ mem_vanishing.1 m _ _).imp fun _ e => (map_pow ..).trans e)
    (C.noetherian.noetherian _)

theorem radical_vanishing : (vanishing U).radical = vanishing U :=
  (Ideal.isRadical_iInf _ fun _ => Ideal.isRadical_iInf _ fun _ => (RingHom.ker_isPrime _).isRadical).radical

theorem mem_of_mem_sup {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] {J : Ideal R} {f : R}
    (h : ∀ n : ℕ, f ∈ J ⊔ I ^ n) : f ∈ J :=
  (Submodule.Quotient.mk_eq_zero J).1 <| (Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := _ ⧸ J) _ (IsAdicComplete.le_jacobson_bot I)).le <|
    (Submodule.mem_iInf _).2 fun n => by simpa [sup_comm] using h n

theorem exists_factor {k R S T : Type} [Field k] [CommRing R] [CommRing S] [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T] {q : R →ₐ[k] S}
    (s : Function.Surjective q) (φ : R →ₐ[k] T) (h : ∀ f, q f = 0 → φ f = 0) : ∃ c : S →ₐ[k] T, φ = c.comp q :=
  ⟨_, (AlgHom.liftOfSurjective_comp q s φ h).symm⟩

namespace Sheet
variable (C : 𝔅.Sheet U) {J : Ideal (𝔅.deg U 0)}
include C

theorem exists_quotient (h : vanishing U ≤ J.radical) : ∃ (S : Test 𝔖.k) (q : 𝔅.deg U 0 →ₐ[𝔖.k] S),
    Function.Surjective q ∧ (∀ f, q f = 0 ↔ f ∈ J) ∧ ∀ f ∈ vanishing U, IsNilpotent (q f) :=
  have := C.finiteType h
  ⟨.of (_ ⧸ J), Ideal.Quotient.mkₐ 𝔖.k J, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem,
    fun _ m => (h m).imp fun _ e => (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 e)⟩

omit C in
theorem le_radical (J : Ideal (𝔅.deg U 0)) (n : ℕ) : vanishing U ≤ (J ⊔ vanishing U ^ n).radical :=
  fun _ m => ⟨n, Ideal.mem_sup_right (Ideal.pow_mem_pow m n)⟩

theorem mem_of_val {f} (h : ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) o, J ≤ RingHom.ker (val₀ x o) → val₀ x o f = 0) : f ∈ J := by
  have := C.noetherian
  have := C.complete radical_vanishing
  refine mem_of_mem_sup (vanishing U) fun n => ?_
  obtain ⟨S, q, -, z, nil⟩ := C.exists_quotient (le_radical J n)
  refine (z f).1 (Tube.Locally.eq_zero ((C.exists_display q nil).mono fun T c ⟨x, o, e⟩ => ?_))
  exact congr($e f).symm.trans (h T x o fun g m => by rw [RingHom.mem_ker, e, AlgHom.comp_apply, (z g).2 (Ideal.mem_sup_left m), map_zero])

variable (R : ∀ T : Test 𝔖.k, 𝔖.Display T → T → Prop) (map : ∀ (T P : Test 𝔖.k) x r (a : T →ₐ[𝔖.k] P), R T x r → R P (x.map a) (a r))
  (unique : ∀ (T : Test 𝔖.k) x r r' (h : 𝔖.Gauge T), ∀ γ ∈ 𝔅.Γ, R T x r → R T (γ • h • x) r' → r = r')
include map unique

theorem descend (φ : 𝔅.deg U 0 →ₐ[𝔖.k] S) (n : ∀ f ∈ vanishing U, IsNilpotent (φ f))
    (total : ∀ (T : Test 𝔖.k) (c : S →ₐ[𝔖.k] T) x o, val₀ x o = c.comp φ → ∃ r, R T x r) :
    ∃ g, ∀ (T : Test 𝔖.k) (c : S →ₐ[𝔖.k] T) r, (∃ x o, val₀ x o = c.comp φ ∧ R T x r) → r = c g :=
  Tube.descend _ (fun _ _ _ _ ⟨_, _, e, r⟩ ⟨_, _, e', r'⟩ => Tube.Locally.eq <| (C.locally_eq (e.trans e'.symm)).mono
      fun _ c ⟨γ, m, h, k⟩ => unique _ _ _ _ h γ m (map _ _ _ _ c r) (k ▸ map _ _ _ _ c r'))
    (fun _ _ _ _ b ⟨_, o, e, r⟩ => ⟨_, o.map b, by rw [val₀_map o, e]; rfl, map _ _ _ _ b r⟩)
    ((C.exists_display φ n).mono fun T c ⟨x, o, e⟩ => (total T c x o e).imp fun _ r => ⟨x, o, e, r⟩)

theorem exists_extend (total : ∀ (T : Test 𝔖.k) x o, J ≤ RingHom.ker (val₀ x o) → ∃ r, R T x r) :
    ∃ g, ∀ (T : Test 𝔖.k) x o r, J ≤ RingHom.ker (val₀ x o) → R T x r → val₀ x o g = r := by
  have (n : ℕ) : ∃ g, ∀ (T : Test 𝔖.k) x o r, J ⊔ vanishing U ^ n ≤ RingHom.ker (val₀ x o) → R T x r → val₀ x o g = r := by
    obtain ⟨S, q, s, z, nil⟩ := C.exists_quotient (le_radical J n)
    obtain ⟨g, e⟩ := C.descend R map unique q nil fun T c x o e =>
      total T x o fun g m => by rw [RingHom.mem_ker, e, AlgHom.comp_apply, (z g).2 (Ideal.mem_sup_left m), map_zero]
    obtain ⟨g, rfl⟩ := s g
    refine ⟨g, fun T x o r l h => ?_⟩
    obtain ⟨c, k⟩ := exists_factor s (val₀ x o) fun f h => l ((z f).1 h)
    rw [e T c r ⟨x, o, k, h⟩, k, AlgHom.comp_apply]
  choose g e using this
  choose a j v m k using fun n => Submodule.mem_sup.1 <| C.mem_of_val (J := J ⊔ vanishing U ^ n) (f := g (n + 1) - g n) fun T x o l => by
    obtain ⟨r, h⟩ := total T x o (le_sup_left.trans l)
    rw [map_sub, e n T x o r l h, e _ T x o r ((sup_le_sup_left (Ideal.pow_le_pow_right n.le_succ) _).trans l) h, sub_self]
  obtain ⟨L, lim⟩ := (C.complete radical_vanishing).prec (f := fun n => ∑ i ∈ .range n, v i) fun {i j} l => SModEq.symm <| by
    rw [SModEq.sub_mem, ← Finset.sum_Ico_eq_sub _ l, smul_eq_mul, Ideal.mul_top]
    exact sum_mem fun n h => Ideal.pow_le_pow_right (Finset.mem_Ico.1 h).1 (m n)
  refine ⟨g 0 + L, fun T x o r l h => ?_⟩
  obtain ⟨n, p⟩ := exists_pow_le C o
  have u := (RingHom.sub_mem_ker_iff _).1 (p (by simpa using SModEq.sub_mem.1 (lim n)))
  rw [← e n T x o r (sup_le l p) h, Finset.eq_sum_range_sub g n]
  simp only [map_add, ← u, map_sum, ← k, RingHom.mem_ker.1 (l (j _)), zero_add]

end Sheet

variable (𝔅 U) in
structure IsChart : Prop where
  sheet : Nonempty (𝔅.Sheet U)
  jac : ∃ y, IsUnit (jac U y)

def IsEquation (j : Fin 𝔖.c) (f : 𝔅.O U) : Prop :=
  f ∈ 𝔅.deg U (𝔖.weight j) ∧ ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) o, (∀ i < j, x.t i = 0) → val x o f = x.t j

variable (U) in
def t (j : Fin 𝔖.c) : 𝔅.O U := Classical.epsilon (IsEquation j)

variable (U) in
def ideal : Ideal (𝔅.O U) := .span (.range (t U))

theorem t_zero_iff {s : Set (Fin 𝔖.c)} (l : IsLowerSet s) (h : ∀ i ∈ s, IsEquation i (t U i)) (o : 𝔅.Over U x) :
    Ideal.span (t U '' s) ≤ RingHom.ker (val x o) ↔ ∀ i ∈ s, x.t i = 0 := by
  rw [Ideal.span_le, Set.image_subset_iff]
  refine ⟨fun z i => ?_, fun z i m => ((h i m).2 (.of S) x o fun j k => z j (l k.le m)).trans (z i m)⟩
  induction i using WellFoundedLT.induction with | _ i ih => exact fun m => ((h i m).2 (.of S) x o fun j k => ih j k (l k.le m)).symm.trans (z m)

namespace IsChart
variable (c : 𝔅.IsChart U) {J : Ideal (𝔅.O U)}
include c

theorem exists_unit (n : ℤ) : ∃ u ∈ 𝔅.deg U n, ∃ v ∈ 𝔅.deg U (-n), u * v = 1 := by
  obtain ⟨y, i⟩ := c.jac
  obtain ⟨u, -, m⟩ := exists_zpow (jac_mem y) fun _ _ => (i.map _).ne_zero
  simp only [mul_one] at m
  exact ⟨_, m n, _, m (-n), by simp⟩

theorem exists_mul (m : f ∈ 𝔅.deg U n) : ∃ (g : 𝔅.deg U 0) (u : (𝔅.O U)ˣ), f = u * g := by
  obtain ⟨u, -, v, d, e⟩ := c.exists_unit n
  exact ⟨⟨v * f, by simpa using SetLike.mul_mem_graded d m⟩, .mkOfMulEqOne u v e, by simp [← mul_assoc, e]⟩

theorem le_ker (h : J.IsHomogeneous (𝔅.deg U)) (o : 𝔅.Over U x) : J.comap (algebraMap _ _) ≤ RingHom.ker (val₀ x o) ↔ J ≤ RingHom.ker (val x o) := by
  classical
  refine ⟨fun l f m => ?_, fun l _ m => l m⟩
  rw [← DirectSum.sum_support_decompose (𝔅.deg U) f]
  refine sum_mem fun n _ => ?_
  obtain ⟨g, u, e⟩ := c.exists_mul (DirectSum.decompose (𝔅.deg U) f n).2
  exact e ▸ Ideal.mul_mem_left _ _ (l (x := g) ((J.unit_mul_mem_iff_mem u.isUnit).1 (e ▸ h n m)))

theorem mem_of_val (j : J.IsHomogeneous (𝔅.deg U)) (m : f ∈ 𝔅.deg U n)
    (h : ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) o, J ≤ RingHom.ker (val x o) → val x o f = 0) : f ∈ J := by
  obtain ⟨g, u, rfl⟩ := c.exists_mul m
  exact J.mul_mem_left _ <| c.sheet.some.mem_of_val (J := J.comap (algebraMap _ _)) (f := g) fun S x o l =>
    (u.isUnit.map (val x o)).mul_right_eq_zero.1 ((map_mul ..).symm.trans (h S x o ((c.le_ker j o).1 l)))

theorem isEquation (j : Fin 𝔖.c) : IsEquation j (t U j) := by
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  obtain ⟨u, m, v, m', e⟩ := c.exists_unit (𝔖.weight j)
  have z {T : Test 𝔖.k} {x : 𝔖.Display T} (o : 𝔅.Over U x) :=
    (c.le_ker (Ideal.homogeneous_span _ _ (Set.forall_mem_image.2 fun i l => ⟨_, (ih i l).1⟩)) o).trans (t_zero_iff (isLowerSet_Iio j) ih o)
  obtain ⟨g, h⟩ := c.sheet.some.exists_extend (fun _ x r => (∀ i < j, x.t i = 0) ∧ ∃ o, val x o v * x.t j = r)
    (by rintro _ _ x _ a ⟨z, o, rfl⟩; exact ⟨by simp +contextual [z], o.map a, by simp [val_map o]⟩)
    (by
      rintro _ x _ _ h γ g ⟨z, o, rfl⟩ ⟨-, _, rfl⟩
      have := x.t_smul h j
      rw [(Ideal.span_eq_bot (s := x.t '' Set.Iio j)).2 (Set.forall_mem_image.2 z), Ideal.mem_bot, sub_eq_zero] at this
      rw [val_sl (o.smul h) g, val_smul o m', Display.t_congr (Display.sl_U ..) (Display.sl_V ..), this, mul_mul_mul_comm, zpow_neg, zpow_natCast,
        ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul])
    fun _ _ o l => ⟨_, (z o).1 l, o, rfl⟩
  refine Classical.epsilon_spec ⟨u * g, by simpa using SetLike.mul_mem_graded m g.2, fun S x o l => ?_⟩
  rw [map_mul, ← val₀_apply, h S x o _ ((z o).2 l) ⟨l, o, rfl⟩, ← mul_assoc, ← map_mul, e, map_one, one_mul]

theorem homogeneous (s) : (Ideal.span (t U '' s)).IsHomogeneous (𝔅.deg U) :=
  Ideal.homogeneous_span _ _ (Set.forall_mem_image.2 fun i _ => ⟨_, (c.isEquation i).1⟩)

theorem homogeneous_pow (n : ℕ) : (ideal U ^ n).IsHomogeneous (𝔅.deg U) := by
  induction n with
  | zero => simpa using .top _
  | succ n ih => exact ih.mul (by simpa [ideal] using c.homogeneous .univ)

theorem t_res (c' : 𝔅.IsChart V) (l : V ≤ U) (j) : res l (t U j) - t V j ∈ Ideal.span (t V '' Set.Iio j) :=
  c'.mem_of_val (c'.homogeneous _) (sub_mem (res_mem l (c.isEquation j).1) (c'.isEquation j).1) fun S x o z => by
    rw [t_zero_iff (isLowerSet_Iio j) fun i _ => c'.isEquation i] at z
    rw [map_sub, val_res, (c.isEquation j).2 S x _ z, (c'.isEquation j).2 S x _ z, sub_self]

theorem ideal_le (o : 𝔅.Over U x) : ideal U ≤ RingHom.ker (val x o) ↔ ∀ i, x.t i = 0 := by
  simpa [ideal] using t_zero_iff isLowerSet_univ (fun i _ => c.isEquation i) o

theorem map_ideal (o : 𝔅.Over U x) : (ideal U).map (val x o) = .span (.range x.t) := eq_of_forall_ge_iff fun I => by
  have := c.ideal_le (o.map (Ideal.Quotient.mkₐ _ I))
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  simpa [SetLike.le_def, val_map o, Ideal.Quotient.eq_zero_iff_mem, Set.range_subset_iff] using this

theorem pow_le (o : 𝔅.Over U x) (n : ℕ) : ideal U ^ n ≤ RingHom.ker (val x o) ↔ Ideal.span (.range x.t) ^ n = ⊥ := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, c.map_ideal]

theorem radical_eq : ((ideal U).comap (algebraMap (𝔅.deg U 0) _)).radical = vanishing U := by
  refine le_antisymm ((Ideal.radical_mono fun f m => mem_vanishing.2 fun x o => (c.ideal_le o).2 (by simp) m).trans radical_vanishing.le) fun f m => ?_
  obtain ⟨C⟩ := c.sheet
  obtain ⟨n, p⟩ := C.x.exists_poleLE
  obtain ⟨Q, h⟩ := Display.exists_lies 𝔖 n
  refine ⟨Q, C.mem_of_val fun S x o l => Tube.Locally.eq_zero <| (C.locally o).mono fun T b ⟨a, k, γ, g, _, e⟩ => ?_⟩
  replace e := (val₀_map o b).symm.trans (val₀_eq (Sheet.over_displayAtNearPoint k) _ g e)
  obtain ⟨S', _, _, _, i, ker, P, _, _, _, _, j, y, u, v⟩ := h T (C.displayAtNearPoint a k)
    (fun s => let ⟨t, _, e⟩ := Sheet.exists_point k s; by
      have := congr(($e).g (.id _ _))
      simp only [Display.map_g, AlgHom.id_comp] at this; exact this ▸ p t)
    ((c.ideal_le (Sheet.over_displayAtNearPoint k)).1 ((c.le_ker (pow_one (ideal U) ▸ c.homogeneous_pow 1) _).1 fun f m => by
      rw [← e]; exact (congrArg b (l m)).trans (map_zero _)))
  rw [← AlgHom.comp_apply, e, map_pow]
  refine ker _ (Tube.Locally.eq_zero (k := 𝔖.k) (.of_away fun s => ?_))
  have o := (Sheet.over_displayAtNearPoint k).map i
  obtain ⟨r, ne, w⟩ := exists_over (x := y) (s := s.comp j) (U := U) (by simpa [v, Display.map_smul] using o s)
  refine ⟨j r, ne, fun T' d un => ?_⟩
  replace w := w (.of (Localization.Away r)) (IsScalarTower.toAlgHom ..) (IsLocalization.Away.algebraMap_isUnit r)
  let q : Localization.Away r →ₐ[𝔖.k] T' := IsLocalization.Away.liftAlgHom (f := d.comp j) r un
  have e : q.comp (IsScalarTower.toAlgHom ..) = d.comp j := AlgHom.ext fun _ => IsLocalization.lift_eq _ _
  have := val₀_eq (w.map q) (o.map d) (one_mem _) (h := Gauge.map d u) (by simp only [v, one_smul, Display.map_smul, Display.map_map, e])
  rw [val₀_map o, val₀_map w, val₀_map (Sheet.over_displayAtNearPoint k)] at this
  exact congr($this f).trans ((congrArg q (nil_of_points fun s => val_map w s f ▸ mem_vanishing.1 m _ _).eq_zero).trans (map_zero _))

omit c in
theorem over_basic (m : f ∈ 𝔅.deg U n) (b : 𝔅.rings.IsBasic f V) (o : 𝔅.Over U x) : 𝔅.Over V x ↔ IsUnit (val x o f) := by
  have (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔅.pt (x.map s).pair ∈ V ↔ s (val x o f) ≠ 0 := by
    rw [b, exists_prop_of_true (o s), ← val_map]; exact val_ne_of_pt _ _ (pt_pick ..) m
  exact (forall_congr' this).trans ⟨isUnit_of_points, fun u s => (u.map s).ne_zero⟩

omit c in
theorem _root_.ArthurParameters.Ambient.Setup.Base.Sheet.exists_basic (C : 𝔅.Sheet U) (m : f ∈ 𝔅.deg U n) : ∃ V ≤ U, Nonempty (𝔅.Sheet V) ∧ 𝔅.rings.IsBasic f V := by
  refine ⟨⟨_, C.isOpen (val _ C.above f)⟩, fun _ ⟨s, _, e⟩ => C.mem.2 ⟨s, e⟩, ⟨C.away (val _ C.above f)⟩, fun z => ⟨?_, fun ⟨u, n⟩ => ?_⟩⟩
  · rintro ⟨s, n, rfl⟩; exact ⟨C.above s, (val_ne_of_pt _ (C.above.map s) (pt_pick ..) m).2 (by rwa [val_map])⟩
  · obtain ⟨s, rfl⟩ := C.mem.1 u; exact ⟨s, val_map _ s f ▸ (val_ne_of_pt _ _ (pt_pick ..) m).1 n, rfl⟩

theorem exists_basic (m : f ∈ 𝔅.deg U n) : ∃ V, 𝔅.IsChart V ∧ 𝔅.rings.IsBasic f V :=
  let ⟨V, l, s, b⟩ := c.sheet.some.exists_basic m; let ⟨y, u⟩ := c.jac; ⟨V, ⟨s, _, res_jac l y ▸ u.map _⟩, b⟩

theorem of_basic (m : f ∈ 𝔅.deg U n) (b : 𝔅.rings.IsBasic f V) : 𝔅.IsChart V :=
  let ⟨_, c, b'⟩ := c.exists_basic m; (SetLike.ext fun z => (b' z).trans (b z).symm) ▸ c

theorem exists_away (l : V ≤ U) {f : 𝔅.deg U 0} (b : 𝔅.rings.IsBasic f.1 V) (n : ℕ) : ∃ (S : Test 𝔖.k) (φ : 𝔅.deg U 0 →ₐ[𝔖.k] S),
    (∀ f ∈ vanishing U, IsNilpotent (φ f)) ∧ (∀ g, ∃ (m : ℕ) (a : _), g * φ f ^ m = φ a) ∧ (∀ a, φ a = 0 → ∃ m : ℕ, f.1 ^ m * a ∈ ideal U ^ n) ∧
      ∀ (T : Test 𝔖.k) x o, (∃ c : S →ₐ[𝔖.k] T, val₀ x o = c.comp φ) ↔ ∃ o, ideal V ^ n ≤ RingHom.ker (val x o) := by
  let J := (ideal U ^ n).comap (algebraMap (𝔅.deg U 0) _)
  have r : vanishing U ≤ J.radical := c.radical_eq ▸ Ideal.radical_le_radical_iff.2 fun _ m => ⟨n, Ideal.le_comap_pow _ _ (Ideal.pow_mem_pow m n)⟩
  obtain ⟨S, q, s, ker, nil⟩ := c.sheet.some.exists_quotient r
  let i := IsScalarTower.toAlgHom 𝔖.k S (Localization.Away (q f))
  refine ⟨.of (Localization.Away (q f)), i.comp q, fun g m => (nil g m).map i, fun g => ?_, fun a z => ?_, fun T x o => ?_⟩
  · exact (IsLocalization.Away.surj (q f) g).imp fun _ => s.exists.1
  · obtain ⟨m, e⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away (q f)) (q f) (a := q a) (z.trans (map_zero _).symm)
    rw [mul_zero, ← map_pow, ← map_mul] at e; exact ⟨m, (ker _).1 e⟩
  have k (v : 𝔅.Over V x) := ((c.of_basic f.2 b).pow_le v n).trans ((c.le_ker (c.homogeneous_pow n) o).trans (c.pow_le o n)).symm
  refine ⟨fun ⟨d, e⟩ => ⟨(over_basic f.2 b o).2 ?_, (k _).2 fun g m => ?_⟩, fun ⟨v, z⟩ => ?_⟩
  · rw [← val₀_apply, e]; exact (IsLocalization.Away.algebraMap_isUnit (q f)).map d
  · simp [e, (ker g).2 m]
  · obtain ⟨d, e⟩ := exists_factor s (val₀ x o) fun f h => (k v).1 z ((ker f).1 h)
    have u := (over_basic f.2 b o).1 v
    rw [← val₀_apply, e, AlgHom.comp_apply] at u
    exact ⟨IsLocalization.Away.liftAlgHom (q f) u, by rw [e]; ext; simp [i]⟩

theorem kernel (l : V ≤ U) {f a : 𝔅.deg U 0} (b : 𝔅.rings.IsBasic f.1 V) {n : ℕ} (h : res l a ∈ ideal V ^ n) : ∃ m : ℕ, f.1 ^ m * a ∈ ideal U ^ n := by
  obtain ⟨S, φ, nil, -, k, i⟩ := c.exists_away l b n
  refine k a (Tube.Locally.eq_zero ((c.sheet.some.exists_display φ nil).mono fun T d ⟨x, o, e⟩ => ?_))
  obtain ⟨v, z⟩ := (i T x o).1 ⟨d, e⟩
  exact congr($e a).symm.trans (by simpa using z h)

theorem fraction (l : V ≤ U) {f : 𝔅.deg U 0} (b : 𝔅.rings.IsBasic f.1 V) (n : ℕ) (g : 𝔅.deg V 0) :
    ∃ m : ℕ, ∃ a ∈ 𝔅.deg U 0, res l f ^ m * g - res l a ∈ ideal V ^ n := by
  obtain ⟨S, φ, nil, k, -, i⟩ := c.exists_away l b n
  obtain ⟨r, e⟩ := c.sheet.some.descend (fun _ x r => ∃ o, val₀ x o g = r) (by rintro _ _ _ _ a ⟨o, rfl⟩; exact ⟨_, val_map o a g⟩)
    (by rintro _ _ _ _ _ _ m ⟨o, rfl⟩ ⟨o', rfl⟩; rw [val₀_eq o o' m rfl]) φ nil fun T d x o e => ⟨_, ((i T x o).1 ⟨d, e⟩).1, rfl⟩
  obtain ⟨m, a, k⟩ := k r
  have c' := c.of_basic f.2 b
  refine ⟨m, a, a.2, c'.mem_of_val (c'.homogeneous_pow n) (res₀ l f ^ m * g - res₀ l a).2 fun T x o z => ?_⟩
  obtain ⟨d, h⟩ := (i T x (o.mono l)).2 ⟨o, z⟩
  have u (a : 𝔅.deg U 0) : val x (o.mono l) a = d (φ a) := congr($h a)
  simp [u, ← k, ← e T d _ ⟨x, _, h, o, rfl⟩, mul_comm]

end IsChart

theorem Sheet.exists_chart (C : 𝔅.Sheet U) {z} (m : z ∈ U) : ∃ V, z ∈ V ∧ 𝔅.IsChart V := by
  obtain ⟨y, x, o, rfl, n⟩ := C.exists_jac m
  obtain ⟨V, l, s, b⟩ := C.exists_basic (jac_mem y)
  obtain ⟨u, e, -⟩ := exists_zpow (res_mem l (jac_mem y)) fun x o => val_res o l _ ▸ ((IsChart.over_basic (jac_mem y) b _).1 o).ne_zero
  exact ⟨V, over_iff.1 ((IsChart.over_basic (jac_mem y) b o).2 n.isUnit), s, _, u, e.trans (res_jac l y)⟩

end ArthurParameters.Ambient.Setup.Base
