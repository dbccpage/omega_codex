import Gln.ArtinConjecture.AllFields.PatchedComplexes.Intertwining.PrincipalValue
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.SimpleRoot
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Topology
namespace ArtinAllFields.Cx.IntertwiningIntegral₃
open Filter Lc Ch
open HeckeOperators (put)
open BruhatCochains (big blk beta)
variable {N : ℕ} {i j : Fin N} (ne : i ≠ j)

section
variable {F : Type} [NormedField F] (x y : F)
theorem big_low : big ne x * BruhatCochains.low ne y = big ne (x - y) := Units.ext <| by
  show blk i j x _ _ _ * blk i j _ _ y _ = blk i j (x - y) _ _ _
  rw [← mul_one (_ * _), ← mul_one (blk i j (x - y) _ _ _)]
  ext r s; simp only [mul_assoc, BruhatCochains.blk_mul ne, if_true, if_neg ne.symm]; split_ifs <;> ring

theorem big_add : big ne (x - y) * (big ne 0)⁻¹ * big ne y = big ne x := by
  rw [show big ne y = big ne 0 * BruhatCochains.low ne (-y) by simp [big_low], mul_assoc, inv_mul_cancel_left, big_low]; simp

theorem tri_zero (ij : i.1 + 1 = j) : BruhatCochains.Tri (1⁻¹ * (big ne x * big ne 0)).val fun l => if l = i then -1 else if l = j then (-1)⁻¹ else 1 := by
  rw [inv_one, one_mul]
  show BruhatCochains.Tri (blk i j x _ _ _ * blk i j (0 : F) _ _ _) _
  rw [← mul_one (blk i j (0 : F) _ _ _)]
  refine ⟨fun r s lt => ?_, fun r => ?_⟩ <;> simp only [BruhatCochains.blk_mul ne, if_true, if_neg ne.symm, Matrix.one_apply] <;> split_ifs <;> first | omega | simp
end

variable {p a : ℕ} [hp : Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)} {v : Pl K}
  {δ δ' : Fin N → (Af K)ˣ →* Rˣ} {f : GA K N → R} {A : Set (Pos K)}

variable (v) in
def op (f : GA K N → R) (x : GA K N) : R := pv fun y => f (x * put v (big ne y))

theorem op_eq : op (R := R) ne v = locOp {v} (op ne v · 1) := by funext f x; simp [op, locOp, HeckeOperators.part_singleAt₂]

theorem unif_line (hf : f ∈ X.ps R S δ) (g) : Unif fun y => f (g * put v (big ne y)) := by
  have c : Continuous (big (F := v.adicCompletion K) ne) := BruhatCochains.continuous_sl ne _ continuous_id continuous_const continuous_const continuous_const
  have t := ((((BruhatCochains.continuous_localEmbedding₄ v).comp (c.mul_const (big ne 0)⁻¹)).const_mul g).mul_const g⁻¹).tendsto' 0 1 (by simp)
  obtain ⟨e, pos, h⟩ := (Metric.nhds_basis_closedBall (x := (0 : v.adicCompletion K))).eventually_iff.1 (t.eventually hf.2.2.1)
  refine mem_of_superset (Ioc_mem_nhdsGT pos) fun _ m x y l => Eq.trans ?_ (h (mem_closedBall_zero_iff.2 (l.trans m.2)) _)
  simp only [← big_add ne x y, Function.comp_apply, map_mul, mul_assoc, inv_mul_cancel_left]

variable (p a S v δ) in
structure Hyp : Prop where
  mem : v ∈ S
  zero : (p : R) ^ a = 0
  deep : Deep (v.adicCompletion K) R (p ^ a)
  root : ∀ l (z : (v.adicCompletion K)ˣ), z.1 ^ p ^ a = 1 → δ l (BruhatCochains.localIdele v z) = 1
  tame : ∀ l (z : (v.adicCompletion K)ˣ), ‖z.1 + 1‖ < 1 → δ l (BruhatCochains.localIdele v z) = 1

theorem tame_of_pow {e : ℕ} (odd : Odd e) (he : ‖(e : v.adicCompletion K)‖ = 1) (pow : ∀ l x, δ l x ^ e = 1) (l) (z : (v.adicCompletion K)ˣ)
    (h : ‖z.1 + 1‖ < 1) : δ l (BruhatCochains.localIdele v z) = 1 := by
  obtain ⟨y, -, hy⟩ := Loc.IwahoriCompletions.exists_root he (u := -z) (by rwa [Units.val_neg, ← neg_add', norm_neg])
  rw [← neg_neg z, ← hy, ← odd.neg_pow, map_pow, map_pow, pow]

include X in
theorem Hyp.of_norm (mem : v ∈ S) (zero : (p : R) ^ a = 0) (norm : p ^ a * p ^ a ∣ Ideal.absNorm v.asIdeal - 1)
    (pow : ∀ l x, δ l x ^ p ^ a = 1) : Hyp p a S v δ := by
  have := Loc.IwahoriCompletions.finite_res v
  rw [← Loc.IwahoriCompletions.card_units v] at norm
  obtain ⟨ζ, m, h⟩ := (Loc.IwahoriCompletions.isRes v).root norm
  have n := (Loc.IwahoriCompletions.isRes v).norm (dvd_of_mul_left_dvd norm)
  refine ⟨mem, zero, ⟨n, by simpa using zero, ζ, IsPrimitiveRoot.coe_units_iff.2 h⟩, fun l z e => ?_, tame_of_pow (hp.1.odd_of_ne_two X.odd).pow n pow⟩
  obtain ⟨k, -, rfl⟩ := h.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity' _ _).2 e)
  obtain ⟨z, -, rfl⟩ := Loc.mem_powUnits.1 m
  simp only [map_pow, pow, one_pow]

namespace Hyp
variable (H : Hyp p a S v δ)
include H
include X in
theorem eps_one : BruhatCochains.epsAt p R v = 1 := MonoidHom.ext fun x => Units.ext <| sub_eq_zero.1 <| zero_dvd_iff.1 <|
  H.zero ▸ X.dvd_eps {v} (m := a) (by rintro _ rfl; exact H.deep.root) (BruhatCochains.localIdele v x)

theorem beta_one {z} (m : ∀ l, δ l (BruhatCochains.localIdele v z) = 1) : beta i j X v δ z = 1 := by
  have (l : Fin N) : BruhatCochains.mu X v δ l z = 1 := by unfold BruhatCochains.mu; split_ifs <;> simp [H.eps_one X, m]
  simp only [beta, MonoidHom.comp_apply, MonoidHom.div_apply, this, div_one, map_one]

theorem beta_root (z : (v.adicCompletion K)ˣ) (e : z.1 ^ p ^ a = 1) : beta i j X v δ z = 1 := H.beta_one X fun l => H.root l z e

theorem beta_tame (z : (v.adicCompletion K)ˣ) (e : ‖z.1 + 1‖ < 1) : beta i j X v δ z = 1 := H.beta_one X fun l => H.tame l z e

variable (ij : i.1 + 1 = j)
include ij

theorem far (hf : f ∈ X.ps R S δ) (g) :
    ∀ᶠ r in atTop, ∀ y : (v.adicCompletion K)ˣ, r < ‖y.1‖ → f (g * put v (big ne y.1)) = beta i j X v δ y * f g := by
  have := (BruhatCochains.line_mem X H.mem ne ij hf g).2
  rw [← Metric.cobounded_eq_cocompact] at this
  obtain ⟨r, -, h⟩ := hasBasis_cobounded_norm.eventually_iff.1 this
  exact (eventually_ge_atTop r).mono fun _ l y m => by simpa only [BruhatCochains.line, BruhatCochains.tail_unit, mul_comm (f g)] using h (l.trans m.le)

theorem hasPrincipalValue (hf : f ∈ X.ps R S δ) (g) : IsPrincipalValue (fun y => f (g * put v (big ne y))) (op ne v f g) :=
  H.deep.hasPrincipalValue (H.beta_root X) (unif_line ne X hf g) (H.far ne X ij hf g)

theorem op_op (hf : f ∈ X.ps R S δ) : op ne v (op ne v f) = f := funext fun g => IsPrincipalValue.eq <| by
  have e (y) : (∏ l, BruhatCochains.mu X v δ l (if l = i then y else if l = j then y⁻¹ else 1) : Rˣ) = beta i j X v δ y := by
    rw [Fintype.prod_eq_mul i j ne fun l k => by simp [k.1, k.2]]; simp [beta, ne.symm, div_eq_mul_inv]
  refine H.deep.invol (H.beta_root X) (unif_line ne X hf g) (H.far ne X ij hf g) (H.beta_tame X) (fun x => ?_) (fun x y => ?_)
    (fun _ => unif_line ne X hf _) fun _ => H.hasPrincipalValue ne X ij hf _
  · rw [mul_assoc, ← map_mul, BruhatCochains.principalSeries_mul_localEmbedding X H.mem hf (tri_zero ne x ij), e, H.beta_tame X _ (by simp), map_one, mul_one, one_mul]
  · rw [BruhatCochains.principalSeries_mul_localEmbedding X H.mem hf (BruhatCochains.tri_far ne ij y), e, mul_assoc g, ← map_mul, big_low]

omit H ij in
theorem _root_.ArtinAllFields.Cx.IntertwiningIntegral₃.op_zero {g} (h : ∀ b, f (g * put v b) = 0) : op ne v f g = 0 := IsPrincipalValue.eq (by simp [IsPrincipalValue, Int, h])

theorem op_mem (rf : IsReflect S δ δ' v i j) (hf : f ∈ X.ps R S δ) : op ne v f ∈ X.ps R S δ' := by
  have eqv (g) (h : BorelIwasawa.standardFlagStabilizer p N S) : op ne v f (g * h) = BorelIwasawa.chi X S δ' h • op ne v f g := by
    obtain ⟨r, b, -, e, l⟩ := BruhatCochains.line_mul X H.mem ne ij rf hf h
    rw [e, H.eps_one X, MonoidHom.one_apply, inv_one, mul_one]
    refine Eq.trans (congrArg pv (funext fun y => (congrArg (·.1 y) (l g)).trans ?_))
      (((H.hasPrincipalValue ne X ij hf g).aff (BruhatCochains.aff i j v b).2.ne_zero (BruhatCochains.aff i j v b).1).mul r.1).eq
    exact congrArg (fun y => r.1 * f (g * put v (big ne y))) (by rw [BruhatCochains.frame_apply] <;> ring)
  obtain ⟨-, u, s, C, c, z⟩ := hf
  refine ⟨fun x b t h g => ?_, fun b m g => congrArg pv (funext fun y => ?_), s.mono fun x h g => by simp only [op, mul_assoc, h],
    C, c, fun g m => op_zero ne fun b => z _ (by simpa [HeckeOperators.part_singleAt₂, H.mem])⟩
  · have m : part S b ∈ BorelIwasawa.standardFlagStabilizer p N S := BorelIwasawa.part_mem_stb_of_mem_borel ((BorelIwasawa.isTri_iff X).1 h).1
    have := eqv (x * part S g) ⟨_, m⟩
    rw [BorelIwasawa.chi_eq X (h := ⟨_, m⟩) (BorelIwasawa.isTri_part X (BorelIwasawa.isTri_part X h S) S), BorelIwasawa.wt_part, BorelIwasawa.wt_part] at this
    simpa only [map_mul, part_part, Set.inter_self, mul_assoc, Units.smul_def] using this
  · rw [mul_assoc, HeckeOperators.mul_singleAt_comm (by simp [H.mem]), ← mul_assoc, u b m]

theorem isMap (rf : IsReflect S δ δ' v i j) (hA : X.IsSupp (S \ {v}) A) : (X.ord S δ A R).IsMap (X.ord S δ' A R) id id (op ne v) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ a _ b => funext fun g => ((H.hasPrincipalValue ne X ij a g).add (H.hasPrincipalValue ne X ij b g)).eq,
    fun r _ a => funext fun g => ((H.hasPrincipalValue ne X ij a g).mul r).eq⟩
  eqv _ _ _ _ _ := funext fun g => by simp only [op, Side.sys_ρ, mul_assoc, id]
  sub _ _ _ := H.op_mem ne X ij rf
  null _ _ _ _ z g m := op_zero ne fun b => z _ fun F sh => HeckeOperators.allows_mul_put X (by simp) hA (m F (by rwa [List.map_id])) b

theorem op_hecke (lev : IsLev p S) (rf : IsReflect S δ δ' v i j) (hf : f ∈ X.ps R S δ) {w} (hw : w ∉ S) (k) :
    op ne v (heckeP w k f) = heckeP w k (op ne v f) := by
  rw [(HeckeOperators.sph_of lev hw hf.2.1).heckeP R, (HeckeOperators.sph_of lev hw (H.op_mem ne X ij rf hf).2.1).heckeP R]
  refine funext fun g => IsPrincipalValue.eq ?_
  have c (x y) : g * put v x * put w y = g * put w y * put v x := by
    rw [mul_assoc, HeckeOperators.mul_singleAt_comm (HeckeOperators.evG_put_of_ne (ne_of_mem_of_not_mem H.mem hw).symm), mul_assoc]
  simp only [HeckeOperators.hp_apply, c]
  exact (IsPrincipalValue.sum _ fun _ => H.hasPrincipalValue ne X ij hf _).mul _
end Hyp

open CategoryTheory Pat

variable (p S) in
def Same (C C' : StChains K R) : Prop := ∃ f : C.Y ≅ C'.Y, ∀ a : StName p R S S, C.op a ≫ f.hom = f.hom ≫ C'.op a

theorem same_reflect [NeZero N] (H : Hyp p a S v δ) (H' : Hyp p a S v δ') (ij : i.1 + 1 = j) (lev : IsLev p S) (rf : IsReflect S δ δ' v i j)
    (rf' : IsReflect S δ' δ v i j) (hA : X.IsSupp (S \ {v}) A) {c} (hc : X.IsKernel c) : Same p S (Pat.ord X S δ A c) (Pat.ord X S δ' A c) := by
  have ne : i ≠ j := by omega
  let φ (δ δ' : Fin N → (Af K)ˣ →* Rˣ) := (isDG_ordinaryChains X S δ A).toHom (isDG_ordinaryChains X S δ' A) (Sys.map _ _ id (op ne v))
  have inv {δ δ'} (H : Hyp p a S v δ) (m : (X.ord S δ A R).IsMap (X.ord S δ' A R) id id (op ne v))
      (m' : (X.ord S δ' A R).IsMap (X.ord S δ A R) id id (op ne v)) : φ δ δ' ≫ φ δ' δ = 𝟙 _ := by
    rw [← IsDifferentialGraded.toHom_comp _ _ _ (m.isHom X.valid_sys X.valid_sys) (m'.isHom X.valid_sys X.valid_sys), ← IsDifferentialGraded.toHom_id]
    refine congrArg _ (Sys.hom_ext fun s n f hf => ?_)
    rw [LinearMap.comp_apply, m.map_of hf, List.map_id, m'.map_of (s := s) (m.sub s n f hf), List.map_id, H.op_op ne X ij hf]; rfl
  have m := H.isMap ne X ij rf hA
  have m' := H'.isMap ne X ij rf' hA
  have hom := m.isHom X.valid_sys X.valid_sys
  have sA : X.IsSupp S A := fun I m J s => hA I m J fun w k => s w k.1
  have comm {f : Module.End R (X.ord S δ A R).Ch} {g : Module.End R (X.ord S δ' A R).Ch} (hf : IsHom 0 ⇑f) (hg : IsHom 0 ⇑g) (e : Sys.map _ _ id (op ne v) ∘ₗ f = g ∘ₗ Sys.map _ _ id (op ne v)) :
      (isDG_ordinaryChains X S δ A).toHom (isDG_ordinaryChains X S δ A) f ≫ φ δ δ' = φ δ δ' ≫ (isDG_ordinaryChains X S δ' A).toHom (isDG_ordinaryChains X S δ' A) g := by
    rw [← IsDifferentialGraded.toHom_comp _ _ _ hf hom, ← IsDifferentialGraded.toHom_comp _ _ _ hom hg, e]
  refine ⟨⟨φ δ δ', φ δ' δ, inv H m m', inv H' m' m⟩, ?_⟩
  rintro (⟨T, le, lv, la, h⟩ | ⟨w, hw, k⟩)
  · have z := Side.isStdZ lv ⟨a, H.zero⟩ hc h
    have o (δ : Fin N → (Af K)ˣ →* Rˣ) : X.IsOrd T (X.ord S δ A R) := Side.IsPair.mono (.sys _ _ sA) le lv.finite isLv_congruence_group
    refine comm (z.isHom (o δ)) (z.isHom (o δ')) ?_
    have m := H.isMap ne X ij rf hA
    rw [op_eq] at m ⊢
    exact (z.natural (o δ) (o δ') (Set.singleton_subset_iff.2 (le H.mem)) m m).symm
  · have t (δ : Fin N → (Af K)ˣ →* Rˣ) : (X.ord S δ A R).IsMap (X.ord S δ A R) id id (heckeP w k) := X.isMap_hecke lev hw sA k
    refine comm ((t δ).isHom X.valid_sys X.valid_sys) ((t δ').isHom X.valid_sys X.valid_sys) (Sys.hom_ext fun s n f hf => ?_)
    rw [Cx.hecke, Cx.hecke, LinearMap.comp_apply, LinearMap.comp_apply, m.map_of hf, (t δ).map_of hf, m.map_of ((t δ).sub s n f hf), (t δ').map_of (m.sub s n f hf),
      H.op_hecke ne X ij lev rf hf hw]

theorem ord_congr (h : ∀ i x, δ' i (part S x) = δ i (part S x)) (c) : Pat.ord X S δ' A c = Pat.ord X S δ A c := by
  have w : X.wt S δ' = X.wt S δ := MonoidHom.ext fun t => by simp only [BorelIwasawa.wt_apply, h]
  have e : X.principalSeriesAt R S δ' = X.principalSeriesAt R S δ := by simp only [Side.principalSeriesAt, w]
  have dg (π : Submodule R (GA K N → R)) : IsDifferentialGraded R (X.sys (coef S (cong p K N) π) A).Ch := X.valid_sys.isDifferentialGraded₂
  exact congrArg (fun π => (⟨(dg π).cx, fun T la => (dg π).toHom _ (X.zeta T c la _), fun v k => (dg π).toHom _ (Cx.hecke v k _)⟩ : StChains K R)) e

variable (p) in
theorem main (n a : ℕ) : StageSwap p (n + 1) a (a + a) := by
  intro K R _ _ _ _ X S v δ δ' A c s h _ hv hA hc zero pow norm e
  let D (s : Equiv.Perm (Fin (n + 1))) (i) : (Af K)ˣ →* Rˣ := (δ i).comp (part (S \ {v})) * (δ (s i)).comp (part {v})
  replace pow (i x) : δ i x ^ p ^ a = 1 := DFunLike.congr_fun (pow i) x
  have H (s) : Hyp p a S v (D s) := .of_norm X hv zero (pow_add p a a ▸ norm.symm.dvd') fun l x => by simp [D, mul_pow, pow]
  have rf (s) (i : Fin n) : IsReflect S (D s) (D (s * Equiv.swap i.castSucc i.succ)) v i.castSucc i.succ := by
    constructor <;> simp [D, part_part, hv]
  rw [ord_congr X (δ := D s) (δ' := δ') fun i x => by simp [e, D, part_part, hv, Set.inter_eq_left.2 (Set.diff_subset (s := S))]]
  suffices Same p S (Pat.ord X S (D s) A c) (Pat.ord X S δ A c) from let ⟨f, h⟩ := this; ⟨.ofIso f, fun a => CyclicPatchedModules.inter_mat (h a)⟩
  clear e
  induction s using Submonoid.induction_of_closure_eq_top_right (Equiv.Perm.mclosure_swap_castSucc_succ n) with
  | one =>
    rw [ord_congr X (δ' := D 1) (δ := δ) fun i x => (map_mul (δ i) _ _).symm.trans (congrArg _ (idele_ext fun w => by
      by_cases a : w ∈ S <;> by_cases b : w = v <;> simp [a, b, hv]))]
    exact ⟨.refl _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | mul_right s _ m ih =>
    obtain ⟨i, rfl⟩ := m
    obtain ⟨g, hg⟩ := ih
    obtain ⟨f, hf⟩ := same_reflect X (H _) (H s) rfl h.lev (by simpa using rf (s * Equiv.swap i.castSucc i.succ) i) (rf s i) hA hc
    exact ⟨f ≪≫ g, fun a => by rw [Iso.trans_hom, ← Category.assoc, hf, Category.assoc, hg, Category.assoc]⟩

end ArtinAllFields.Cx.IntertwiningIntegral₃
