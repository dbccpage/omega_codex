import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist.Operators
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TwistedLineCharacter
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.Cx (Af Pl IsClassFn IsLev Side)
open Sh (Oper)
open Sh.Oper Sh.ExactFreeChains
open Sh.ChartTwist (Conj classFn_inv)
open _root_.ArtinAllFields.EF.Op.DualOperator (tw_tsub tc)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} {𝔬 : FieldChoices 𝔨 𝔫} {A ι : Type} [Fintype ι] [CommRing A]
  [Algebra ℤ_[p] A] {L M : Set (Pl 𝔫.K)} {χ : (Af 𝔫.K)ˣ →* Aˣ}

open _root_.ArtinAllFields.Cx Lc in
theorem cls_mono (c : IsClassFn L χ) (le : L ⊆ M) : IsClassFn M χ := ⟨c.1, c.2, fun x u h => by
  have := c.unram x (ArtinAllFields.Cx.part Mᶜ u) fun v _ => by rw [valuation_part]; split_ifs with m; exacts [h v m, rfl]
  rwa [part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 le)] at this⟩

theorem untwist (c : IsClassFn L χ) {Z Z' : Oper n A 𝔫.X L} (h : twistBy χ Z' = Z) : twistBy χ⁻¹ Z = Z' := by
  rw [← h, ← twistBy_mul _ c (classFn_inv c), mul_inv_cancel χ, twistBy_one]

theorem conj_twist (c : IsClassFn L χ) (Z : Oper n A 𝔫.X L) : Conj χ Z (twistBy χ⁻¹ Z) := by
  obtain ⟨Z', h⟩ := Sh.ChartTwist.exists_conj c Z
  rwa [untwist c (Z' := Z')]
  exact twistBy_eq fun C => ⟨_, tw_tsub _ C.π c, LinearMap.congr_fun (h C (tc χ C) .id ⟨c, rfl, fun f m =>
    EF.Op.DualOperator.mem_tsub.2 (by simpa only [LinearMap.id_apply, ← Units.smul_def, inv_smul_smul] using m)⟩)⟩

variable (nil : IsNilpotent (p : A))
include nil

theorem twist_flip (lev : IsLev p L) (c : IsClassFn L χ) (Z : Oper n A 𝔫.X L) : twistBy χ Z.flip = (twistBy χ⁻¹ Z).flip := by
  have e := EF.Op.DualOperator.isClassFn_epsPow 𝔫.X lev nil (1 - n)
  rw [flip_eq, flip_eq, twistBy_dual _ c, ← twistBy_mul _ e (classFn_inv c), ← twistBy_mul _ (classFn_inv c) e, mul_comm χ⁻¹]

variable [Algebra (Witt p) A] {u : A} {b : ι → A}

variable (n) in
theorem twistBy_gop_eq_smul_add_sum {U} (h : Th.Adm 𝔬 L M U) (c : IsClassFn L χ) (near : ∀ a, U a → χ a - u ∈ Ideal.span (.range b)) (k) : ∃ Z : ι → Oper (n + 1) A 𝔫.X L,
    twistBy χ⁻¹ (Th.idelicThetaOperator 𝔬 A n L M U (LaurentRing₃.coeff k)) = u • Th.idelicThetaOperator 𝔬 A n L M U (LaurentRing₃.coeff k) + ∑ t, b t • Z t := by
  have z := h.isZeta nil (𝔬.nonempty_cyc A nil).some n
  rw [Th.gop_eq_zop_ker nil]
  generalize Th.ker (𝔬.nonempty_cyc A nil).some n = κ, Th.chi (𝔬.nonempty_cyc A nil).some = ξ at z ⊢
  obtain ⟨C, e⟩ : ∃ C : A →+* LaurentRing₃ A, ∀ r a, LaurentRing₃.coeff k (C r * a) = r * LaurentRing₃.coeff k a := ⟨HahnSeries.C, fun r a => HahnSeries.coeff_single_zero_mul⟩
  have cM : IsClassFn M χ := cls_mono c h.le
  have zs (s : A → A) : EF.Op.IsZeta 𝔫.X M ξ κ (Th.fn A U * fun x => C (s (χ x))) := by
    rw [mul_comm]; simpa only [mul_one, Pi.mul_def] using z.mul (Th.cls_comp cM fun u => C (s u)) 1
  let Z (s : A → A) := Th.stageThetaOperator 𝔫.X L M κ (Th.fn A U * fun x => C (s (χ x))) (LaurentRing₃.coeff k)
  have lin (r : A) (s t) : Z (r • s + t) = r • Z s + Z t := by
    simp only [Z]
    rw [← (Th.isLinearMap_zop (zs s) h.le).map_smul, ← show (LaurentRing₃.coeff k).comp (.mulLeft (C r)) = r • LaurentRing₃.coeff k from AddMonoidHom.ext (e r), ← Th.zop_smul_add (zs s) h.le _ (zs t).cls]
    refine congrArg (Th.stageThetaOperator 𝔫.X L M κ · (LaurentRing₃.coeff k)) (funext fun x => ?_)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]; ring
  choose! s hs using fun r : A => (Ideal.mem_span_range_iff_exists_fun (v := b) (x := r - u)).1
  have sum (T : Finset ι) : Z (∑ t ∈ T, b t • (s · t)) = ∑ t ∈ T, b t • Z (s · t) := by
    induction T using Finset.induction with
    | empty => simpa using lin 1 0 0
    | insert t T m ih => rw [Finset.sum_insert m, Finset.sum_insert m, lin, ih]
  refine ⟨fun t => Z (s · t), (untwist c (Z' := Z id) (twistBy_eq fun D => ⟨_, tw_tsub _ D.π c, fun x => ?_⟩)).trans ?_⟩
  · rw [Th.ch_zop_eq_coeff z h.le, Th.ch_zop_eq_coeff (zs id) h.le]
    exact (LinearMap.congr_fun (z.twist (LaurentRing₃.coeff k) (isOrd h.le z.lev (tc χ D)) (isOrd h.le z.lev D) (ξ := (Units.coeHom A).comp χ) (Th.cls_comp cM Units.val)
      (Th.cls_comp cM fun u => C u) (fun _ => e _) ((tw_tsub _ D.π c).sys _)) x).symm
  rw [show Th.stageThetaOperator 𝔫.X L M κ (Th.fn A U) (LaurentRing₃.coeff k) = Z 1 by simp [Z, Pi.mul_def], ← sum, ← lin]
  refine congrArg (Th.stageThetaOperator 𝔫.X L M κ · (LaurentRing₃.coeff k)) (funext fun x => ?_)
  by_cases m : U x
  · simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (b _), hs _ (near x m), Pi.one_apply, mul_one, add_sub_cancel, id]
  · simp [Th.fn, m]

variable (n) (dual : Bool) {c : ThetaCoefficientIndex F} (lev : IsLev p L) (h : Mod 𝔬.X c.S ∧ L ⊆ 𝔫.lev c.S 0)
include lev h

theorem conj_op (cl : IsClassFn L χ) (near : ∀ a, 𝔫.limCl c.S (fun _ => a) / c.g ∈ c.U → (cond dual χ⁻¹ χ) a - u ∈ Ideal.span (.range b)) : ∃ Z : ι → Oper (n + 1) A 𝔫.X L,
    Conj χ ((cond dual 𝔬.raw.dual 𝔬.raw).op A n L c) (u • (cond dual 𝔬.raw.dual 𝔬.raw).op A n L c + ∑ t, b t • Z t) := by
  have a := Th.adm_fixed 𝔬 h.1 lev h.2
  cases dual <;> simp only [cond_true, cond_false, OperatorMeasure.dual, dualOp, Th.op_eq] at near ⊢
  · exact (twistBy_gop_eq_smul_add_sum n nil a cl near c.k).imp fun Z e => by rw [← e]; exact conj_twist cl _
  obtain ⟨Z, e⟩ := twistBy_gop_eq_smul_add_sum n nil a (classFn_inv cl) near c.k
  replace e := congrArg Sh.Oper.flip e
  simp only [← twist_flip nil lev (classFn_inv cl), map_add, map_sum, map_smul] at e
  exact ⟨fun t => (Z t).flip, by rw [← e]; exact conj_twist cl _⟩

theorem push_op {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] [Algebra (Witt p) A'] (φ : A →+* A') (w : φ.comp (algebraMap (Witt p) A) = algebraMap _ _) :
    (((cond dual 𝔬.patchedTheta.dual 𝔬.patchedTheta).op A n L c).push φ L - (cond dual 𝔬.raw.dual 𝔬.raw).op A' n L c).Null := by
  have a : ((𝔬.patchedTheta.op A n L c).push φ L - 𝔬.raw.op A' n L c).Null := by
    have z := (Th.adm_fixed 𝔬 h.1 lev h.2).isZeta (Th.Im.nil nil) (𝔬.nonempty_cyc _ (Th.Im.nil nil)).some n
    have a := (Th.adm_fixed 𝔬 h.1 lev h.2).push (n := n) (Th.Im.nil nil) (φ.comp (Th.Im.ι p A)) w 1 c.k
    rw [Th.coeffReading_one, Th.coeffReading_one, Th.gop_eq_zop_ker (Th.Im.nil nil), Th.push_zop_eq_zop_comp z h.2 _ _ le_rfl] at a
    rw [Th.zet_op_eq_push_raw_op, Th.op_eq, Th.op_eq, Th.gop_eq_zop_ker (Th.Im.nil nil), Th.push_zop_eq_zop_comp z h.2 _ _ le_rfl, Th.push_zop_eq_zop_comp z h.2 _ _ le_rfl]
    exact a
  cases dual <;> simp only [cond_true, cond_false, OperatorMeasure.dual, dualOp]
  · exact a
  · rw [push_flip _ lev nil φ lev subset_rfl, ← map_sub]; exact a.flip

end ArtinAllFields.EF.MC.TwistedLineCharacter
