import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open Filter MC
open Pat (StageIndex₂ StageUltrafilter₃)
open Sh (Oper)
variable {p N : ℕ} [Fact p.Prime] {W : Type} [CommRing W]

section
open _root_.ArtinAllFields.Cx
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra W R] {X : Side p K} {S T : Set (Pl K)} {Z : Oper N R X S}

variable (W Z) in
structure IsStageLetterOperator : Prop where
  const : ∀ φ : R →ₐ[W] R, Z.Over φ.toRingHom Z
  comm : ∀ v k, (Z * Oper.hecke X S v k - Oper.hecke X S v k * Z).Null

variable [Algebra ℤ_[p] R] (lev : IsLev p S) (nil : IsNilpotent (p : R))
include lev nil

theorem IsStageLetterOperator.flip (h : IsStageLetterOperator W Z) : IsStageLetterOperator W Z.flip := ⟨fun φ => (h.const φ).flip lev nil lev, fun v => MC.OperatorDuality.flip_central lev nil fun k _ => h.comm v k⟩

theorem isStageLetterOperator_zeta {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [Algebra W₀ R] (w : ∀ a : W₀, ∃ b : W, algebraMap _ R a = algebraMap _ R b) (κ : X.KroneckerData W₀) (le : S ⊆ T)
    (lev' : IsLev p T) {la : (Af K)ˣ → R} (cl : IsClassFn T la) (ind : ∀ a, la a = 1 ∨ la a = 0) : IsStageLetterOperator W (Oper.zeta X S T (Sh.StageRingComparison.ker (N + 1) R κ) la) := by
  have z : X.IsStdZ T (Sh.StageRingComparison.ker (N + 1) R κ) la := Side.isStdZ lev' nil (Sh.StageRingComparison.isKernel κ nil) cl
  have e {H : Type 1} [Ring H] (a b : H) : -1 * (a - b) * 1 = b - a := by simp
  refine ⟨fun φ => ?_, fun v k => by rw [← e]; exact (Sh.Oper.hecke_zeta_le z lev le v k).sandwich _ _⟩
  have a : φ.toRingHom ∘ la = la := funext fun a => by obtain h | h := ind a <;> simp [h]
  have b : (φ.toRingHom ∘ Sh.StageRingComparison.ker (N + 1) R κ ·) = Sh.StageRingComparison.ker (N + 1) R κ := funext₂ fun s U =>
    (w (Zeta.kernel κ _ _ s U)).elim fun b e => (congrArg φ e).trans ((φ.commutes b).trans e.symm)
  have := (Sh.Oper.over_iff_chainMap_over _ _).2 ((Oper.zeta X S T (Sh.StageRingComparison.ker (N + 1) R κ) la).ov_ch_push_ch φ.toRingHom le_rfl)
  rwa [Sh.Oper.zeta_push z le _ le_rfl, a, b] at this
end

variable [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {𝔱 : ComplexChoices W D} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (n : ℕ) (S : D.K.Lev) (c : ThetaCoefficientIndex D.K)

theorem terms_spec (𝔫 : Sh.Num D.K) : c.Terms (ZetaOperatorFamily.terms c) :=
  have h := Classical.epsilon_spec (ThetaCoefficientIndex.exists_terms (Th.fixedField 𝔫) { c with k := 0 })
  ⟨h.stages, fun _ => rfl, h.mem⟩

theorem op_katz (T U g k) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, 𝔷.op₀ n S ⟨T, U, g, k⟩ none i =
    𝔱.𝔫.katz (n + 1) S (𝔱.𝔫.kr 𝔷.𝒪) T (fun i a => if k = 0 ∧ Th.cls 𝔱.𝔫 U i.2 a = g then 1 else 0) i :=
  Th.ae fun j => (Th.cls_terms 𝔱.𝔫 (terms_spec ⟨T, U, g, k⟩ 𝔱.𝔫)).mono fun m e => by simp only [ZetaOperatorFamily.op₀, Sh.Num.katz, e]

variable {S}

set_option maxHeartbeats 400000 in
theorem isStageLetterOperator_op {l : 𝔷.Kind × ThetaCoefficientIndex D.K} (h : 𝔷.X l.1 ⊔ S ≤ l.2.S) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsStageLetterOperator W (𝔷.op n S l i) := by
  obtain ⟨⟨j, s⟩, c⟩ := l
  have nil := Th.nil_st _ (Th.p_mem (𝔱.fr n S))
  suffices k : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsStageLetterOperator W (𝔷.op₀ n S c j i) by
    cases s <;> simp only [ZetaOperatorFamily.op, cond_true, cond_false]
    exacts [k, k.mono fun i k => k.flip (𝔱.𝔫.isLev S _) (nil _)]
  cases j with
  | none =>
    obtain ⟨T, U, g, k⟩ := c
    filter_upwards [op_katz 𝔷 n S T U g k] with i e
    rw [e, Sh.Num.katz]
    exact isStageLetterOperator_zeta (W₀ := 𝔷.W₀) (𝔱.𝔫.isLev S _) (nil _) (fun a => ⟨algebraMap _ W a, congrArg (algebraMap _ (Sh.TruncatedStageRing (𝔱.fr n S).Λ i.1)) (IsScalarTower.algebraMap_apply 𝔷.W₀ W (𝔱.fr n S).Λ a)⟩)
      (𝔱.𝔫.kr 𝔷.𝒪 i.2) (𝔱.𝔫.lev_mono _ (le_sup_right.trans h) _) (𝔱.𝔫.isLev T _) (Pat.cls_comp (Th.cls_fn 𝔱.𝔫 U i.2) fun q => if k = 0 ∧ q = g then 1 else 0) fun _ => ite_eq_or_eq ..
  | some j =>
    filter_upwards [(𝔷.𝔬 j).isConst (𝔣 := 𝔱.fr n S) (ZetaOperatorFamily.terms c), Th.ae (P := fun i => MC.Mod _ (ZetaOperatorFamily.terms c i.2).S ∧ 𝔱.𝔫.lev S i.2 ⊆ 𝔱.𝔫.lev (ZetaOperatorFamily.terms c i.2).S 0)
      fun _ => Th.isSeq (𝔷.𝔬 j) h (terms_spec c 𝔱.𝔫)] with i a b
    simp only [ZetaOperatorFamily.op₀]
    refine ⟨a, ?_⟩
    simp only [OperatorMeasure.seq]; exact Th.op_hecke _ (nil _) b.1 (𝔱.𝔫.isLev S _) b.2

omit [Algebra (ArtinSoluble.L.Op.Witt p) W] in
theorem isLetter_of {𝔣 : Frame W n S} {𝔫} {Z : 𝔣.Ops 𝔫} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsStageLetterOperator W (Z i)) : 𝔣.IsLetter Z :=
  ⟨h.mono fun _ h => h.const, fun v k => h.mono fun i h => h.comm (𝔫.pl v i.2) k⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
