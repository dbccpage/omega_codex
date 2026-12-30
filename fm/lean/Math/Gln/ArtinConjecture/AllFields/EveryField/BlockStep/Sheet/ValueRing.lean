import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.SheetValues
open ArtinSoluble ArtinSoluble.CA Iwasawa RankInduction₂ RankInduction₂.Purity₃
open Function (Injective Surjective)
open Pat (OO StageIndex₂ StageUltrafilter₃)
variable {p n : ℕ} [Fact p.Prime] {R C K L : Type} [CommRing R] [CommRing C] [Field K] [Field L]

section
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
include p

theorem exists_measure {l : R →+* C} (inj : Injective l) (m : Iwasawa C G) (h : ∀ U (g : G), ∃ x, l x = (proj U m).coeff g) : ∃ μ, mapCoeff G l μ = m := by
  have this (φ) : ∃ x, l x = Iwasawa.integral m φ := l.range.sum_mem fun q _ => mul_mem (intCast_mem _ _) (QuotientGroup.induction_on q (h _))
  choose x e using this
  obtain ⟨μ, k⟩ := integral_bijective.2 (AddMonoidHom.mk' x fun _ _ => inj (by simp [e]))
  exact ⟨μ, integral_bijective.1 (AddMonoidHom.ext fun φ => (Iwasawa.integral_map l.toAddMonoidHom (x := μ) (by simp) φ).trans (by rw [k]; exact e φ))⟩

theorem integral_cell (π : G →ₜ* H) (μ : Iwasawa R G) {U : OpenSubgroup G} {g} {l : LocallyConstant H ℤ} (e : ∀ a, l (π a) = if a / g ∈ U then 1 else 0) :
    Iwasawa.integral (push R π μ) l = (proj U μ).coeff g := by
  obtain ⟨V, h⟩ := Integral.exists_inv l
  replace e (a) : Integral.ind U g a = l (π a) := by rw [e]; exact @if_congr _ _ _ (_) (_) _ _ _ _ QuotientGroup.eq_iff_div_mem rfl rfl
  obtain ⟨N, le⟩ : ∃ N : OpenSubgroup G, ∀ a ∈ N, π a ∈ V := ⟨V.comap π.1 π.2, fun _ => id⟩
  have k : Integral.Inv N (Integral.ind U g) := fun a b q => by rw [e, e]; exact h _ _ (QuotientGroup.eq.2 (by simpa using le _ (QuotientGroup.eq.1 q)))
  rw [← integral_ind, Iwasawa.integral_eq h, Iwasawa.integral_eq k, proj_push π N V le]
  induction proj N μ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | single q r => obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; rw [levelMap_single, Integral.lev_single h, Integral.lev_single k, e]
end

theorem exists_lift {J : Ideal R} (g : R →+* L) (e : RingHom.ker g = J) : ∃ φ : _ →+* L, φ.comp (gen J) = g := by
  subst e
  have := RingHom.ker_isPrime g
  exact ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun _ => IsFractionRing.lift_algebraMap g.kerLift_injective _⟩

variable [IsCNL R] {f : R →+* C} {u : C →+* L}

theorem exists_order {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {V : Set B} (fg : (Submodule.span A V).FG) (int : ∀ x ∈ V, IsIntegral A x)
    (g : A →+* R) (r : R →+* K) (κ : B →+* K) (c : r.comp g = κ.comp (algebraMap A B)) (ι : K →+* L) (e : ∀ a, u (f a) = ι (r a)) (inj : Injective u) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (i : R →+* Λ) (j : Λ →+* K) (l : Λ →+* C), i.Finite ∧ Injective j ∧ Injective l ∧ j.comp i = r ∧ l.comp i = f ∧
      ∀ x ∈ V, ∀ c, ι (κ x) = u c → ∃ z, l z = c ∧ κ x = j z := by
  obtain ⟨t, le, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset V).1 fg
  algebraize [r]
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := R) (t.finite_toSet.image κ) (Set.forall_mem_image.2 fun x m => (int x (le m)).map_of_comp_eq g κ c)
  have mem (x) (m : x ∈ Submodule.span A (t : Set B)) : κ x ∈ Algebra.adjoin R (κ '' t) := by
    induction m using Submodule.span_induction with
    | mem x m => exact Algebra.subset_adjoin ⟨x, m, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul a _ _ b => rw [Algebra.smul_def, map_mul, ← κ.comp_apply, ← c]; exact mul_mem (Subalgebra.algebraMap_mem _ (g a)) b
  generalize Algebra.adjoin R (κ '' t) = M at this mem
  obtain ⟨Λ, h⟩ : ∃ Λ : Subalgebra R K, ∀ x, x ∈ Λ ↔ x ∈ M ∧ ∃ c, u c = ι x := ⟨M ⊓ ⟨u.rangeS.comap ι, fun a => ⟨_, e a⟩⟩, fun _ => .rfl⟩
  have sub : Λ ≤ M := fun x m => ((h x).1 m).1
  have fin : (algebraMap R Λ).Finite := RingHom.finite_algebraMap.2 (.of_injective (Subalgebra.inclusion sub).toLinearMap (Subalgebra.inclusion_injective sub))
  choose l k using fun x : Λ => ((h x).1 x.2).2
  exact ⟨Λ, inferInstance, isCNL_of_finite_of_isDomain _ fin, _, Λ.val.toRingHom, .mk' ⟨⟨l, inj (by simp [k])⟩, fun _ _ => inj (by simp [k])⟩ fun _ _ => inj (by simp [k]), fin,
    Subtype.val_injective, fun a b q => Subtype.ext (ι.injective ((k a).symm.trans ((congrArg u q).trans (k b)))), rfl, RingHom.ext fun a => inj ((k _).trans (e a).symm),
    fun x m c q => ⟨⟨_, (h _).2 ⟨mem x (sp.le (Submodule.subset_span m)), c, q.symm⟩⟩, inj ((k _).trans q), rfl⟩⟩

theorem eps_eq (s : C →+* K) {P : C → C → Prop} {a b x} (ne : s b ≠ 0) (h : P a b) (e : s b * x = s a) (k : ∀ c d, P c d → s (c * b - a * d) = 0) :
    (Classical.epsilon fun x => ∃ a b, IsUnit (s b) ∧ P a b ∧ s b * x = s a) = x := by
  obtain ⟨c, d, u, q, r⟩ := Classical.epsilon_spec (p := fun x => ∃ a b, IsUnit (s b) ∧ P a b ∧ s b * x = s a) ⟨x, a, b, ne.isUnit, h, e⟩
  simp only [map_sub, map_mul] at k
  exact (u.mul ne.isUnit).mul_left_cancel (by linear_combination s b * r - s d * e + k c d q)

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {𝔱 : ComplexChoices W D} {S T : D.K.Lev} {𝔶 : Ideal (𝒰 (OO W) D.K n)}

set_option maxHeartbeats 800000 in
theorem exists_values [IsDomain R] [Algebra (OO W) R] (dp : S.IsDeep) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S))) (π : 𝒰 (OO W) D.K n →ₐ[OO W] R)
    (su : Surjective π) (ker : RingHom.ker π = Cond.locus {} 𝔶 S) (inj : Injective f) (iu : Injective u) : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (i : R →+* Λ)
    (j : Λ →+* FractionRing (𝒰 (OO W) D.K n ⧸ Cond.locus {} 𝔶 S)) (l : Λ →+* C), i.Finite ∧ Injective j ∧ Injective l ∧ j.comp (i.comp π.toRingHom) = gen _ ∧ l.comp i = f ∧
    ∀ (𝔞 : LevelAlphabet 𝔱 S) a val, (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) ((u.comp f).comp (π.comp (data _ D.K n)).toRingHom) val → ∀ c, val (𝔞.op n a) = u c →
      ∃ z, l z = c ∧ 𝔞.val 𝔶 (gen (Cond.locus {} 𝔶 S)) a = j z := by
  unfold LevelAlphabet.val
  generalize Cond.locus {} 𝔶 S = Y at *
  have : Y.IsPrime := ker ▸ RingHom.ker_isPrime π
  obtain ⟨κ, hκ⟩ := exists_lift (J := hecke Y) ((gen Y).comp (data _ D.K n).toRingHom) (Ideal.ext fun _ => ThetaCoefficients.gen_eq_zero (J := Y))
  obtain ⟨ι, hι⟩ := exists_lift ((u.comp f).comp π.toRingHom) ((RingHom.ker_comp_of_injective _ (f := u.comp f) (iu.comp inj)).trans ker)
  obtain ⟨r, hr⟩ := MC.LValueAlgebra.factor (s := π.toRingHom) su (g := gen Y) fun _ m => ThetaCoefficients.gen_eq_zero.2 (ker.le m)
  obtain ⟨Λ, _, _, i, j, l, fin, ij, il, rfl, e, H⟩ := exists_order (f := f) (line.fg_span dp {T | (𝔱.fr n S).IsLetter T})
    (Set.forall_mem_image.2 fun T m => line.integral dp (Z := {T | (𝔱.fr n S).IsLetter T}) (fun _ => id) (Subring.subset_closure (by simp [m.out])))
    (π.toRingHom.comp (data _ D.K n).toRingHom) r κ (by rw [← RingHom.comp_assoc, hr]; exact hκ.symm) ι
    (su.forall.2 fun a => ((congrArg ι (RingHom.congr_fun hr a)).trans (RingHom.congr_fun hι a)).symm) iu
  refine ⟨Λ, inferInstance, inferInstance, i, j, l, fin, ij, il, hr, e, fun 𝔞 x val has c v => ?_⟩
  obtain rfl := line.unique (ι.comp κ) (val := val) (by rw [RingHom.comp_assoc, hκ, ← RingHom.comp_assoc, hι]; exact has)
  refine (H _ ⟨_, 𝔞.3 n x, rfl⟩ c v).imp fun _ => And.imp_right (Eq.trans ?_)
  obtain ⟨a, b, ne, th⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (hecke Y) (𝔞.op n x))
  refine eps_eq (gen Y) (mt ThetaCoefficients.gen_eq_zero.1 (by exact ne)) (TowerConstituents.thU th) ?_ fun c d h => ThetaCoefficients.gen_eq_zero.2 (h a b th)
  have := congrArg κ th
  rw [κ.map_mul, ← κ.comp_apply, ← κ.comp_apply, hκ] at this; exact this

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)

theorem katz_ok_none_of_isDeep_of_large (dp : S.IsDeep) (large : S.Large) (m : IsDeepModulus S T) (s U g) : 𝔷.Ok true S ((none, s), ⟨T, U, g, 0⟩) := by
  have le : 𝔷.X (none, s) ⊔ S ≤ T := sup_le (Gal.wildLev_le T) m.le
  refine ⟨le, fun _ => ⟨⊥, .head _, bot_le, 𝔷.reg_katz dp large m.toDeepLE (fun h => m.zeta large (Ideal.mem_span_singleton.1 ?_)) s⟩, fun _ => 𝔷.isLetter dp le⟩
  refine sup_le (c := (Ideal.span {(p : Iwasawa ℤ_[p] (ClassGroupModTorsion T))}).comap (push ℤ_[p] (ClassGroupModTorsion.mk T))) (by simp) (Ideal.span_le.2 ?_) h
  rintro _ ⟨a, t, rfl⟩
  simp [show ClassGroupModTorsion.mk T a = 1 from (QuotientGroup.eq_one_iff a).2 (Subgroup.le_topologicalClosure _ t)]

theorem op_katz (s) (U : OpenSubgroup T.LevelClassGroup) (g : T.LevelClassGroup) :
    letI Z : (𝔱.fr n S).Ops 𝔱.𝔫 := 𝔱.𝔫.katz (n + 1) S (𝔱.𝔫.kr 𝔷.𝒪) T fun i a => if MC.Th.cls 𝔱.𝔫 U i.2 a = g then 1 else 0
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, 𝔷.op n S ((none, s), ⟨T, U, g, 0⟩) i = bif s then (Z i).flip else Z i :=
  Pat.StageUltrafilter₃.of_forall fun _ => (MC.Th.cls_terms 𝔱.𝔫 (ModulusChange.terms_spec 𝔱.𝔫 ⟨T, U, g, 0⟩)).mono fun m e => by
    cases s <;> simp only [ZetaOperatorFamily.op, ZetaOperatorFamily.op₀, cond_true, cond_false, Sh.Num.katz, e, true_and, MC.dualOp]

end ArtinAllFields.EF.BlockStep₂.SheetValues
