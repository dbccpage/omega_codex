import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.FiniteSubalgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.UltrapowerPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.ThetaCoefficients
open CategoryTheory Gal
open Pat (OO)
open ArtinAllFields.OperatorCalculus (tens)
open Sh (Betti)

theorem closure_right {E G : Type*} [Ring E] [Ring G] {R : Type} [CommRing R] (F : E →+ R) (g : G →+* R) {s : Set (E × G)}
    (h : ∀ x ∈ s, ∀ T, F (T * x.1) = g x.2 * F T) : ∀ x ∈ Subring.closure s, ∀ T, F (T * x.1) = g x.2 * F T := fun x m => by
  induction m using Subring.closure_induction with
  | mem x m => exact h x m
  | mul x y _ _ a b => intro T; rw [Prod.fst_mul, ← mul_assoc, b, a, Prod.snd_mul, map_mul]; ring
  | _ => clear h; simp [*, mul_add, add_mul]

theorem closure_left {E G : Type*} [Ring E] [Ring G] {R : Type} [CommRing R] (F : E →+ R) (g : G →+* R) {s : Set (E × G)}
    (h : ∀ x ∈ s, ∀ T, F (x.1 * T) = g x.2 * F T) : ∀ x ∈ Subring.closure s, ∀ T, F (x.1 * T) = g x.2 * F T := fun x m => by
  induction m using Subring.closure_induction with
  | mem x m => exact h x m
  | _ => clear h; simp [*, mul_assoc, add_mul]

theorem closure_mul {E : Type*} [Ring E] {R : Type} [CommRing R] (F : E →+ R) (one : F 1 = 1) {s : Set E}
    (h : ∀ x ∈ s, ∀ T, F (T * x) = F T * F x) : ∀ x ∈ Subring.closure s, ∀ T, F (T * x) = F T * F x := fun x m => by
  induction m using Subring.closure_induction with
  | mem x m => exact h x m
  | _ => clear h; simp [*, ← mul_assoc, mul_add]

variable {p : ℕ} [Fact p.Prime] {W R A : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing A] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {I J : Ideal (𝕋 (OO W) D.K n)} {Z : Set (𝔣.Ops 𝔫)} {τ : 𝔣.Tower 𝔫} {g : 𝕋 (OO W) D.K n →+* R} {val val' : 𝔣.Ops 𝔫 → R}
  {e : 𝔣.Ops 𝔫 →₀ R} {U : 𝔣.Ops 𝔫}

variable (𝔣 𝔫) in
def graph : Subring (𝔣.Ops 𝔫 × 𝕋 (OO W) D.K n) := .closure {x | (∃ (v : TamePrime D.K) (k : ℕ), v.1 ∉ S.primes ∧ x = (𝔫.hecke _ S _ v.1 k, (uT _ _ n).rev v k)) ∨
  ∃ a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ), x = (fun i => a i • 1, 𝔣.x a)}

theorem polys_mono : 𝔣.polys ∅ ≤ 𝔣.polys Z := Subring.closure_mono (Set.union_subset_union_left _ Z.empty_subset)

theorem exists_graph (m : U ∈ 𝔣.polys ∅) : ∃ t, (U, t) ∈ graph 𝔣 𝔫 := by
  suffices 𝔣.polys ∅ ≤ (graph 𝔣 𝔫).map (RingHom.fst _ _) by obtain ⟨x, k, rfl⟩ := this m; exact ⟨x.2, k⟩
  refine Subring.closure_le.2 ?_
  rintro T (⟨⟨⟩⟩ | ⟨v, k, rfl⟩ | ⟨a, rfl⟩)
  · by_cases h : v ∈ S.primes
    · exact ⟨0, (graph 𝔣 𝔫).zero_mem, funext fun i => by rw [Sh.Num.hecke, Sh.Oper.hecke, if_pos ⟨v, h, rfl⟩]; rfl⟩
    · exact ⟨_, Subring.subset_closure (.inl ⟨⟨v, fun w => h (w.mem S)⟩, k, h, rfl⟩), rfl⟩
  · exact ⟨_, Subring.subset_closure (.inr ⟨a, rfl⟩), rfl⟩

theorem op_mul (T U : 𝔣.Ops 𝔫) : 𝔣.op τ g (T * U) = 𝔣.op τ g U ≫ 𝔣.op τ g T := by
  obtain ⟨f, h⟩ := 𝔣.exists_opHom τ g; rw [← h]; exact f.map_mul T U

theorem isAE_comp_lim (φ : OO 𝔣.Λ →+* A) : Sh.FactorsThroughGerm (φ.comp (Sh.lim 𝔣.Λ)) := Sh.FactorsThroughGerm.comp (by have := Sh.factorsThroughGerm_of_isLim (Sh.Tot.isLim 𝔣.Λ); exact this) φ

section
variable (h : 𝔣.Has τ g val)
include h

theorem val_one : val 1 = 1 := by
  obtain ⟨⟨f, e⟩, c, k⟩ := And.intro (𝔣.exists_opHom τ g) h.2
  rw [← k, ← e, f.map_one]; exact c.one

def valAdd : 𝔣.Ops 𝔫 →+ R := .mk' val fun x y => by
  obtain ⟨⟨f, e⟩, c, k⟩ := And.intro (𝔣.exists_opHom τ g) h.2
  rw [← k, ← k, ← k, ← e, f.map_add]; exact (matrixCoeffLinearMap c).map_add _ _

theorem val_smul (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) {T : 𝔣.Ops 𝔫} (e : ∀ i, U i = a i • T i) : val U = g (𝔣.x a) * val T := by
  obtain ⟨c, k⟩ := h.2
  rw [← k, ← k, funext e, show 𝔣.op τ g (fun i => a i • T i) = g (𝔣.x a) • 𝔣.op τ g T by rw [Frame.op, Sh.Num.op, Sh.patchOp_smul]; rfl]
  exact (matrixCoeffLinearMap c).map_smul _ _

theorem val_right : ∀ x ∈ graph 𝔣 𝔫, ∀ T, val (T * x.1) = g x.2 * val T := closure_right (valAdd h) g <| by
  rintro _ (⟨v, k, m, rfl⟩ | ⟨a, rfl⟩) T
  exacts [(h.1 v m k T).1, val_smul h a fun i => mul_smul_one (a i) (T i)]

theorem val_left : ∀ x ∈ graph 𝔣 𝔫, ∀ T, val (x.1 * T) = g x.2 * val T := closure_left (valAdd h) g <| by
  rintro _ (⟨v, k, m, rfl⟩ | ⟨a, rfl⟩) T
  exacts [(h.1 v m k T).2, val_smul h a fun i => smul_one_mul (a i) (T i)]

theorem val_graph {t} (m : (U, t) ∈ graph 𝔣 𝔫) : val U = g t := by simpa only [one_mul, val_one h, mul_one] using val_right h _ m 1

theorem val_mid (l : 𝔣.IsLetter U) : ∀ x ∈ graph 𝔣 𝔫, ∀ T, val (T * x.1 * U) = g x.2 * val (T * U) :=
    closure_right ((valAdd h).comp (.mulRight U)) g <| by
  rintro _ (⟨v, k, m, rfl⟩ | ⟨a, rfl⟩) T
  · refine Eq.trans (?_ : val (T * 𝔫.hecke _ S _ v.1 k * U) = _) (h.1 v m k (T * U)).1
    obtain ⟨c, e⟩ := h.2
    obtain ⟨H⟩ : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g (U * 𝔫.hecke _ S _ v.1 k)) (𝔣.op τ g (𝔫.hecke _ S _ v.1 k * U)) := by
      apply Sh.patchOp_htpy; exacts [isAE_comp_lim (g.comp 𝔣.ι), l.comm v.1 k]
    rw [mul_assoc, mul_assoc, ← e, ← e, op_mul T, op_mul T]
    exact (val_htpy c (H.compRight _)).symm
  · exact val_smul h a fun i => show T i * a i • 1 * U i = a i • (T i * U i) by rw [mul_smul_one, smul_mul_assoc]
end

section
variable (hon : 𝔣.CutsOutRankOneEigenmodule τ g e val) (su : ∀ T ∈ e.support, T ∈ 𝔣.polys ∅)
include hon

theorem sum_one : ∑ U ∈ e.support, e U * val U = 1 := by
  obtain ⟨c, pr, k⟩ := hon.2
  have : matrixCoeffLinearMap c (∑ U ∈ e.support, e U • 𝔣.op τ g U) = _ := InductionComplexes.proj_pair pr c.cyc c.cocyc
  simpa only [map_sum, map_smul, matrixCoeffLinearMap_apply, k, c.one, mul_one, smul_eq_mul] using this

include su
theorem act_eq (L : (𝔣.cx τ g ⟶ 𝔣.cx τ g) →ₗ[R] R) {y} (h : ∀ x ∈ graph 𝔣 𝔫, L (𝔣.op τ g x.1) = g x.2 * y) : L (𝔣.act τ g e) = y := by
  rw [← one_mul y, ← sum_one hon, Finset.sum_mul, Frame.act, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun U m => ?_
  obtain ⟨t, m⟩ := exists_graph (su U m)
  rw [map_smul, h _ m, val_graph hon.has m, mul_assoc, smul_eq_mul]

theorem unique (h : 𝔣.Has τ g val') : val' = val := by
  obtain ⟨⟨c, pr, k⟩, c', k'⟩ := And.intro hon.2 h.2
  have l (T) : c'.val (𝔣.op τ g T ≫ 𝔣.act τ g e) = val' T := act_eq hon su (matrixCoeffLinearMap c' ∘ₗ Linear.leftComp R _ (𝔣.op τ g T)) fun x m => by
    rw [← val_left h x m, ← k', op_mul, LinearMap.comp_apply, Linear.leftComp_apply, matrixCoeffLinearMap_apply]
  have r (T) : c'.val (𝔣.act τ g e ≫ 𝔣.op τ g T ≫ 𝔣.act τ g e) = val' T :=
    act_eq hon su (matrixCoeffLinearMap c' ∘ₗ Linear.rightComp R _ (𝔣.op τ g T ≫ 𝔣.act τ g e)) fun x m => by
      rw [← val_right h x m, ← l, op_mul, LinearMap.comp_apply, Linear.rightComp_apply, matrixCoeffLinearMap_apply, Category.assoc]
  simp only [val_outer pr, k] at r
  have := r 1
  rw [val_one h, val_one hon.has, mul_one] at this
  exact funext fun T => by rw [← r, this, one_mul]

theorem val_mul (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) : ∀ U ∈ 𝔣.polys Z, ∀ T, val (T * U) = val T * val U := closure_mul (valAdd hon.has) (val_one hon.has) <| by
  rintro U (m | m) T <;> change val (T * U) = val T * val U
  · obtain ⟨c, pr, k⟩ := hon.2
    rw [← k T, ← k U, ← val_inner pr]
    exact .symm <| act_eq hon su (matrixCoeffLinearMap c ∘ₗ Linear.leftComp R _ (𝔣.op τ g U) ∘ₗ Linear.rightComp R _ (𝔣.op τ g T)) fun x a => by
      rw [← val_mid hon.has (hZ U m) x a, ← k, op_mul, op_mul, LinearMap.comp_apply, LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, matrixCoeffLinearMap_apply]
  · obtain ⟨t, m⟩ := exists_graph (U := U) (Subring.subset_closure (.inr m))
    rw [val_graph hon.has m, mul_comm (val T)]; exact val_right hon.has _ m T

omit su in
theorem exists_tens (x : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ) →+* A) (φ : A →+* R) (eq : φ.comp x = g.comp 𝔣.x) :
    ∃ c : Vec ((tens φ).cx.obj ((𝔫.cx S x ⊥).obj ((𝔫.sharp 𝔣.y.st).obj τ))) (Sh.top (n + 1) 𝔫.K),
      c.IsProj (∑ U ∈ e.support, e U • (tens φ).cx.map ((𝔫.op x ⊥ U).app _)) ∧ ∀ T, c.val ((tens φ).cx.map ((𝔫.op x ⊥ T).app _)) = val T := by
  obtain ⟨i⟩ : Nonempty (Sh.patchingFunctor x ⋙ (tens φ).cx ≅ Sh.patchingFunctor (g.comp 𝔣.x)) := by rw [← eq]; apply Sh.nonempty_patF_comp_tens_iso
  exact vec_carry (a := 𝔣.op τ g) (i.symm.app _) (fun T => i.inv.naturality _) hon.2
end

theorem betti (dp : S.IsDeep) (φ : OO 𝔣.Λ →+* A) : ∃ r, Betti 1 ((𝔫.cx S (φ.comp (Sh.lim 𝔣.Λ)) ⊥).obj ((𝔫.sharp 𝔣.y.st).obj (𝔣.ord 𝔫))) r := by
  have := (Sh.Num.IsFin.ord (D := 𝔫)).betti (𝔣.small.ok dp fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)) (isAE_comp_lim φ) (.inl rfl)
  rwa [Nat.cast_one] at this

theorem gen_eq_zero {J : Ideal R} {a} : gen J a = 0 ↔ a ∈ J := (IsFractionRing.to_map_eq_zero_iff (R := R ⧸ J) (K := FractionRing (R ⧸ J)) (x := Ideal.Quotient.mk J a)).trans Ideal.Quotient.eq_zero_iff_mem

theorem exists_frac {J : Ideal R} [J.IsPrime] (x : FractionRing (R ⧸ J)) : ∃ a, ∃ b ∉ J, gen J b * x = gen J a := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, m⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ J)) x
  exact ⟨a, b, fun h => nonZeroDivisors.ne_zero m (Ideal.Quotient.eq_zero_iff_mem.2 h), (mul_comm _ _).trans e⟩

theorem exists_local {I J : Ideal R} [I.IsPrime] [J.IsPrime] (le : I ≤ J) : ∃ (A : Type) (_ : CommRing A) (ι : R →+* A) (ψ : A →+* _) (φ : A →+* _),
    ψ.comp ι = gen I ∧ φ.comp ι = gen J ∧ Function.Surjective φ ∧ ∀ a, ψ a = 0 → φ a = 0 := by
  have u {I : Ideal R} [I.IsPrime] (le : I ≤ J) (b : J.primeCompl) : IsUnit (gen I b) := Ne.isUnit fun z => b.2 (le (gen_eq_zero.1 z))
  refine ⟨Localization.AtPrime J, inferInstance, algebraMap _ _, IsLocalization.lift (u le), IsLocalization.lift (u le_rfl), IsLocalization.lift_comp _,
    IsLocalization.lift_comp _, fun x => ?_, fun x => ?_⟩
  · obtain ⟨a, b, m, e⟩ := exists_frac x
    exact ⟨IsLocalization.mk' _ a (⟨b, m⟩ : J.primeCompl), (IsLocalization.lift_mk'_spec ..).2 e.symm⟩
  · obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq J.primeCompl x
    simp only [IsLocalization.lift_mk'_spec, mul_zero, gen_eq_zero]; exact @le a

set_option maxHeartbeats 600000 in
variable (τ) in
theorem exists_opHom (x : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ) →+* R) (e : x = g.comp 𝔣.x) :
    ∃ ρ : 𝔣.Ops 𝔫 →+* End ((𝔫.cx S x ⊥).obj ((𝔫.sharp 𝔣.y.st).obj τ)), ⇑ρ = fun T => (𝔫.op x ⊥ T).app ((𝔫.sharp 𝔣.y.st).obj τ) := by
  have := 𝔣.exists_opHom τ g
  subst e
  exact this

set_option maxHeartbeats 400000 in
theorem on_mono {k : Type} [Field k] {g' : 𝕋 (OO W) D.K n →+* k} {e' val'} (h : 𝔣.CutsOutRankOneEigenmodule τ g e val) (h' : 𝔣.CutsOutRankOneEigenmodule τ g' e' val') (su : ∀ T ∈ e.support, T ∈ 𝔣.polys ∅)
    (su' : ∀ T ∈ e'.support, T ∈ 𝔣.polys ∅) {x : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ) →+* A} {r} (B : Betti 1 ((𝔫.cx S x ⊥).obj ((𝔫.sharp 𝔣.y.st).obj τ)) r)
    {ι : 𝕋 (OO W) D.K n →+* A} {ψ : A →+* R} {φ : A →+* k} (eψ : ψ.comp ι = g) (eφ : φ.comp ι = g') (ex : x = ι.comp 𝔣.x) (s : Function.Surjective φ)
    (l : ∀ a, ψ a = 0 → φ a = 0) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) {T a b} (hT : T ∈ 𝔣.polys Z) (H : g b * val T = g a) : g' b * val' T = g' a := by
  obtain ⟨c, -, v⟩ := exists_tens h x ψ (by rw [← eψ, RingHom.comp_assoc, ex])
  obtain ⟨c', pr, v'⟩ := exists_tens h' x φ (by rw [← eφ, RingHom.comp_assoc, ex])
  rw [← eψ, RingHom.comp_apply, RingHom.comp_apply] at H
  rw [← eφ, RingHom.comp_apply, RingHom.comp_apply]
  refine char_mono B s l (exists_opHom τ x ex) (G := 𝔣.polys Z) (θ := val) (θ' := val') (e := e') (s := e'.support) v v' pr (sum_one h') (val_mul h su hZ) (fun U m => ?_) hT H
  obtain ⟨t, g⟩ := exists_graph (su' U m)
  exact ⟨polys_mono (su' U m), ι t, by rw [val_graph h.has g, ← eψ, RingHom.comp_apply], by rw [val_graph h'.has g, ← eφ, RingHom.comp_apply]⟩

theorem th_mono (dp : S.IsDeep) (h : 𝔣.IsLine 𝔫 I) (h' : 𝔣.IsLine 𝔫 J) (le : I ≤ J) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) {T a b} (hT : T ∈ 𝔣.polys Z) (H : 𝔣.Th I T a b) :
    𝔣.Th J T a b := by
  obtain ⟨_, -, e, su, k⟩ := h
  obtain ⟨_, -, e', su', k'⟩ := h'
  obtain ⟨A, _, ι, ψ, φ, eψ, eφ, s, l⟩ := exists_local le
  obtain ⟨r, B⟩ := betti (𝔣 := 𝔣) (𝔫 := 𝔫) dp (ι.comp 𝔣.ι)
  exact on_mono k k' su su' B eψ eφ (by rw [Frame.x, RingHom.comp_assoc]) s l hZ hT H

end ArtinAllFields.EF.RankInduction₂.ThetaCoefficients

namespace ArtinAllFields.EF.RankInduction₂.Frame.IsLine
open Gal
open scoped Fr
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K}
  {J 𝔮 𝔮' : Ideal (𝕋 (OO W) D.K n)} {Y 𝔭 : Ideal (𝒰 (OO W) D.K n)} {Z : Set (𝔣.Ops 𝔫)}

theorem unique (h : 𝔣.IsLine 𝔫 J) {k : Type} [Field k] (φ : FractionRing (_ ⧸ J) →+* k) {val} (H : 𝔣.Has (𝔣.ord 𝔫) (φ.comp (gen J)) val) :
    val = φ ∘ 𝔣.theta J := by
  obtain ⟨e, su, k⟩ := h.line
  exact ThetaCoefficients.unique (k.map φ) (fun T m => su T (Finsupp.support_mapRange m)) H
theorem exists_hom (h : 𝔣.IsLine 𝔫 J) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) : ∃ θ : 𝔣.polys Z →+* FractionRing (_ ⧸ J), ∀ T, θ T = 𝔣.theta J T.1 := by
  obtain ⟨e, su, k⟩ := h.line
  exact ⟨.mk' ⟨⟨fun T => 𝔣.theta J T.1, ThetaCoefficients.val_one k.has⟩, fun T U => ThetaCoefficients.val_mul k su hZ U.1 U.2 T.1⟩ fun T U => (ThetaCoefficients.valAdd k.has).map_add T.1 U.1, fun _ => rfl⟩

theorem exists_fg (dp : S.IsDeep) (h : 𝔣.IsLine 𝔫 J) : letI := ((gen J).comp 𝔣.ι).toAlgebra
    ∃ N : Submodule (OO 𝔣.Λ) (FractionRing (_ ⧸ J)), N.FG ∧ ∀ T : 𝔣.Ops 𝔫, 𝔣.theta J T ∈ N := by
  obtain ⟨e, -, k⟩ := h.line
  obtain ⟨r, B⟩ := ThetaCoefficients.betti (𝔣 := 𝔣) (𝔫 := 𝔫) dp (.id _)
  obtain ⟨c, -, v⟩ := ThetaCoefficients.exists_tens k ((RingHom.id _).comp (Sh.lim 𝔣.Λ)) ((gen J).comp 𝔣.ι) (by rw [RingHom.id_comp, Frame.x, RingHom.comp_assoc])
  exact (ThetaCoefficients.exists_fg B c).imp fun N h => ⟨h.1, fun T => by rw [← v]; exact h.2 _⟩

theorem fg_span (dp : S.IsDeep) (h : 𝔣.IsLine 𝔫 J) (Z : Set (𝔣.Ops 𝔫)) : (Submodule.span (𝕋 (OO W) D.K n) (𝔣.theta J '' Z)).FG :=
  have := h.prime
  ThetaCoefficients.fg_span 𝔣.ι ((h.exists_fg dp).imp fun _ h => ⟨h.1, Set.image_subset_iff.2 fun T _ => h.2 T⟩)

theorem integral (dp : S.IsDeep) (h : 𝔣.IsLine 𝔫 J) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) {T} (hT : T ∈ 𝔣.polys Z) : IsIntegral (𝕋 (OO W) D.K n) (𝔣.theta J T) := by
  have := h.prime
  obtain ⟨e, su, k⟩ := h.line
  refine ThetaCoefficients.integral_of_fg ⟨⟨𝔣.theta J '' (𝔣.polys Z : Set (𝔣.Ops 𝔫)), ?_⟩, 1, (𝔣.polys Z).one_mem, ThetaCoefficients.val_one k.has⟩ (h.fg_span dp _) ⟨T, hT, rfl⟩
  rintro _ _ ⟨T, a, rfl⟩ ⟨U, b, rfl⟩
  exact ⟨T * U, (𝔣.polys Z).mul_mem a b, ThetaCoefficients.val_mul k su hZ U b T⟩

private theorem vars (B : Subring (𝕋 (OO W) D.K n)) (hι : ∀ a, 𝔣.ι a ∈ B) (h0 : ∀ a ∈ rel₀ (OO W) n S, a ∈ B)
    (hv : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ k, (uT _ _ n).rev v k ∈ B) : ∀ c, Ser.X (OO W) c ∈ B := by
  rintro ((_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · rw [← 𝔣.var_w, ← 𝔣.ι_X]; exact hι _
  · have k {a x} (h : 𝔣.ι a - (1 + x) ∈ B) : x ∈ B := by simpa using sub_mem (sub_mem (hι a) h) B.one_mem
    exact k (h0 _ (𝔣.δ v g i))
  · by_cases m : v.1 ∈ S.primes
    · exact Set.mem_of_eq_of_mem (s := (B : Set _)) (𝔣.η ⟨⟨v.1, m⟩, v.2⟩ i).symm (hι _)
    · refine h0 _ ?_
      simp only [rel₀, Ser.cut, Submodule.mem_iInf]
      exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i
  · refine ThetaCoefficients.a_mem B (P := uT _ _ n) (v := v) (fun k => ?_) i
    by_cases m : v.1 ∈ S.primes
    · have : (-1) ^ (k.1 + 1) * (uT _ _ n).rev v (k + 1) ∈ B := Set.mem_of_eq_of_mem (s := (B : Set _)) (𝔣.s ⟨⟨v.1, m⟩, v.2⟩ k).symm (hι _)
      rcases neg_one_pow_eq_or (𝕋 (OO W) D.K n) (k.1 + 1) with e | e <;> simpa [e] using this
    · exact hv v m _

variable (dp : S.IsDeep) (q : Y.IsPrime) (le : Cond.all (OO W) n {} S ≤ Y) (h : 𝔣.IsLine 𝔫 (hecke Y))
include dp q le h
theorem finite : ((Ideal.Quotient.mk (hecke Y)).comp 𝔣.ι).Finite := by
  have := h.prime
  obtain ⟨e, -, k⟩ := h.line
  obtain ⟨N, fg, mem⟩ := h.exists_fg dp
  let := ((Ideal.Quotient.mk (hecke Y)).comp 𝔣.ι).toAlgebra
  obtain ⟨B, fg, mem⟩ := ThetaCoefficients.exists_subalgebra (A := OO 𝔣.Λ) (IsFractionRing.injective (_ ⧸ hecke Y) (FractionRing (_ ⧸ hecke Y)))
    ((ThetaCoefficients.graph 𝔣 𝔫).map ((Ideal.Quotient.mk (hecke Y)).comp (RingHom.snd _ _))).toSubmonoid ⟨N, fg, by
      rintro _ ⟨⟨U, t⟩, m, rfl⟩
      have := mem U
      rwa [ThetaCoefficients.val_graph k.has m] at this⟩
  have : IsNoetherianRing (_ ⧸ Y) := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective (S := sols (OO W) n S) (le_sup_left.trans le))
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk Y) Ideal.Quotient.mk_surjective
  refine ThetaCoefficients.finite_of_vars (Ideal.Quotient.mk (hecke Y)) Ideal.Quotient.mk_surjective (Ideal.quotientMap Y (data (OO W) D.K n).toRingHom le_rfl) Ideal.quotientMap_injective
    (fun x u => .of_map (data (OO W) D.K n) x (this.1 _ u)) B fg (fun c => ?_) (vars (𝔣 := 𝔣) (B.toSubring.comap (Ideal.Quotient.mk (hecke Y))) B.algebraMap_mem (fun a m => ?_)
      fun v m k => mem _ ⟨_, Subring.subset_closure (.inl ⟨v, k, m, rfl⟩), rfl⟩)
  · obtain ⟨e, k⟩ := 𝔣.exists_equiv
    rw [show algebraMap _ _ c = 𝔣.ι (e.symm (algebraMap _ _ c)) by rw [k, e.apply_symm_apply, AlgHom.commutes]]
    exact B.algebraMap_mem _
  · rw [Subring.mem_comap, (Ideal.Quotient.eq_zero_iff_mem (I := hecke Y) (a := a)).2 (le (blockTriangularIdeal_le_all (b := 0) _ (rels_le (Ideal.mem_sup_left (Ideal.mem_sup_left m)))))]
    exact zero_mem _
theorem noeth : IsNoetherianRing (_ ⧸ hecke Y) := by
  let := ((Ideal.Quotient.mk (hecke Y)).comp 𝔣.ι).toAlgebra
  have : Module.Finite (OO 𝔣.Λ) (_ ⧸ hecke Y) := finite dp q le h
  exact .of_finite (OO 𝔣.Λ) _

variable (hZ : ∀ T ∈ Z, 𝔣.IsLetter T)
include hZ
theorem fg : (Submodule.span (𝕋 (OO W) D.K n) (𝔣.theta (hecke Y) '' (𝔣.polys Z : Set (𝔣.Ops 𝔫)))).FG := h.fg_span dp _
theorem defAt (r : RegAt (hecke Y) 𝔮) {T} (hT : T ∈ 𝔣.polys Z) : DefAt (𝔣.Th (hecke Y) T) 𝔮 := by
  obtain ⟨a, b, nb, e⟩ := ThetaCoefficients.exists_frac (𝔣.theta (hecke Y) T)
  obtain ⟨a', b', m, k⟩ := ThetaCoefficients.exists_denom h.prime r (.id _) (gen _) (fun _ => ThetaCoefficients.gen_eq_zero.1) (h.integral dp hZ hT) e nb
  rw [← ThetaCoefficients.gen_eq_zero] at k nb
  simp only [RingHom.id_apply, map_sub, map_mul, ← e] at k
  exact ⟨a', b', m, mul_left_cancel₀ nb (by linear_combination -k)⟩
theorem defAtU (r : RegAt Y 𝔭) {T} (hT : T ∈ 𝔣.polys Z) : IsRat Y (𝔣.ThU Y T) ∧ DefAt (𝔣.ThU Y T) 𝔭 := by
  obtain ⟨a, b, nb, e⟩ := ThetaCoefficients.exists_frac (𝔣.theta (hecke Y) T)
  have z (a) : gen (hecke Y) a = 0 → (data (OO W) D.K n).toRingHom a ∈ Y := (ThetaCoefficients.gen_eq_zero (J := hecke Y)).1
  have i := ThetaCoefficients.rat_iff q _ _ z e nb
  obtain ⟨a', b', m, k⟩ := ThetaCoefficients.exists_denom q r _ _ z (h.integral dp hZ hT) e nb
  exact ⟨⟨_, _, nb, i⟩, a', b', m, (i _ _).2 k⟩
theorem th_mono (h' : 𝔣.IsLine 𝔫 J) (l : hecke Y ≤ J) {T a b} (hT : T ∈ 𝔣.polys Z) (H : 𝔣.Th (hecke Y) T a b) : 𝔣.Th J T a b := ThetaCoefficients.th_mono dp h h' l hZ hT H

end ArtinAllFields.EF.RankInduction₂.Frame.IsLine
