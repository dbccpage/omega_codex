import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open ArtinAllFields.Cx
variable {K Y Y' Z R M : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup M] [Module R M] {S T : Set (Pl K)}
  {f : (Af K)ˣ → Y} {g : (Af K)ˣ → Y'}

theorem cls_const (y : Y) : IsClassFn S fun _ => y := ⟨.const y, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cls_comp₂ (h : IsClassFn S f) (k : IsClassFn S g) (φ : Y → Y' → Z) : IsClassFn S fun x => φ (f x) (g x) :=
  ⟨h.smooth.comp₂ k.smooth φ, fun _ _ => by rw [h.princ, k.princ], fun _ _ u => by rw [h.unram _ _ u, k.unram _ _ u]⟩

theorem cls_comp (h : IsClassFn S f) (φ : Y → Z) : IsClassFn S fun x => φ (f x) := cls_comp₂ h h fun y _ => φ y

theorem cls_mono {f : (Af K)ˣ → R} (h : IsClassFn S f) (le : S ⊆ T) (fin : T.Finite) : IsClassFn T f := by
  rw [← Set.union_eq_left.2 le]
  clear le
  induction T, fin using Set.Finite.induction_on with
  | empty => simpa
  | insert _ _ ih => rw [Set.insert_union]; exact Zeta.RankOneMeasure.classFn_insert ih _

theorem cls_translates {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] (X : Side p K) (lev : IsLev p S) {f : (Af K)ˣ → R} (h : IsClassFn S f)
    (Φ : ((Af K)ˣ → R) → R) : IsClassFn S fun x => Φ fun y => f (x * y) := by
  convert Zeta.RankOneMeasure.classFn_translates X lev.finite h Φ using 2 with x
  simp only [mul_comm x]

theorem cls_eps {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] (X : Side p K) (lev : IsLev p S) (nil : IsNilpotent (p : R)) :
    IsClassFn S fun x => (eps p .univ R x : R) :=
  ⟨(eps_smooth .univ nil).comp _,
    fun x u => by simp [show eps p .univ R (princ u) = 1 by simpa [eps, Lc.part_empty] using eps_princ (p := p) (R := R) .univ u],
    fun x u m => by simp [eps_unit _ _ lev.wild m]⟩

variable (S) in
def ClsLin (Z : ((Af K)ˣ → R) → M) : Prop := ∀ f g, IsClassFn S f → IsClassFn S g → ∀ a : R, Z (a • f + g) = a • Z f + Z g

theorem ClsLin.zero {Z : ((Af K)ˣ → R) → M} (h : ClsLin S Z) : (Z fun _ => 0) = 0 :=
  show Z 0 = 0 by simpa using h 0 0 (cls_const 0) (cls_const 0) 1

theorem ClsLin.sum {Z : ((Af K)ˣ → R) → M} (h : ClsLin S Z) {ι : Type} [Fintype ι] (a : ι → R) {f : ι → (Af K)ˣ → R} {g k}
    (hf : ∀ t, IsClassFn S (f t)) (hg : IsClassFn S g) (e : k = ∑ t, a t • f t + g) : Z k = ∑ t, a t • Z (f t) + Z g := by
  refine And.right (a := IsClassFn S k) ?_
  subst e
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa
  | cons t s _ ih =>
    simp only [Finset.sum_cons, add_assoc, ← ih.2]
    exact ⟨cls_comp₂ (hf t) ih.1 (a t * · + ·), h _ _ (hf t) ih.1 _⟩

theorem clsLin_zeta {p N : ℕ} [Fact p.Prime] [NeZero N] [Algebra ℤ_[p] R] {X : Side p K} {Ψ : OrdinaryCoefficientSystem N K R M} {c} (g : Ch.IsDifferentialGraded R Ψ.Ch)
    (z : ∀ la, IsClassFn S la → X.IsStdZ S c la) (o : X.IsOrd S Ψ) : ClsLin S fun la => g.toHom g (X.zeta S c la Ψ) := fun _ _ h k a => by
  refine (congrArg (g.toHom g) ((z _ h).linear (z _ k) o a).1).trans ?_
  rw [g.toHom_add g ?_ ((z _ k).isHom o), g.toHom_smul g ((z _ h).isHom o)]
  exacts [rfl, ((z _ h).isHom o).smul g a]

end ArtinAllFields.Pat
