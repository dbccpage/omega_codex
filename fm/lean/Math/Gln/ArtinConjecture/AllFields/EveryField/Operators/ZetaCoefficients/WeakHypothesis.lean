import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaMap
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
variable {p N n : ℕ} [Fact p.Prime] {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] {X : Side p K} {S : Set (Pl K)}
  {χ : Kˣ →* A} {c : Ker N N K A} {la : (Af K)ˣ → A}

theorem ZetaCoefficients.cochain (lev : IsLev p S) (h : (zetaSite N X S χ).IsCochain c) : (X.site' (X.zetaShape N S S χ)).IsCochain c := by
  refine ⟨h.nil, h.dist, fun s U a t d => h.supp s U a t ?_, h.sym⟩
  obtain ⟨L, -, r⟩ := Tr.exists_lift (N := N) lev.finite
  exact Set.disjoint_left.2 fun y m st => Set.disjoint_left.1 d m fun F sh =>
    have : X.Stable S F y := fun v _ => st F sh v trivial
    ⟨(r ⟨y, t.sub m⟩).finrank_eq X lev this, this⟩

theorem ZetaCoefficients.cocycle (lev : IsLev p S) (h : (zetaSite N X S χ).IsCocycle n c) : (X.site' (X.zetaShape N S S χ)).IsCocycle n c := ⟨cochain lev h.1, h.deg, h.closed⟩

theorem ZetaCoefficients.isExact (lev : IsLev p S) (h : (zetaSite N X S χ).IsExact c) : (X.site' (X.zetaShape N S S χ)).IsExact c := h.imp fun _ => .imp_left (cochain lev)

theorem IsZeta.toZ' [NeZero N] (h : IsZeta X S χ c la) : X.IsGeneralZetaKernel S S χ (cong p K N) (cong p K N) stdTest c la :=
  have z := Side.isStdZ (N := N) (X := X) (c := 0) (la := 0) h.lev h.nil
    ⟨⟨rfl, fun _ _ => .zero, by simp, by simp⟩, by simp, by simp⟩ ⟨.const _, by simp, by simp⟩
  ⟨⟨h.lev, h.nil, z.lv₁, z.lv₂, z.smooth, z.compact, z.inv, h.cls.smooth, h.cls.princ, h.cls.unram⟩, subset_rfl, ZetaCoefficients.cocycle h.lev h.ker⟩

end ArtinAllFields.EF.Op
