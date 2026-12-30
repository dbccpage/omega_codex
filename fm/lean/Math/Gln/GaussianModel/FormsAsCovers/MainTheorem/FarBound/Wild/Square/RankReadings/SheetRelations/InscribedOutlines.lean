import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.SquareData

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Set Robustness Counted Diagonal.True NumberField
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Graph (Meets IsGauss)
open Kept (port exponents Outline IsEven)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n} {P ι : Type} [Divisors P] [Fintype ι]

section
variable {X : Summit.Model P d}

def Lower.IsInscribed (D : Lower ι c X) : Prop :=
  D.total.NearlyContainsPolytopes ∧ ∀ m φ, ∃ ψ : D.outline.E, ∀ i, D.footed.Comes fun p => |D.total.val m (D.pr i p) φ - -(D.χ (D.pr i p)).val ψ|

variable [NeZero d]

theorem Lower.IsInscribed.line {D : Lower ι c X} (h : D.IsInscribed) : D.line.IsInscribed := ⟨h.1, fun m φ => (h.2 m φ).imp fun _ k i => comes_line (k i)⟩

theorem Lower.IsInscribed.data [DecidableEq ι] {o slower rest} {D : Lower ι c (Whole.Charts.model slower)} (h : D.IsInscribed) (B : Basis c o X slower D rest) (e) :
    (B.data e).IsInscribed := h

end

theorem Power.inscribed {d₀ : ℕ} {P₀ P' : Type} [Meets d₀ P₀] [MulAction (Special n) P₀] [Meets d P'] {W : Counted P₀} {W' : Counted P'} {B₀ : W'.Atlas} {Y : B₀.Places P} {turn}
    {H : W.Fibres c.𝓖 Unit} {H' : W'.Fibres c.𝓖 ι} (N : Power H H' Y turn) (inscribes : N.total.model.NearlyContainsPolytopes) (even : IsEven H' B₀) (o : ι)
    (maps : ∀ m (φ : (N.total.piece m).V), (N.f o).exp φ ∈ (B₀.piece m).V) {C C' R G χ sym Λ j} (T : Whole.IsTotal H χ sym) (S : IsSlow (Y := Y) (turn := turn) H' C' R G)
    (later : ExtendsSlowerAtlas c Λ R.Γ G.𝓡 G.E) (label A₂) {A₁} (good : IsGood P₀ H C A₁) : (N.lower j T S later label A₂ good).IsInscribed := by
  refine ⟨inscribes, fun m (φ : (N.total.piece m).V) => ?_⟩
  obtain ⟨b, e⟩ := (T.base (φ - (port H ()).exp ((port H ()).proj φ))).2 (sub_eq_zero.2 (by simp [(port H ()).same]))
  have same := (port H' o).zero ((N.beside o).base b)
  rw [e, map_sub, map_sub, N.exp_inclusion, (port H' o).inv, sub_eq_zero] at same
  refine ⟨⟨(port H ()).proj φ, (S.mem_iff _).2 fun i => same ▸ even i o (Submodule.mem_iSup_of_mem m (maps m φ))⟩, fun i =>
    (congrArg R.Comes (funext fun p => ?_)).mp (Footed.Comes.sup (R := R) (N.comes S i b) (N.comes S i (-b)))⟩
  exact (congrArg (max _) (by simp only [map_neg])).trans (congrArg abs ((congrArg _ e).trans ((map_sub ..).trans (congrArg _ (T.val ..)))))

theorem single_inscribed {P₀ : Type} [Meets d P₀] [MulAction (Special n) P₀] {W : Counted P₀} {H : W.Fibres c.𝓖 Unit} {χ sym} (T : Whole.IsTotal H χ sym) {A : W.Atlas}
    (inscribes : A.model.NearlyContainsPolytopes) (even : IsEven H A) {C C' R G Λ j slow later label A₂ A₁ good} :
    ((single T A).lower (c := c) (C := C) (C' := C') (R := R) (G := G) (Λ := Λ) (A₁ := A₁) j T slow later label A₂ good).IsInscribed :=
  (single T A).inscribed inscribes even () (fun _ φ => φ.2) ..

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} {T : Total c.𝓖 𝓗 S}

theorem double_inscribed {h : T.HasSquare} {A B} (a : h.Above A B) (inscribes : A.model.NearlyContainsPolytopes) (even : IsEven (W := h.counted) h.fibres B)
    {C C' R G χ sym Λ j total slow later label A₂ A₁ good} :
    ((double a).lower (c := c) (C := C) (C' := C') (R := R) (G := G) (χ := χ) (sym := sym) (Λ := Λ) (A₁ := A₁) j total slow later label A₂ good).IsInscribed :=
  (double a).inscribed inscribes even 0 (fun m φ => ((a.over.hom 0).exp m φ).2) ..

end FormsAsCovers.Summit.Far.Halves
