import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.CorollaryReduction
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DensePullback
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

def pull {E : PField p} {B B' : Dom E} {f : B →+* B'} (hf : IsMap f) (b : B'.Pt) : B.Pt where
  f := b.f.comp f
  lin a := by rw [RingHom.comp_apply, hf.lin, b.lin]
  le a := b.le (f a)
  lt a h := b.lt (f a) fun hu => h (hf.loc.map_nonunit a hu)

theorem data_pull {C : Const p} {𝒦 E : PField p} {I : Type} {B B' : Dom E} {f : B →+* B'}
    {w : B} {ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B} {z : I → Fin C.N → B.Pt → PadicAlgCl p}
    {w' : B'} {ρ' : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B'} {z' : I → Fin C.N → B'.Pt → PadicAlgCl p}
    (hf : IsFamMap C f w ρ z w' ρ' z') (b : B'.Pt)
    (G₁ : PadicAlgCl p → MatrixFunctionTuple C 𝒦 I → (I → Fin C.N → PadicAlgCl p) → Prop) :
    G₁ (b.f w') (fun u s => (ρ' u s).map b.f) (fun u i => z' u i b) ↔
      G₁ ((pull hf.toIsMap b).f w) (fun u s => (ρ u s).map (pull hf.toIsMap b).f)
        (fun u i => z u i (pull hf.toIsMap b)) := by
  have hρ : (fun u s => (ρ' u s).map b.f) = fun u s => (ρ u s).map (pull hf.toIsMap b).f := by
    funext u s
    rw [← hf.rep u s, Matrix.map_map]
    rfl
  have hz : (fun u i => z' u i b) = fun u i => z u i (pull hf.toIsMap b) := by
    funext u i
    exact hf.mark u i b _ rfl
  have hw : b.f w' = (pull hf.toIsMap b).f w := congrArg b.f hf.w.symm
  rw [hρ, hz, hw]

theorem dense_range {E : PField p} {B B' : Dom E} {f : B →+* B'} (hf : IsMap f) (inj : Function.Injective f)
    {Z : B.Pt → Prop} (hZ : ∀ b, Z (pull hf b)) : B.Dense Z := fun a ha =>
  inj <| by
    rw [map_zero]
    exact B'.dense (f a) fun b _ => ha _ (hZ b)

theorem good {C : Const p} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {w₁ : ℕ} {I : Type} {E₀ E : PField p}
    {V₀ : MatrixFunctionTuple C 𝒦 I} {G₁ : PadicAlgCl p → MatrixFunctionTuple C 𝒦 I → (I → Fin C.N → PadicAlgCl p) → Prop} {G₂ : MatrixFunctionTuple C 𝒦 I → Prop}
    (hG : IsGood C w₁ E₀ V₀ G₁ G₂) (hE : E₀ ≤ E) {Z B N : Dom E}
    {wZ : Z} {ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z} {zZ : I → Fin C.N → Z.Pt → PadicAlgCl p}
    {wB : B} {ρB : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B} {zB : I → Fin C.N → B.Pt → PadicAlgCl p}
    {wN : N} {ρN : I → 𝒦.fixingSubgroup → Mat (2 * C.b) N} {zN : I → Fin C.N → N.Pt → PadicAlgCl p}
    {f : Z →+* B} {h : N →+* B} (hZ : IsFam C wZ ρZ zZ) (hN : IsFam C wN ρN zN)
    {b₀ : Z.Pt} (h0 : b₀.f wZ = 0) (hV : ∀ u s, (ρZ u s).map b₀.f = V₀ u s)
    (ht : ∀ u, TrueAt C b₀ wZ (ρZ u) (zZ u))
    (hf : IsFamMap C f wZ ρZ zZ wB ρB zB) (hh : IsFamMap C h wN ρN zN wB ρB zB) (inj : Function.Injective h)
    (n : N.Pt) : G₁ (n.f wN) (fun u s => (ρN u s).map n.f) (fun u i => zN u i n) := by
  have onB : ∀ b : B.Pt, G₁ (b.f wB) (fun u s => (ρB u s).map b.f) (fun u i => zB u i b) := fun b =>
    (data_pull hf b G₁).2 (hG.start E hE Z wZ ρZ zZ hZ b₀ h0 hV ht _)
  exact hG.closed₁ E hE N wN ρN zN hN
    (dense_range hh.toIsMap inj fun b => (data_pull hh b G₁).1 (onB b)) n

end ArtinAllFieldsProofs.DensePullback
