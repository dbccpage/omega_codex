import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Contragredient
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.DualDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open CategoryTheory Sh Ch _root_.ArtinAllFields.Cx Function
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At IndOp)
variable {p n M : ℕ} [Fact p.Prime] {K G A : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Side p K} {𝔲 : Set (Pl K)}
  {L L' : At (n + 1) G 𝔲} {J : Subgroup G} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {B : StageIndex₂ → Type} [∀ i, Ring (B i)]
  [∀ i : StageIndex₂, Algebra (R i.1) (B i)] {S : ℕ → Set (Pl K)} {σ σ' : ∀ i, G → B i}

variable (n X) in
theorem exists_eps (h : ℕ) : ∃ M ≠ 0, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], (p : R) ^ h = 0 → ∀ u ∈ cong M K (n + 1), eps p .univ R (X.cls u) = 1 := by
  let I : Ideal ℤ_[p] := .span {(p : ℤ_[p]) ^ h}
  have nil : IsNilpotent (p : ℤ_[p] ⧸ I) := ⟨h, by simpa only [map_pow, map_natCast] using Ideal.Quotient.mk_singleton_self ((p : ℤ_[p]) ^ h)⟩
  obtain ⟨M, ne, k⟩ := Lc.hasBasis_cong.eventually_iff.1
    (((eps_smooth (K := K) (T := .univ) nil).comp_continuous (Lc.continuous_cls X)).eventually_eq (1 : GA K (n + 1)))
  refine ⟨M, ne, fun R _ _ z u m => ?_⟩
  have le : I ≤ RingHom.ker (algebraMap ℤ_[p] R) := (Ideal.span_singleton_le_iff_mem _).2 (by simpa using z)
  have := congrArg (Units.map (Ideal.Quotient.lift I _ le).toMonoidHom) (k m)
  simp only [Function.comp_apply, map_one] at this
  exact this

theorem IsVal.dual {x : StageRingProduct R →+* A} {θ eig Val} (h : IsVal (X := X) (S := S) (L := L) (J := J) (σ := σ) M x θ eig Val) (lev : ∀ m, IsLev p (S m))
    (nil : ∀ j, IsNilpotent (p : R j)) (ε : ∀ j, ∀ u ∈ cong M K (n + 1), eps p .univ (R j) (X.cls u) = 1) (hL : ∀ g, L.inc g = contra (L'.inc g))
    (hσ : ∀ (i : StageIndex₂) g, σ i g = (eps p .univ (R i.1) (X.cls (L'.inc g))).val ^ n • σ' i g) :
    ∃ Val', IsVal (X := X) (S := S) (L := L') (J := J) (σ := σ') M x (fun T => θ fun i => MC.dualOp (T i))
      (fun H => eig fun i g => (eps p .univ (R i.1) (X.cls (L'.inc g))).val ^ n • H i g) Val' := by
  choose P lin op adm nul hec using fun i : StageIndex₂ => ContragredientTwist.exists_pull (J := J) (lev i.2) (nil i.1) hL (hσ i) (ε i.1)
  refine ⟨fun Z => Val fun i => P i (Z i), h.unique, fun k => h.ex (k.mono fun i => adm i _), fun c a b => ?_, fun k => h.null (k.mono fun i => nul i _), fun T => ?_,
    fun e a k => h.hecke e a (k.mono fun i => .imp (adm i _) (hec i _ _ _))⟩
  · simp only [lin]; exact h.lin c a b
  · simp only [op]; exact h.op _

end ArtinAllFields.EF.An.Core
