import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.FieldsAndLines
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.LeadingCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.StablePosition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Theta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.NormRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnVectors
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
open Expansion (form)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (G.Can.BundledLayer.K D.toR).Splits Q) [NormedAlgebra ℚ_[p] C] {κ G G' : Type} [Fintype κ] [DecidableEq κ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E : Edge p G}

theorem near_tame {R : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, R χ) : ∀ᶠ χ in E.near C, ∀ π : G →ₜ* Multiplicative ℤ_[p],
    (∀ d ∈ E.D, π d = 1) → ∀ ξ : Crys.Disc p C, R (χ * ξ.comp π) :=
  (E.eventually_mul_ball h zero_lt_one).mono fun χ h π t ξ => h _ fun d m => by simp [t d m]

theorem lead_val (hι : IsPoint ι) (τ φ : κ → G) {c : Finset κ → E.𝔸 O.WW} (h : ∀ J, (c J).IsOver) : ∀ᶠ χ in E.near C,
    (∀ i, χ (τ i) = 1) → (∀ i, χ (φ i) = 1) → ∀ π : G →ₜ* Multiplicative ℤ_[p], (∀ d ∈ E.D, π d = 1) →
    Crys.Lead (fun ξ : Crys.Disc p C => E.val ι (form c (fun i => (E.univ O.WW (τ i)).1 - 1) fun i => 1 - E.univ O.WW (φ i)) (χ * ξ.comp π)) (Fintype.card κ)
      (form (fun J => E.val ι (c J) χ) (fun i => algebraMap ℚ_[p] C (π (τ i)).toAdd) fun i => -algebraMap ℚ_[p] C (π (φ i)).toAdd) := by
  filter_upwards [near_tame (val_form (C := C) E hι τ φ h),
    eventually_all.2 fun J => (E.overFun_val (C := C) hι (h J)).1.approx (Chars.affinoid_ball (r := 2⁻¹) (by norm_num))] with χ v ap a b π t
  refine (Crys.Lead.sum .univ (F := fun J ξ => E.val ι (c J) (χ * ξ.comp π) *
    ((∏ i ∈ J, ((ξ (π (τ i)) : C) - 1)) * ∏ i ∈ Jᶜ, (1 - (ξ (π (φ i)) : C)))) fun J _ => ?_).congr fun ξ _ => ?_
  · have l : Crys.Lead (fun ξ : Crys.Disc p C => E.val ι (c J) (χ * (1 * ξ.comp π))) 0 _ :=
      .of_approx ((ap J).affine Crys.Disc.affinoid 1 π fun ξ m => by rw [one_mul]; exact fun g _ => m _ trivial)
    have := l.mul ((Crys.Lead.prod J fun i _ => .apply (C := C) (π (τ i))).mul
      (Crys.Lead.prod Jᶜ fun i _ => (Crys.Lead.apply (C := C) (π (φ i))).map (-.id C C)))
    simpa [Expansion.mono, show (1 : Crys.Disc p C).comp π = 1 from rfl] using this
  · rw [v π t]; simp [form, Expansion.mono, a, b]

def Stab (N : LimitField p) (t : Bool) (χ : 𝔾 p → Cˣ) (x : Mod.Row p D.basic.N → P.E.V) : Prop :=
  ∀ (M : LimitField p) [D.B.Over M.toSubgroup], N ≤ M → M ≤ D.K → ∀ δ : Mod.BlockCharacters D.basic.N D.B M C, P.c.IsBlk χ δ →
    ∃ a : Cˣ, ∀ z : Multivectors.Multi δ, Multivectors.Alt z → z (P.E.pos δ x) = a * z (Multivectors.hPos (fun v : D.B.PrimesAboveP M => 𝔏.Bd v.K) t δ)

variable {L N : LimitField p} [D.B.Over L.toSubgroup]

def Tame {U} (π : Cl L.toSubgroup U →ₜ* Multiplicative ℤ_[p]) : Prop := ∀ w ∈ pPlaces p, ∀ g : L.toSubgroup, g.1 ∈ w.D → π (toCl _ U g) = 1

variable (D) in
theorem Tame.units {U} [Fact (IsLevel L.toSubgroup U)] {π} (h : Tame (L := L) (U := U) π) : ∀ d ∈ (Fam.edge D.B L U).D, π d = 1 :=
  show (Fam.edge D.B L U).D ≤ π.toMonoidHom.ker from
    iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun g m => h w hw g (Place.I_le_D _ m)

variable (D) in
theorem Tame.locs {U} {π} (h : Tame (L := L) (U := U) π) (v u) : π (Multivectors.localToClassGroup D.B L U v u) = 1 := by
  change π (D.B.comp v.emb (toCl _ U) u) = 1
  rw [D.B.comp_apply]; exact h _ (D.B.place_mem v.emb) _ (D.B.mem_D.2 ⟨_, rfl⟩)

end ArtinSoluble.L.Purity₂.Tr
