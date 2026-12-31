import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Iwasawa
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Generic
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Monsky

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Function Multiplicative
open Tower (IsFree IsBasis Iwasawa)

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]

namespace Measures
variable {T : Type} [CommGroup T] [TopologicalSpace T] {π : P →ₜ* T}

variable (π) in
def inflate (χ : T →* PadicAlgCl p) : Character p P := (χ.comp π.toMonoidHom).toHomUnits

theorem inflate_apply_eq_one {χ : T →* PadicAlgCl p} {y : P} : inflate π χ y = 1 ↔ χ (π y) = 1 :=
  Units.ext_iff

theorem ker_inflate (χ : T →* PadicAlgCl p) : (inflate π χ).ker = χ.ker.comap π.toMonoidHom :=
  Subgroup.ext fun _ => inflate_apply_eq_one

theorem isOpen_ker_inflate {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) :
    IsOpen ((inflate π χ).ker : Set P) := ker_inflate (π := π) χ ▸ hχ.preimage π.continuous

variable (π) in
theorem exists_measure [IsTopologicalGroup T] [CompactSpace T] {f : Character p P → PadicAlgCl p}
    (hf : IsIwasawa f) : ∃ a : Iwasawa p T, ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)),
      Tower.Iwasawa.eval p χ hχ a = f (inflate π χ) := by
  refine (Tower.Iwasawa.exists_eval_eq_of_forall (fun _ => True) (f ∘ inflate π) fun N => ?_).imp
    fun a ha χ hχ => ha χ hχ trivial
  obtain ⟨μ, hμ⟩ := isIwasawa_iff.1 hf (Tower.Iwasawa.preimage π N)
  refine ⟨μ.sum fun y c => c • Tower.Iwasawa.of p (π y), fun χ hχ hN _ => ?_⟩
  rw [comp_apply, hμ _ fun y hy => inflate_apply_eq_one.2 (hN hy)]
  simp only [map_finsuppSum, map_smul, Tower.Iwasawa.eval_of]
  rfl

variable [IsTopologicalGroup P]

variable (π) in
structure IsHomology : Prop where
  surjective : Surjective π
  ker : π.toMonoidHom.ker = (commutator P).topologicalClosure

theorem closure_commutator_le_ker {A : Type} [CommGroup A] (f : P →* A)
    (h : IsClosed (f.ker : Set P)) : (commutator P).topologicalClosure ≤ f.ker :=
  Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker f) h

theorem IsHomology.fixesClass_iff (hπ : IsHomology π) {α : MulAut P} {y : P} :
    FixesClass α y ↔ π (α y) = π y := by
  rw [FixesClass, ← hπ.ker, MonoidHom.mem_ker, map_mul_inv, mul_inv_eq_one]
  rfl

variable [CompactSpace P]

theorem IsHomology.exists_inflate_eq [T2Space T] (hπ : IsHomology π) {t : Character p P}
    (ht : IsOpen (t.ker : Set P)) :
    ∃ χ : T →* PadicAlgCl p, IsOpen (χ.ker : Set T) ∧ inflate π χ = t := by
  obtain ⟨s, hs⟩ : ∃ s : Character p T, s.comp π.toMonoidHom = t :=
    ⟨_, π.toMonoidHom.liftOfRightInverse_comp _ (rightInverse_surjInv hπ.surjective)
      ⟨t, hπ.ker.trans_le (closure_commutator_le_ker t (t.ker.isClosed_of_isOpen ht))⟩⟩
  obtain ⟨χ, rfl⟩ : ∃ χ, inflate π χ = t :=
    ⟨(Units.coeHom _).comp s, hs ▸ MonoidHom.ext fun _ => Units.ext rfl⟩
  exact ⟨χ, Tower.Profinite.isOpen_of_isOpen_comap π hπ.surjective (ker_inflate (π := π) χ ▸ ht), rfl⟩

theorem IsHomology.exists_semiconj [T2Space T] (hπ : IsHomology π) {α : MulAut P}
    (hα : Continuous α) : ∃ β : T →ₜ* T, Semiconj π α β := by
  let φ : P →ₜ* T := π.comp ⟨α.toMonoidHom, hα⟩
  have h := hπ.ker.trans_le (closure_commutator_le_ker _ (Tower.Profinite.isClosed_ker φ))
  exact ⟨_, fun y => (Tower.Profinite.descend_apply π hπ.surjective φ h y).symm⟩

theorem exists_isHomology [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P) :
    ∃ π : P →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]), IsHomology π := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  let T := Multiplicative (Fin g ⊕ Fin g → ℤ_[p])
  obtain ⟨x, hx⟩ : ∃ x : Fin g ⊕ Fin g → T, IsBasis p x :=
    ⟨fun i => ofAdd (Pi.single i 1), .refl _, fun _ => rfl⟩
  obtain ⟨π, ha, hb⟩ : ∃ π : P →ₜ* T, π ∘ a = x ∘ .inl ∧ π ∘ b = x ∘ .inr :=
    h.exists_lift (P := .of T) (Forms.Rigidity.isProPGroup_of_tendsto (IsFree.isProP p T).tendsto_pow)
      (show AnabelianReciprocityLaw.surfaceWord (x ∘ .inl) (x ∘ .inr) ![] = 1 by simp [AnabelianReciprocityLaw.surfaceWord])
  have hπ : ∀ i, π (Sum.elim a b i) = x i := Sum.forall.2 ⟨congrFun ha, congrFun hb⟩
  refine ⟨π, fun z => ?_, le_antisymm (fun y (hy : π y = 1) => by_contra fun ne => ?_)
    (closure_commutator_le_ker _ (Tower.Profinite.isClosed_ker π))⟩
  · exact hx.induction_on (P := (· ∈ π.toMonoidHom.range)) z (isCompact_range π.continuous).isClosed
      (one_mem _) (fun i => ⟨_, hπ i⟩) fun _ _ => mul_mem
  obtain ⟨ε, hε⟩ := hP.exists_ne_one_iff.2 ne
  let η := (hx.constr fun i => ε (Sum.elim a b i)).comp π
  have : Set.EqOn ε η (Set.range a ∪ Set.range b) := by
    rw [← Set.Sum.elim_range]
    rintro _ ⟨i, rfl⟩
    simp [η, hπ]
  have : ⇑ε = η := Continuous.ext_on (X := ℤ_[p]) (h.dense (P := .of P) hP.1) ε.continuous η.continuous
    (MonoidHom.eqOn_closure (f := ε.toMonoidHom) (g := η.toMonoidHom) this)
  exact hε ((congrFun this y).trans (by simp [η, hy]))

end Measures

open Measures in
theorem monsky [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : IsProSurfaceGroup p g P) : Monsky p P := by
  intro f t hf ht ne
  obtain ⟨π, hπ⟩ := exists_isHomology hP
  obtain ⟨a, ha⟩ := exists_measure π hf
  obtain ⟨χ, hχ, rfl⟩ := hπ.exists_inflate_eq ht
  obtain ⟨S, hS, h⟩ := Tower.Iwasawa.exists_finset_eval_ne_zero (a := a) fun e => ne <| by
    rw [← ha χ hχ, e, map_zero]
  choose y hy using hπ.surjective
  have : ∀ x ∈ S, ∀ᶠ s in generic p P, s (y x) ≠ 1 := fun x hx =>
    eventually_apply_ne_one <| hP.exists_ne_one_iff.2 fun e =>
      hS ((hy x).symm.trans (hπ.ker.ge e) ▸ hx)
  filter_upwards [eventually_isOpen_ker, S.eventually_all.2 this] with s hs hsS
  obtain ⟨ψ, hψ, rfl⟩ := hπ.exists_inflate_eq hs
  exact ha ψ hψ ▸ h ψ hψ (by simpa only [Ne, inflate_apply_eq_one, hy] using hsS)

end MainClauses.AnabelianReciprocity.ProP.Density
