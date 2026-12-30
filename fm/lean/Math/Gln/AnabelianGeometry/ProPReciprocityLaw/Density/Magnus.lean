import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Iwasawa
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Magnus.Fourier
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Magnus.Jacobian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Function Matrix
open Forms.Rigidity (IsProPGroup IsProPresentation)

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]

namespace Magnus
variable {a b : Fin g → P}

theorem exists_character [IsTopologicalGroup P] (h : IsProPresentation p a b) (k : Fin g) (m : ℕ) :
    ∃ τ : Character p P, IsOpen (τ.ker : Set P) ∧ (∀ i ≠ k, τ (a i) = 1) ∧ (∀ i, τ (b i) = 1) ∧
      IsPrimitiveRoot (τ (a k)) (p ^ m) := by
  obtain ⟨ε, hε⟩ := exists_padicCharacter h (Pi.mulSingle k (.ofAdd 1)) 1
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m)
  have hζ := hζ.isUnit_unit (NeZero.ne _)
  obtain ⟨φ, hφ, e, -⟩ := Generic.exists_padicPow hζ.pow_eq_one
  simp only [funext_iff, Function.comp_apply] at hε
  exact ⟨φ.comp ε.toMonoidHom, (hφ.comp_continuous (map_continuous ε)).isOpen_fiber 1,
    by simp +contextual [hε, e, hζ]⟩

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {A : Type} [CommGroup A]
  [Finite A] (hP : IsProPGroup p P) (h : IsProPresentation p a b) (π : P →* A)
include hP h

theorem exists_foxDerivatives : ∀ y, ∃ D : Fin g ⊕ Fin g → groupRing p A, ∀ χ : Character p A,
    ∀ c ∈ crossedHoms (χ.comp π), ∑ j, (D j).1 χ * c (Sum.elim a b j) = c y := by
  let S : Set (P × (Fin g ⊕ Fin g → groupRing p A)) := {q | ∀ χ : Character p A,
    ∀ c ∈ crossedHoms (χ.comp π), ∑ j, (q.2 j).1 χ * c (Sum.elim a b j) = c q.1}
  have closed : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    refine isClosed_iInter fun χ => isClosed_biInter fun c hc => isClosed_eq
      (continuous_finsetSum _ fun j _ => .mul_const ?_ _) (hc.1.comp continuous_fst)
    have : Continuous fun q : P × (Fin g ⊕ Fin g → groupRing p A) => (q.2 j).1 := by fun_prop
    exact continuous_pi_iff.1 this χ
  have generator (k) : ∃ D, (Sum.elim a b k, D) ∈ S :=
    ⟨Pi.single k ⟨1, one_mem_groupRing⟩, fun χ c _ =>
      (Fintype.sum_eq_single k fun j hj => by simp [hj]).trans (by simp)⟩
  let shift (x) (d : groupRing p A) : groupRing p A :=
    ⟨_, mul_mem_groupRing (apply_mem_groupRing (π x)) d.2⟩
  exact mem_of_generators hP h
    { carrier := {y | ∃ D, (y, D) ∈ S}
      one_mem' := ⟨0, fun χ c hc => by simp [hc.2.apply_one]⟩
      mul_mem' := fun {x y} ⟨D, hD⟩ ⟨E, hE⟩ => ⟨D + shift x ∘ E, fun χ c hc => by
        rw [hc.2, ← hD χ c hc, ← hE χ c hc, Finset.mul_sum, ← Finset.sum_add_distrib]
        simp [shift, add_mul, mul_assoc]⟩
      inv_mem' := fun {x} ⟨D, hD⟩ => ⟨-(shift x⁻¹ ∘ D), fun χ c hc => by
        rw [hc.2.apply_inv, ← hD χ c hc, Finset.mul_sum]
        simp [shift, mul_assoc]⟩ }
    (by simpa [Set.image] using isClosedMap_fst_of_compactSpace S closed)
    (fun i => generator (.inl i)) fun i => generator (.inr i)

theorem exists_trace (hπ : IsOpen (π.ker : Set P)) (onto : Surjective π) {α : MulAut P}
    (cont : Continuous α) (hα : ∀ y, FixesClass α y) (τ : Character p A) {k : Fin g}
    (ha : ∀ i ≠ k, τ (π (a i)) = 1) (hb : ∀ i, τ (π (b i)) = 1) :
    ∃ f ∈ groupRing p A, (∀ χ ≠ 1, f χ = memberTrace (χ.comp π) α) ∧
      ∃ z : ℤ_[p], f 1 + z • (orderOf τ : PadicAlgCl p) = 2 * g - 2 := by
  have all (H : Subgroup A) (ha : ∀ i, π (a i) ∈ H) (hb : ∀ i, π (b i) ∈ H) : ∀ x, x ∈ H :=
    onto.forall.2 (mem_of_generators hP h (H.comap π)
      (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H.ker_le_comap π) hπ)) ha hb)
  choose D hD using fun i => exists_foxDerivatives hP h π (α (Sum.elim a b i))
  let J (χ : Character p A) := Matrix.of fun i j => (D i j).1 χ
  let ρ (χ : Character p A) := foxVector (χ.comp π) a b
  let u (χ : Character p A) := (J χ).trace - 1 - memberTrace (χ.comp π) α
  have hJ (χ : Character p A) : IsFoxJacobian (χ.comp π) a b α (J χ) :=
    fun c hc => funext fun i => hD i χ c hc
  have eigen (χ j) : ∑ i, ρ χ i * (D i j).1 χ = ρ χ j * u χ := by
    by_cases e : χ.comp π = 1
    · simp [ρ, e]
    exact (congrFun ((hJ χ).vecMul_eq hP h (Subgroup.isOpen_mono (χ.ker.ker_le_comap π) hπ) e
      ⟨cont, fun y => congrArg χ (apply_eq_of_fixesClass π (π.ker.isClosed_of_isOpen hπ) (hα y))⟩)
      j).trans (mul_comm _ _)
  have hρ : ∀ i, (ρ · i) ∈ groupRing p A :=
    Sum.rec (fun _ => sub_mem one_mem_groupRing (apply_mem_groupRing _))
      fun _ => sub_mem (apply_mem_groupRing _) one_mem_groupRing
  have mem (j) : (fun χ => ρ χ j * u χ) ∈ groupRing p A := by
    simp only [← eigen, ← Finset.sum_fn]
    exact sum_mem fun i _ => mul_mem_groupRing (hρ i) (D i j).2
  obtain ⟨v, hv, hvu⟩ := exists_eq_of_denominators (all (denominators u) (fun i => mem (.inr i))
    fun i => by simpa [mem_denominators, ρ, foxVector, Pi.neg_def, sub_mul] using neg_mem (mem (.inl i)))
  obtain ⟨z, hz⟩ := exists_apply_one_eq (.zpowers τ) (sub_mem hv (D (.inr k) (.inr k)).2)
    fun χ ⟨n, hn⟩ ne => by
      have ha (i) (hi : i ≠ k) : χ (π (a i)) = 1 := by simp [← hn, ha i hi]
      have hb (i) : χ (π (b i)) = 1 := by simp [← hn, hb]
      have : ρ χ (.inr k) ≠ 0 := fun e => ne <| MonoidHom.ext <| all χ.ker
        (fun i => (ne_or_eq i k).elim (ha i) fun hi => hi ▸ Units.ext (sub_eq_zero.1 e)) hb
      rw [Pi.sub_apply, sub_eq_zero, hvu χ ne, ← mul_right_inj' this, ← eigen]
      exact Fintype.sum_eq_single _ (by simp +contextual [ρ, foxVector, ha, hb])
  have diagonal (i) : (D i i).1 1 = 1 :=
    (congrFun₂ (IsFoxJacobian.eq_one hP h (hJ 1) hα) i i).trans (one_apply_eq i)
  refine ⟨∑ i, (D i i).1 - 1 - v, sub_mem (sub_mem (sum_mem fun i _ => (D i i).2) one_mem_groupRing) hv,
    fun χ ne => by simp [hvu χ ne, u, J, Matrix.trace], z, ?_⟩
  rw [← Nat.card_zpowers, hz]
  simp [diagonal]
  ring

end Magnus

open Magnus in
theorem magnusTrace [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : IsProSurfaceGroup p g P) (hg : 2 ≤ g) : MagnusTrace p P g := by
  classical
  refine fun α cont hα => ⟨fun t => if t = 1 then (2 * g - 2 : ℕ) else memberTrace t α,
    isIwasawa_iff.2 fun U => ?_, by simp, fun t _ ne => by simp [ne]⟩
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  obtain ⟨m, hm⟩ : ∃ m, U.toSubgroup.index = p ^ m := (hP.1 U).exists_card_eq
  obtain ⟨τ, hτ, ha, hb, root⟩ := exists_character h ⟨0, by omega⟩ m
  obtain ⟨A, _, _, π, hπ, onto, factor⟩ : ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (π : P →* A),
      IsOpen (π.ker : Set P) ∧ Surjective π ∧
        ∀ t : Character p P, U.toSubgroup ⊓ τ.ker ≤ t.ker → ∃ χ : Character p A, χ.comp π = t :=
    let V : OpenNormalSubgroup P := U ⊓ ⟨⟨τ.ker, hτ⟩, τ.normal_ker⟩
    ⟨Abelianization (P ⧸ V.toSubgroup), inferInstance, inferInstance,
      Abelianization.of.comp (QuotientGroup.mk' _),
      ((Forms.Rigidity.isLocallyConstant_mk V).comp Abelianization.of).isOpen_fiber 1,
      QuotientGroup.mk_surjective.comp QuotientGroup.mk_surjective,
      fun t ht => ⟨Abelianization.lift (QuotientGroup.lift _ t ht), rfl⟩⟩
  obtain ⟨τ, rfl⟩ := factor τ inf_le_right
  obtain ⟨n, hn⟩ := root.dvd_of_pow_eq_one _ (DFunLike.congr_fun (pow_orderOf_eq_one τ) _)
  obtain ⟨f, hf, value, z, hz⟩ := exists_trace hP.1 h π hπ onto cont hα τ ha hb
  rw [groupRing, ← onto.range_comp, ← Finsupp.range_linearCombination] at hf
  obtain ⟨μ, hμ⟩ := hf
  obtain ⟨ν, hν⟩ := exists_normElement (p := p) U.toSubgroup
  refine ⟨μ + z • n • ν, fun t ht => ?_⟩
  obtain ⟨χ, rfl⟩ := factor t (inf_le_left.trans ht)
  have : Finsupp.linearCombination ℤ_[p] (fun y => (χ.comp π y).val) μ = f χ := by
    simp [← hμ, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_add, map_smul, map_nsmul, hν _ ht, this]
  split_ifs with e
  · obtain rfl : χ = 1 := (MonoidHom.cancel_right onto).1 e
    rw [Nat.cast_sub (by omega)]
    simpa [hn, hm, mul_comm] using hz.symm
  · simp [value χ fun h => e (h ▸ rfl)]

end MainClauses.AnabelianReciprocity.ProP.Density
