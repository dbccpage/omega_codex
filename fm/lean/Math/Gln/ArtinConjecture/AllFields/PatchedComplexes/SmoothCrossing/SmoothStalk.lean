import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
import Gln.ArtinConjecture.AllFields.Complexes.Transitions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing.SmoothStalk
open ArtinSoluble CA Iwasawa IsLocalRing Function ArtinAllFields ArtinAllFields.Common Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {m M : ℕ} {O A R : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing R] [IsCNL A] [IsCNL R]

omit [IsCNL A] [IsCNL R] in
theorem exists_sec (S : F.Lev) : ∃ s : S.H ⧸ CommGroup.torsion S.H →* S.H, ∀ a, QuotientGroup.mk (s a) = a := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.H
  refine ⟨QuotientGroup.lift _ (.mk' (fun a => a / (e a).1) fun a b => by simp [div_mul_div_comm]) fun a ha => ?_, ?_⟩
  · have : e a = (⟨a, ha⟩, 1) := (e.symm_apply_eq.1 (he ⟨a, ha⟩)).symm
    simp [this]
  · exact QuotientGroup.mk_surjective.forall.2 fun a => by simp

theorem head_apply (a : S.Tor m) (i : Fin M) : EisensteinContinuation₃.head S m M a i = if h : i.1 < m then a ⟨i, h⟩ else 1 := rfl

theorem smooth_head (hmM : m ≤ M) {x : Pt O (S.Tor M) R} {y : Pt O (S.Tor m) A} {g : A →+* R} [IsLocalHom g] [PerfectField (ResidueField R)]
    (hp : (p : R) ∈ maximalIdeal R) (hx : PEtale p x) (hy : PEtale p y)
    (eq : x.pull (EisensteinContinuation₃.head S m M) = y.map g) (surj : Surjective ((residue R).comp g))
    (le : (tors O _).map x ≤ maximalIdeal R) :
    ∃ V, Smooth g V ∧ V ⊔ ((tors O _).map y).map g = (tors O _).map x := by
  have := Sheet.IsCoord.charP_residue hp
  have hpA : (p : A) ∈ maximalIdeal A := by
    by_contra h
    have := (IsLocalRing.notMem_maximalIdeal.1 h).map g
    rw [map_natCast] at this
    exact hp this
  have : PComplete p A := .of_mem _ hpA
  have hchr : ∀ a, g (y.chr a) = x.chr (EisensteinContinuation₃.head S m M a) := fun a => by rw [← Pt.chr_pull, eq]; rfl
  let r : S.Tor M →* S.Tor m := .pi fun i => Pi.evalMonoidHom _ (Fin.castLE hmM i)
  let c : S.Tor M →* ({l : Fin M // m ≤ l.1} → S.H ⧸ CommGroup.torsion S.H) :=
    .pi fun l => (QuotientGroup.mk' _).comp (Pi.evalMonoidHom _ l.1)
  obtain ⟨sec, hsec⟩ := exists_sec (p := p) S
  let s : ({l : Fin M // m ≤ l.1} → S.H ⧸ CommGroup.torsion S.H) →* S.Tor M :=
    .mk' (fun γ i => if h : m ≤ i.1 then sec (γ ⟨i, h⟩) else 1) fun a b => funext fun i => by
      by_cases h : m ≤ i.1 <;> simp [h]
  have ri : ∀ a, r (EisensteinContinuation₃.head S m M a) = a := fun a => funext fun i => by
    simp [r, head_apply, show (Fin.castLE hmM i).1 < m from i.2]
  have ci : ∀ a, c (EisensteinContinuation₃.head S m M a) = 1 := fun a => funext fun l => by
    simp [c, head_apply, show ¬ l.1.1 < m from not_lt.2 l.2]
  have rs : ∀ γ, r (s γ) = 1 := fun γ => funext fun i => by
    simp [r, s, show ¬ m ≤ (Fin.castLE hmM i).1 from not_le.2 i.2]
  have cs : ∀ γ, c (s γ) = γ := fun γ => funext fun l => by
    simp [c, s, l.2, hsec]
  have mul : ∀ {I J : Ideal R} {a b}, (x.chr a : R) - 1 ∈ I → (x.chr b : R) - 1 ∈ J → (x.chr (a * b) : R) - 1 ∈ I ⊔ J :=
    fun {I J a b} ha hb => Submodule.mem_sup.2 ⟨_, ha, _, J.mul_mem_left (x.chr a) hb, by simp; ring⟩
  have tor : ∀ a, r a = 1 → c a = 1 → IsOfFinOrder a := fun a h1 h2 => IsOfFinOrder.pi fun i => by
    by_cases h : m ≤ i.1
    · have := congrFun h2 ⟨i, h⟩
      simpa [c, QuotientGroup.eq_one_iff, CommGroup.mem_torsion] using this
    · have := congrFun h1 ⟨i, not_le.1 h⟩
      simp only [r, MonoidHom.pi_apply, Pi.evalMonoidHom_apply, Pi.one_apply] at this
      rw [show i = Fin.castLE hmM ⟨i, not_le.1 h⟩ from rfl, this]
      exact IsOfFinOrder.one
  have K : ∀ a, r a = 1 → c a = 1 → (x.chr a : R) - 1 ∈ (tors O _).map x := fun a h1 h2 => by
    rw [tors, x.map_augIdeal]
    exact Ideal.subset_span ⟨a, tor a h1 h2, rfl⟩
  obtain ⟨π, su, e, k⟩ := exists_split (p := p) (isPatch hx) (isPatch hy) r c (EisensteinContinuation₃.head S m M).toMonoidHom s ri ci rs cs g hchr
    (residue R) surj fun a h1 h2 => Ideal.Quotient.eq.2 (le (K a h1 h2))
  rw [Ideal.map_map, ← Pt.map, ← eq]
  refine ⟨_, .of_iwasawa (p := p) su e, le_antisymm (sup_le ?_ ?_) ?_⟩
  · rw [k, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact K a ha.1 ha.2
  · simp only [tors, Pt.map_augIdeal, Ideal.span_le, Pt.chr_pull]
    rintro _ ⟨a, ha, rfl⟩
    exact Ideal.subset_span ⟨_, (EisensteinContinuation₃.head S m M).toMonoidHom.isOfFinOrder ha, rfl⟩
  · rw [tors, x.map_augIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hb1 : r (a * (EisensteinContinuation₃.head S m M (r a))⁻¹) = 1 := by rw [map_mul, map_inv, ri, mul_inv_cancel]
    have hb2 : c (a * (EisensteinContinuation₃.head S m M (r a))⁻¹) = 1 := by
      rw [map_mul, map_inv, ci, inv_one, mul_one]
      exact funext fun l => by simpa [c, QuotientGroup.eq_one_iff, CommGroup.mem_torsion] using (Pi.evalMonoidHom _ l.1).isOfFinOrder ha
    rw [show a = a * (EisensteinContinuation₃.head S m M (r a))⁻¹ * EisensteinContinuation₃.head S m M (r a) by group]
    refine mul ?_ ?_
    · rw [k]; exact Ideal.subset_span ⟨_, ⟨hb1, hb2⟩, rfl⟩
    · rw [tors, Pt.map_augIdeal, ← Pt.chr_pull]
      exact Ideal.subset_span ⟨_, r.isOfFinOrder ha, rfl⟩

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing.SmoothStalk
