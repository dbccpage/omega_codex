import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.ChainsTensor
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.StageClosedFibre
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R']

theorem exists_tensor {G : Type} [Group G] {φ : R →+* R'} {U V : Rep.{0} R G} {U' V' : Rep.{0} R' G}
    (a : Semi φ U U') (b : Semi φ V V') (ha : IsBC a.f) (hb : IsBC b.f) :
    ∃ c : Semi φ (U ⊗ V) (U' ⊗ V'), IsBC c.f := by
  refine ⟨⟨TensorProduct.map a.f b.f, fun g => ?_⟩, ?_⟩
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      change a.f (U.ρ g u) ⊗ₜ[R'] b.f (V.ρ g v) = U'.ρ g (a.f u) ⊗ₜ[R'] V'.ρ g (b.f v)
      rw [a.eqv, b.eqv]
    | add x y h k => simp only [map_add, h, k]
  · obtain ⟨ι, e, e', he⟩ := ha
    obtain ⟨κ, f, f', hf⟩ := hb
    exact ⟨ι × κ, e.tensorProduct f, e'.tensorProduct f', fun k => by
      simp [Module.Basis.tensorProduct_apply', he, hf]⟩

theorem isMod_one {S : Set (Pl K)} {V : Rep.{0} R (GA K N)} (h : IsMod S V) (n : ℤ) : IsMod S ((one.obj V).X n) := by
  obtain rfl | ne := eq_or_ne n 0
  · exact h
  · have := _root_.ArtinAllFields.EF.An.KosBC.subsingleton V ne
    exact ⟨fun v => .of_forall fun g => Subsingleton.elim _ _, inferInstance, fun g => LinearMap.ext fun v => Subsingleton.elim _ _⟩

omit [Fact p.Prime] in
theorem isChart_zero {ι : Type} {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R} [IsSt p R] {k : Type} [Field k]
    (h : IsChart p g η I) (hp : (p : k) = 0) : IsChart p g (0 : ι → Polynomial k) ⊥ where
  inj := h.inj
  valid := h.valid
  p_mem := hp
  coeff j i := Ideal.mem_bot.2 (Polynomial.coeff_zero i)
  deep j := by
    have : Nontrivial R := (IsSt.isLocal (p := p) (R := R)).toNontrivial
    refine Ideal.bot_pow fun z => ?_
    have e := h.deep j
    rw [z, pow_zero, Ideal.one_eq_top] at e
    exact top_ne_bot e

omit [Fact p.Prime] in
theorem isSt_field (k : Type) [Field k] (h : (p : k) = 0) : IsSt p k :=
  ⟨inferInstance, inferInstance, h ▸ IsNilpotent.zero⟩

theorem smooth_sub {S T : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} (le : T ⊆ S) (h : IsLocallyConstant (χ ∘ part S)) :
    IsLocallyConstant (χ ∘ part T) := by
  have e : χ ∘ part T = (χ ∘ part S) ∘ part T := funext fun a => by
    simp [part_part, Set.inter_eq_right.2 le]
  rw [e]
  exact h.comp_continuous (Lc.continuous_part T)

theorem fibre_stage (X : Side p K) {S T : Set (Pl K)} {A : Set (Pos K)} [IsSt p R] [IsLocalRing R] [Algebra ℤ_[p] R]
    [Algebra ℤ_[p] (ResidueField R)] {ι : Type} [Fintype ι] {g : ι → Gen K} {η : ι → Polynomial R}
    {δ : Fin N → (Af K)ˣ →* Rˣ} (lev : IsLev p S) (lev' : IsLev p T) (le : T ⊆ S)
    (hQ : S \ T = Set.range fun j => (g j).w) (hA : A = ∅ ∨ A = .univ) (hc : IsChart p g η (nilradical R))
    (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (hδ : ∀ i a, residue R (δ i a : R) = 1)
    (hη : ∀ j, (η j).map (residue R) = 0) :
    Nonempty ((ArtinAllFields.OperatorCalculus.tens (residue R)).cx.obj ((tot (chains X S (idRel N R S) A)).obj
        ((onComplexes (tensorRight (chart p N g η))).obj (one.obj (ps X T δ)))) ≅
      (chains X T (idRel N (ResidueField R) T) A).obj (ps X T (1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ))) := by
  have odd : p ≠ 2 := X.odd
  have nil : IsNilpotent (p : R) := IsSt.nil
  have hp : (p : ResidueField R) = 0 := by
    rw [← map_natCast (residue R)]; exact (nil.map (residue R)).eq_zero
  have := isSt_field (ResidueField R) hp
  have hc' := isChart_zero (k := ResidueField R) hc hp
  have sm' : ∀ i, IsLocallyConstant (⇑((1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ) i) ∘ ⇑(part T)) :=
    fun _ => IsLocallyConstant.const _
  obtain ⟨w, hw, -⟩ := principalSeries_baseChange X lev'.finite nil sm (residue R)
    (δ' := (1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ)) fun i a => by simp [hδ]
  obtain ⟨z, hz, -, -⟩ := hc.bc odd (residue R) (η' := (0 : ι → Polynomial (ResidueField R))) fun j => (hη j).symm
  obtain ⟨c, hc₂⟩ := exists_tensor w z hw hz
  obtain ⟨b, -⟩ := _root_.ArtinAllFields.EF.An.KosBC.single c hc₂
  have mP : IsMod T (ps X T δ) := isMod_ps X lev'.finite nil sm
  have mP' : IsMod T (ps X T (1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ)) :=
    isMod_ps X lev'.finite (IsSt.nil (p := p)) sm'
  have mV : IsMod S (ps X T δ ⊗ chart p N g η) :=
    IsMod.tensor mP (hc.isMod odd) (Set.union_subset le (hQ.ge.trans Set.sdiff_subset))
  obtain ⟨E, -⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.chains_baseChange X lev hA (residue R)
  have e := E _ _ b (isMod_one mV)
  obtain ⟨l, -⟩ := hc'.zero odd rfl
  obtain ⟨L, -⟩ := chains_lat (R := ResidueField R) (N := N) X lev lev' le hA
  have f := (chains X S (idRel N (ResidueField R) S) A).mapIso
    (whiskerLeftIso (ps X T (1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ)) (l ≪≫ eqToIso (by rw [← hQ])))
  exact ⟨(ArtinAllFields.OperatorCalculus.tens (residue R)).cx.mapIso ((tot (chains X S (idRel N R S) A)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (tensorRight (chart p N g η)) (.up ℤ) 0).app _)) ≪≫
    e ≪≫ ((totOne (chains X S (idRel N (ResidueField R) S) A)).app _).symm ≪≫ f ≪≫ L _ ⟨mP'.smooth, mP'.at_⟩⟩

end ArtinAllFieldsProofs.StageClosedFibre
