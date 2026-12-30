import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.ChainsTensor
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.HidaEigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockFibreIsomorphism
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
open Topology

variable {G R R' : Type} [Group G] [CommRing R] [CommRing R'] {φ : R →+* R'}

theorem semi_tensor {V W : Rep.{0} R G} {V' W' : Rep.{0} R' G} (a : Semi φ V V') (b : Semi φ W W')
    (ha : IsBC a.f) (hb : IsBC b.f) : ∃ c : Semi φ (V ⊗ W) (V' ⊗ W'), IsBC c.f := by
  obtain ⟨ι, u, u', hu⟩ := ha
  obtain ⟨κ, v, v', hv⟩ := hb
  refine ⟨⟨TensorProduct.map a.f b.f, fun g x => ?_⟩, ⟨_, u.tensorProduct v, u'.tensorProduct v', fun k => ?_⟩⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [a.eqv, b.eqv]
    | add x y hx hy => simp only [map_add, hx, hy]
  · simp [Module.Basis.tensorProduct_apply', hu, hv]

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem exists_compactInduction_trivial_baseChange (φ : R →+* R') {T : Set (Pl K)} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt T J) :
    ∃ w : Semi φ ((compactInductionFunctor R T J).obj (Rep.trivial R J R)) ((compactInductionFunctor R' T J).obj (Rep.trivial R' J R')), IsBC w.f := by
  obtain ⟨C, hC⟩ := IsCompactOpenSubgroupAt.exists_sum h
  obtain ⟨e, he⟩ := hC R (Rep.trivial R J R) (fun _ => .of_forall fun _ => rfl)
  obtain ⟨e', he'⟩ := hC R' (Rep.trivial R' J R') (fun _ => .of_forall fun _ => rfl)
  have mem (f : (compactInductionFunctor R T J).obj (Rep.trivial R J R)) :
      (fun a => φ (f.1 a)) ∈ indSub {b : GA K N × J × R' | part T b.1 = b.2.1 ∧ b.2.2 = 1} (Rep.trivial R' J R') := by
    obtain ⟨a, c, C, k, z⟩ := f.2
    refine ⟨fun b hb g => ?_, c.mono fun _ h g => congrArg φ (h g), C, k, fun g hg => ?_⟩
    · have := congrArg φ (a (b.1, b.2.1, 1) ⟨hb.1, rfl⟩ g)
      simpa [hb.2] using this
    · have := congrArg φ (z g fun b m => hg (b.1, b.2.1, 1) ⟨m.1, rfl⟩)
      simpa using this
  refine ⟨⟨⟨⟨fun f => ⟨_, mem f⟩, fun f g => Subtype.ext (funext fun a => map_add φ _ _)⟩,
    fun r f => Subtype.ext (funext fun a => map_mul φ r _)⟩, fun _ _ => rfl⟩,
    ⟨_, Module.Basis.ofRepr e, Module.Basis.ofRepr e', fun k => e'.injective (Finsupp.ext fun c => ?_)⟩⟩
  refine (he' _ c).trans ?_
  change φ ((e.symm (Finsupp.single k 1)).1 c) = e' (e'.symm (Finsupp.single k 1)) c
  rw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem isMod_one {T : Set (Pl K)} {V : Rep.{0} R (GA K N)} (h : IsMod T V) (n : ℤ) : IsMod T ((one.obj V).X n) := by
  obtain rfl | ne := eq_or_ne n 0
  · exact h
  · have := ArtinAllFields.EF.An.KosBC.subsingleton V ne
    exact ⟨fun v => .of_forall fun _ => Subsingleton.elim _ _, inferInstance, fun g => LinearMap.ext fun v => Subsingleton.elim _ _⟩

omit [Fact p.Prime] in
theorem chart_zero {k : Type} [Field k] [Nontrivial R] {ι : Type} {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}
    (h : IsChart p g η I) (nk : (p : k) = 0) : IsChart p g (0 : ι → Polynomial k) (nilradical k) := by
  refine ⟨h.inj, h.valid, mem_nilradical.2 ⟨1, by rw [pow_one, nk]⟩,
    fun j i => by rw [Pi.zero_apply, Polynomial.coeff_zero]; exact zero_mem _, fun j => ?_⟩
  have ne : depth p (g j).w ≠ 0 := fun e => by
    have d := h.deep j
    rw [e, pow_zero, Ideal.one_eq_top] at d
    exact top_ne_bot d
  rw [nilradical_eq_zero]
  exact zero_pow ne

theorem stage [IsSt p R] [IsLocalRing R] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (ResidueField R)] (X : Side p K)
    {L : Set (Pl K)} (lev : IsLev p L) {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) {ι : Type} [Fintype ι]
    {g : ι → Gen K} {η : ι → Polynomial R} (h : IsChart p g η (nilradical R))
    (hL : L \ wild p K = Set.range fun j => (g j).w)
    {δ : Fin N → (Af K)ˣ →* Rˣ} (smw : ∀ k, IsLocallyConstant (δ k ∘ part (wild p K))) (one_ : ∀ k a, residue R (δ k a : R) = 1)
    (B : Blk N M K) (le : B.V ⊆ wild p K) {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) :
    Nonempty ((ArtinAllFields.OperatorCalculus.tens (residue R)).cx.obj
        ((par X (wild p K) δ B ⋙ tensorRight (chart p N g η) ⋙ chains X L (idRel N R L) A).obj
          ((compactInductionFunctor R B.V J).obj (Rep.trivial R J R))) ≅
      (chains X (wild p K) (parRel X (wild p K) 1 B) A).obj
        ((compactInductionFunctor (ResidueField R) B.V J).obj (Rep.trivial (ResidueField R) J (ResidueField R)))) := by
  have hk : IsNilpotent (p : R) := IsSt.nil
  have nk : (p : ResidueField R) = 0 := by
    rw [← map_natCast (residue R)]
    exact (hk.map (residue R)).eq_zero
  have : IsSt p (ResidueField R) := { isLocal := inferInstance, artinian := inferInstance, nil := ⟨1, by simp [nk]⟩ }
  have wl : IsLev p (wild p K) := ⟨lev.finite.subset lev.wild, le_rfl⟩
  have sub : wild p K ⊆ L := lev.wild
  obtain ⟨c, hc⟩ := exists_compactInduction_trivial_baseChange (residue R) hJ
  have mW : IsMod B.V ((compactInductionFunctor R B.V J).obj (Rep.trivial R J R)) := hJ.isMod (fun _ => .of_forall fun _ => rfl)
  have mW' : IsMod B.V ((compactInductionFunctor (ResidueField R) B.V J).obj (Rep.trivial (ResidueField R) J (ResidueField R))) :=
    hJ.isMod (fun _ => .of_forall fun _ => rfl)
  obtain ⟨a, ha, -⟩ := parabolicInduction_baseChange X (δ := δ) wl.finite hk smw (residue R)
    (δ' := (1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ)) (fun k a => by simp [one_]) le mW.smooth c
  have z (j : ι) : (0 : ι → Polynomial (ResidueField R)) j = (η j).map (residue R) := by
    ext k
    simp [((mem_nilradical.1 (h.coeff j k)).map (residue R)).eq_zero]
  obtain ⟨b, hb, -⟩ := h.bc X.odd (residue R) z
  obtain ⟨w, hw⟩ := semi_tensor a b (ha hc) hb
  obtain ⟨β, -⟩ := ArtinAllFields.EF.An.KosBC.single w hw
  have h' := chart_zero (k := ResidueField R) h nk
  obtain ⟨ez, -⟩ := h'.zero (N := N) X.odd rfl
  rw [← hL] at ez
  have mP := isMod_par X (δ := δ) wl.finite hk smw le mW
  have mC : IsMod (L \ wild p K) (chart p N g η) := hL ▸ h.isMod X.odd
  have mU := mP.tensor mC (S := L) (Set.union_subset sub Set.sdiff_subset)
  obtain ⟨eb, -⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.chains_baseChange (p := p) (N := N) X lev hA (residue R)
  obtain ⟨el, -⟩ := chains_lat (N := N) (R := ResidueField R) X lev wl sub hA
  have mP' := isMod_par X (R := ResidueField R) (δ := (1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ)) wl.finite
    ⟨1, by simp [nk]⟩ (fun _ => IsLocallyConstant.const _) le mW'
  obtain ⟨ei, -⟩ := chains_ind (p := p) (N := N) X wl
    (ExactFreeChains.off_par X (R := ResidueField R) (S := wild p K) (1 : Fin N → (Af K)ˣ →* (ResidueField R)ˣ) B) hA
  exact ⟨(ArtinAllFields.OperatorCalculus.tens (residue R)).cx.mapIso ((totOne (chains X L (idRel N R L) A)).app _) ≪≫
    eb _ _ β (isMod_one mU) ≪≫ ((totOne (chains X L (idRel N (ResidueField R) L) A)).app _).symm ≪≫
    (chains X L (idRel N (ResidueField R) L) A).mapIso (whiskerLeftIso _ ez) ≪≫
    el _ ⟨mP'.smooth, mP'.at_⟩ ≪≫ ei.app _⟩

end ArtinAllFieldsProofs.BlockFibreIsomorphism
