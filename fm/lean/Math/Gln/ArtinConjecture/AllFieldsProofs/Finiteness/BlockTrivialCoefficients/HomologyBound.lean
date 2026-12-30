import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockHomologyBound
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.EF.Sh.PatchedBaseChange

theorem exists_linearMap_generalizedInverse {L V W : Type} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W] (f : V →ₗ[L] W) :
    ∃ g : W →ₗ[L] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨G, fun v => ?_⟩
  have h₁ : G (f v) = g (f.rangeRestrict v) := LinearMap.congr_fun hG (f.rangeRestrict v)
  have h₂ : f.rangeRestrict (g (f.rangeRestrict v)) = f.rangeRestrict v := LinearMap.congr_fun hg _
  rw [h₁]
  exact congrArg Subtype.val h₂

theorem exists_rk {L : Type} [Field L] (Y : ArtinAllFields.OperatorCalculus.Cx L) (n : ℤ) [Module.Finite L (Y.homology n)] :
    Nonempty (FiniteRankHomotopy (Fin (Module.finrank L (Y.homology n))) (n - 1) n (n + 1) Y 1) := by
  obtain ⟨inj, sur, ei, eπ⟩ := HomotopyMultiplicities.pres n Y
  obtain ⟨b, hb⟩ := exists_linearMap_generalizedInverse (Y.d n (n + 1)).hom
  obtain ⟨g, hg⟩ := exists_linearMap_generalizedInverse (Y.toCycles (n - 1) n).hom
  let B := Module.finBasis L (Y.homology n)
  have : Module.Projective L (Y.homology n) := .of_basis B
  obtain ⟨τ, hτ⟩ := (Y.homologyπ n).hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sur)
  obtain ⟨ρ, hρ⟩ := (Y.iCycles n).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  let z : Y.X n →ₗ[L] Y.cycles n := ρ ∘ₗ (.id - b ∘ₗ (Y.d n (n + 1)).hom)
  let q : Y.X n →ₗ[L] Y.homology n := (Y.homologyπ n).hom ∘ₗ z
  refine ⟨⟨g ∘ₗ (z - τ ∘ₗ q), b, fun l => B.coord l ∘ₗ q, fun l => (Y.iCycles n).hom (τ (B l)), fun y => ?_⟩⟩
  have hz : (Y.iCycles n).hom (z y) = y - b ((Y.d n (n + 1)).hom y) := by
    obtain ⟨x, hx⟩ : y - b ((Y.d n (n + 1)).hom y) ∈ (Y.iCycles n).hom.range := by
      rw [ei, LinearMap.mem_ker, map_sub, hb, sub_self]
    have : z y = ρ (y - b ((Y.d n (n + 1)).hom y)) := rfl
    rw [this, ← hx]; exact congrArg _ (LinearMap.congr_fun hρ x)
  have hw : (Y.d (n - 1) n).hom (g (z y - τ (q y))) = (Y.iCycles n).hom (z y - τ (q y)) := by
    obtain ⟨x, hx⟩ : z y - τ (q y) ∈ (Y.toCycles (n - 1) n).hom.range := by
      rw [eπ, LinearMap.mem_ker, map_sub]; exact sub_eq_zero.2 (LinearMap.congr_fun hτ (q y)).symm
    rw [← hx]
    exact congr($(Y.toCycles_i (n - 1) n).hom (g _)).symm.trans (congrArg (Y.iCycles n).hom (hg x))
  have hs : ∑ l, B.coord l (q y) • (Y.iCycles n).hom (τ (B l)) = (Y.iCycles n).hom (τ (q y)) := by
    conv_rhs => rw [← B.sum_repr (q y), map_sum, map_sum]
    simp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  rw [hw, hs, map_sub, hz, one_smul]
  abel

theorem finrank_le_of_rk {L : Type} [Field L] {Y : ArtinAllFields.OperatorCalculus.Cx L} {n : ℤ} {r : ℕ} (h : FiniteRankHomotopy (Fin r) (n - 1) n (n + 1) Y 1) :
    Module.Finite L (Y.homology n) ∧ Module.finrank L (Y.homology n) ≤ r := by
  obtain ⟨inj, sur, ei, eπ⟩ := HomotopyMultiplicities.pres n Y
  let T : (Fin r → L) →ₗ[L] Y.X n := Fintype.linearCombination L h.t
  let f : Y.cycles n →ₗ[L] Fin r → L := LinearMap.pi fun l => h.s l ∘ₗ (Y.iCycles n).hom
  have le : f.ker ≤ (Y.homologyπ n).hom.ker := fun z (m : f z = 0) => by
    have d : (Y.d n (n + 1)).hom ((Y.iCycles n).hom z) = 0 := ei.le ⟨z, rfl⟩
    refine eπ.le ⟨h.a ((Y.iCycles n).hom z), inj ?_⟩
    have e := h.eq ((Y.iCycles n).hom z)
    have s0 (l) : h.s l ((Y.iCycles n).hom z) = 0 := congrFun m l
    rw [d, map_zero, add_zero, one_smul] at e
    simp only [s0, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (congr($(Y.toCycles_i (n - 1) n).hom _)).trans e
  have : Function.Surjective (f.ker.liftQ _ le ∘ₗ f.quotKerEquivRange.symm.toLinearMap) :=
    (Function.Surjective.of_comp (f := f.ker.liftQ _ le) (g := f.ker.mkQ) sur).comp f.quotKerEquivRange.symm.surjective
  exact ⟨.of_surjective _ this, (LinearMap.finrank_le_finrank_of_surjective this).trans (f.range.finrank_le.trans (by simp))⟩

theorem finrank_homology_baseChange_le {L L' : Type} [Field L] [Field L'] {φ : L →+* L'} {Y : ArtinAllFields.OperatorCalculus.Cx L} {Y' : ArtinAllFields.OperatorCalculus.Cx L'} (m : SemilinearChainMap₂ φ Y Y')
    (U : ∀ n, Univ (m.f n)) (n : ℤ) [Module.Finite L (Y.homology n)] :
    Module.Finite L' (Y'.homology n) ∧ Module.finrank L' (Y'.homology n) ≤ Module.finrank L (Y.homology n) := by
  obtain ⟨r⟩ := exists_rk Y n
  obtain ⟨r', -⟩ := r.exists_over U
  rw [map_one] at r'
  exact finrank_le_of_rk r'

variable {p N M : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R']

theorem cind_trivial_baseChange (φ : R →+* R') {T : Set (Pl K)} {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) :
    ∃ w : Semi φ ((compactInductionFunctor R T J).obj (Rep.trivial R J R)) ((compactInductionFunctor R' T J).obj (Rep.trivial R' J R')), IsBC w.f := by
  obtain ⟨C, hC⟩ := hJ.exists_sum
  have sm {A : Type} [CommRing A] : IsSmoothRep (Rep.trivial A J A) := fun _ => .of_forall fun _ => rfl
  obtain ⟨E, hE⟩ := hC R (Rep.trivial R J R) sm
  obtain ⟨E', hE'⟩ := hC R' (Rep.trivial R' J R') sm
  have mem (f : indSub {b : GA K M × J × R | part T b.1 = b.2.1 ∧ b.2.2 = 1} (Rep.trivial R J R)) :
      φ ∘ f.1 ∈ indSub {b : GA K M × J × R' | part T b.1 = b.2.1 ∧ b.2.2 = 1} (Rep.trivial R' J R') := by
    obtain ⟨a, c, C, k, e⟩ := f.2
    refine ⟨fun b hb g => ?_, c.mono fun x h g => congrArg φ (h g), C, k, fun g h => ?_⟩
    · have := a (b.1, b.2.1, 1) ⟨hb.1, rfl⟩ g
      rw [hb.2, one_smul]
      rw [one_smul] at this
      exact congrArg φ this
    · rw [Function.comp_apply, e g fun b hb => h (b.1, b.2.1, 1) ⟨hb.1, rfl⟩, map_zero]
  let w : (compactInductionFunctor R T J).obj (Rep.trivial R J R) →ₛₗ[φ] (compactInductionFunctor R' T J).obj (Rep.trivial R' J R') :=
    { toFun := fun f => ⟨φ ∘ f.1, mem f⟩
      map_add' := fun f g => Subtype.ext (funext fun x => map_add φ _ _)
      map_smul' := fun r f => Subtype.ext (funext fun x => map_mul φ _ _) }
  refine ⟨⟨w, fun g f => rfl⟩, ?_⟩
  obtain ⟨c, bc, k⟩ := exists_isBC_of_linearEquiv (isBC_finsupp_mapRange (ι := C) (w := φ.toSemilinearMap) ⟨Unit, .singleton _ R, .singleton _ R', by simp⟩) E.symm E'.symm
  have : c = w := LinearMap.ext fun f => E'.injective (Finsupp.ext fun x => by
    obtain ⟨v, rfl⟩ := E.symm.surjective f
    have hv : (E.symm v).1 x = v x := by rw [← hE, LinearEquiv.apply_symm_apply]
    rw [k, LinearEquiv.apply_symm_apply, hE']
    exact congrArg φ hv.symm)
  exact this ▸ bc

theorem fibre_bound (X : Side p K) (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ) (B : Blk N M K) (le : B.V ⊆ wild p K)
    {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) :
    ∃ r : ℤ → ℕ, ∀ (k : Type) [Field k] [CharP k p] [Algebra ℤ_[p] k] (n : ℤ),
      Module.Finite k (((chains X (wild p K) (parRel X (wild p K) 1 B) A).obj ((compactInductionFunctor k B.V J).obj (Rep.trivial k J k))).homology n) ∧
      Module.finrank k (((chains X (wild p K) (parRel X (wild p K) 1 B) A).obj ((compactInductionFunctor k B.V J).obj (Rep.trivial k J k))).homology n) ≤ r n := by
  let _ : Algebra ℤ_[p] (ZMod p) := (PadicInt.toZMod (p := p)).toAlgebra
  refine ⟨fun n => Module.finrank (ZMod p) (((chains X (wild p K) (parRel X (wild p K) 1 B) A).obj
    ((compactInductionFunctor (ZMod p) B.V J).obj (Rep.trivial (ZMod p) J (ZMod p)))).homology n), fun k _ _ _ n => ?_⟩
  have := finite_par (k := ZMod p) X hA le hJ n
  obtain ⟨w, hw⟩ := cind_trivial_baseChange (ZMod.castHom (dvd_refl p) k) hJ
  obtain ⟨w', bc, e⟩ := parabolicInduction_baseChange (T := wild p K) (δ := (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ)) (δ' := (1 : Fin N → (Af K)ˣ →* kˣ)) (B := B) X
    (Lc.finite_wild p K) ⟨1, by simp⟩ (fun _ => IsLocallyConstant.const (1 : (ZMod p)ˣ)) (ZMod.castHom (dvd_refl p) k)
    (fun _ _ => by simp) le (isSmoothRep_ind _ _) w
  obtain ⟨m, U, -⟩ := IsInducedBaseChange.exists_chains (φ := ZMod.castHom (dvd_refl p) k) X hA (ExactFreeChains.off_par X (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ) B)
    (ExactFreeChains.off_par X (1 : Fin N → (Af K)ˣ →* kˣ) B) ⟨w'.f, bc hw, e⟩
  exact finrank_homology_baseChange_le m U.univ n

end ArtinAllFieldsProofs.BlockHomologyBound
