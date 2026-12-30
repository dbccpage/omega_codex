import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.PatchingBaseChanges
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.b6b
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)

theorem cyc_disj {k k₁ K X L : Fld} [NumberField k] [NumberField k₁] [NumberField K] [NumberField L]
    {s : G} {σ : k₁ ≃+* k₁} {η : Hecke k} (C : CycExt k k₁ 2 s σ η) (h : k ≤ K) (hKX : K ≤ X)
    (dj : LinearlyDisjointFromGalois k k₁ X) (hL : Gal L = Gal k₁ ⊓ Gal K) (hKL : K ≤ L) :
    ∃ (t : G) (τ : L ≃+* L), CycExt K L 2 t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) := by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨χ, hχ, hη⟩ := C.eta
  obtain ⟨a, ha, hb⟩ := dj s C.mem
  set t : G := a⁻¹ * s with ht
  have htK : t ∈ Gal K := Gal_anti hKX hb
  have inc := CharactersWithLocalConditions.Gal_anti h
  have hG : GalOver K L := by
    have g2 := galOver_of_cyc C
    refine ⟨hKL, fun g hg x hx => ?_⟩
    rw [hL] at hx ⊢
    exact Subgroup.mem_inf.2 ⟨g2.2 g (inc hg) x hx.1, (Gal K).mul_mem ((Gal K).mul_mem hg hx.2) ((Gal K).inv_mem hg)⟩
  let τ : L ≃+* L :=
    { toFun := fun a => ⟨t a, ClassFieldsTheory.I.map_mem hG ⟨t, htK⟩ a⟩
      invFun := fun a => ⟨t⁻¹ a, ClassFieldsTheory.I.map_mem hG ⟨t, htK⟩⁻¹ a⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hξa : ξ ⟨a, Gal_anti C.le ha⟩ = 1 := (hξ _).2 ha
  refine ⟨t, τ, ⟨hKL, htK, fun a => rfl, ⟨ξ.comp (Subgroup.inclusion inc), fun g => ?_, ?_⟩,
    ⟨χ.comp (Subgroup.inclusion inc), fun g => ?_, isArt_res h (chi_cont hχ) hη⟩⟩⟩
  · rw [MonoidHom.comp_apply, hξ, hL]
    exact ⟨fun x => ⟨x, g.2⟩, fun x => x.1⟩
  · show ξ ⟨t, inc htK⟩ = _
    rw [show (⟨t, inc htK⟩ : Gal k) = (⟨a, Gal_anti C.le ha⟩ : Gal k)⁻¹ * ⟨s, C.mem⟩ from rfl, map_mul, map_inv, hξa,
      inv_one, one_mul, hs]
  · rw [MonoidHom.comp_apply, hχ, hL]
    exact ⟨fun x => ⟨x, g.2⟩, fun x => x.1⟩

end PolarisedDeformation.b6b

namespace PolarisedDeformation.B
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp)
def Out : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], AutomorphicTensorProduct.Base k → ∀ (L : Fld) [NumberField L] (hL : k ≤ L) (n : ℕ)
  (bad : Finset (AutomorphicTensorProduct.Pl k)), 1 ≤ n → (2 * n + 1).Prime → ∃ T : AutomorphicTensorProduct.Types k (2 * n + 1), Disjoint T.S bad ∧
    (∀ v ∈ T.S, AutomorphicTensorProduct.SplitIn hL v) ∧ ∀ κ : ℕ, ∃ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, l.c φ = 0 ∧ κ ≤ l.st φ) ∧ ∀ τ, AutomorphicTensorProduct.Tw T l τ →
      ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K), K ≤ L → ∃ τK : Cusp K (Fin (2 * n + 1)),
        AutomorphicTensorProduct.IsCuspidalWeakBaseChange h (AutomorphicTensorProduct.cfT τ) τK ∧ IsUnitaryConjSelfDual τK ∧ (∀ φ, τK.inf (rsC K φ) = τ.inf (rsC k φ)) ∧
        (∀ P (hP : P.IsMaximal), Sph τ P → Sph τK P ∧ AutomorphicTensorProduct.sat (τK.loc (pt K P hP).v) =
          (AutomorphicTensorProduct.sat (τ.loc (pt k P hP).v)).map (· ^ AutomorphicTensorProduct.fd h (pt K P hP).v)) ∧
        ∀ P (hP : P.IsMaximal), (pt k P hP).v ∈ T.S → IsSupercuspidalAt₂ τK P ∧ ∀ e ϑ, IsDepthZeroSupercuspidalType τ P e ϑ → IsDepthZeroSupercuspidalType τK P e ϑ
end PolarisedDeformation.B
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.b6b
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)

section
variable {l n : ℕ} [Fact l.Prime] {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] {P : Ideal Zb}
  [P.IsMaximal] {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)}

theorem charpoly_frobenius_extension_eq_pow (le : k ≤ k') (hR : IsHom (Gal k) (gen R)) {M : Multiset ℂ} (h : UnramifiedWithFrobeniusCharpoly ι k P R (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M)) {f : ℕ}
    (hq : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f) {φ : G} (hφ : IsFrob k' P φ) :
    (gen R φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map (· ^ f)) := by
  have cm : ∀ A : Matrix (Fin n) (Fin n) (Ql l), A.charpoly.map ι.toRingHom = (ι.toRingHom.mapMatrix A).charpoly :=
    fun A => (Matrix.charpoly_map A _).symm
  obtain ⟨ψ, hψ⟩ := ex_frob k P
  have h1 := frob_dec hψ (weilGroup_le_of_le le (mem_weilGroup_of_isFrob hφ))
  rw [deg_sub le hq (mem_weilGroup_of_isFrob hφ), deg_frob hφ, mul_one, zpow_natCast] at h1
  have u1 : gen R ((ψ ^ f)⁻¹ * φ) = 1 := by
    have := h.1 _ h1
    simp [gen, this]
  have h2 : gen R φ⁻¹ = gen R ψ⁻¹ ^ f := by
    have := hR _ (pow_mem hψ.1 f) _ (mem_gal_of_mem_localInertiaGroup h1)
    rw [mul_inv_cancel_left, u1, mul_one, hR.pow hψ.1] at this
    rw [hR.inv (Gal_anti le hφ.1), hR.inv hψ.1, this, inv_pow]
  rw [h2, cm, Units.val_pow_eq_pow_val, map_pow]
  exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ ((cm _).symm.trans (h.2 ψ hψ)) f

end

section
variable {l n : ℕ} [Fact l.Prime] {k k' : Fld} [NumberField k] [NumberField k'] {P : Ideal Zb}
  {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)}

theorem hp_pol (π : Cusp k (Fin n)) (e : ℤ) (hP : P.IsMaximal) :
    hp π e P hP = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π.loc (pt k P hP).v)).map fun α => (GaloisComparison.qq k P : ℂ) ^ e * α) := by
  simp [hp, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]

theorem sat_pow (le : k ≤ k') (hR : IsHom (Gal k) (gen R)) {π : Cusp k (Fin n)} {A : Cusp k' (Fin n)} {e : ℤ}
    (hP : P.IsMaximal) (h : UnramifiedWithFrobeniusCharpoly ι k P R (hp π e P hP)) (h' : UnramifiedWithFrobeniusCharpoly ι k' P R (hp A e P hP)) {f : ℕ}
    (hq : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f) :
    AutomorphicTensorProduct.sat (A.loc (pt k' P hP).v) = (AutomorphicTensorProduct.sat (π.loc (pt k P hP).v)).map (· ^ f) := by
  have := hP
  obtain ⟨φ, hφ⟩ := ex_frob k' P
  rw [hp_pol] at h h'
  have e1 := (h'.2 φ hφ).symm.trans (charpoly_frobenius_extension_eq_pow le hR h hq hφ)
  have e2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj e1
  rw [Multiset.map_map] at e2
  have q0 : ((GaloisComparison.qq k' P : ℂ) ^ e) ≠ 0 := zpow_ne_zero _ (by
    have := one_lt_residueCard₁₃ k' P
    exact_mod_cast (by omega : GaloisComparison.qq k' P ≠ 0))
  have e3 : (AutomorphicTensorProduct.sat (A.loc (pt k' P hP).v)).map (fun α => (GaloisComparison.qq k' P : ℂ) ^ e * α) =
      ((AutomorphicTensorProduct.sat (π.loc (pt k P hP).v)).map (· ^ f)).map (fun α => (GaloisComparison.qq k' P : ℂ) ^ e * α) := by
    rw [e2, Multiset.map_map]
    refine Multiset.map_congr rfl fun α _ => ?_
    have e4 : ((GaloisComparison.qq k P : ℂ) ^ e) ^ f = ((GaloisComparison.qq k P : ℂ) ^ f) ^ e := by
      rw [← zpow_natCast _ f, ← zpow_natCast _ f, ← zpow_mul, ← zpow_mul, mul_comm]
    simp only [Function.comp_apply, mul_pow, hq, Nat.cast_pow, e4]
  exact Multiset.map_injective (fun a b c => mul_left_cancel₀ q0 c) e3

end

end PolarisedDeformation.b6b
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.b6b
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

structure In : Prop where
  seed : PolarisedDeformation.B.Seed
  main : PolarisedDeformation.B.Main
  de : PolarisedDeformation.B.TowerDescent₃
  dn : PolarisedDeformation.B.Dn
  tw : PolarisedDeformation.B.Tw
  ty : PolarisedDeformation.B.TypesTransfer
  hf : AutomorphicTensorProduct.HilbertNinetyBaseFields
  quad : AutomorphicTensorProduct.Quad
  up : PolarisedDeformation.K.Up
  lo : PolarisedDeformation.K.Lo
  at' : PolarisedDeformation.K.At
  bc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit
  gal2 : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll
  pi : BaseChangeAndInduction.PatchI
  ds : BaseChangeAndInduction.Desc
  bw : BaseChangeAndInduction.BCw
  ls : BaseChangeAndInduction.WeakLiftSplitExactness
  wo : BaseChangeAndInduction.WeakLiftFormalProperties
  sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne
  gl : BaseChangeAndInduction.Glob
  pl : AutomorphicTensorProduct.Places

section
variable {k k₁ : Fld} [NumberField k] [NumberField k₁] {n : ℕ} {τ : Cusp k (Fin n)} {t : Cusp k₁ (Fin n)}

theorem rg_of_baseChange_odd_rank (I : In) (hk : Fd k) (ht : FieldTower₃ k k₁) (uτ : τ.Unitary) (ut : t.Unitary) (bt : IsWeakBaseChangeOf τ t) (hn : 0 < n) (ho : Odd n)
    (h1 : 1 < n) (c : IsUnitaryConjSelfDual τ) {u : ℕ} (hu : 0 < u) (ap : HasArithmeticProgressionWeights τ u) (g : Gd t) : Rg t := by
  obtain ⟨f, cs, -, -, -, a, -⟩ := I.up n k k₁ τ t hk ht uτ ut bt
  exact ⟨ho, h1, f, cs c, (I.lo n k₁ t ⊥ hn f ut).2.1 u hu ho ((a u).1 ap), g⟩

theorem chain' (I : In) {k' L : Fld} [NumberField k'] [NumberField L] (hn : 0 < n) (hk : Fd k) (uτ : τ.Unitary) (t1 : FieldTower₃ k k₁)
    (t0 : FieldTower₃ k k') (t2 : FieldTower₃ k₁ L) (t3 : FieldTower₃ k' L) {P : Ideal Zb} (sc : IsSupercuspidalAt₂ τ P) (l1 : loc k P ≤ Gal k₁)
    (l2 : loc k P ≤ Gal k') (l3 : loc k P ≤ Gal L) {u : Cusp k' (Fin n)} (uu : u.Unitary) (bu : IsWeakBaseChangeOf τ u) :
    ∃ (t : Cusp k₁ (Fin n)) (x : Cusp L (Fin n)), t.Unitary ∧ x.Unitary ∧ IsWeakBaseChangeOf τ t ∧ IsWeakBaseChangeOf t x ∧ IsWeakBaseChangeOf u x := by
  obtain ⟨f1, le1⟩ := ke.fieldTower_isUnramifiedCMField_and_le t1 hk
  obtain ⟨f0, le0⟩ := ke.fieldTower_isUnramifiedCMField_and_le t0 hk
  obtain ⟨t, ut, bt⟩ := I.bc n k k₁ τ P hn hk t1 uτ sc l1
  obtain ⟨x, ux, bx⟩ := I.bc n k₁ L t P hn f1 t2 ut (sc_up I.up hk t1 uτ ut bt l1 sc)
    ((inf_le_inf_left _ (Gal_anti le1)).trans l3)
  obtain ⟨y, uy, by'⟩ := I.bc n k' L u P hn f0 t3 uu (sc_up I.up hk t0 uτ uu bu l2 sc)
    ((inf_le_inf_left _ (Gal_anti le0)).trans l3)
  refine ⟨t, x, ut, ux, bt, bx, ?_⟩
  obtain ⟨h1, n1, b1⟩ := bt
  obtain ⟨h2, n2, b2⟩ := bx
  obtain ⟨h3, n3, b3⟩ := bu
  obtain ⟨h4, n4, b4⟩ := by'
  have e := BaseChangeAndInduction.TwistActionPoleCount.weakBaseChange_unique₄ I.sm (h1.trans h2) (unit_one.2 ux) (unit_one.2 uy) (weakBaseChange_trans₂ I.wo b1 b2) (weakBaseChange_trans₂ I.wo b3 b4)
  have e' : x = y := (BaseChangeAndInduction.TwistActionPoleCount.cf_inj₂ n2 n4).1 (Multiset.singleton_inj.1 e)
  rw [e']; exact ⟨h4, n4, b4⟩
end

theorem loc_sup {k K k₁ : Fld} {P : Ideal Zb} (h1 : k ≤ k₁) (a : loc k P ≤ Gal K) : loc k₁ P ≤ Gal (k₁ ⊔ K) := fun g hg =>
  Gal_sup k₁ K ▸ Subgroup.mem_inf.2 ⟨hg.2, a ⟨hg.1, Gal_anti h1 hg.2⟩⟩

structure QuadraticStepOutput {k k₁ : Fld} [NumberField k] [NumberField k₁] (K : Fld) [NumberField (k₁ ⊔ K : Fld)] {m : ℕ} (u : ℕ)
    (τ : Cusp k (Fin m)) (D : Set (Ideal Zb)) (t : Cusp k₁ (Fin m)) (A : Cusp (k₁ ⊔ K : Fld) (Fin m)) : Prop where
  ut : t.Unitary
  bt : IsWeakBaseChangeOf τ t
  rg : Rg t
  fd1 : Fd k₁
  tw1 : FieldTower₃ k k₁
  fd : Fd (k₁ ⊔ K : Fld)
  ba : BXa t A
  sph : ∀ P, P ∉ D → Sph t P → Sph A P
  sc : ∀ P ∈ D, IsSupercuspidalAt₂ A P
  section_or_supercuspidal : ∀ P ∈ D, IsSupercuspidalAt₂ t P
  ty : ∀ P ∈ D, HasLargePrimeOrderType t 1 P
  dg : IsSplitPlaceSetAwayFromEll 1 k₁ D
  two : Two D ∅
  spl : ∀ P ∈ D, Spl (k₁ ⊔ K : Fld) P
  inDefiniteUnitaryRange₂ : Rg A
  lq : ∀ P ∈ D, loc k₁ P ≤ Gal (k₁ ⊔ K : Fld)
  l1 : ∀ P ∈ D, loc k P ≤ Gal k₁
  tyA : ∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType t P e ϑ → IsDepthZeroSupercuspidalType A P e ϑ

theorem stage (I : In) {k K X : Fld} [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] {m kk : ℕ} {D : Set (Ideal Zb)}
    (hp : Pk m kk) (hk : Fd k) (uk : IsUnramifiedCMField k) (hkK : k ≤ K) (fdK : Fd K) (fX : FiniteDimensional ℚ X) (gX : GalOver k X)
    (hkD : ∀ P ∈ D, (kk : Zb) ∉ P) {S : Finset (AutomorphicTensorProduct.Pl k)} (hD : DD k m S D) (lKD : ∀ P ∈ D, loc k P ≤ Gal K)
    {P₀ P₁ : Ideal Zb} (h0 : P₀ ∈ D) (h1 : P₁ ∈ D)
    (far : Far P₀ P₁) {π₀ : Cusp k (Fin m)} (w0 : W0 π₀) (t0 : ∀ P ∈ D, HasLargePrimeOrderType π₀ 1 P) (seed : PolarisedDeformation.BSeed π₀ D)
    (pot : IsPotentiallySphericalOutside π₀ D) {τ : Cusp k (Fin m)} (hm : 0 < m) (fτ : TypedForm (m * kk) τ D) (same : ∃ P ∈ D, HaveTypesOfSameOrder π₀ τ P)
    (hH : HilbertNinetyTowerProperty S {cf τ hm}) (B : Finset (AutomorphicTensorProduct.Pl k)) :
    ∃ (k₁ : Fld) (_ : NumberField k₁) (_ : IsCMField k₁) (s₁ : G) (σ₁ : k₁ ≃+* k₁) (η₁ : Hecke k)
      (C : CycExt k k₁ 2 s₁ σ₁ η₁) (_ : NumberField (k₁ ⊔ K : Fld)) (t : Cusp k₁ (Fin m)) (A : Cusp (k₁ ⊔ K : Fld) (Fin m)),
      Ok C.le ∧ LinearlyDisjointFromGalois k k₁ X ∧ (∀ v ∈ B, SplitIn C.le v) ∧ QuadraticStepOutput K (m * kk) τ D t A := by
  have fk : FiniteDimensional ℚ k := inferInstance
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have uτ := fτ.conjSelfDual₂.1
  have odd : Odd m := hp.pm.odd_of_ne_two hp.m2
  have one := hp.pm.one_lt
  have hu : 0 < m * kk := Nat.mul_pos hm hp.pk.pos
  obtain ⟨A, hA⟩ : ∃ A : Isob k, A = {cf τ hm} := ⟨_, rfl⟩
  rw [← hA] at hH
  have Bfin : {v | ¬ SphI A v}.Finite := Filter.eventually_cofinite.1 (sph_ae' A)
  obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, ok, dj, hBs, hU⟩ := I.quad k X Bfin.toFinset (S ∪ B) uk fX gX
  have hBs' : ∀ v, ¬ SphI A v → SplitIn C.le v ∧ ∀ w, und C.le w = v → Split w :=
    fun v h => hBs v (Bfin.mem_toFinset.2 h)
  have l₁ : ∀ P ∈ D, loc k P ≤ Gal k₁ := fun P m => by
    have hP := hD.max P m
    have := (ke.splitIn_iff k k₁ P hP C.le).1 (hU _ (Finset.mem_union_left _ ((hD.iff P hP).1 m))) 1 (one_mem _)
    simpa using this
  have tw1 : Tower (ovr {v | ¬ SphI A v}) k k₁ := Tower.step k k k₁ 2 s₁ σ₁ η₁ C (Tower.refl k) Nat.prime_two ok.1 fun v => by
    by_cases hv : SphI A v
    · rcases ok.2 v with a | a
      · exact .inl a
      · refine .inr (.inr ⟨a, ?_⟩)
        rw [Set.disjoint_left]
        rintro P ⟨-, u, hu, e⟩ ⟨-, u', hu', e'⟩
        obtain rfl : u = v := hu
        have : u = u' := HeightOneSpectrum.ext (e.symm.trans e')
        exact hu' (this ▸ hv)
    · exact .inr (.inl (hBs' v hv).1)
  obtain ⟨tK1, f1⟩ := ke.tower_of_tower _ tw1 hk
  obtain ⟨k', _, _, hk', twk', -, splk', hf⟩ := hH k fk gk
  obtain ⟨tK', f'⟩ := ke.tower_of_tower _ twk' hk
  obtain ⟨u, uu, ub, ui⟩ := hf (cf τ hm) (by simp [hA])
  have lek₁ := (ke.fieldTower_isUnramifiedCMField_and_le tK1 hk).2
  have nF₁ : NumberField (k₁ ⊔ K : Fld) := { to_finiteDimensional := fd_sup inferInstance inferInstance }
  have fF₁ : Fd (k₁ ⊔ K : Fld) := ke.fd_sup hk f1 fdK lek₁ hkK
  obtain ⟨Kt, hKt⟩ : ∃ Kt, Kt = k₁ ⊔ k' := ⟨_, rfl⟩
  have : NumberField Kt := { to_finiteDimensional := hKt ▸ fd_sup inferInstance inferInstance }
  obtain ⟨F, hF⟩ : ∃ F, F = k' ⊔ (k₁ ⊔ K : Fld) := ⟨_, rfl⟩
  have : NumberField F := { to_finiteDimensional := hF ▸ fd_sup inferInstance inferInstance }
  have tK₁K : FieldTower₃ k₁ Kt := hKt ▸ ke.fieldTower_sup_of_towers hk tK' tK1
  have tK'K : FieldTower₃ k' Kt := by
    have := ke.fieldTower_sup_of_towers hk tK1 tK'
    rw [sup_comm] at this; exact hKt ▸ this
  have tkK : FieldTower₃ k Kt := tK1.trans tK₁K
  obtain ⟨fK, le₁⟩ := ke.fieldTower_isUnramifiedCMField_and_le tK₁K f1
  have leK := (ke.fieldTower_isUnramifiedCMField_and_le tkK hk).2
  obtain ⟨tF₁F, fF, -⟩ := I.tw k k' (k₁ ⊔ K : Fld) hk fF₁ (lek₁.trans le_sup_left) tK'
  rw [← hF] at tF₁F fF
  have l' : ∀ P ∈ D, loc k P ≤ Gal k' := fun P m => by
    have hP := hD.max P m
    have := (ke.splitIn_iff k k' P hP hk').1 (splk' _ ((hD.iff P hP).1 m)) 1 (one_mem _)
    simpa using this
  have lK : ∀ P ∈ D, loc k P ≤ Gal Kt := fun P m g hg => by
    rw [hKt, Gal_sup]; exact ⟨l₁ P m hg, l' P m hg⟩
  have lekF₁ : k₁ ≤ (k₁ ⊔ K : Fld) := le_sup_left
  have leKF : Kt ≤ F := by
    rw [hKt, hF]; exact sup_le (le_sup_left.trans le_sup_right) le_sup_left
  have l₁F₁ : ∀ P ∈ D, loc k₁ P ≤ Gal (k₁ ⊔ K : Fld) := fun P m => loc_sup lek₁ (lKD P m)
  have lF₁F : ∀ P ∈ D, loc (k₁ ⊔ K : Fld) P ≤ Gal F := fun P m g hg => by
    rw [hF, Gal_sup]
    exact ⟨l' P m ⟨hg.1, Gal_anti (lek₁.trans lekF₁) hg.2⟩, hg.2⟩
  have l₁K : ∀ P ∈ D, loc k₁ P ≤ Gal Kt := fun P m => (inf_le_inf_left _ (Gal_anti lek₁)).trans (lK P m)
  have lKF : ∀ P ∈ D, loc Kt P ≤ Gal F := fun P m g hg => by
    have g1 : g ∈ loc k P := ⟨hg.1, Gal_anti leK hg.2⟩
    rw [hF, Gal_sup, Gal_sup]
    exact ⟨l' P m g1, l₁ P m g1, lKD P m g1⟩
  have sc : ∀ {n : ℕ} (hn : 0 < n) (z : Cusp k (Fin n)), z.Unitary → HasLargePrimeOrderType z 1 P₀ → IsSupercuspidalAt₂ z P₀ := fun hn z uz ⟨e, ϑ, _, _, _, ty⟩ =>
    (I.lo _ k z P₀ hn hk uz).2.2.2.2.2.2.2.2.1 e ϑ ty
  obtain ⟨t, x, ut, ux, bt, bx, bux⟩ := chain' I hm hk uτ tK1 tK' tK₁K tK'K (sc hm τ uτ (fτ.ty P₀ h0)) (l₁ P₀ h0) (l' P₀ h0)
    (lK P₀ h0) uu ⟨hk', hm, ub⟩
  have gdt : Gd t := gd_of_baseChange I.up hk tK1 uτ ut bt C.le fun v => by
    by_cases hv : SphI A v
    · exact .inl (by simpa [hA, SphI] using hv)
    · exact .inr (hBs' v hv).2
  have rgt := rg_of_baseChange_odd_rank I hk tK1 uτ ut bt hm odd one fτ.conjSelfDual₂ hu fτ.ap gdt
  have upt := I.up m k k₁ τ t hk tK1 uτ ut bt
  have apt : HasArithmeticProgressionWeights t (m * kk) := (upt.2.2.2.2.2.1 _).1 fτ.ap
  have upx := I.up m k₁ Kt t x f1 tK₁K ut ux bx
  have rgx := upx.2.2.2.2.1 rgt
  have apx := (upx.2.2.2.2.2.1 _).1 apt
  have tyt : ∀ P ∈ D, HasLargePrimeOrderType t 1 P := fun P m => ty1_up I.up hk tK1 uτ ut bt (hD.max P m) (l₁ P m) (fτ.ty P m)
  have tyx : ∀ P ∈ D, HasLargePrimeOrderType x 1 P := fun P m => ty1_up I.up f1 tK₁K ut ux bx (hD.max P m) (l₁K P m) (tyt P m)
  have hUd : IsSplitPlaceSetAwayFromEll 1 Kt (RamifiedPlacesOutside x x D) := dv_one_UU I.lo fK hm hm rgx.gd rgx.gd rgx.conjSelfDual₂ rgx.conjSelfDual₂
    fun P m g hg => hD.inv P m g (Gal_anti (ke.maximalReal_le_of_le leK) hg)
  have disj : Disjoint D (RamifiedPlacesOutside x x D) := Set.disjoint_left.2 fun P a b => b.2.1 a
  have iw : ∀ {n : ℕ} {u : Cusp k' (Fin n)}, (∀ w, und hk' w ∉ S → Fixes (u.loc w) (AutomorphicRepresentationsGL.Iw w _) ∧ (Split w ∨ (u.loc w).Sph)) →
      ∀ P (hP : P.IsMaximal), P ∉ D → HasIwahoriFixedVector u P := fun h P hP a =>
    ⟨hP, (h (pt k' P hP).v (by rw [ke.under_place_point_of_le k k' P hP hk']; exact fun c => a ((hD.iff P hP).2 c))).1⟩
  have fm : IsTypedIwahoriForm x (m * kk) 1 D (RamifiedPlacesOutside x x D) := ⟨rgx, apx, tyx, fun P hP a b => by_contra fun hn => b ⟨hP, a, .inl hn⟩,
    fun P h => iwa_baseChange_tower I.up f' tK'K uu ux bux (iw ui P h.1 h.2.1)⟩
  have same' : ∃ P ∈ D, HaveTypesOfSameOrder π₀ x P := by
    obtain ⟨P, m, e, ϑ, ϑ', pe, je, a, b⟩ := same
    exact ⟨P, m, e, ϑ, ϑ', pe, je, a, isDepthZeroSupercuspidalType_of_loc_le I.up f1 tK₁K ut ux bx (hD.max P m) (l₁K P m)
      (isDepthZeroSupercuspidalType_of_loc_le I.up hk tK1 uτ ut bt (hD.max P m) (l₁ P m) b)⟩
  have dgx : IsDivisionPlaceSet 1 m Kt D := degreeSet_up hD hk tkK fK lK h0 h1 far
  obtain ⟨A₀, ba, hs, hsc⟩ := I.main m kk k Kt F π₀ x D (RamifiedPlacesOutside x x D) hp hk tkK w0 dgx hkD ⟨fF, leKF, lKF⟩
    (fun P m => ⟨lK P m, t0 P m⟩) seed same' pot hUd disj fm
  have inf_tx : ∀ φ, x.inf (rsC Kt φ) = t.inf (rsC k₁ φ) := upx.2.2.1
  have ba' : BXa t A₀ := (I.dn m k₁ Kt F t x A₀ leKF bx inf_tx).1 ba
  have dg1 : IsDivisionPlaceSet 1 m k₁ D := degreeSet_up hD hk tK1 f1 l₁ h0 h1 far
  have splF₁ : ∀ P ∈ D, Spl (k₁ ⊔ K : Fld) P := fun P m => ke.spl_mono f1 fF₁ lekF₁ (dg1.1.spl P m)
  have sphK : ∀ P, Sph t P → P ∉ D → Sph A₀ P := fun P s a =>
    hs P s.1 a fun c => c.2.2.elim (· (sph_up I.up f1 tK₁K ut ux bx s)) (· (sph_up I.up f1 tK₁K ut ux bx s))
  obtain ⟨A₁, bA₁, -, sA₁, dA₁⟩ := I.de m (m * kk) k₁ (k₁ ⊔ K : Fld) F t A₀ D ∅ dg1.1 dg1.2.1 ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
    (by rw [Set.union_empty]; exact ⟨fF₁, lekF₁, l₁F₁⟩) rgt apt (by rw [Set.union_empty]; exact tyt) hu tF₁F lF₁F ba'
    (fun P m => ⟨1, one_mem _, by simpa using hsc P m⟩) (by simp) fun P s ns => sphK P s fun m => ns (splF₁ P m)
  obtain ⟨rgA, -, tyA⟩ := I.ty m (m * kk) k₁ (k₁ ⊔ K : Fld) t A₁ D dg1.1 dg1.2.1 ⟨fF₁, lekF₁, l₁F₁⟩ rgt apt tyt hu bA₁
    (fun P s ns => sA₁ P s (sphK P s fun m => ns (splF₁ P m))) fun P m => dA₁ P (.inl m)
  refine ⟨k₁, inferInstance, inferInstance, s₁, σ₁, η₁, C, nF₁, t, A₁, ok, dj, fun v hv => hU v (Finset.mem_union_right _ hv),
    ⟨ut, bt, rgt, f1, tK1, fF₁, bA₁, fun P a s => sA₁ P s (sphK P s a), fun P m => (dA₁ P (.inl m)).1, fun P m => ?_, tyt, dg1.1,
      dg1.2.1, splF₁, rgA, l₁F₁, l₁, tyA⟩⟩
  obtain ⟨e, ϑ, _, _, _, ty⟩ := tyt P m
  exact (I.lo _ k₁ t P hm f1 ut).2.2.2.2.2.2.2.2.1 e ϑ ty

end PolarisedDeformation.b6b
end
end
