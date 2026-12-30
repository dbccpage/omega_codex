import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Reciprocity
import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
import Gln.Functoriality.Statements.Algebra.BasedRings.ClebschGordan
import Gln.Functoriality.Statements.Algebra.BasedRings.SymmetricTowerPart02
import Gln.Functoriality.Statements.Algebra.BasedRings.SymmetricTowerPart03
import Gln.Functoriality.Statements.Algebra.BasedRings.ThirdPowerReducible
import Gln.Functoriality.Statements.Algebra.BasedRings.FourthPowerReducible
import Gln.Functoriality.Statements.Algebra.BasedRings.SixthPowerReducible
import Gln.Functoriality.Statements.Algebra.BasedRings.SymmetricTowerPart08
import Gln.Functoriality.Statements.Algebra.BasedRings.RankTwoProducts
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.Basic
import Gln.Functoriality.Statements.NumberFields.Places.Fibres
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.MackeyFormula
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.SymmetricPowers
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.EulerProductPoleOrder
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.EulerProductInduction
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.IsobaricDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.IsobaricPairing
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.RankinSelbergPole
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.Criterion
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.TemperedFactor
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.TemperedRing
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.BasedRingComparison
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.Adjunction
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.FirstNoncuspidalPower
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.SymmetricPowerDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.SymmetricPowerCriterion
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.SelfTwistInduced
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.TensorCriteria
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.GL2Products
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.ArthurClozelMackey
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.BaseChangeInduction
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.DihedralTensor
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.RankinSelbergPole
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.FamilyOperations
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.TemperedSystem
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.FiniteOrderCharacters
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
theorem conjugation₂ : CuspidalConjugatesExist := by
  intro F K _ _ _ _ _ σ b hb
  obtain ⟨f, hf⟩ := hb
  obtain ⟨π, -, hs, -, -, -⟩ := RamanujanSelberg.dnF K f
  obtain ⟨pl, hpl, hπ⟩ := RamanujanSelberg.tr K K σ.toRingEquiv
  obtain ⟨π', -, -, hv⟩ := hπ π
  obtain ⟨g, -, hg, -⟩ := RamanujanSelberg.up K π'
  have hf' : ∀ᶠ w in cofinite, Sat (pl.symm w) f.φ (b (pl.symm w)) :=
    pl.symm.injective.tendsto_cofinite.eventually hf
  refine ⟨fun w => sat π' w, ⟨g, ?_⟩, ?_⟩
  · filter_upwards [hf'] with w hw
    have h2 := (hv (pl.symm w)).1.2 (hs _ _ hw).1
    rw [Equiv.apply_symm_apply] at h2
    exact hg w h2
  · filter_upwards [hf'] with w hw w' hw'
    have e : pl w' = w := by
      apply HeightOneSpectrum.ext
      ext x
      rw [hpl w' x, hw']
      have hx : RingOfIntegers.mapRingHom ((σ.toRingEquiv : K ≃+* K) : K →+* K) x = σ • x := rfl
      rw [hx]
      exact Ideal.smul_mem_pointwise_smul_iff
    subst e
    rw [Equiv.symm_apply_apply] at hw
    have h3 := (hs _ _ hw)
    exact h3.2.symm.trans ((hv w').2.1 h3.1).symm
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
namespace TransferCuspidality.CyclicPrimeTower
theorem tower_of_prime {K K' : Type} [Field K] [Field K'] [Algebra K K'] [FiniteDimensional K K'] [hg : IsGalois K K']
    (hp : (Module.finrank K K').Prime) : SolubleTowers.IsTower K K' := by
  refine Relation.ReflTransGen.single ⟨bot_le, ?_, ?_⟩
  · rw [IntermediateField.extendScalars_top]
    exact IsGalois.of_algEquiv (IntermediateField.topEquiv (F := (⊥ : IntermediateField K K')) (E := K')).symm
  · rw [IntermediateField.extendScalars_top, IntermediateField.finrank_top']
    have e := Module.finrank_mul_finrank K (⊥ : IntermediateField K K') K'
    rw [IntermediateField.finrank_bot, one_mul] at e
    rwa [e]
end TransferCuspidality.CyclicPrimeTower
namespace TransferCuspidality
theorem cyc : SolubleTowers.BaseChange → TransferCuspidality.PrimeCyclicExtensions := by
  intro h F K _ _ _ _ _ ha hg hp
  have t : SolubleTowers.IsTower F K :=
    have : FiniteDimensional F K := Module.finite_of_finrank_pos hp.pos
    CyclicPrimeTower.tower_of_prime hp
  have b := h F K ha
  exact ⟨(b.1 t).1, (b.1 t).2, (b.2 hg hp).1, (b.2 hg hp).2⟩
end TransferCuspidality
end
section
open NumberField Filter IsDedekindDomain Polynomial
open scoped Classical Pointwise IsMulCommutative
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality
namespace FrobeniusOrderZeta
theorem roots_sum {f : ℕ} (hf : 0 < f) (j : ℕ) :
    ((nthRoots f (1 : ℂ)).map (· ^ j)).sum = if f ∣ j then (f : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp f hf.ne'
  generalize Complex.exp _ = z at hz
  rw [hz.nthRoots_eq (α := 1) (one_pow _), Multiset.map_map]
  have e : ((Multiset.range f).map ((· ^ j) ∘ fun i => z ^ i * 1)).sum = ∑ i ∈ Finset.range f, (z ^ j) ^ i := by
    refine Finset.sum_congr (s₁ := Finset.range f) rfl fun i _ => ?_
    simp [← pow_mul, mul_comm]
  rw [e]
  split_ifs with h
  · simp [(hz.pow_eq_one_iff_dvd j).2 h]
  · rw [geom_sum_eq (fun c => h ((hz.pow_eq_one_iff_dvd j).1 c)), ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one]
    simp

theorem dual_vals {A : Type} [CommGroup A] [Finite A] [Fintype (A →* ℂˣ)] (σ : A) (g : ℕ) (h : g * orderOf σ = Nat.card A) :
    Finset.univ.val.map (fun χ : A →* ℂˣ => ((χ σ : ℂˣ) : ℂ)) = g • nthRoots (orderOf σ) (1 : ℂ) := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  refine AutomorphicRepresentationsGL.psum_inj fun j => ?_
  rw [Multiset.map_nsmul, Multiset.sum_nsmul, roots_sum (orderOf_pos σ), Multiset.map_map]
  let E : (A →* ℂˣ) →* ℂ :=
    { toFun := fun χ => ((χ (σ ^ j) : ℂˣ) : ℂ), map_one' := by simp, map_mul' := fun a b => by simp }
  have e : (Finset.univ.val.map ((· ^ j) ∘ fun χ : A →* ℂˣ => ((χ σ : ℂˣ) : ℂ))).sum = ∑ χ, E χ :=
    Finset.sum_congr (s₁ := Finset.univ) rfl fun χ _ => by simp [E]
  rw [e]
  split_ifs with c
  · have : σ ^ j = 1 := orderOf_dvd_iff_pow_eq_one.1 c
    have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ
    rw [Nat.card_eq_fintype_card, ← h] at hc
    simp [E, this, hc]
  · rw [smul_zero]
    refine sum_hom_units_eq_zero E fun c' => ?_
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ
      (a := σ ^ j) fun d => c (orderOf_dvd_iff_pow_eq_one.2 d)
    exact hφ (Units.ext (DFunLike.congr_fun c' φ))

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]

theorem order_frob (w : RamanujanSelberg.Pl K) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (σ : Gal(K/F))
    (hσ : IsArithFrobAt (𝓞 F) σ w.asIdeal) : orderOf σ = w.asIdeal.inertiaDeg (𝓞 F) := by
  let p := (w.under (𝓞 F)).asIdeal
  have := w.isMaximal
  have : p.IsMaximal := (w.under (𝓞 F)).isMaximal
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  let _ : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field _
  let _ : Field (𝓞 F ⧸ p) := Ideal.Quotient.field _
  have : Finite (𝓞 F ⧸ p) := hσ.finite_quotient
  let _ := Fintype.ofFinite (𝓞 F ⧸ p)
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have hI : w.asIdeal.inertia Gal(K/F) = ⊥ := by
    rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn p,
      Ideal.ramificationIdxIn_eq_ramificationIdx p w.asIdeal Gal(K/F), he]
  have hp : ∀ (j : ℕ) (x : 𝓞 K), Ideal.Quotient.mk w.asIdeal (σ ^ j • x) =
      (FiniteField.frobeniusAlgHom (𝓞 F ⧸ p) (𝓞 K ⧸ w.asIdeal) ^ j) (Ideal.Quotient.mk w.asIdeal x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ, pow_succ, mul_smul, ih, AlgHom.mul_apply]
      congr 1
      refine (hσ.mk_apply x).trans ?_
      rw [FiniteField.frobeniusAlgHom_apply, ← Nat.card_eq_fintype_card]
      rfl
  rw [Ideal.inertiaDeg_eq_of_isMaximal p, ← FiniteField.orderOf_frobeniusAlgHom, orderOf_eq_orderOf_iff]
  intro j
  constructor
  · intro h
    refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← hp, h, one_smul]; rfl
  · intro h
    rw [← Subgroup.mem_bot, ← hI]
    intro x
    have := hp j x
    rw [h] at this
    exact Ideal.Quotient.eq.1 this

theorem zeta_at (w : RamanujanSelberg.Pl K) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) : ∃ g : ℕ,
    g * w.asIdeal.inertiaDeg (𝓞 F) = Nat.card Gal(K/F) ∧
    zeta F K (w.under (𝓞 F)) = g • nthRoots (w.asIdeal.inertiaDeg (𝓞 F)) (1 : ℂ) := by
  let p := (w.under (𝓞 F)).asIdeal
  have := w.isPrime
  have : p.IsPrime := (w.under (𝓞 F)).isPrime
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  have hf := NonSolubleDescent.BaseChangeCharacterTensor.over_fin (L := K) (w.under (𝓞 F))
  refine ⟨hf.toFinset.card, ?_, ?_⟩
  · have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 K) Gal(K/F)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p w.asIdeal Gal(K/F),
      Ideal.inertiaDegIn_eq_inertiaDeg p w.asIdeal Gal(K/F), he, one_mul] at h
    rw [← h, ← Set.ncard_eq_toFinset_card _ hf,
      ← Set.ncard_image_of_injective _ (f := HeightOneSpectrum.asIdeal) fun a b => HeightOneSpectrum.ext]
    congr 2
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hx).symm⟩⟩
    · rintro ⟨hP, hL⟩
      exact ⟨⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 F)).ne_bot P⟩, HeightOneSpectrum.ext hL.over.symm, rfl⟩
  · unfold zeta automorphicInductionSatake
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := x.isPrime
    have : x.asIdeal.LiesOver p := ⟨(congrArg HeightOneSpectrum.asIdeal (hf.mem_toFinset.1 hx)).symm⟩
    rw [Multiset.singleton_bind, Ideal.inertiaDeg_eq_of_isGaloisGroup p x.asIdeal w.asIdeal Gal(K/F)]
end FrobeniusOrderZeta
open FrobeniusOrderZeta in
theorem cf2 : AbelianZetaFactorisation := by
  intro F K _ _ _ _ _ hab
  have : NeZero ((Monoid.exponent Gal(K/F) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have hc : Nat.card (Gal(K/F) →* ℂˣ) = Module.finrank F K :=
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(K/F) ℂ).trans (IsGalois.card_aut_eq_finrank F K)
  have : Finite (Gal(K/F) →* ℂˣ) := Nat.finite_of_card_ne_zero (hc ▸ Module.finrank_pos.ne')
  let _ := Fintype.ofFinite (Gal(K/F) →* ℂˣ)
  let e : (Gal(K/F) →* ℂˣ) ≃ Fin (Module.finrank F K) := Finite.equivFinOfCardEq hc
  choose c hc1 hc2 using fun χ : Gal(K/F) →* ℂˣ => ArtinReciprocityCharacter.artin χ
  refine ⟨fun i => c (e.symm i), fun i => hc1 _, ?_⟩
  filter_upwards [eventually_all.2 hc2, NonSolubleDescent.BaseChangeCharacterTensor.ev_over (F := F) (ArtinReciprocityCharacter.unr_ae (F := F) (K := K))] with v h1 h2
  obtain ⟨w, rfl⟩ := NonSolubleDescent.BaseChangeCharacterTensor.under_surj (L := K) v
  have := w.isPrime
  have he : w.asIdeal.ramificationIdx (𝓞 F) = 1 := Ideal.ramificationIdx_eq_one_iff.2 (h2 w rfl)
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (R := 𝓞 F) (G := Gal(K/F)) w.asIdeal
  obtain ⟨g, hg, hz⟩ := zeta_at w he
  rw [← order_frob w he σ hσ] at hg hz
  rw [hz, ← dual_vals σ g hg, ← Finset.map_univ_equiv e.symm,
    Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => (h1 _ w rfl σ hσ).symm
end TransferCuspidality
end
end
section
open scoped Classical
namespace TransferCuspidality
namespace BasedRingBasics
open Based
variable {R : Type} [CommRing R] (B : Based R)

theorem inPos {x : R} (h : x ∈ B.C) : x ∈ B.Pos := AddSubmonoid.subset_closure h

theorem posInd (P : R → Prop) (hC : ∀ x ∈ B.C, P x) (h0 : P 0)
    (hadd : ∀ x y, x ∈ B.Pos → y ∈ B.Pos → P x → P y → P (x + y)) {x : R} (h : x ∈ B.Pos) : P x := by
  unfold Based.Pos at h hadd
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact hC x hx
  | zero => exact h0
  | add x y hx hy ihx ihy => exact hadd x y hx hy ihx ihy

theorem allR (P : R → Prop) (hC : ∀ x ∈ B.C, P x) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hneg : ∀ x, P x → P (-x)) (x : R) : P x := by
  have h : x ∈ AddSubgroup.closure B.C := B.span ▸ AddSubgroup.mem_top x
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hC x hx
  | zero => exact h0
  | add x y _ _ ihx ihy => exact hadd x y ihx ihy
  | neg x _ ih => exact hneg x ih

theorem exS {x : R} (h : x ∈ B.Pos) : ∃ S : Multiset R, (∀ a ∈ S, a ∈ B.C) ∧ S.sum = x := by
  obtain ⟨S, hS, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure h
  exact ⟨S, hS, rfl⟩

theorem sumPos (S : Multiset R) (h : ∀ a ∈ S, a ∈ B.C) : S.sum ∈ B.Pos :=
  AddSubmonoid.multiset_sum_mem _ _ fun a ha => inPos B (h a ha)

theorem ipS {c : R} (hc : c ∈ B.C) (S : Multiset R) (h : ∀ a ∈ S, a ∈ B.C) :
    B.ip c S.sum = (S.count c : ℤ) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have h1 := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.sum_cons, map_add, h1, B.orth c hc a (h a (Multiset.mem_cons_self a S)),
      Multiset.count_cons]
    by_cases e : c = a
    · subst e; simp; ring
    · simp [e]

theorem based_ip_symm (x y : R) : B.ip x y = B.ip y x := by
  refine allR B (fun x => ∀ y, B.ip x y = B.ip y x) ?_ ?_ ?_ ?_ x y
  · intro x hx y
    refine allR B (fun y => B.ip x y = B.ip y x) ?_ ?_ ?_ ?_ y
    · intro y hy
      rw [B.orth x hx y hy, B.orth y hy x hx]
      by_cases e : x = y
      · simp [e]
      · simp [e, Ne.symm e]
    · simp
    · intro a b ha hb; simp [ha, hb]
    · intro a ha; simp [ha]
  · simp
  · intro a b ha hb y; simp [ha, hb]
  · intro a ha y; simp [ha]

theorem θθ' (x : R) : B.θ (B.θ x) = x := by
  refine allR B (fun x => B.θ (B.θ x) = x) ?_ ?_ ?_ ?_ x
  · intro x hx; exact (B.dual x hx).2.1
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro a ha; simp [ha]

theorem rkθ' (x : R) : B.rk (B.θ x) = B.rk x := by
  refine allR B (fun x => B.rk (B.θ x) = B.rk x) ?_ ?_ ?_ ?_ x
  · intro x hx; exact (B.dual x hx).2.2.1
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro a ha; simp [ha]

theorem ipθ' (x y : R) : B.ip (B.θ x) (B.θ y) = B.ip x y := by
  refine allR B (fun x => ∀ y, B.ip (B.θ x) (B.θ y) = B.ip x y) ?_ ?_ ?_ ?_ x y
  · intro x hx y
    refine allR B (fun y => B.ip (B.θ x) (B.θ y) = B.ip x y) ?_ ?_ ?_ ?_ y
    · intro y hy
      rw [B.orth _ (B.dual x hx).1 _ (B.dual y hy).1, B.orth x hx y hy]
      have : B.θ x = B.θ y ↔ x = y := ⟨fun e => by rw [← θθ' B x, e, θθ' B], fun e => by rw [e]⟩
      simp [this]
    · simp
    · intro a b ha hb; simp [ha, hb]
    · intro a ha; simp [ha]
  · simp
  · intro a b ha hb y; simp [ha, hb]
  · intro a ha y; simp [ha]

theorem posθ' {x : R} (h : x ∈ B.Pos) : B.θ x ∈ B.Pos := by
  refine posInd B (fun x => B.θ x ∈ B.Pos) ?_ ?_ ?_ h
  · intro x hx; exact inPos B (B.dual x hx).1
  · simp [B.Pos.zero_mem]
  · intro a b _ _ ha hb; simpa using B.Pos.add_mem ha hb

theorem posMul' {x y : R} (hx : x ∈ B.Pos) (hy : y ∈ B.Pos) : x * y ∈ B.Pos := by
  refine posInd B (fun x => x * y ∈ B.Pos) ?_ ?_ ?_ hx
  · intro x hx
    refine posInd B (fun y => x * y ∈ B.Pos) ?_ ?_ ?_ hy
    · intro y hy; exact B.mul x hx y hy
    · simp [B.Pos.zero_mem]
    · intro a b _ _ ha hb; simpa [mul_add] using B.Pos.add_mem ha hb
  · simp [B.Pos.zero_mem]
  · intro a b _ _ ha hb; simpa [add_mul] using B.Pos.add_mem ha hb

theorem based_ip_nonneg {c y : R} (hc : c ∈ B.C) (hy : y ∈ B.Pos) : 0 ≤ B.ip c y := by
  obtain ⟨S, hS, rfl⟩ := exS B hy
  rw [ipS B hc S hS]; positivity

theorem nonneg' {x y : R} (hx : x ∈ B.Pos) (hy : y ∈ B.Pos) : 0 ≤ B.ip x y := by
  refine posInd B (fun x => 0 ≤ B.ip x y) (fun x hx => based_ip_nonneg B hx hy) (by simp) ?_ hx
  intro a b _ _ ha hb; simpa using add_nonneg ha hb

theorem inner_self_eq_one_of_mem_basis {c : R} (hc : c ∈ B.C) : B.ip c c = 1 := by simp [B.orth c hc c hc]

theorem cases' {x : R} (h : x ∈ B.Pos) : x = 0 ∨ ∃ a ∈ B.C, ∃ t ∈ B.Pos, x = a + t := by
  refine posInd B (fun x => x = 0 ∨ ∃ a ∈ B.C, ∃ t ∈ B.Pos, x = a + t) ?_ (Or.inl rfl) ?_ h
  · intro x hx; exact Or.inr ⟨x, hx, 0, B.Pos.zero_mem, by simp⟩
  · rintro x y hx hy (rfl | ⟨a, ha, t, ht, rfl⟩) hy'
    · simpa using hy'
    · exact Or.inr ⟨a, ha, t + y, B.Pos.add_mem ht hy, by ring⟩

theorem selfExp {a t : R} (ha : a ∈ B.C) :
    B.ip (a + t) (a + t) = 1 + 2 * B.ip a t + B.ip t t := by
  have := based_ip_symm B t a
  simp only [map_add, AddMonoidHom.add_apply, inner_self_eq_one_of_mem_basis B ha, this]; ring

theorem eq_zero_of_inner_self_nonpos {t : R} (ht : t ∈ B.Pos) (h : B.ip t t ≤ 0) : t = 0 := by
  rcases cases' B ht with rfl | ⟨a, ha, u, hu, rfl⟩
  · rfl
  · rw [selfExp B ha] at h
    have h1 := based_ip_nonneg B ha hu
    have h2 := nonneg' B hu hu
    omega

theorem mem_basis_iff_inner_self_eq_one {x : R} (hx : x ∈ B.Pos) : x ∈ B.C ↔ B.ip x x = 1 := by
  refine ⟨inner_self_eq_one_of_mem_basis B, fun h => ?_⟩
  rcases cases' B hx with rfl | ⟨a, ha, t, ht, rfl⟩
  · simp at h
  · rw [selfExp B ha] at h
    have h1 := based_ip_nonneg B ha ht
    have h2 := nonneg' B ht ht
    have : t = 0 := eq_zero_of_inner_self_nonpos B ht (by omega)
    simpa [this] using ha

theorem eq_add_basis_of_inner_self_eq_two {x : R} (hx : x ∈ B.Pos) (h : B.ip x x = 2) :
    ∃ y ∈ B.C, ∃ z ∈ B.C, y ≠ z ∧ x = y + z := by
  rcases cases' B hx with rfl | ⟨a, ha, t, ht, rfl⟩
  · simp at h
  · rw [selfExp B ha] at h
    have h1 := based_ip_nonneg B ha ht
    have h2 := nonneg' B ht ht
    have h3 : B.ip a t = 0 := by omega
    have h4 : B.ip t t = 1 := by omega
    refine ⟨a, ha, t, (mem_basis_iff_inner_self_eq_one B ht).2 h4, ?_, rfl⟩
    rintro rfl
    rw [inner_self_eq_one_of_mem_basis B ha] at h3
    omega

theorem rank_nonneg_of_mem_pos {x : R} (hx : x ∈ B.Pos) : 0 ≤ B.rk x := by
  refine posInd B (fun x => 0 ≤ B.rk x) (fun x hx => (B.dual x hx).2.2.2.le) (by simp) ?_ hx
  intro a b _ _ ha hb; simpa using add_nonneg ha hb

theorem rkZ {x : R} (hx : x ∈ B.Pos) (h : B.rk x = 0) : x = 0 := by
  rcases cases' B hx with rfl | ⟨a, ha, t, ht, rfl⟩
  · rfl
  · rw [map_add] at h
    have h1 := (B.dual a ha).2.2.2
    have h2 := rank_nonneg_of_mem_pos B ht
    omega

theorem rkOne {x : R} (hx : x ∈ B.Pos) (h : B.rk x = 1) : x ∈ B.C := by
  rcases cases' B hx with rfl | ⟨a, ha, t, ht, rfl⟩
  · simp at h
  · rw [map_add] at h
    have h1 := (B.dual a ha).2.2.2
    have h2 := rank_nonneg_of_mem_pos B ht
    have : t = 0 := rkZ B ht (by omega)
    simpa [this] using ha

theorem eqOf {x y : R} (hx : x ∈ B.Pos) (hy : y ∈ B.Pos) (h : ∀ c ∈ B.C, B.ip c x = B.ip c y) :
    x = y := by
  obtain ⟨S, hS, rfl⟩ := exS B hx
  obtain ⟨T, hT, rfl⟩ := exS B hy
  congr 1
  ext a
  by_cases ha : a ∈ B.C
  · have := h a ha
    rw [ipS B ha S hS, ipS B ha T hT] at this
    exact_mod_cast this
  · rw [Multiset.count_eq_zero_of_notMem (fun m => ha (hS a m)),
      Multiset.count_eq_zero_of_notMem (fun m => ha (hT a m))]

theorem diffPos (z : R) : ∃ p ∈ B.Pos, ∃ q ∈ B.Pos, z = p - q := by
  refine allR B (fun z => ∃ p ∈ B.Pos, ∃ q ∈ B.Pos, z = p - q) ?_ ?_ ?_ ?_ z
  · intro x hx; exact ⟨x, inPos B hx, 0, B.Pos.zero_mem, by simp⟩
  · exact ⟨0, B.Pos.zero_mem, 0, B.Pos.zero_mem, by simp⟩
  · rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
    exact ⟨p + p', B.Pos.add_mem hp hp', q + q', B.Pos.add_mem hq hq', by ring⟩
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    exact ⟨q, hq, p, hp, by ring⟩

theorem ext' {x y : R} (h : ∀ c ∈ B.C, B.ip c x = B.ip c y) : x = y := by
  obtain ⟨p, hp, q, hq, e⟩ := diffPos B (x - y)
  have : p = q := by
    refine eqOf B hp hq fun c hc => ?_
    have h1 : B.ip c (x - y) = 0 := by simp [h c hc]
    rw [e] at h1
    simp only [map_sub] at h1
    omega
  rw [this, sub_self] at e
  exact sub_eq_zero.1 e

theorem sub' {x y : R} (hx : x ∈ B.Pos) (hy : y ∈ B.Pos) (h : ∀ c ∈ B.C, B.ip c x ≤ B.ip c y) :
    y - x ∈ B.Pos := by
  obtain ⟨S, hS, rfl⟩ := exS B hx
  obtain ⟨T, hT, rfl⟩ := exS B hy
  have hle : S ≤ T := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ B.C
    · have := h a ha
      rw [ipS B ha S hS, ipS B ha T hT] at this
      exact_mod_cast this
    · rw [Multiset.count_eq_zero_of_notMem (fun m => ha (hS a m))]; omega
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  rw [Multiset.sum_add, add_sub_cancel_left]
  exact sumPos B U fun a ha => hT a (Multiset.mem_add.2 (Or.inr ha))

theorem occ' {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.Pos) : 0 < B.ip x y ↔ y - x ∈ B.Pos := by
  constructor
  · intro h
    refine sub' B (inPos B hx) hy fun c hc => ?_
    rw [B.orth c hc x hx]
    by_cases e : c = x
    · subst e; simp; omega
    · simpa [e] using based_ip_nonneg B hc hy
  · intro h
    have h1 := based_ip_nonneg B hx h
    have h2 : B.ip x y = B.ip x (y - x) + 1 := by simp [inner_self_eq_one_of_mem_basis B hx]
    omega

theorem ex' {x : R} (hx : x ∈ B.Pos) (h : x ≠ 0) : ∃ c ∈ B.C, 0 < B.ip c x := by
  rcases cases' B hx with rfl | ⟨a, ha, t, ht, rfl⟩
  · exact absurd rfl h
  · refine ⟨a, ha, ?_⟩
    have h1 := based_ip_nonneg B ha ht
    have h2 : B.ip a (a + t) = 1 + B.ip a t := by simp [inner_self_eq_one_of_mem_basis B ha]
    omega

theorem common' {x y : R} (hx : x ∈ B.Pos) (h : 0 < B.ip x y) :
    ∃ c ∈ B.C, 0 < B.ip c x ∧ 0 < B.ip c y := by
  refine posInd B (fun x => 0 < B.ip x y → ∃ c ∈ B.C, 0 < B.ip c x ∧ 0 < B.ip c y) ?_ ?_ ?_ hx h
  · intro x hx h; exact ⟨x, hx, by simp [inner_self_eq_one_of_mem_basis B hx], h⟩
  · simp
  · intro a b ha hb iha ihb h
    simp only [map_add, AddMonoidHom.add_apply] at h
    by_cases h0 : 0 < B.ip a y
    · obtain ⟨c, hc, h1, h2⟩ := iha h0
      have := based_ip_nonneg B hc hb
      exact ⟨c, hc, by simp only [map_add]; omega, h2⟩
    · obtain ⟨c, hc, h1, h2⟩ := ihb (by omega)
      have := based_ip_nonneg B hc ha
      exact ⟨c, hc, by simp only [map_add]; omega, h2⟩

theorem rkLe' {c y : R} (hc : c ∈ B.C) (hy : y ∈ B.Pos) (h : 0 < B.ip c y) :
    B.rk c ≤ B.rk y ∧ (B.rk c = B.rk y → y = c) := by
  have h1 := (occ' B hc hy).1 h
  have h2 := rank_nonneg_of_mem_pos B h1
  rw [map_sub] at h2
  refine ⟨by omega, fun e => ?_⟩
  exact sub_eq_zero.1 (rkZ B h1 (by rw [map_sub]; omega))

theorem chr' {χ : R} (h : B.Char χ) : χ * B.θ χ = 1 ∧ B.Char (B.θ χ) ∧ (∀ x ∈ B.C, χ * x ∈ B.C) ∧
    (∀ ψ, B.Char ψ → B.Char (χ * ψ)) ∧ (∀ n : ℕ, B.Char (χ ^ n)) ∧
    ∀ x y, B.ip (χ * x) (χ * y) = B.ip x y := by
  obtain ⟨hC, hr⟩ := h
  have hθ := (B.dual χ hC).1
  have hr' : B.rk (B.θ χ) = 1 := by rw [rkθ' B, hr]
  have h1 : χ * B.θ χ = 1 := by
    have hm : χ * B.θ χ ∈ B.C := rkOne B (posMul' B (inPos B hC) (inPos B hθ)) (by simp [hr, hr'])
    have h2 : B.ip (χ * B.θ χ) 1 = 1 := by
      rw [B.adj, one_mul, θθ' B, inner_self_eq_one_of_mem_basis B hC]
    rw [B.orth _ hm 1 B.one] at h2
    by_contra e
    simp [e] at h2
  have hip : ∀ x y, B.ip (χ * x) (χ * y) = B.ip x y := by
    intro x y
    rw [mul_comm χ x, B.adj, mul_right_comm, h1, one_mul]
  have hx : ∀ x ∈ B.C, χ * x ∈ B.C := fun x hx =>
    (mem_basis_iff_inner_self_eq_one B (posMul' B (inPos B hC) (inPos B hx))).2 (by rw [hip, inner_self_eq_one_of_mem_basis B hx])
  have hc : ∀ ψ, B.Char ψ → B.Char (χ * ψ) := fun ψ hψ => ⟨hx ψ hψ.1, by simp [hr, hψ.2]⟩
  refine ⟨h1, ⟨hθ, hr'⟩, hx, hc, ?_, hip⟩
  intro n
  induction n with
  | zero => exact ⟨by simpa using B.one, by simp⟩
  | succ n ih => rw [pow_succ']; exact hc _ ih

theorem lem : B.Lem where
  symm := based_ip_symm B
  ipθ := ipθ' B
  θθ := θθ' B
  rkθ := rkθ' B
  ofC := fun _ h => inPos B h
  posθ := fun _ h => posθ' B h
  posMul := fun _ hx _ hy => posMul' B hx hy
  nonneg := fun _ hx _ hy => nonneg' B hx hy
  occ := fun _ hx _ hy => occ' B hx hy
  sub := fun _ hx _ hy h => sub' B hx hy h
  ext := fun _ _ h => ext' B h
  norm1 := fun _ hx => mem_basis_iff_inner_self_eq_one B hx
  norm2 := fun _ hx h => eq_add_basis_of_inner_self_eq_two B hx h
  rk0 := fun _ hx => ⟨rank_nonneg_of_mem_pos B hx, rkZ B hx, rkOne B hx⟩
  ex := fun _ hx h => ex' B hx h
  common := fun _ hx _ _ h => common' B hx h
  rkLe := fun _ hc _ hy h => rkLe' B hc hy h
  chr := fun _ h => chr' B h

end BasedRingBasics

theorem basedRingBasicLemmas_holds : TransferCuspidality.BasedRingBasicLemmas := fun _ _ B => BasedRingBasics.lem B

end TransferCuspidality
end
section
namespace TransferCuspidality

theorem coreOfTowerLemmas_holds : CoreOfTowerLemmas := by
  classical
  intro hK0 hK1 hK2 hK3 hK5 hK6 hK7 hK8
  unfold Core ForAllBasedRings
  intro R _ B π ω S T
  have L : B.Lem := hK0 R B
  have TL : B.SymmetricTowerIdentities ω S := hK1 R B L π ω S T
  obtain ⟨k3a, k3b, k3c, k3d⟩ := hK3 R B L π ω S T TL
  obtain ⟨k8a, k8b, k8c, k8d, k8e⟩ := hK8 R B L π ω S T TL
  have k2 := hK2 R B L π ω S T TL
  have k5 := hK5 R B L π ω S T TL
  have k6 := hK6 R B L π ω S T TL
  have k7 := hK7 R B L π ω S T TL
  obtain ⟨hπ, hω, -, rω, -, hS0, hS1, -, -⟩ := id T
  have cω : B.Char ω := ⟨hω, rω⟩
  have mono : ∀ k j, j ≤ k → S k ∈ B.C → S j ∈ B.C := fun k j hjk h =>
    (TL.crit j).2 fun i hi hij => (TL.crit k).1 h i hi (hij.trans hjk)
  by_cases hall : ∀ k, S k ∈ B.C
  · refine ⟨⊤, fun k => ⟨fun _ => ENat.natCast_lt_top k, fun _ => hall k⟩, TL.crit, by simp, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => k8e hall⟩
    · exact ⟨fun h => absurd (hall 2) (k3a.1 h), fun h => absurd h (by simp)⟩
    · exact fun _ => ⟨fun h => absurd (hall 3) (k3b (hall 2) h), fun h => absurd h (by simp)⟩
    · exact fun _ => ⟨fun h => absurd (hall 4) (k3c (hall 3) h), fun h => absurd h (by simp)⟩
    · exact fun _ => ⟨fun h => absurd (hall 6) (k3d (hall 4) (hall 5) h), fun h => absurd h (by simp)⟩
    all_goals exact fun h => absurd h (by simp)
  · have hex : ∃ k, S k ∉ B.C := not_forall.1 hall
    obtain ⟨m, hF⟩ : ∃ m, B.First S m :=
      ⟨Nat.find hex, fun k hk => not_not.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
    have hlt : ∀ k, S k ∈ B.C ↔ k < m := fun k =>
      ⟨fun h => by
        by_contra hh
        exact hF.2 (mono k m (not_lt.1 hh) h), hF.1 k⟩
    have h2 : 2 ≤ m := by
      by_contra hh
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · exact hF.2 (hS0 ▸ B.one)
      · exact hF.2 (hS1 ▸ hπ)
    have hsh : 3 ≤ m → B.Shape π ω S m := fun h => k2 m h hF
    have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
      rcases Nat.lt_or_ge m 3 with h | h
      · left; omega
      · rcases hsh h with ⟨h3, -⟩ | ⟨h46, -⟩
        · right; left; exact h3
        · right; right; exact h46
    have e2 : ((m : ℕ∞) = 2) ↔ m = 2 := by norm_cast
    have e3 : ((m : ℕ∞) = 3) ↔ m = 3 := by norm_cast
    have e4 : ((m : ℕ∞) = 4) ↔ m = 4 := by norm_cast
    have e6 : ((m : ℕ∞) = 6) ↔ m = 6 := by norm_cast
    have l2 : ((2 : ℕ∞) < m) ↔ 2 < m := by norm_cast
    have l3 : ((3 : ℕ∞) < m) ↔ 3 < m := by norm_cast
    have l4 : ((4 : ℕ∞) < m) ↔ 4 < m := by norm_cast
    have et : ((m : ℕ∞) = ⊤) ↔ False := by simp
    refine ⟨(m : ℕ∞), fun k => by rw [hlt k]; norm_cast, TL.crit, ?_⟩
    simp only [e2, e3, e4, e6, l2, l3, l4, et, or_false, false_imp_iff, and_true]
    have d6 : m = 6 → B.IcosahedralDecomposition π ω S := by
      rintro rfl
      have sh := hsh (by omega)
      exact k7 hF sh fun j hj hj' hc => by
        have := (k8d hF sh).2 ⟨hj, hc⟩
        omega
    refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k3a, hlt 2]; omega
    · intro h
      refine ⟨fun hs => ?_, fun h3 => ?_⟩
      · have := k3b ((hlt 2).2 h) hs
        rw [hlt 3] at this; omega
      · subst h3
        obtain ⟨μ, cμ, n1, -, hμ, -⟩ := k5 hF (hsh le_rfl)
        exact ⟨μ, cμ, n1, hμ⟩
    · intro h
      refine ⟨fun hs => ?_, fun h4 => ?_⟩
      · have := k3c ((hlt 3).2 h) hs
        rw [hlt 4] at this; omega
      · subst h4
        obtain ⟨η, σ, -, cη, n1, -, hη, -⟩ := k6 hF (hsh (by omega))
        exact ⟨η, cη, n1, hη⟩
    · intro h4
      refine ⟨fun _ => by omega, fun h6 => ?_⟩
      obtain ⟨p, -, A, hA, -, -, -, -, h5, -⟩ := d6 h6
      refine ⟨ω ^ 2 * A, L.ofC _ ((L.chr (ω ^ 2) ((L.chr ω cω).2.2.2.2.1 2)).2.2.1 A hA), ?_⟩
      rw [h5]; ring
    · rintro rfl
      exact k5 hF (hsh le_rfl)
    · rintro rfl
      exact k6 hF (hsh (by omega))
    · exact d6
    · rintro rfl
      exact k8a hF
    · rintro rfl
      exact k8b hF (k5 hF (hsh le_rfl))
    · rintro rfl
      exact k8c hF (k6 hF (hsh (by omega)))
    · rintro rfl
      exact k8d hF (hsh (by omega))

end TransferCuspidality

end
section
namespace TransferCuspidality.CuspidalityAssembly
theorem core : Core := coreOfTowerLemmas_holds basedRingBasicLemmas_holds towerClebschGordanLaws_holds firstReducibleHasShape_holds selfTwistReducibilityCriteria_holds decompositionAtSymCube_holds decompositionAtSymFourth_holds decompositionAtSymSixth_holds firstPowerWithCharacter_holds
theorem all_decompositionFacts : All DecompositionFacts := dec all_elementary_family_identities ops
theorem pairing : All Pairing := pair all_elementary_family_identities poleOrderCalculus_holds (cuspidalPairPoleOrder₂ rsf) ops all_decompositionFacts
theorem jacquetShalika : JacquetShalikaPoleOrder := js all_elementary_family_identities rsf ops
theorem criterion : JacquetShalikaCuspidalityCriterion := jacquetShalika_criterion all_elementary_family_identities rsf ops poleOrderCalculus_holds all_decompositionFacts pairing
theorem localIsogenyCalculus_holds : CuspidalityInputs := ⟨poleOrderCalculus_holds, ops, all_decompositionFacts, pairing, all_elementary_family_identities, extension_family_identities, loc2 extension_family_identities, loc3, exteriorPowersOfSplitTensor₂, grp extension_family_identities, conjugation₂, criterion, exa ops criterion,
  tensorExtendsToSums_of_operations all_elementary_family_identities loc3 all_decompositionFacts ops, cf1, cf2⟩
theorem adjAll : AdjunctionInExtensions := baseChange_induction_adjunction localIsogenyCalculus_holds
theorem modAll : MOD := based_ring_model_of_hypotheses localIsogenyCalculus_holds
theorem representation_family_dictionary : BasedRingDictionaryHolds := dict localIsogenyCalculus_holds basedRingBasicLemmas_holds
theorem critAll : TransferCuspidalityCriteria := crit localIsogenyCalculus_holds adjAll
theorem first (t : AdmissibleTransfers) : SymM := symM localIsogenyCalculus_holds t modAll representation_family_dictionary core
theorem mainOf (t : AdmissibleTransfers) (t2 : AdmissibleSecondCondition) (i : InfinityTypeOfTensor) (b : SolubleTowers.BaseChange) : Main :=
  have s := symCrit localIsogenyCalculus_holds t tri (first t)
  have e := selfInd localIsogenyCalculus_holds adjAll (cyc b)
  ⟨jacquetShalika, criterion, s.1, s.2, symDec localIsogenyCalculus_holds t modAll representation_family_dictionary core (first t), e.2, e.1, tenCrit localIsogenyCalculus_holds t,
    tenAny localIsogenyCalculus_holds t2 i, rankTwoTensorCuspCriterion_of_basedRing localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds tensorGL2GL2Criterion_holds tensorGL2GL3Criterion_holds, critAll, baseChange_and_automorphic_induction localIsogenyCalculus_holds adjAll t, tenDih localIsogenyCalculus_holds adjAll (cyc b)⟩
end TransferCuspidality.CuspidalityAssembly
end
