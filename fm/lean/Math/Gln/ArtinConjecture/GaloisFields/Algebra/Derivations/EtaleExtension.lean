import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open IsLocalRing

noncomputable section
namespace ArtinGaloisProofs.DerivationAdicApproximation

def mkD {A : Type} (a b : A) : DualNumber A := (a, b)
@[simp] theorem fst_mkD {A : Type} (a b : A) : (mkD a b).fst = a := rfl
@[simp] theorem snd_mkD {A : Type} (a b : A) : (mkD a b).snd = b := rfl

set_option linter.style.haveILetI false

section top
variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[p] O] [CharZero O]
  [Module.Finite ℤ_[p] O]

theorem free_O : Module.Free ℤ_[p] O := by
  have hinj : Function.Injective (algebraMap ℤ_[p] O) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    have h1 : a = (PadicInt.unitCoeff h0 : ℤ_[p]) * (p : ℤ_[p]) ^ a.valuation := PadicInt.unitCoeff_spec h0
    rw [h1, map_mul, map_pow, map_natCast] at ha
    rcases mul_eq_zero.1 ha with h | h
    · exact ((PadicInt.unitCoeff h0).isUnit.map (algebraMap ℤ_[p] O)).ne_zero h
    · exact (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) h
  have : Module.IsTorsionFree ℤ_[p] O := .of_smul_eq_zero fun c x hcx => by
    rw [Algebra.smul_def] at hcx
    exact (mul_eq_zero.1 hcx).imp (fun h => hinj (by rw [h, map_zero])) id
  infer_instance

include p in
theorem exists_compact_top :
    ∃ t : TopologicalSpace O, @IsTopologicalRing O t _ ∧ @CompactSpace O t ∧ @T2Space O t := by
  have := free_O (p := p) O
  let b := Module.Free.chooseBasis ℤ_[p] O
  letI : TopologicalSpace O := moduleTopology ℤ_[p] O
  haveI : IsModuleTopology ℤ_[p] O := ⟨rfl⟩
  haveI : IsTopologicalRing O := IsModuleTopology.isTopologicalRing ℤ_[p] O
  refine ⟨_, inferInstance, ?_, ?_⟩
  · exact Function.Surjective.compactSpace (f := b.equivFun.symm.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap _) b.equivFun.symm.surjective
  · exact T2Space.of_injective_continuous b.equivFun.injective
      (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)

end top

open Filter Topology in
theorem cluster_aux {S T : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [CompactSpace S] [T2Space S]
    [IsNoetherianRing S] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [Algebra S T] [Module.Finite S T]
    {N : ℕ} (a : ℕ → Fin N → T) :
    ∃ a₀ : Fin N → T, ∀ n : ℕ, ∃ᶠ j in atTop, ∀ k, a j k - a₀ k ∈ maximalIdeal T ^ n := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' S T
  choose g hg using hπ
  obtain ⟨c, hc⟩ : ∃ c : Fin N → Fin r → S, MapClusterPt c atTop fun j k => g (a j k) :=
    exists_clusterPt_of_compactSpace _
  refine ⟨fun k => π (c k), fun n => ?_⟩
  set q : Ideal S := (maximalIdeal T).comap (algebraMap S T) with hq
  haveI : q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal T)
  haveI : Finite (S ⧸ q) := inferInstance
  haveI : Finite (T ⧸ maximalIdeal T) := by
    haveI : Module.Finite (S ⧸ q) (T ⧸ maximalIdeal T) := Module.Finite.of_restrictScalars_finite S _ _
    exact Module.finite_of_finite (S ⧸ q)
  haveI : Finite (T ⧸ maximalIdeal T ^ n) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  set P : Submodule S (Fin r → S) := ((maximalIdeal T ^ n).restrictScalars S).comap π with hP
  have hclosed : IsClosed (P : Set (Fin r → S)) := by
    obtain ⟨u, f, hf⟩ := (Submodule.fg_iff_exists_fin_linearMap S (Fin r → S)).1 (IsNoetherian.noetherian P)
    rw [← hf, LinearMap.coe_range]
    exact (isCompact_range f.continuous_on_pi).isClosed
  haveI : P.toAddSubgroup.FiniteIndex := by
    let φ : (Fin r → S) →+ T ⧸ maximalIdeal T ^ n :=
      (Ideal.Quotient.mk (maximalIdeal T ^ n)).toAddMonoidHom.comp π.toAddMonoidHom
    have : P.toAddSubgroup = φ.ker := by
      ext v; simp [hP, φ, Ideal.Quotient.eq_zero_iff_mem]
    rw [this]; infer_instance
  have hopen : IsOpen (P : Set (Fin r → S)) :=
    P.toAddSubgroup.isOpen_of_isClosed_of_finiteIndex hclosed
  have hU : {v : Fin N → Fin r → S | ∀ k, v k - c k ∈ P} ∈ 𝓝 c := by
    refine IsOpen.mem_nhds ?_ fun k => by simp
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      hopen.preimage ((continuous_apply k).sub continuous_const)
  exact (mapClusterPt_iff_frequently.1 hc _ hU).mono fun j hj k => by
    simpa [hP, hg] using hj k

theorem exists_cluster {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Algebra ℤ_[p] O] [CharZero O] [Module.Finite ℤ_[p] O] {m : ℕ} {T : Type} [CommRing T] [IsLocalRing T]
    [IsNoetherianRing T] [Algebra (MvPowerSeries (Fin m) O) T] [Module.Finite (MvPowerSeries (Fin m) O) T]
    {N : ℕ} (a : ℕ → Fin N → T) :
    ∃ a₀ : Fin N → T, ∀ n : ℕ, ∃ᶠ j in Filter.atTop, ∀ k, a j k - a₀ k ∈ maximalIdeal T ^ n := by
  obtain ⟨t, h1, h2, h3⟩ := exists_compact_top (p := p) O
  letI := t
  open scoped MvPowerSeries.WithPiTopology in
  haveI : CompactSpace (MvPowerSeries (Fin m) O) :=
    inferInstanceAs (CompactSpace ((Fin m →₀ ℕ) → O))
  open scoped MvPowerSeries.WithPiTopology in
  haveI : IsTopologicalRing (MvPowerSeries (Fin m) O) := MvPowerSeries.WithPiTopology.instIsTopologicalRing _ _
  open scoped MvPowerSeries.WithPiTopology in
  exact cluster_aux (S := MvPowerSeries (Fin m) O) a

theorem exists_pow_mul_mem {S T K R : Type} [CommRing S] [CommRing T] [CommRing R] [Algebra R S] [Algebra S T]
    [IsNoetherianRing S] [Module.Finite S T] [Field K] (h : T) [Algebra.Etale S (Localization.Away h)]
    (eT : T →+* K) (hh : eT h ≠ 0) (d : Derivation R S S) (D : Derivation ℤ K K)
    (hD : ∀ s, D (eT (algebraMap S T s)) = eT (algebraMap S T (d s))) :
    ∃ k : ℕ, ∀ a, ∃ b, eT b = eT h ^ k * D (eT a) := by
  let B := Localization.Away h
  let ε : B →+* K := IsLocalization.Away.lift (S := B) h (isUnit_iff_ne_zero.2 hh)
  have hε : ∀ a, ε (algebraMap T B a) = eT a := fun a => IsLocalization.Away.lift_eq h _ a
  have hεS : ∀ s, ε (algebraMap S B s) = eT (algebraMap S T s) := fun s => by
    rw [IsScalarTower.algebraMap_apply S T B, hε]
  let φ : S →+* DualNumber B :=
    { toFun := fun s => mkD (algebraMap S B s) (algebraMap S B (d s))
      map_one' := by ext <;> simp
      map_mul' := fun s t => by ext <;> simp [mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun s t => by ext <;> simp }
  letI : Algebra S (DualNumber B) := φ.toAlgebra
  let fB : DualNumber B →ₐ[S] B :=
    { (TrivSqZeroExt.fstHom B B B).toRingHom with
      commutes' := fun s => by simp [RingHom.algebraMap_toAlgebra, φ] }
  have hsq : IsNilpotent (RingHom.ker fB.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [Submodule.pow_succ, Submodule.pow_one, Submodule.zero_eq_bot, eq_bot_iff]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx', hy']
  obtain ⟨L, hL⟩ : ∃ L : B →ₐ[S] DualNumber B, fB.comp L = AlgHom.id S B :=
    ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S B) fB (fun b => ⟨TrivSqZeroExt.inl b, rfl⟩) hsq,
      Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _⟩
  have hL1 : ∀ b, (L b).fst = b := fun b => AlgHom.congr_fun hL b
  let ψ : S →+* DualNumber K :=
    { toFun := fun s => mkD (eT (algebraMap S T s)) (eT (algebraMap S T (d s)))
      map_one' := by ext <;> simp
      map_mul' := fun s t => by ext <;> simp [mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun s t => by ext <;> simp }
  letI : Algebra S (DualNumber K) := ψ.toAlgebra
  let g₁ : B →ₐ[S] DualNumber K :=
    { toFun := fun b => mkD (ε b) (D (ε b))
      map_one' := by ext <;> simp
      map_mul' := fun s t => by ext <;> simp [mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun s t => by ext <;> simp
      commutes' := fun s => by ext <;> simp [RingHom.algebraMap_toAlgebra, ψ, hεS, hD] }
  let g₂ : B →ₐ[S] DualNumber K :=
    { toFun := fun b => mkD (ε b) (ε (L b).snd)
      map_one' := by ext <;> simp
      map_mul' := fun s t => by ext <;> simp [mul_comm, hL1]
      map_zero' := by ext <;> simp
      map_add' := fun s t => by ext <;> simp
      commutes' := fun s => by
        rw [AlgHom.commutes]
        ext <;> simp [RingHom.algebraMap_toAlgebra, φ, ψ, hεS] }
  have hsqK : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) := by
    refine ⟨2, ?_⟩
    rw [Submodule.pow_succ, Submodule.pow_one, Submodule.zero_eq_bot, eq_bot_iff]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx', hy']
  have h12 : g₁ = g₂ := Algebra.FormallyUnramified.lift_unique _ hsqK g₁ g₂ (AlgHom.ext fun b => by
    refine Ideal.Quotient.eq.2 ?_
    show TrivSqZeroExt.fst (g₁ b - g₂ b) = (0 : K)
    simp [g₁, g₂])
  have key : ∀ a : T, D (eT a) = ε (L (algebraMap T B a)).snd := fun a => by
    have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun h12 (algebraMap T B a))
    simpa [g₁, g₂, hε] using this
  have hex : ∀ a : T, ∃ k b, eT b = eT h ^ k * D (eT a) := fun a => by
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj h (L (algebraMap T B a)).snd
    refine ⟨n, b, ?_⟩
    have := congrArg ε hb
    rw [map_mul, map_pow, hε, hε, ← key] at this
    rw [← this, mul_comm]
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' S T
  choose k b hb using fun l => hex (π (Pi.single l 1))
  refine ⟨Finset.univ.sup k, fun a => ?_⟩
  obtain ⟨v, rfl⟩ := hπ a
  refine ⟨∑ l, (algebraMap S T (v l) * (h ^ (Finset.univ.sup k - k l) * b l) +
    π (Pi.single l 1) * (h ^ Finset.univ.sup k * algebraMap S T (d (v l)))), ?_⟩
  have hv : π v = ∑ l, algebraMap S T (v l) * π (Pi.single l 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, Algebra.smul_def]
  rw [hv, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hkl : eT h ^ (Finset.univ.sup k) = eT h ^ (Finset.univ.sup k - k l) * eT h ^ k l := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ l))]
  simp only [map_add, map_mul, map_pow, Derivation.leibniz, smul_eq_mul, hb, hD]
  rw [hkl]; ring

end ArtinGaloisProofs.DerivationAdicApproximation
