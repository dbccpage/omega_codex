import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.Nilpotence
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.QuotientCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyLattice.CoefficientLattice
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open NumberField IsDedekindDomain Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightCohomologyFinite
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGaloisProofs.CoefficientLatticeFiniteness (bT bj bT_repr_mem_of_mem_tensorPowerLattice)

variable {B : Base}

theorem exists_sub (D : Datum B) (n cc : ℕ) : ∃ V : Subgroup (LevelSubgroup D n cc),
    Finite (LevelSubgroup D n cc ⧸ V) ∧ HasTorsionFreeLocalFactor (V.map (LevelSubgroup D n cc).subtype) ∧
    IsOpen (V.map (LevelSubgroup D n cc).subtype : Set (FiniteAdelicGL₁₁ D)) ∧ IsCompact (V.map (LevelSubgroup D n cc).subtype : Set (FiniteAdelicGL₁₁ D)) := by
  obtain ⟨-, hO, hC⟩ := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 D.K)
  let w : RamanujanSelberg.Pl D.K := ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField D.K)⟩
  have : CharZero (w.adicCompletion D.K) :=
    charZero_of_injective_algebraMap (algebraMap D.K (w.adicCompletion D.K)).injective
  obtain ⟨j, hj⟩ := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.prime_bound (Valued.v : Valuation (w.adicCompletion D.K) _)
  have hr : WithZero.exp (-(j : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  let V : Subgroup (LevelSubgroup D n cc) := ((ArtinGaloisProofs.CohomologyFiniteIndex.RadiusCongruenceSubgroup D w _ hr).comap (atW D w)).subgroupOf (LevelSubgroup D n cc)
  have hV : V.map (LevelSubgroup D n cc).subtype = (ArtinGaloisProofs.CohomologyFiniteIndex.RadiusCongruenceSubgroup D w _ hr).comap (atW D w) ⊓ LevelSubgroup D n cc :=
    Subgroup.subgroupOf_map_subtype _ _
  have hop : IsOpen ((ArtinGaloisProofs.CohomologyFiniteIndex.RadiusCongruenceSubgroup D w _ hr).comap (atW D w) : Set (FiniteAdelicGL₁₁ D)) :=
    (ArtinGaloisProofs.CohomologyFiniteIndex.isOpen_radiusCongruenceSubgroup D w _ hr WithZero.exp_ne_zero).preimage (ArtinGaloisProofs.CohomologyFiniteIndex.continuous_atW D w)
  refine ⟨V, ?_, ⟨w, fun u hu k hk e => ?_⟩, ?_, ?_⟩
  · have : CompactSpace (LevelSubgroup D n cc) := isCompact_iff_compactSpace.1 hC
    exact Subgroup.quotient_finite_of_isOpen V (hop.preimage continuous_subtype_val)
  · rw [hV] at hu
    exact ArtinGaloisProofs.CohomologyFiniteIndex.eq_one_of_pow_eq_one_of_mem_Kr D w _ hr hj _ hu.1 k hk e
  · rw [hV]; exact hop.inter hO
  · rw [hV]; exact hC.inter_left (Subgroup.isClosed_of_isOpen _ hop)

theorem finite_level (D : Datum B) (n cc : ℕ) {R : Type} [CommRing R]
    (i : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Finite M] (ρ : Representation R (LevelSubgroup D n cc) M) :
    Finite (groupCohomology (Rep.of (EquivariantFunctionsRep D (LevelSubgroup D n cc) ρ)) i) := by
  obtain ⟨V, hV, hTF, hO, hC⟩ := exists_sub D n cc
  refine ArtinGaloisProofs.CohomologyFiniteIndex.finite_up (LevelSubgroup D n cc) V (fun M _ _ _ σ i => ?_) i M ρ
  obtain ⟨Y, top, -, hY, ⟨e⟩⟩ := ArtinGalois.Fam.lem5A_holds B D (ArtinGaloisProofs.CohomologyFiniteIndex.lvl (LevelSubgroup D n cc) V) σ hTF hO hC
  refine ArtinGaloisProofs.CochainHomotopyLifting.finite_homology (fun j => ?_) e i
  obtain ⟨r, s, t, hts⟩ := hY j
  exact Finite.of_injective s (Function.LeftInverse.injective (g := t) fun x => LinearMap.congr_fun hts x)

section lattice
variable {D : Datum B}

theorem tensorPowerLattice_fg (O : Subring (Ql B.p)) (n m : ℕ) : (TensorPowerLattice (Ql B.p) n m O).FG := by
  have e : TensorPowerLattice (Ql B.p) n m O = Submodule.span O (Set.range (bT (Ql B.p) n m)) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [← (bT (Ql B.p) n m).sum_repr x]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ (⟨_, bT_repr_mem_of_mem_tensorPowerLattice O hx k⟩ : O) (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      refine Submodule.subset_span ⟨fun j => bj (Ql B.p) n m j (k j), fun q r => ?_, ?_,
        Basis.piTensorProduct_apply _ _⟩
      · show (Pi.basisFun (Ql B.p) (Fin n) (show Fin n from k (.inl q))) r ∈ O
        generalize (show Fin n from k (.inl q)) = c
        rw [Pi.basisFun_apply, Pi.single_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      · show (Basis.singleton Unit (Ql B.p)) (show Unit from k (.inr ())) ∈ O
        rw [Basis.singleton_apply]
        exact one_mem _
  exact ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset, e]⟩

theorem lat_fg (O : Subring (Ql B.p)) [IsNoetherianRing O] {n : ℕ} {a : Fin n → ℤ} (W : WeylData (Ql B.p) n a) :
    (W.lat O).FG := by
  have : Module.Finite O (TensorPowerLattice (Ql B.p) n W.m O) := Module.Finite.iff_fg.2 (tensorPowerLattice_fg O _ _)
  have hle : W.lat O ≤ TensorPowerLattice (Ql B.p) n W.m O := Submodule.span_le.2 fun x hx => hx.2
  have h := (IsNoetherian.noetherian ((W.lat O).comap (TensorPowerLattice (Ql B.p) n W.m O).subtype)).map
    (TensorPowerLattice (Ql B.p) n W.m O).subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 hle] at h

theorem weightLattice_fg (O : Subring (Ql B.p)) [IsNoetherianRing O] {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : (WeylModuleLattice O W).FG := by
  have := Fintype.ofFinite (Fac D)
  choose r a ha using fun i : Fac D => Submodule.fg_iff_exists_fin_generating_family.1 (lat_fg O (W i.tau))
  let tp : MultilinearMap O (fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (W i.tau).m) (AmbientWeightTensorSpace W) :=
    (PiTensorProduct.tprod (Ql B.p) (s := fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (W i.tau).m)).restrictScalars O
  have e : WeylModuleLattice O W = Submodule.span O (Set.range fun K : ∀ i, Fin (r i) => tp fun i => a i (K i)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, hf, rfl⟩
      have hc : ∀ i, ∃ c : Fin (r i) → O, ∑ j, c j • a i j = f i := fun i =>
        (Submodule.mem_span_range_iff_exists_fun _).1 ((ha i).ge (hf i))
      choose c hc using hc
      have h : tp (fun i => ∑ j, c i j • a i j) ∈
          Submodule.span O (Set.range fun K : ∀ i, Fin (r i) => tp fun i => a i (K i)) := by
        rw [MultilinearMap.map_sum]
        refine Submodule.sum_mem _ fun K _ => ?_
        rw [MultilinearMap.map_smul_univ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩)
      rw [show (fun i => ∑ j, c i j • a i j) = f from funext hc] at h
      exact h
    · rintro _ ⟨K, rfl⟩
      exact Submodule.subset_span ⟨fun i => a i (K i), fun i => (ha i).le (Submodule.subset_span ⟨K i, rfl⟩), rfl⟩
  exact ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset, e]⟩

end lattice

theorem main : ArtinGalois.Fam.FinCcW := by
  unfold ArtinGalois.Fam.FinCcW
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ _ _ _ _ I _ hfin _ W ε εA cc U Uw _ _ m R _ _ φR hR c' _ i
  obtain ⟨-, hsur, hker⟩ := hR
  have := hfin m
  have hR : Finite R := Finite.of_surjective (Ideal.Quotient.lift (I m) φR fun a ha => (hker a).2 ha)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ hsur)
  have : IsNoetherianRing c.O := LocalLiftingRing.noethO c.fin
  have : Module.Finite c.O (WeylModuleLattice (CoeffIntegerSubring c) W) := Module.Finite.iff_fg.2 (weightLattice_fg (CoeffIntegerSubring c) W)
  have := (ArtinGalois.Fam.descendedLatticeFreeSpanning_holds D c W0).2.1
  have : Finite (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R) := Module.finite_of_finite R
  have : Finite (MaW D c (DescendedBasicLattice c W0) R) := Module.finite_of_finite R
  exact ⟨finite_level D 0 c' i _ (twistedLatticeRep W εA R φR c'), finite_level D 0 c' i _ (MbR W0 f0 R φR c')⟩

end ArtinGaloisProofs.WeightCohomologyFinite

theorem ArtinGalois.Fam.finCcW_holds : ArtinGalois.Fam.FinCcW := ArtinGaloisProofs.WeightCohomologyFinite.main
