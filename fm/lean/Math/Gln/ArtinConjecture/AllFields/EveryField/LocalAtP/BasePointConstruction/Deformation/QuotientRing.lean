import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.UpperEntries
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

section
variable {n : ℕ} {Q : Type} [CommRing Q] [IsDomain Q] [IsCNL Q] [Algebra O (MvPowerSeries Unit Q)]


theorem constantCoeff_constantCoeff_pi0 (b : (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q))) :
    MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff (pi0 b)) = MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff b) := by
  simp [pi0, MvPowerSeries.constantCoeff_map]

theorem L_core (ρ : R0 O n →+* Q) (ρinj : Function.Injective ρ)
    (ρmax : ∀ a : R0 O n, MvPowerSeries.constantCoeff a = 0 → ρ a ∈ maximalIdeal Q)
    (compat : ∀ c : O, algebraMap O (MvPowerSeries Unit Q) c = MvPowerSeries.C (ρ (algebraMap O (R0 O n) c)))
    (χ₀ : Fin (n + 1) → 𝔾 p → RootPowerSeriesRing O n) (E₀ : Fin (n + 1) → Fin (n + 1) → 𝔾 p → RootPowerSeriesRing O n) (η₀ : TamePrime D.K → Fin (n + 1) → RootPowerSeriesRing O n)
    (z₀ : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → RootPowerSeriesRing O n)
    (χc : ∀ x g, χ₀ x g = MvPowerSeries.C (MvPowerSeries.constantCoeff (χ₀ x g)))
    (ηc : ∀ v i, η₀ v i = MvPowerSeries.C (MvPowerSeries.constantCoeff (η₀ v i)))
    (E0 : ∀ x y g, MvPowerSeries.constantCoeff (E₀ x y g) = 0) (z0 : ∀ v x y, MvPowerSeries.constantCoeff (z₀ v x y) = 0)
    (ev₀ : ∀ i, (mkPt D χ₀ E₀ η₀ z₀ 0).hom O (Ser.X O i) = (mkPt D χ₀ E₀ η₀ z₀ 0).co i)
    (small₀ : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff ((mkPt D χ₀ E₀ η₀ z₀ 0).co i)) = 0)
    (S₀ : A.Level) (pl₀ : IsPlainSolution (disc n) D.F (RootPowerSeriesRing O n) S₀.1 (mkPt D χ₀ E₀ η₀ z₀ 0))
    (E₁ : Fin (n + 1) → Fin (n + 1) → 𝔾 p → (MvPowerSeries Unit Q)) (z₁ : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → (MvPowerSeries Unit Q))
    (E1 : ∀ x y g, MvPowerSeries.constantCoeff (E₁ x y g) = 0) (z1 : ∀ v x y, MvPowerSeries.constantCoeff (z₁ v x y) = 0)
    (ev₁ : ∀ i, (mkPt D (fun x g => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (χ₀ x g)))) E₁
      (fun v i => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (η₀ v i)))) z₁ 0).hom O (Ser.X O i) =
      (mkPt D (fun x g => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (χ₀ x g)))) E₁
      (fun v i => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (η₀ v i)))) z₁ 0).co i)
    (X' : Set (WildPrime D.K)) (sol₁ : ∃ S : A.Level, parallelDiagonalIdeal O (disc n) X' S.1 ≤ RingHom.ker ((mkPt D (fun x g => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (χ₀ x g)))) E₁
      (fun v i => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (η₀ v i)))) z₁ 0).hom O))
    (sep : ∀ S : A.Level, ∀ v : TamePrime D.K, v.1 ∈ S.1.primes → ∀ x y, x ≠ y → χ₀ x (frob v.1) ≠ χ₀ y (frob v.1)) :
    ∃ 𝔩 : Ideal (PlainUniversalRing O D Unit n), 𝔩.IsPrime ∧ 𝔩 ≤ RingHom.ker ((mkPt D χ₀ E₀ η₀ z₀ 0).hom O) ∧
      𝔩 ≤ RingHom.ker ((mkPt D (fun x g => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (χ₀ x g)))) E₁
        (fun v i => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (η₀ v i)))) z₁ 0).hom O) ∧
      ∀ᶠ S in far A, conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S ≤ 𝔩 := by
  haveI : Nontrivial (MvPowerSeries Unit Q) := inferInstance
  have locO : ∀ c : O, ¬ IsUnit c → algebraMap O (MvPowerSeries Unit Q) c = 0 := fun c hc => by
    rw [compat, MvPowerSeries.algebraMap_apply, IsLocalRing.ResidueField.algebraMap_eq,
      (IsLocalRing.residue_eq_zero_iff c).2 ((mem_maximalIdeal c).2 hc)]
    simp
  haveI : IsLocalHom (algebraMap O (MvPowerSeries Unit Q)) := ⟨fun c hu => by_contra fun hc => not_isUnit_zero (locO c hc ▸ hu)⟩
  have locOB : ∀ c : O, ¬ IsUnit c → algebraMap O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) c = 0 := fun c hc => by
    rw [MvPowerSeries.algebraMap_apply, locO c hc, map_zero]
  haveI : IsLocalHom (algebraMap O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q))) := ⟨fun c hu => by_contra fun hc => not_isUnit_zero (locOB c hc ▸ hu)⟩
  haveI cnlBQ : IsCNL (MvPowerSeries Unit Q) := {}
  haveI cnlBL : IsCNL (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) := {}
  haveI : AnalyticLocalRing O (MvPowerSeries Unit Q) := AnalyticLocalRing.of_isCNL
  haveI : AnalyticLocalRing O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) := AnalyticLocalRing.of_isCNL
  set P₀ := mkPt D χ₀ E₀ η₀ z₀ (0 : Fin n → RootPowerSeriesRing O n) with hP₀
  set P₁ := mkPt D (fun x g => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (χ₀ x g)))) E₁
    (fun v i => MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (η₀ v i)))) z₁ (0 : Fin n → (MvPowerSeries Unit Q)) with hP₁
  set ρQ : R0 O n →+* (MvPowerSeries Unit Q) := (MvPowerSeries.C (σ := Unit)).comp ρ
  set ι : RootPowerSeriesRing O n →+* (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) := MvPowerSeries.map ρQ with hι
  have ιinj : Function.Injective ι := map_C_injective ρinj
  have ιC : ∀ r, ι (MvPowerSeries.C r) = MvPowerSeries.C (MvPowerSeries.C (ρ r)) := fun r => by
    simp [hι, ρQ, MvPowerSeries.map_C]
  haveI : IsLocalHom ι := ⟨fun x hu => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hu ⊢
    rw [hι, MvPowerSeries.constantCoeff_map] at hu
    by_contra hn
    have hcc : MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff x) = 0 := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hn; exact hn
    have := ρmax _ hcc
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hu
    simp only [ρQ, RingHom.comp_apply, MvPowerSeries.constantCoeff_C] at hu
    exact this hu⟩
  haveI : IsLocalHom (MvPowerSeries.C (σ := Fin (n + 1) × Fin (n + 1)) (R := (MvPowerSeries Unit Q))) := ⟨fun q hu => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C] at hu; exact hu⟩
  set L := mkPt D (fun x g => ι (χ₀ x g)) (addE (fun x y g => ι (E₀ x y g)) (fun x y g => MvPowerSeries.C (E₁ x y g)))
    (fun v i => ι (η₀ v i)) (fun v x y => ι (z₀ v x y) + MvPowerSeries.C (z₁ v x y)) (0 : Fin n → (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q))) with hL
  have χeq : ∀ x g, MvPowerSeries.C (MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (χ₀ x g)))) = ι (χ₀ x g) := fun x g => by
    conv_rhs => rw [χc x g]
    rw [ιC]
  have ηeq : ∀ v i, MvPowerSeries.C (MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (η₀ v i)))) = ι (η₀ v i) := fun v i => by
    conv_rhs => rw [ηc v i]
    rw [ιC]
  have hL0 : L.map pi0 = P₀.map ι := by
    rw [hL, hP₀, mkPt_map, mkPt_map]
    have e1 : ∀ x g, pi0 (ι (χ₀ x g)) = ι (χ₀ x g) := fun x g => pi0_map ρ _
    have e2 : ∀ v i, pi0 (ι (η₀ v i)) = ι (η₀ v i) := fun v i => pi0_map ρ _
    have e3 : ∀ v x y, pi0 (ι (z₀ v x y) + MvPowerSeries.C (z₁ v x y)) = ι (z₀ v x y) := fun v x y => by
      rw [map_add, pi0_map ρ]
      have : pi0 (MvPowerSeries.C (σ := Fin (n + 1) × Fin (n + 1)) (z₁ v x y)) = 0 := by
        simp [pi0, MvPowerSeries.map_C, z1]
      rw [this, add_zero]
    simp only [e1, e2, e3, Pi.zero_apply, map_zero]
    apply mkPt_congr
    intro x y hxy
    funext g
    simp only [addE, if_pos hxy, map_add]
    have : pi0 (MvPowerSeries.C (σ := Fin (n + 1) × Fin (n + 1)) (E₁ x y g)) = 0 := by
      simp [pi0, MvPowerSeries.map_C, E1]
    rw [this, add_zero]
    exact pi0_map ρ _
  have hL1 : L.map (MvPowerSeries.constantCoeff : (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) →+* (MvPowerSeries Unit Q)) = P₁ := by
    rw [hL, hP₁, mkPt_map]
    have e1 : ∀ x g, MvPowerSeries.constantCoeff (ι (χ₀ x g)) = MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (χ₀ x g))) :=
      fun x g => by rw [hι, MvPowerSeries.constantCoeff_map]; rfl
    have e2 : ∀ v i, MvPowerSeries.constantCoeff (ι (η₀ v i)) = MvPowerSeries.C (ρ (MvPowerSeries.constantCoeff (η₀ v i))) :=
      fun v i => by rw [hι, MvPowerSeries.constantCoeff_map]; rfl
    have e3 : ∀ v x y, MvPowerSeries.constantCoeff (ι (z₀ v x y) + MvPowerSeries.C (z₁ v x y)) = z₁ v x y := fun v x y => by
      rw [map_add, hι, MvPowerSeries.constantCoeff_map, z0, map_zero, MvPowerSeries.constantCoeff_C, zero_add]
    simp only [e1, e2, e3, Pi.zero_apply, map_zero]
    apply mkPt_congr
    intro x y hxy
    funext g
    simp only [addE, if_pos hxy, map_add, MvPowerSeries.constantCoeff_C]
    rw [hι, MvPowerSeries.constantCoeff_map, E0, map_zero, zero_add]
  have m₀ : ∀ a, ι (P₀.co a) ∈ maximalIdeal (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) := fun a => by
    apply mem_max_B
    rw [hι, MvPowerSeries.constantCoeff_map]
    simp only [ρQ, RingHom.comp_apply, MvPowerSeries.constantCoeff_C]
    exact ρmax _ (small₀ a)
  have mL : ∀ a, L.co a ∈ maximalIdeal (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) := fun a => by
    apply mem_max_B
    rw [← constantCoeff_constantCoeff_pi0, ← Pl.co_map, hL0, Pl.co_map]
    exact cc_mem_max (m₀ a)
  have m₁ : ∀ a, P₁.co a ∈ maximalIdeal (MvPowerSeries Unit Q) := fun a => by
    rw [← hL1, Pl.co_map]
    exact mem_maximalIdeal_of_constantCoeff_mem (cc_mem_max (mL a))
  have cpi0 : ∀ c : O, pi0 (algebraMap O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) c) = algebraMap O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) c := fun c => by
    simp only [MvPowerSeries.algebraMap_apply, compat]
    simp [pi0, MvPowerSeries.map_C]
  have cι : ∀ c : O, ι (algebraMap O (RootPowerSeriesRing O n) c) = algebraMap O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) c := fun c => by
    simp only [MvPowerSeries.algebraMap_apply, compat]
    exact ιC _
  have cpi1 : ∀ c : O, MvPowerSeries.constantCoeff (algebraMap O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) c) = algebraMap O (MvPowerSeries Unit Q) c := fun c => by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C]
  let pi0A : (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) →ₐ[O] (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) := ⟨pi0, cpi0⟩
  let ιA : RootPowerSeriesRing O n →ₐ[O] (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) := ⟨ι, cι⟩
  let pi1A : (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) →ₐ[O] (MvPowerSeries Unit Q) := ⟨MvPowerSeries.constantCoeff, cpi1⟩
  haveI : IsLocalHom (pi0A.comp (L.hom O)) := (Ser.isLocalHom_iff _).2 fun a => by
    simp only [AlgHom.comp_apply, Pl.hom, Ser.ev_X mL]
    show pi0 (L.co a) ∈ _
    apply mem_max_B; rw [constantCoeff_constantCoeff_pi0]; exact cc_mem_max (mL a)
  have H0 : pi0A.comp (L.hom O) = ιA.comp (P₀.hom O) := Ser.hom_ext _ _ fun a => by
    simp only [AlgHom.comp_apply]
    rw [show (P₀.hom O) (Ser.X O a) = P₀.co a from ev₀ a, Pl.hom, Ser.ev_X mL]
    show pi0 (L.co a) = ι (P₀.co a)
    rw [← Pl.co_map, hL0, Pl.co_map]
  haveI : IsLocalHom (pi1A.comp (L.hom O)) := (Ser.isLocalHom_iff _).2 fun a => by
    simp only [AlgHom.comp_apply, Pl.hom, Ser.ev_X mL]
    show MvPowerSeries.constantCoeff (L.co a) ∈ _
    exact mem_maximalIdeal_of_constantCoeff_mem (cc_mem_max (mL a))
  have H1 : pi1A.comp (L.hom O) = P₁.hom O := Ser.hom_ext _ _ fun a => by
    simp only [AlgHom.comp_apply]
    rw [ev₁ a, Pl.hom, Ser.ev_X mL]
    show MvPowerSeries.constantCoeff (L.co a) = P₁.co a
    rw [← Pl.co_map, hL1]
  refine ⟨RingHom.ker (L.hom O), RingHom.ker_isPrime _, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rw [RingHom.mem_ker] at hu ⊢
    apply ιinj
    have := congrArg (fun f => f u) H0
    simp only [AlgHom.comp_apply, hu, map_zero] at this
    rw [map_zero]; exact this.symm
  · rw [RingHom.mem_ker] at hu ⊢
    have := congrArg (fun f => f u) H1
    simp only [AlgHom.comp_apply, hu, map_zero] at this
    exact this.symm
  obtain ⟨S₁, hS₁⟩ := sol₁
  have std : Std D (disc n) D.F := ⟨disc_ok, Or.inr rfl⟩
  haveI : IsLocalHom (P₁.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [ev₁ a]; exact m₁ a
  have pl₁ : IsPlainSolution (disc n) D.F (MvPowerSeries Unit Q) S₁.1 P₁ := by
    have := (std.plainSolutionIdeal_le (S := S₁.1) (P₁.hom O)).1 (le_trans (by unfold parallelDiagonalIdeal conditionSolutionIdeal; exact le_sup_of_le_left le_sup_left) hS₁)
    rwa [Pl.map_hom m₁] at this
  unfold far
  rw [Filter.eventually_map, Filter.eventually_atTop]
  refine ⟨S₀ ⊔ S₁, fun S hS => ?_⟩
  have a₀ : IsPlainSolution (disc n) D.F (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) S.1 (mkPt D (fun x g => ι (χ₀ x g)) (fun x y g => ι (E₀ x y g)) (fun v i => ι (η₀ v i))
      (fun v x y => ι (z₀ v x y)) 0) := isPl_mkPt_map ι (pl₀.mono (le_sup_left.trans hS))
  have a₁ := isPl_mkPt_map (MvPowerSeries.C (σ := Fin (n + 1) × Fin (n + 1)) (R := (MvPowerSeries Unit Q))) (pl₁.mono (le_sup_right.trans hS))
  simp only [χeq, ηeq] at a₁
  have pL : IsPlainSolution (disc n) D.F (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q)) S.1 L := isPl_mkPt_addE a₀ a₁ fun v hv x y hxy e => sep S v hv x y hxy (ιinj e)
  haveI : IsLocalHom (AlgHom.id O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q))) := ⟨fun a ha => ha⟩
  refine sup_le (fun u hu => ?_) ?_
  · have := disc_ok.plainSolutionIdeal_le_comap mL (AlgHom.id O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q))) (S := S.1) (H := D.F) (by
      have e : L.map (AlgHom.id O (MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (MvPowerSeries Unit Q))).toRingHom = L := Pl.co_inj.2 fun a => by rw [Pl.co_map]; rfl
      rw [e]; exact pL) hu
    simpa using this
  · have hu := Pl.map_hom (O := O) mL
    refine Ideal.span_le.2 fun r hr => ?_
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    have hc : ∀ v g, ((uP O D Unit n).toLoc.c v g).y.map (L.hom O) = (L.c v g).y := by
      intro v g
      conv_rhs => rw [← hu]
      rfl
    have hce : ∀ v g j, L.hom O (((uP O D Unit n).toLoc.c v g).e j) = (L.c v g).e j := by
      intro v g j
      conv_rhs => rw [← hu]
      rfl
    have hδ : ∀ v g i, L.hom O ((uP O D Unit n).toLoc.δ v g i) = L.δ v g i := by
      intro v g i
      conv_rhs => rw [← hu]
      rfl
    have hw : L.hom O (uP O D Unit n).toLoc.w = L.w := by
      conv_rhs => rw [← hu]
      rfl
    cases hr with
    | w => exact hw
    | tri v g i k ho =>
      have := congrFun₂ (hc v g) i k
      simp only [Matrix.map_apply] at this
      rw [this]
      have hik : i ≠ k := by
        unfold Out at ho; split_ifs at ho
        · exact fun e => (lt_irrefl i) (e ▸ ho)
        · exact ne_of_lt ho
      exact Matrix.diagonal_apply_ne _ hik
    | chr v g i =>
      rw [map_sub, hδ]
      have := congrFun₂ (hc v g) i i
      simp only [Matrix.map_apply] at this
      rw [this]
      show (Matrix.diagonal fun i => ι (χ₀ i g.1.1)) i i - ι (χ₀ i g.1.1) = 0
      simp
    | tors v g j _ => rw [hce]; rfl
    | wt v g i h' hw' _ => simp [Cond.diag] at hw'
    | zero j hj => simp [Cond.diag] at hj
    | cut v g i k ha =>
      have := congrFun₂ (hc v g) i k
      simp only [Matrix.map_apply] at this
      rw [this]
      have hik : i ≠ k := by
        rintro rfl
        obtain ⟨j, -, hj⟩ := ha
        omega
      exact Matrix.diagonal_apply_ne _ hik
    | half v g i k hv _ => simp [Cond.diag] at hv
    | tie v g i k hv => simp [Cond.diag] at hv
    | modp a _ ha =>
      rw [AlgHom.commutes]
      exact locOB a ha

end

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

section
variable {n : ℕ} {T : Finset D.K.Prime} {R : Type} [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R)

variable (O n T R) in
def baseToQuotientHom : R0 O n →+* R ⧸ 𝔮 := (Ideal.Quotient.mk 𝔮).comp ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C)

theorem baseToQuotientHom_injective (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥) :
    Function.Injective (baseToQuotientHom O n T R 𝔮) := by
  rw [RingHom.injective_iff_ker_eq_bot, baseToQuotientHom, ← RingHom.comap_ker, Ideal.mk_ker, hq]

theorem mem_max_of_cc [IsLocalRing R] (σ : R →+* PowerSeries (ResidueField O)) (σloc : IsLocalHom σ)
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
    {a : R0 O n} (ha : MvPowerSeries.constantCoeff a = 0) :
    algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C a) ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro u
  have := u.map σ
  rw [σC, ha, map_zero] at this
  exact not_isUnit_zero this

theorem baseToQuotientHom_mem_maximalIdeal [IsLocalRing R] [𝔮.IsPrime] (σ : R →+* PowerSeries (ResidueField O)) (σloc : IsLocalHom σ)
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
    {a : R0 O n} (ha : MvPowerSeries.constantCoeff a = 0) :
    haveI : IsLocalRing (R ⧸ 𝔮) := .of_surjective' _ Ideal.Quotient.mk_surjective
    baseToQuotientHom O n T R 𝔮 a ∈ maximalIdeal (R ⧸ 𝔮) := by
  haveI : IsLocalRing (R ⧸ 𝔮) := .of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk 𝔮) := (Ideal.Quotient.mk_surjective (I := 𝔮)).isLocalHom
  exact map_nonunit (Ideal.Quotient.mk 𝔮) _ (mem_max_of_cc σ σloc σC ha)

end

end ArtinAllFieldsProofs.GrowthAtP
end
end
