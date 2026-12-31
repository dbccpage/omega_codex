import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SystemExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
open DerivedPatching.IwahoriCharacterSystem
noncomputable section
namespace DerivedPatching.PGLTwoSmallLevel
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)}
theorem fin_le {Γ : Type} [Group Γ] {U K : Subgroup Γ} {δ : Γ} (hUK : U ≤ K) (hf : Finite (K ⧸ TameTaylorWilesSystems.cap K K δ))
    (hd : ∀ u ∈ U, δ⁻¹ * u * δ ∈ K → δ⁻¹ * u * δ ∈ U) : Finite (U ⧸ TameTaylorWilesSystems.cap U U δ) := by
  let f : U ⧸ TameTaylorWilesSystems.cap U U δ → K ⧸ TameTaylorWilesSystems.cap K K δ := fun q => ((⟨q.out.1, hUK q.out.2⟩ : K) : K ⧸ TameTaylorWilesSystems.cap K K δ)
  refine Finite.of_injective f fun q q' e => ?_
  obtain ⟨k, hk, hke⟩ := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
  have e1 : δ * k * δ⁻¹ = ((q.out⁻¹ * q'.out : U) : Γ) := hke
  have e2 : δ⁻¹ * ((q.out⁻¹ * q'.out : U) : Γ) * δ = k := by rw [← e1]; group
  have hk' := hd _ (q.out⁻¹ * q'.out).2 (by rw [e2]; exact hk)
  rw [e2] at hk'
  exact ⟨k, hk', e1⟩
theorem det_conj {w : AdelicSymplecticBasics.Pl F} (δ u : TameTaylorWilesSystems.Gv w 2) : (δ⁻¹ * u * δ).val.det = u.val.det := by
  simp only [Units.val_mul, Matrix.det_mul]
  rw [mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]
  simp
theorem fin_J (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) {I : Set (AdelicSymplecticBasics.Pl F)} (hS : ArithmeticGroupCohomology.Small D I J) {w : AdelicSymplecticBasics.Pl F}
    (hw : w ∈ I) (p : (TameTaylorWilesSystems.Fv w)ˣ) :
    Finite (J w ⧸ TameTaylorWilesSystems.cap (J w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 2 1))) := by
  rcases hS.2.2.2 w hw with e | ⟨hn, hd⟩
  · rw [e]; exact (isDoubleCosetAdmissible_iwahoriLevel hc w p).fin
  · refine fin_le (hS.2.1 w) (isDoubleCosetAdmissible_iwahoriLevel hc w p).fin fun u hu hk => ?_
    rw [iwahoriLevelOn_of_notMem hn] at hk
    exact (hd _).2 ⟨hk, by rw [det_conj]; exact ((hd _).1 hu).2⟩
theorem prodSubgroupPGL_le_iwahoriLevelOn (h : ∀ w, J w ≤ IwahoriLevelOn D w) : prodSubgroupPGL J ≤ prodSubgroupPGL (IwahoriLevelOn D) :=
  Subgroup.map_mono fun _ hg => mem_prod.2 fun w => h w (mem_prod.1 hg w)
def lvJ (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (hle : prodSubgroupPGL J ≤ prodSubgroupPGL (IwahoriLevelOn D)) : Level S (PGa F) :=
  ⟨prodSubgroupPGL J, (lvChi hc).comp (Subgroup.inclusion hle)⟩
theorem isDoubleCosetAdmissible_smallLevel (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (hle : prodSubgroupPGL J ≤ prodSubgroupPGL (IwahoriLevelOn D)) (hJ : ∀ w, J w ≤ IwahoriLevelOn D w)
    (w : AdelicSymplecticBasics.Pl F) (p : (TameTaylorWilesSystems.Fv w)ˣ) (hf : Finite (J w ⧸ TameTaylorWilesSystems.cap (J w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 2 1)))) :
    IsDoubleCosetAdmissible (lvJ hc hle) (localToAdelicPGL w) (J w) (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 2 1)) :=
  have h := isDoubleCosetAdmissible_iwahoriLevel hc w p
  ⟨hf, h.one, fun x hx y hy => h.mul x (hJ w hx) y (hJ w hy), fun u hu hv => h.con u (hJ w hu) (hJ w hv),
    fun y hy => ⟨localToAdelicGL w y, loc_mem (J := J) hy, rfl⟩, fun y hy => h.lvChi y (hJ w hy)⟩
theorem hecke_eq_doubleCosetOperator_of_admissible {𝒢 H : Type} [Group 𝒢] [Group H] {L : Level S 𝒢} {j : H →* 𝒢} {U : Subgroup H} {ψ : H → S} {δ : H}
    (h : IsDoubleCosetAdmissible L j U ψ δ) : L.hk j U δ = doubleCosetOperator j U ψ δ := by
  unfold ArithmeticGroupCohomology.Level.hk doubleCosetOperator
  refine finsum_congr fun x => ?_
  have e : L.chi (j (x.out : U)⁻¹.val) = ψ (x.out : U)⁻¹.val := by
    rw [ArithmeticGroupCohomology.Level.chi, dif_pos (h.mem _ ((x.out : U)⁻¹).2)]; exact h.lvChi _ ((x.out : U)⁻¹).2
  rw [e]
theorem smallLevel_local_decomposition (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (hle : prodSubgroupPGL J ≤ prodSubgroupPGL (IwahoriLevelOn D)) (w : AdelicSymplecticBasics.Pl F)
    (u : (lvJ hc hle).K) : ∃ g : J w, ∃ u' : (lvJ hc hle).K,
      (u : PGa F) = localToAdelicPGL w g * u' ∧ ∀ y, Commute (u' : PGa F) (localToAdelicPGL w y) := by
  obtain ⟨u, ⟨g, hg, rfl⟩⟩ := u
  have hw := mem_prod.1 hg w
  refine ⟨⟨_, hw⟩, ⟨ProjGenLinGroup.mk ((localToAdelicGL w (localComponentGL w g))⁻¹ * g),
    ⟨_, mul_mem (inv_mem (loc_mem (J := J) hw)) hg, rfl⟩⟩, ?_, fun y => ?_⟩
  · show ProjGenLinGroup.mk g = ProjGenLinGroup.mk _ * ProjGenLinGroup.mk _
    rw [← map_mul]; simp
  · refine Commute.map (comm_of fun u => ?_) ProjGenLinGroup.mk
    by_cases e : u = w
    · subst e
      rw [map_mul, map_inv, cmp_loc, inv_mul_cancel]; exact Commute.one_left _
    · rw [cmp_loc_ne e]; exact Commute.one_right _
end DerivedPatching.PGLTwoSmallLevel
open DerivedPatching.PGLTwoSmallLevel in
theorem ArithmeticGroupCohomology.siegelSystemExists_holds : ArithmeticGroupCohomology.SiegelSystemExists := by
  intro F _ _ S _ D c I ϖ J ⟨hc, _⟩ hS
  have hJ := hS.2.1
  have hle := prodSubgroupPGL_le_iwahoriLevelOn hJ
  have hO := fun w : I => isDoubleCosetAdmissible_smallLevel hc hle hJ w.1 (ϖ w) (fin_J hc hS w.2 (ϖ w))
  obtain ⟨a, ha⟩ := actOf (lvJ hc hle) (I := I)
    (fun w => doubleCosetOperator (localToAdelicPGL w.1) (J w.1) (heckeOperatorChar D c w.1) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)))
    (fun w => doubleCosetOperator_mem_hecke (hO w) (smallLevel_local_decomposition hc hle _)) (fun w w' => by
      by_cases e : w = w'
      · rw [e]
      · exact doubleCosetOperator_mul_comm (hO w) (hO w') fun y y' =>
          (loc_comm (fun h => e (Subtype.ext h)) y y').map ProjGenLinGroup.mk)
  refine ⟨⟨lvJ hc hle, rfl, fun g hg => ?_, a, fun w => ?_⟩⟩
  · have h' : ProjGenLinGroup.mk g ∈ (lvJ hc hle).K := ⟨g, hg, rfl⟩
    rw [ArithmeticGroupCohomology.Level.chi, dif_pos h']
    exact chi_apply hc g (mem_prod.2 fun w => hJ w (mem_prod.1 hg w)) (hle h')
  · rw [ha, hecke_eq_doubleCosetOperator_of_admissible (hO w)]; exact sub_mem_of_eq _ rfl
end
end
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
open DerivedPatching.IwahoriCharacterSystem
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
variable {F : Type} [Field F] [NumberField F]
theorem step_idx (A : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (w : AdelicSymplecticBasics.Pl F) (B : Subgroup (TameTaylorWilesSystems.Gv w 2)) (hB : B ≤ A w) :
    (prodGL (Function.update A w B)).relIndex (prodGL A) = B.relIndex (A w) := by
  let f : prodGL A →* A w := ((localComponentGL w).comp (prodGL A).subtype).codRestrict (A w) fun g => mem_prod.1 g.2 w
  have hf : Function.Surjective f := fun y => ⟨⟨localToAdelicGL w y.1, loc_mem y.2⟩, Subtype.ext (cmp_loc w y.1)⟩
  have e : (prodGL (Function.update A w B)).subgroupOf (prodGL A) = (B.subgroupOf (A w)).comap f := by
    ext g
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_subgroupOf, mem_prod]
    constructor
    · intro h
      have := h w
      rw [Function.update_self] at this
      exact this
    · intro h u
      by_cases hu : u = w
      · subst hu; rw [Function.update_self]; exact h
      · rw [Function.update_of_ne hu]; exact mem_prod.1 g.2 u
  rw [Subgroup.relIndex, e, Subgroup.index_comap_of_surjective _ hf]; rfl
theorem prod_mono {A B : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (h : ∀ w, B w ≤ A w) : prodGL B ≤ prodGL A :=
  fun _ hg => mem_prod.2 fun w => h w (mem_prod.1 hg w)
theorem relIndex_prodGL_ite (A B : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (hle : ∀ w, B w ≤ A w) (S : Finset (AdelicSymplecticBasics.Pl F)) :
    (prodGL fun w => if w ∈ S then B w else A w).relIndex (prodGL A) = ∏ w ∈ S, (B w).relIndex (A w) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert w S hw ih =>
    rw [Finset.prod_insert hw, ← ih]
    have e : (fun u => if u ∈ insert w S then B u else A u) =
        Function.update (fun u => if u ∈ S then B u else A u) w (B w) := by
      funext u
      by_cases hu : u = w
      · subst hu; simp
      · rw [Function.update_of_ne hu]; simp [hu]
    have h1 : B w ≤ (fun u => if u ∈ S then B u else A u) w := by simp [hw, hle w]
    have h2 := step_idx (fun u => if u ∈ S then B u else A u) w (B w) h1
    rw [if_neg hw] at h2
    rw [e, ← h2, Subgroup.relIndex_mul_relIndex]
    · refine prod_mono fun u => ?_
      by_cases hu : u = w
      · subst hu; simpa using h1
      · rw [Function.update_of_ne hu]
    · refine prod_mono fun u => ?_
      by_cases hu : u ∈ S
      · simp [hu, hle u]
      · simp [hu]
theorem ind_prod (A B : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (hle : ∀ w, B w ≤ A w) (S : Finset (AdelicSymplecticBasics.Pl F))
    (hS : ∀ w ∉ S, B w = A w) : (prodGL B).relIndex (prodGL A) = ∏ w ∈ S, (B w).relIndex (A w) := by
  rw [← relIndex_prodGL_ite A B hle S]
  congr 2
  funext w
  by_cases hw : w ∈ S
  · simp [hw]
  · simp [hw, hS w hw]
theorem index_prodSubgroupPGL_dvd_relIndex {A B : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (hle : ∀ w, B w ≤ A w) :
    ((prodSubgroupPGL B).subgroupOf (prodSubgroupPGL A)).index ∣ (prodGL B).relIndex (prodGL A) := by
  have hs := MonoidHom.subgroupMap_surjective (ProjGenLinGroup.mk (n := Fin 2) (R := AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (prodGL A)
  have d := Subgroup.index_map_dvd ((prodGL B).subgroupOf (prodGL A)) hs
  have e : ((prodGL B).subgroupOf (prodGL A)).map (ProjGenLinGroup.mk.subgroupMap (prodGL A)) =
      ((prodGL B).map ProjGenLinGroup.mk).subgroupOf ((prodGL A).map ProjGenLinGroup.mk) := by
    ext x
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.1, Subgroup.mem_subgroupOf.1 hg, rfl⟩
    · rintro ⟨g, hg, e⟩
      exact ⟨⟨g, prod_mono hle hg⟩, Subgroup.mem_subgroupOf.2 hg, Subtype.ext e⟩
  rw [e] at d
  exact d
theorem prodSubgroupPGL_subgroupOf_normal {A B : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (hle : ∀ w, B w ≤ A w)
    (hn : ∀ w, ((B w).subgroupOf (A w)).Normal) : ((prodSubgroupPGL B).subgroupOf (prodSubgroupPGL A)).Normal := by
  refine ⟨fun n hn' g => ?_⟩
  obtain ⟨k, hk, ek⟩ := Subgroup.mem_subgroupOf.1 hn'
  obtain ⟨x, hx, ex⟩ := g.2
  refine Subgroup.mem_subgroupOf.2 ⟨x * k * x⁻¹, mem_prod.2 fun w => ?_, ?_⟩
  · have hkw := mem_prod.1 hk w
    have := (hn w).conj_mem ⟨localComponentGL w k, hle w hkw⟩ (Subgroup.mem_subgroupOf.2 hkw) ⟨localComponentGL w x, mem_prod.1 hx w⟩
    simpa using Subgroup.mem_subgroupOf.1 this
  · simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [show ProjGenLinGroup.mk x = (g : PGa F) from ex, show ProjGenLinGroup.mk k = (n : PGa F) from ek]
theorem loc_fin {w : AdelicSymplecticBasics.Pl F} {A B : Subgroup (TameTaylorWilesSystems.Gv w 2)} (hO : IsOpen (B : Set (TameTaylorWilesSystems.Gv w 2))) (h : B ≤ A)
    (hA : A ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : B.relIndex A ≠ 0 := by
  have h1 : Finite (SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ⧸ B.subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) :=
    Subgroup.quotient_finite_of_isOpen _ (hO.preimage continuous_subtype_val)
  have h2 : B.relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [← Subgroup.relIndex_mul_relIndex B A _ h hA] at h2
  exact left_ne_zero_of_mul h2
theorem unit_of {R : Type} [CommRing R] {l r n : ℕ} (hl : l.Prime) (h : (l : R) ^ r = 0) (hn : ¬ l ∣ n) :
    IsUnit (n : R) := by
  have c : Nat.Coprime n (l ^ r) := (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hl).2 hn).symm)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have e' := congrArg (Int.cast : ℤ → R) e
  push_cast at e'
  rw [h, mul_zero, add_zero] at e'
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact e')
theorem iwahoriLevelOn_le_integralGL {F : CharactersWithLocalConditions.Fld} [NumberField F] (D : Finset (AdelicSymplecticBasics.Pl F)) (w : AdelicSymplecticBasics.Pl F) : DerivedPatching.IwahoriLevelOn D w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  refine le_trans ?_ (TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := w) (a := 2)).le
  by_cases h : w ∈ D
  · rw [iwahoriLevelOn_of_mem h]; exact TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _
  · rw [iwahoriLevelOn_of_notMem h]
theorem isLevel_prodSubgroupPGL {J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (h : IsLev J) : IsLevelPGL (prodSubgroupPGL J) :=
  ⟨Subgroup.map_mono (prod_mono fun w => (h.1 w).2), J, h, le_rfl⟩
theorem isLevel_prodSubgroupPGL_iwahoriLevelOn {F : CharactersWithLocalConditions.Fld} [NumberField F] {D : Finset (AdelicSymplecticBasics.Pl F)} {J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (h : IsLev J)
    (hle : ∀ w, J w ≤ DerivedPatching.IwahoriLevelOn D w) : IsLevelPGL (prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) :=
  ⟨Subgroup.map_mono (prod_mono (iwahoriLevelOn_le_integralGL D)), J, h, Subgroup.map_mono (prod_mono hle)⟩
theorem finiteIndex_prodSubgroupPGL {A B : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (hle : ∀ w, B w ≤ A w) (hS : {w | B w ≠ A w}.Finite)
    (h : ∀ w, (B w).relIndex (A w) ≠ 0) : ((prodSubgroupPGL B).subgroupOf (prodSubgroupPGL A)).FiniteIndex := by
  refine ⟨fun e => ?_⟩
  have d := index_prodSubgroupPGL_dvd_relIndex hle
  rw [e, zero_dvd_iff, ind_prod A B hle hS.toFinset (fun w hw => by simpa using hw), Finset.prod_eq_zero_iff] at d
  obtain ⟨w, _, hw⟩ := d
  exact h w hw
theorem not_dvd_index_prodSubgroupPGL {A B : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} {l : ℕ} (hl : l.Prime) (hle : ∀ w, B w ≤ A w)
    (hS : {w | B w ≠ A w}.Finite) (h : ∀ w, ¬ l ∣ (B w).relIndex (A w)) :
    ¬ l ∣ ((prodSubgroupPGL B).subgroupOf (prodSubgroupPGL A)).index := fun d => by
  have d' := d.trans (index_prodSubgroupPGL_dvd_relIndex hle)
  rw [ind_prod A B hle hS.toFinset (fun w hw => by simpa using hw)] at d'
  obtain ⟨w, _, hw⟩ := (Prime.dvd_finsetProd_iff hl.prime _).1 d'
  exact h w hw
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
section
open scoped Classical
open DerivedPatching.IwahoriCharacterSystem
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
variable {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H]
variable {L : Level S 𝒢} {j : H →* 𝒢} {J : Subgroup H} {ψ : H → S} {δ : H}
theorem ideal_hecke {x : MonoidAlgebra S 𝒢} (hx : x ∈ L.ideal) : x ∈ L.hecke := fun y _ => L.ideal.mul_mem_left y hx
theorem single_hecke (k : 𝒢) (hn : ∀ u : L.K, ∃ u' : L.K, (u : 𝒢) * k = k * u' ∧ (L.χ u' : S) = L.χ u) :
    MonoidAlgebra.single k (1 : S) ∈ L.hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact L.ideal.mul_mem_left _ hx
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨u', e, ec⟩ := hn u
    have := L.ideal.mul_mem_left (MonoidAlgebra.single k 1) (Ideal.subset_span ⟨u', rfl⟩)
    convert this using 1
    simp [sub_mul, mul_sub, MonoidAlgebra.single_mul_single, e, ec]
theorem mem_cap {y : J} : y ∈ TameTaylorWilesSystems.cap J J δ ↔ δ⁻¹ * y * δ ∈ J := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨z, hz, e⟩
    have e' : δ * z * δ⁻¹ = y := e
    rw [← e']; simpa [mul_assoc] using hz
  · intro h
    exact ⟨_, h, by show δ * (δ⁻¹ * y * δ) * δ⁻¹ = y; group⟩
theorem term_conj (d : H) (hc : Commute d δ) (hψ : ∀ x ∈ J, ψ (d * x * d⁻¹) = ψ x) (x y : J)
    (hy : (y : H) = d * x * d⁻¹) : MonoidAlgebra.single (j d) (1 : S) * doubleCosetTerm j J ψ δ x =
      doubleCosetTerm j J ψ δ y * MonoidAlgebra.single (j d) 1 := by
  have e1 : ((y⁻¹ : J) : H) = d * ((x⁻¹ : J) : H) * d⁻¹ := by
    simp [hy, mul_assoc]
  have e2 : j d * j (x * δ) = j (y * δ) * j d := by
    rw [← map_mul, ← map_mul, hy]
    congr 1
    have := hc.eq
    calc d * (x * δ) = d * x * δ := by group
      _ = d * x * (d⁻¹ * (d * δ)) := by group
      _ = d * x * (d⁻¹ * (δ * d)) := by rw [this]
      _ = _ := by group
  simp only [doubleCosetTerm, MonoidAlgebra.single_mul_single, one_mul, mul_one, e2, e1, hψ _ (x⁻¹).2]
theorem conj_comm (h : IsDoubleCosetAdmissible L j J ψ δ) (d : H) (hd : ∀ x, x ∈ J ↔ d * x * d⁻¹ ∈ J) (hc : Commute d δ)
    (hψ : ∀ x ∈ J, ψ (d * x * d⁻¹) = ψ x) (hs : MonoidAlgebra.single (j d) (1 : S) ∈ L.hecke) :
    MonoidAlgebra.single (j d) 1 * doubleCosetOperator j J ψ δ - doubleCosetOperator j J ψ δ * MonoidAlgebra.single (j d) 1 ∈ L.ideal := by
  have := h.fin
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  let c : J → J := fun x => ⟨d * x * d⁻¹, (hd x).1 x.2⟩
  let τ : J ⧸ TameTaylorWilesSystems.cap J J δ → J ⧸ TameTaylorWilesSystems.cap J J δ := fun q => ((c q.out : J) : J ⧸ TameTaylorWilesSystems.cap J J δ)
  have hinj : Function.Injective τ := by
    intro q q' e
    have h1 := mem_cap.1 (QuotientGroup.eq.1 e)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    refine QuotientGroup.eq.2 (mem_cap.2 ?_)
    have e2 : δ⁻¹ * (((c q.out)⁻¹ * c q'.out : J) : H) * δ =
        d * (δ⁻¹ * ((q.out⁻¹ * q'.out : J) : H) * δ) * d⁻¹ := by
      have hc' : δ⁻¹ * d = d * δ⁻¹ := (hc.inv_right).eq.symm
      have hc'' : d⁻¹ * δ = δ * d⁻¹ := (hc.inv_left).eq
      simp only [c, Subgroup.coe_mul, Subgroup.coe_inv]
      calc _ = δ⁻¹ * d * ((q.out : H)⁻¹ * q'.out) * (d⁻¹ * δ) := by group
        _ = _ := by rw [hc', hc'']; group
    rw [e2] at h1
    exact (hd _).2 h1
  have hb := Finite.injective_iff_bijective.1 hinj
  let σ := Equiv.ofBijective τ hb
  have e1 : MonoidAlgebra.single (j d) 1 * doubleCosetOperator j J ψ δ =
      ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j J ψ δ (c q.out) * MonoidAlgebra.single (j d) 1 := by
    rw [doubleCosetOperator_eq_sum₃, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => term_conj d hc hψ _ _ rfl
  have e2 : doubleCosetOperator j J ψ δ * MonoidAlgebra.single (j d) (1 : S) =
      ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j J ψ δ (σ q).out * MonoidAlgebra.single (j d) 1 := by
    rw [doubleCosetOperator_eq_sum₃, Finset.sum_mul]
    exact (Equiv.sum_comp σ fun q => doubleCosetTerm j J ψ δ q.out * MonoidAlgebra.single (j d) (1 : S)).symm
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine sum_mem fun q _ => ?_
  rw [← sub_mul]
  exact hs _ (doubleCosetTerm_sub_mem_ideal h (QuotientGroup.out_eq' (τ q)))
theorem doubleCosetOperator_sub_mem_ideal_of_same_cosets {K : Subgroup H} (hK : IsDoubleCosetAdmissible L j K ψ δ) (hJ : Finite (J ⧸ TameTaylorWilesSystems.cap J J δ)) (hle : J ≤ K)
    (hin : ∀ u ∈ J, δ⁻¹ * u * δ ∈ K → δ⁻¹ * u * δ ∈ J)
    (hsu : ∀ y ∈ K, ∃ x ∈ J, ∃ c ∈ K, y = x * c ∧ δ⁻¹ * c * δ ∈ K) :
    doubleCosetOperator j J ψ δ - doubleCosetOperator j K ψ δ ∈ L.ideal := by
  have := hK.fin
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  let := Fintype.ofFinite (K ⧸ TameTaylorWilesSystems.cap K K δ)
  let inc : J → K := fun x => ⟨x.1, hle x.2⟩
  let φ : J ⧸ TameTaylorWilesSystems.cap J J δ → K ⧸ TameTaylorWilesSystems.cap K K δ := fun q => ((inc q.out : K) : K ⧸ TameTaylorWilesSystems.cap K K δ)
  have hinj : Function.Injective φ := by
    intro q q' e
    have h1 := mem_cap.1 (QuotientGroup.eq.1 e)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 (mem_cap.2 (hin _ (q.out⁻¹ * q'.out).2 h1))
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨x, hx, c, hc, e, hc'⟩ := hsu r.out.1 r.out.2
    let q : J ⧸ TameTaylorWilesSystems.cap J J δ := ((⟨x, hx⟩ : J) : J ⧸ TameTaylorWilesSystems.cap J J δ)
    refine ⟨q, ?_⟩
    have h1 : (inc q.out : K ⧸ TameTaylorWilesSystems.cap K K δ) = ((⟨x, hle hx⟩ : K) : K ⧸ TameTaylorWilesSystems.cap K K δ) := by
      have h2 := mem_cap.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' q))
      refine QuotientGroup.eq.2 (mem_cap.2 (hle h2))
    have h3 : ((⟨x, hle hx⟩ : K) : K ⧸ TameTaylorWilesSystems.cap K K δ) = ((r.out : K) : K ⧸ TameTaylorWilesSystems.cap K K δ) := by
      refine QuotientGroup.eq.2 (mem_cap.2 ?_)
      have e3 : (((⟨x, hle hx⟩ : K)⁻¹ * r.out : K) : H) = c := by
        simp [e]
      rw [e3]; exact hc'
    show (inc q.out : K ⧸ TameTaylorWilesSystems.cap K K δ) = r
    rw [h1, h3, QuotientGroup.out_eq']
  let σ := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have e2 : doubleCosetOperator j K ψ δ = ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j K ψ δ (σ q).out := by
    rw [doubleCosetOperator_eq_sum₃]
    exact (Equiv.sum_comp σ fun q => doubleCosetTerm j K ψ δ q.out).symm
  rw [e2, doubleCosetOperator_eq_sum₃, ← Finset.sum_sub_distrib]
  refine sum_mem fun q _ => ?_
  exact doubleCosetTerm_sub_mem_ideal hK (x' := inc q.out) (QuotientGroup.out_eq' (φ q))
theorem poly_comm {I : Type} (o : I → MonoidAlgebra S 𝒢) (hm : ∀ i, o i ∈ L.hecke) (s : MonoidAlgebra S 𝒢)
    (h : ∀ i, o i * s - s * o i ∈ L.ideal) (t : MvPolynomial I S) :
    polyOp o t * s - s * polyOp o t ∈ L.ideal := by
  let C : Subalgebra S (MonoidAlgebra S 𝒢) :=
    { carrier := {x | x ∈ L.hecke ∧ x * s - s * x ∈ L.ideal}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        have e : a * b * s - s * (a * b) = a * (b * s - s * b) + (a * s - s * a) * b := by noncomm_ring
        rw [e]; exact add_mem (L.ideal.mul_mem_left _ hb.2) (hb.1 _ ha.2)⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        have e : (a + b) * s - s * (a + b) = (a * s - s * a) + (b * s - s * b) := by noncomm_ring
        rw [e]; exact add_mem ha.2 hb.2⟩
      algebraMap_mem' := fun r => ⟨L.hecke.algebraMap_mem r, by rw [Algebra.commutes, sub_self]; exact zero_mem _⟩ }
  have ho : ∀ i, o i ∈ C := fun i => ⟨hm i, h i⟩
  have : polyOp o t ∈ C := by
    refine sum_mem fun e _ => C.smul_mem (Subalgebra.list_prod_mem _ fun x hx => ?_) _
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact pow_mem (ho i) _
  exact this.2
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
open DerivedPatching.IwahoriCharacterSystem DerivedPatching.PGLTwoSmallLevel
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S}
theorem mem_integralGL_two_iff {w : AdelicSymplecticBasics.Pl F} (x : TameTaylorWilesSystems.Gv w 2) : x ∈ TameTaylorWilesSystems.Kx w 2 ↔
    ∀ i j, Valued.v (x.val i j) ≤ 1 ∧ Valued.v (x⁻¹.val i j) ≤ 1 := by
  rw [((TameTaylorWilesSystems.finIdx F w 2 (fun _ => 0) (fun _ => 0) 1).2.1 x)]
  simp
theorem int_det {w : AdelicSymplecticBasics.Pl F} (M : Matrix (Fin 2) (Fin 2) (TameTaylorWilesSystems.Fv w)) (h : ∀ i j, Valued.v (M i j) ≤ 1) :
    Valued.v M.det ≤ 1 := by
  rw [Matrix.det_fin_two]
  refine (Valuation.map_sub_le _ ?_ ?_)
  · rw [map_mul]; exact mul_le_one' (h _ _) (h _ _)
  · rw [map_mul]; exact mul_le_one' (h _ _) (h _ _)
theorem v_det {w : AdelicSymplecticBasics.Pl F} {g : TameTaylorWilesSystems.Gv w 2} (hg : g ∈ TameTaylorWilesSystems.Kx w 2) : Valued.v g.val.det = 1 := by
  have h := (mem_integralGL_two_iff g).1 hg
  have h1 := int_det g.val fun i j => (h i j).1
  have h2 := int_det (g⁻¹).val fun i j => (h i j).2
  have e : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have e' : Valued.v g.val.det * Valued.v (g⁻¹).val.det = 1 := by rw [← map_mul, e, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = Valued.v g.val.det * Valued.v (g⁻¹).val.det := e'.symm
    _ ≤ Valued.v g.val.det * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _
theorem diagonalPower_commute {w : AdelicSymplecticBasics.Pl F} (p q : (TameTaylorWilesSystems.Fv w)ˣ) (n m : Fin 2 → ℤ) : Commute (TameTaylorWilesSystems.uniformiserDiagonal₂ p n) (TameTaylorWilesSystems.uniformiserDiagonal₂ q m) :=
  Units.ext (by
    show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _)
theorem diagonal_unit_mem_integralGL₂ {w : AdelicSymplecticBasics.Pl F} (u : (TameTaylorWilesSystems.Fv w)ˣ) (hu : Valued.v (u : TameTaylorWilesSystems.Fv w) = 1) (n : Fin 2 → ℤ) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ u n ∈ TameTaylorWilesSystems.Kx w 2 := by
  have hv : ∀ m : ℤ, Valued.v ((u ^ m : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) = 1 := fun m => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hu, one_zpow]
  refine (mem_integralGL_two_iff _).2 fun i j => ⟨?_, ?_⟩
  · show Valued.v (Matrix.diagonal _ i j) ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact (hv _).le
    · simp
  · show Valued.v (Matrix.diagonal _ i j) ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact (hv _).le
    · simp
theorem det_dec {w : AdelicSymplecticBasics.Pl F} {U : Subgroup (TameTaylorWilesSystems.Gv w 2)} (hU : IsDet1 w U) {g : TameTaylorWilesSystems.Gv w 2} (hg : g ∈ TameTaylorWilesSystems.Kx w 2) :
    ∃ x ∈ U, ∃ d ∈ TameTaylorWilesSystems.Kx w 2, g = x * d ∧ ∀ p : (TameTaylorWilesSystems.Fv w)ˣ, Commute d (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 2 1)) := by
  let u : (TameTaylorWilesSystems.Fv w)ˣ := Matrix.GeneralLinearGroup.det g
  have hu : Valued.v (u : TameTaylorWilesSystems.Fv w) = 1 := v_det hg
  let d : TameTaylorWilesSystems.Gv w 2 := TameTaylorWilesSystems.diagonalPowerOnSet u (TameTaylorWilesSystems.firstS 2 1)
  have hd : d ∈ TameTaylorWilesSystems.Kx w 2 := diagonal_unit_mem_integralGL₂ u hu _
  have hdet : d.val.det = u := by
    show (Matrix.diagonal _).det = _
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [TameTaylorWilesSystems.firstS]
  refine ⟨g * d⁻¹, (hU _).2 ⟨mul_mem hg (inv_mem hd), ?_⟩, d, hd, by simp, fun p => diagonalPower_commute _ _ _ _⟩
  have e : (g * d⁻¹).val.det = 1 := by
    have h1 : d.val.det * (d⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
    have h2 : (u : TameTaylorWilesSystems.Fv w) = g.val.det := rfl
    rw [Units.val_mul, Matrix.det_mul, ← h2, ← hdet, h1]
  rw [e, sub_self, map_zero]
  exact zero_lt_one
theorem det_norm {w : AdelicSymplecticBasics.Pl F} {U : Subgroup (TameTaylorWilesSystems.Gv w 2)} (hU : IsDet1 w U) {d : TameTaylorWilesSystems.Gv w 2} (hd : d ∈ TameTaylorWilesSystems.Kx w 2)
    (y : TameTaylorWilesSystems.Gv w 2) : y ∈ U ↔ d * y * d⁻¹ ∈ U := by
  have e : (d * y * d⁻¹).val.det = y.val.det := by
    have := det_conj d⁻¹ y
    rwa [inv_inv] at this
  rw [hU, hU, e]
  refine and_congr_left fun _ => ⟨fun h => mul_mem (mul_mem hd h) (inv_mem hd), fun h => ?_⟩
  have := mul_mem (mul_mem (inv_mem hd) h) hd
  simpa [mul_assoc] using this
def opJ (D : Finset (AdelicSymplecticBasics.Pl F)) (c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) (ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ)
    (J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (w : AdelicSymplecticBasics.Pl F) : MonoidAlgebra S (PGa F) :=
  doubleCosetOperator (localToAdelicPGL w) (J w) (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1))
theorem op_level {J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {w : AdelicSymplecticBasics.Pl F}
    {L : Level S (PGa F)} {K : Subgroup (TameTaylorWilesSystems.Gv w 2)} (hK : K = DerivedPatching.IwahoriLevelOn D w)
    (hO : IsDoubleCosetAdmissible L (localToAdelicPGL w) K (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)))
    (hdec : ∀ u : L.K, ∃ g : K, ∃ u' : L.K, (u : PGa F) = localToAdelicPGL w g * u' ∧ ∀ y, Commute (u' : PGa F) (localToAdelicPGL w y))
    (hA : J w = DerivedPatching.IwahoriLevelOn D w ∨ (w ∉ D ∧ IsDet1 w (J w))) (hle : J w ≤ DerivedPatching.IwahoriLevelOn D w)
    (hf : Finite (J w ⧸ TameTaylorWilesSystems.cap (J w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)))) :
    opJ D c ϖ J w - doubleCosetOperator (localToAdelicPGL w) K (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ L.ideal ∧
      opJ D c ϖ J w ∈ L.hecke := by
  subst hK
  have h1 : opJ D c ϖ J w - doubleCosetOperator (localToAdelicPGL w) (DerivedPatching.IwahoriLevelOn D w) (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ L.ideal := by
    rcases hA with e | ⟨hn, hU⟩
    · unfold opJ; rw [e, sub_self]; exact zero_mem _
    · refine doubleCosetOperator_sub_mem_ideal_of_same_cosets hO hf hle (fun u hu hk => ?_) fun y hy => ?_
      · rw [iwahoriLevelOn_of_notMem hn] at hk
        exact (hU _).2 ⟨hk, by rw [det_conj]; exact ((hU _).1 hu).2⟩
      · rw [iwahoriLevelOn_of_notMem hn] at hy
        obtain ⟨x, hx, d, hd, e, hc⟩ := det_dec hU hy
        refine ⟨x, hx, d, by rw [iwahoriLevelOn_of_notMem hn]; exact hd, e, ?_⟩
        have : (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1))⁻¹ * d * TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1) = d := by
          rw [mul_assoc, (hc _).eq]; simp
        rw [this, iwahoriLevelOn_of_notMem hn]; exact hd
  refine ⟨h1, ?_⟩
  have := add_mem (ideal_hecke h1) (doubleCosetOperator_mem_hecke hO hdec)
  simpa using this
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
open DerivedPatching.IwahoriCharacterSystem DerivedPatching.PGLTwoSmallLevel
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {J J₁ : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)}
theorem single_mem_hecke_of_normalizes (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (hle : prodSubgroupPGL J ≤ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) {k : PGa F}
    (hk : k ∈ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) (hn : ∀ u ∈ prodSubgroupPGL J, k⁻¹ * u * k ∈ prodSubgroupPGL J) :
    MonoidAlgebra.single k (1 : S) ∈ (lvJ hc hle).hecke := by
  have e : ∀ (u : PGa F) (hu : u ∈ prodSubgroupPGL J) (hu2 : k⁻¹ * u * k ∈ prodSubgroupPGL J), Subgroup.inclusion hle ⟨k⁻¹ * u * k, hu2⟩ =
      (⟨k, hk⟩ : prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D))⁻¹ * Subgroup.inclusion hle ⟨u, hu⟩ * ⟨k, hk⟩ := fun _ _ _ => Subtype.ext rfl
  have h : ∀ a b : Sˣ, a⁻¹ * b * a = b := fun a b => by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  refine single_hecke k fun u => ⟨⟨k⁻¹ * u * k, hn _ u.2⟩, by show _ = k * (k⁻¹ * u * k); group, ?_⟩
  exact congrArg Units.val ((congrArg (lvChi hc) (e _ u.2 _)).trans (by rw [map_mul, map_mul, map_inv, h]; rfl))
theorem op_comm (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {I : Set (AdelicSymplecticBasics.Pl F)}
    (hS : Small D I J) (hle : prodSubgroupPGL J ≤ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) (hJJ : ∀ w, J w ≤ J₁ w)
    (hn : ∀ w, ((J w).subgroupOf (J₁ w)).Normal) (hJ₁ : ∀ w, J₁ w ≤ DerivedPatching.IwahoriLevelOn D w) (hI : ∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn D w)
    {w : AdelicSymplecticBasics.Pl F} (hw : w ∈ I) {k : PGa F} (hk : k ∈ prodSubgroupPGL J₁) :
    opJ D c ϖ J w * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * opJ D c ϖ J w ∈ (lvJ hc hle).ideal := by
  have hO : IsDoubleCosetAdmissible (lvJ hc hle) (localToAdelicPGL w) (J w) (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) :=
    isDoubleCosetAdmissible_smallLevel hc hle hS.2.1 w (ϖ w) (fin_J hc hS hw (ϖ w))
  have hsub : prodSubgroupPGL J₁ ≤ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D) := Subgroup.map_mono (prod_mono hJ₁)
  have hN := prodSubgroupPGL_subgroupOf_normal hJJ hn
  have hs : ∀ {k : PGa F}, k ∈ prodSubgroupPGL J₁ → MonoidAlgebra.single k (1 : S) ∈ (lvJ hc hle).hecke := fun {k} hk =>
    single_mem_hecke_of_normalizes hc hle (hsub hk) fun u hu => by
      have hu' : u ∈ prodSubgroupPGL J₁ := Subgroup.map_mono (prod_mono hJJ) hu
      have := hN.conj_mem ⟨u, hu'⟩ (Subgroup.mem_subgroupOf.2 hu) (⟨k, hk⟩ : prodSubgroupPGL J₁)⁻¹
      simpa using Subgroup.mem_subgroupOf.1 this
  obtain ⟨g, hg, rfl⟩ := hk
  have hgw := mem_prod.1 hg w
  have hdec : ∃ x ∈ J w, ∃ d ∈ J₁ w, localComponentGL w g = x * d ∧
      MonoidAlgebra.single (localToAdelicPGL w d) (1 : S) * opJ D c ϖ J w -
        opJ D c ϖ J w * MonoidAlgebra.single (localToAdelicPGL w d) 1 ∈ (lvJ hc hle).ideal := by
    rcases hS.2.2.2 w hw with e | ⟨hnD, hU⟩
    · have e1 : J₁ w = J w := le_antisymm (by rw [e]; exact hJ₁ w) (hJJ w)
      refine ⟨_, e1 ▸ hgw, 1, one_mem _, by simp, ?_⟩
      have e2 : MonoidAlgebra.single (localToAdelicPGL w 1) (1 : S) = 1 := by rw [map_one]; rfl
      rw [e2, one_mul, mul_one, sub_self]; exact zero_mem _
    · have eK : J₁ w = TameTaylorWilesSystems.Kx w 2 := (hI w hw).trans (iwahoriLevelOn_of_notMem hnD)
      obtain ⟨x, hx, d, hd, e, hcm⟩ := det_dec hU (eK ▸ hgw)
      refine ⟨x, hx, d, eK ▸ hd, e, ?_⟩
      refine conj_comm hO d (det_norm hU hd) (hcm _) (fun y _ => ?_) (hs ⟨localToAdelicGL w d, loc_mem (eK ▸ hd), rfl⟩)
      have e2 : heckeOperatorChar D c w = 1 := if_neg hnD
      rw [e2]; rfl
  obtain ⟨x, hx, d, hd, e, hB⟩ := hdec
  have hg' : (localToAdelicGL w (localComponentGL w g))⁻¹ * g ∈ prodGL J₁ := mul_mem (inv_mem (loc_mem hgw)) hg
  have hkk : ProjGenLinGroup.mk g =
      localToAdelicPGL w x * localToAdelicPGL w d * ProjGenLinGroup.mk ((localToAdelicGL w (localComponentGL w g))⁻¹ * g) := by
    show ProjGenLinGroup.mk g = ProjGenLinGroup.mk (localToAdelicGL w x) * ProjGenLinGroup.mk (localToAdelicGL w d) * ProjGenLinGroup.mk _
    rw [← map_mul, ← map_mul, ← map_mul (localToAdelicGL w), ← e, mul_inv_cancel_left]
  have hC : ∀ y, Commute (ProjGenLinGroup.mk ((localToAdelicGL w (localComponentGL w g))⁻¹ * g)) (localToAdelicPGL w y) := fun y => by
    refine Commute.map (comm_of fun u => ?_) ProjGenLinGroup.mk
    by_cases eu : u = w
    · subst eu
      rw [map_mul, map_inv, cmp_loc, inv_mul_cancel]; exact Commute.one_left _
    · rw [cmp_loc_ne eu]; exact Commute.one_right _
  have hCE := single_commute_doubleCosetOperator hO _ hC
  have hA := single_mul_doubleCosetOperator_sub_mem_ideal hO ⟨x, hx⟩
  have hA2 : MonoidAlgebra.single (localToAdelicPGL w x) (1 : S) - algebraMap S _ (heckeOperatorChar D c w x) ∈ (lvJ hc hle).ideal := by
    have := hO.lvChi x hx
    rw [← this]
    exact Ideal.subset_span ⟨⟨_, hO.mem x hx⟩, rfl⟩
  have hBh := hs (k := localToAdelicPGL w d) ⟨localToAdelicGL w d, loc_mem hd, rfl⟩
  have hCh := hs (k := ProjGenLinGroup.mk ((localToAdelicGL w (localComponentGL w g))⁻¹ * g)) ⟨_, hg', rfl⟩
  have hsplit : MonoidAlgebra.single (ProjGenLinGroup.mk g) (1 : S) = MonoidAlgebra.single (localToAdelicPGL w x) 1 *
      MonoidAlgebra.single (localToAdelicPGL w d) 1 * MonoidAlgebra.single (ProjGenLinGroup.mk ((localToAdelicGL w (localComponentGL w g))⁻¹ * g)) 1 := by
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, ← hkk]; simp
  rw [hsplit]
  change MonoidAlgebra.single _ 1 * doubleCosetOperator _ _ _ _ - _ ∈ _ at hA
  change _ ∈ _ at hB
  have hEE : opJ D c ϖ J w = doubleCosetOperator (localToAdelicPGL w) (J w) (heckeOperatorChar D c w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) := rfl
  rw [← hEE] at hCE hA
  generalize opJ D c ϖ J w = E at *
  generalize MonoidAlgebra.single (localToAdelicPGL w x) (1 : S) = A at *
  generalize MonoidAlgebra.single (localToAdelicPGL w d) (1 : S) = B at *
  generalize MonoidAlgebra.single (ProjGenLinGroup.mk ((localToAdelicGL w (localComponentGL w g))⁻¹ * g)) (1 : S) = C at *
  have h1 : E * A - A * E ∈ (lvJ hc hle).ideal := by
    have e1 : E * A - A * E = E * (A - algebraMap S _ (heckeOperatorChar D c w x)) - (A * E - heckeOperatorChar D c w x • E) := by
      rw [Algebra.smul_def, Algebra.commutes]; noncomm_ring
    rw [e1]
    exact sub_mem ((lvJ hc hle).ideal.mul_mem_left _ hA2) hA
  have key : E * (A * B * C) - A * B * C * E = (E * A - A * E) * (B * C) - A * ((B * E - E * B) * C) := by
    have : A * B * C * E = A * B * E * C := by rw [mul_assoc (A * B), hCE, ← mul_assoc]
    rw [this]; noncomm_ring
  rw [key]
  exact sub_mem (mul_mem hBh hCh _ h1) ((lvJ hc hle).ideal.mul_mem_left _ (hCh _ hB))
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
open DerivedPatching.IwahoriCharacterSystem DerivedPatching.PGLTwoSmallLevel MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
theorem semi_inj (hSM : SemiMap) {T T' Γ : Type} [CommRing T] [CommRing T'] [Group Γ] (M' : Rep T' Γ) (M : Rep T Γ)
    (b : M'.V →+ M.V) (b' : M.V →+ M'.V) (n : ℕ) (hb : ∀ γ x, b (M'.ρ γ x) = M.ρ γ (b x))
    (hb' : ∀ γ x, b' (M.ρ γ x) = M'.ρ γ (b' x)) (hbb : ∀ x, b' (b x) = x) :
    ∃ β : groupCohomology M' n →+ groupCohomology M n, Function.Injective β ∧
      ∀ (t : T) (t' : T'), (∀ x, b (t' • x) = t • b x) → ∀ x, β (t' • x) = t • β x := by
  obtain ⟨β, hI, hT, -⟩ := hSM T T' Γ Γ (MonoidHom.id Γ) M' M b n hb
  obtain ⟨β', hI', -, -⟩ := hSM T' T Γ Γ (MonoidHom.id Γ) M M' b' n hb'
  refine ⟨β, Function.LeftInverse.injective (g := β') fun x => ?_, hT⟩
  refine groupCohomology_induction_on (C := fun x => β' (β x) = x) x fun z => ?_
  obtain ⟨z', e1, e2⟩ := hI z
  obtain ⟨z'', e3, e4⟩ := hI' z'
  rw [e2, e4]
  congr 1
  have hi : Function.Injective (groupCohomology.iCocycles M' n) := (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hi (funext fun γ => ?_)
  rw [e3 γ]
  have := e1 γ
  simp only [MonoidHom.id_apply] at this
  simp only [MonoidHom.id_apply]
  erw [this]
  exact hbb _
variable {F : Type} [Field F] [NumberField F] {S S' : Type} [CommRing S] [CommRing S'] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S}
theorem psi_map (ρ : S →+* S') (w : AdelicSymplecticBasics.Pl F) (c : TameTaylorWilesSystems.Fv w → S) (g : TameTaylorWilesSystems.Gv w 2) :
    ρ (DerivedPatching.psi w c g) = DerivedPatching.psi w (fun y => ρ (c y)) g := by
  rw [psi_eq, psi_eq, map_mul]
theorem tame_map (ρ : S →+* S') {w : AdelicSymplecticBasics.Pl F} {c : TameTaylorWilesSystems.Fv w → S} (h : TameTaylorWilesSystems.IsTameChar w c) :
    TameTaylorWilesSystems.IsTameChar w fun y => ρ (c y) :=
  ⟨by simp [h.1], fun x y hx hy => by simp [h.2.1 x y hx hy], fun x hx => by simp [h.2.2 x hx]⟩
theorem heckeOperatorChar_map (ρ : S →+* S') (w : AdelicSymplecticBasics.Pl F) (g : TameTaylorWilesSystems.Gv w 2) :
    ρ (heckeOperatorChar D c w g) = heckeOperatorChar D (fun w y => ρ (c w y)) w g := by
  by_cases h : w ∈ D
  · have e1 : heckeOperatorChar D c w = DerivedPatching.psi w (c w) := if_pos h
    have e2 : heckeOperatorChar D (fun w y => ρ (c w y)) w = DerivedPatching.psi w (fun y => ρ (c w y)) := if_pos h
    rw [e1, e2, psi_map]
  · have e1 : heckeOperatorChar D c w = 1 := if_neg h
    have e2 : heckeOperatorChar D (fun w y => ρ (c w y)) w = 1 := if_neg h
    rw [e1, e2]; simp
theorem chi_map (ρ : S →+* S') (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (hc' : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w fun y => ρ (c w y))
    (k : prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) : (lvChi hc' k : S') = ρ (lvChi hc k : S) := by
  obtain ⟨x, hx⟩ := k
  obtain ⟨g, hg, e⟩ := id hx
  subst e
  rw [chi_apply hc' g hg hx, chi_apply hc g hg hx, map_prod]
  exact Finset.prod_congr rfl fun w _ => (psi_map ρ w _ _).symm
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
open DerivedPatching.IwahoriCharacterSystem DerivedPatching.PGLTwoSmallLevel MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
variable {F : Type} [Field F] [NumberField F] {S Λ Λ' : Type} [CommRing S] [CommRing Λ] [CommRing Λ'] [Algebra S Λ]
  [Algebra Λ Λ'] {D : Finset (AdelicSymplecticBasics.Pl F)} {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S}
abbrev rr (S Λ Λ' : Type) [CommRing S] [CommRing Λ] [CommRing Λ'] [Algebra S Λ] [Algebra Λ Λ'] : S →+* Λ' :=
  (algebraMap Λ Λ').comp (algebraMap S Λ)
variable {hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)} {hc' : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w fun y => rr S Λ Λ' (c w y)}
  {I T T' : Type} [CommRing T] [CommRing T'] [Algebra S T] [Algebra Λ' T']
def bUp (a : (iwahoriLevel hc).Act T) (a' : (iwahoriLevel hc').Act T') : Fn a Λ →+ Fn a' Λ' where
  toFun f := ⟨fun g => algebraMap Λ Λ' (f.val g), fun ⟨k, hk⟩ g => by
    have hk' : k ∈ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D) := hk
    have e' : f.val (g * k) = (lvChi hc ⟨k, hk'⟩ : S) • f.val g := f.2 ⟨k, hk'⟩ g
    show algebraMap Λ Λ' (f.val (g * k)) = (lvChi hc' ⟨k, hk'⟩ : Λ') • algebraMap Λ Λ' (f.val g)
    rw [e', chi_map (rr S Λ Λ') hc hc', Algebra.smul_def, map_mul, smul_eq_mul]; rfl⟩
  map_zero' := Fn.ext fun g => map_zero (algebraMap Λ Λ')
  map_add' f f' := Fn.ext fun g => map_add (algebraMap Λ Λ') _ _
def postcompCoefficientMap (p : Λ' →ₗ[Λ] Λ) (a : (iwahoriLevel hc).Act T) (a' : (iwahoriLevel hc').Act T') : Fn a' Λ' →+ Fn a Λ where
  toFun f := ⟨fun g => p (f.val g), fun ⟨k, hk⟩ g => by
    have hk' : k ∈ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D) := hk
    have e' : f.val (g * k) = (lvChi hc' ⟨k, hk'⟩ : Λ') • f.val g := f.2 ⟨k, hk'⟩ g
    show p (f.val (g * k)) = (lvChi hc ⟨k, hk'⟩ : S) • p (f.val g)
    rw [e', chi_map (rr S Λ Λ') hc hc', smul_eq_mul]
    have e2 : rr S Λ Λ' (lvChi hc ⟨k, hk'⟩ : S) * f.val g = (algebraMap S Λ (lvChi hc ⟨k, hk'⟩ : S)) • f.val g := by
      rw [Algebra.smul_def]; rfl
    rw [e2, map_smul, smul_eq_mul, ← Algebra.smul_def]⟩
  map_zero' := Fn.ext fun g => map_zero p
  map_add' f f' := Fn.ext fun g => map_add p _ _
theorem tr_map {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (U : Subgroup H) (ψ : H → S) (ψ' : H → Λ') (δ : H)
    (hψ : ∀ y, ψ' y = rr S Λ Λ' (ψ y)) (hf : Finite (U ⧸ TameTaylorWilesSystems.cap U U δ)) (f : 𝒢 → Λ) (g : 𝒢) :
    algebraMap Λ Λ' (transl Λ (doubleCosetOperator j U ψ δ) f g) = transl Λ' (doubleCosetOperator j U ψ' δ) (fun y => algebraMap Λ Λ' (f y)) g := by
  let := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U U δ)
  rw [doubleCosetOperator_eq_sum₃, doubleCosetOperator_eq_sum₃, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [doubleCosetTerm, doubleCosetTerm, transl_single, transl_single, hψ, Algebra.smul_def, map_mul, smul_eq_mul]
  rfl
theorem up_smul {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} (a : (iwahoriLevel hc).Act (MvPolynomial I S))
    (a' : (iwahoriLevel hc').Act (MvPolynomial I Λ'))
    (hop : ∀ w : I, a.op (X w) - doubleCosetOperator (localToAdelicPGL w.1) (DerivedPatching.IwahoriLevelOn D w.1) (heckeOperatorChar D c w.1) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ (iwahoriLevel hc).ideal)
    (hop' : ∀ w : I, a'.op (X w) - doubleCosetOperator (localToAdelicPGL w.1) (DerivedPatching.IwahoriLevelOn D w.1) (heckeOperatorChar D (fun w y => rr S Λ Λ' (c w y)) w.1)
      (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ (iwahoriLevel hc').ideal) (t : MvPolynomial I S) (f : Fn a Λ) :
    bUp a a' (t • f) = MvPolynomial.map (rr S Λ Λ') t • bUp a a' f := by
  induction t using MvPolynomial.induction_on generalizing f with
  | C s =>
    rw [map_C]
    have e1 : (C s : MvPolynomial I S) • f = s • f := algebraMap_smul (MvPolynomial I S) s f
    have e2 : ∀ y : Fn a' Λ', (C (rr S Λ Λ' s) : MvPolynomial I Λ') • y = rr S Λ Λ' s • y :=
      fun y => algebraMap_smul (MvPolynomial I Λ') _ y
    rw [e1, e2]
    refine Fn.ext fun g => ?_
    show algebraMap Λ Λ' (s • f.val g) = rr S Λ Λ' s • algebraMap Λ Λ' (f.val g)
    rw [Algebra.smul_def, map_mul, smul_eq_mul]; rfl
  | add p q hp hq => rw [add_smul, map_add, map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    have hX : bUp a a' ((X i : MvPolynomial I S) • f) = (X i : MvPolynomial I Λ') • bUp a a' f := by
      refine Fn.ext fun g => ?_
      show algebraMap Λ Λ' (((X i : MvPolynomial I S) • f).val g) = ((X i : MvPolynomial I Λ') • bUp a a' f).val g
      have h1 : transl Λ (a.op (X i)) f.val = transl Λ _ f.val := Level.Act.congr Λ (hop i) f.2
      have h2 : transl Λ' (a'.op (X i)) (bUp a a' f).val = transl Λ' _ (bUp a a' f).val :=
        Level.Act.congr Λ' (hop' i) (bUp a a' f).2
      rw [Fn.smul_val, Fn.smul_val, h1, h2]
      exact tr_map _ _ _ _ _ (fun y => (heckeOperatorChar_map (rr S Λ Λ') i.1 y).symm) (isDoubleCosetAdmissible_iwahoriLevel hc i.1 (ϖ i)).fin _ _
    rw [mul_smul, hp, hX, map_mul, map_X, mul_smul]
theorem compare (hSM : SemiMap) {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {Γ : Type} [Group Γ]
    (ι : Γ →* PGa F) (a : (iwahoriLevel hc).Act (MvPolynomial I S)) (a' : (iwahoriLevel hc').Act (MvPolynomial I Λ'))
    (hop : ∀ w : I, a.op (X w) - doubleCosetOperator (localToAdelicPGL w.1) (DerivedPatching.IwahoriLevelOn D w.1) (heckeOperatorChar D c w.1) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ (iwahoriLevel hc).ideal)
    (hop' : ∀ w : I, a'.op (X w) - doubleCosetOperator (localToAdelicPGL w.1) (DerivedPatching.IwahoriLevelOn D w.1) (heckeOperatorChar D (fun w y => rr S Λ Λ' (c w y)) w.1)
      (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ (iwahoriLevel hc').ideal) (p : Λ' →ₗ[Λ] Λ) (hp : ∀ x, p (algebraMap Λ Λ' x) = x) (n : ℕ) :
    ∃ β : coh a Λ ι n →+ coh a' Λ' ι n, Function.Injective β ∧
      ∀ (t : MvPolynomial I S) x, β (t • x) = MvPolynomial.map (rr S Λ Λ') t • β x := by
  obtain ⟨β, hi, ht⟩ := semi_inj hSM (coef a Λ ι) (coef a' Λ' ι) (bUp a a') (postcompCoefficientMap p a a') n
    (fun γ x => Fn.ext (a := a') (N := Λ') fun g => rfl) (fun γ x => Fn.ext (a := a) (N := Λ) fun g => rfl)
    (fun x => Fn.ext (a := a) (N := Λ) fun g => hp _)
  exact ⟨β, hi, fun t x => ht _ t (up_smul a a' hop hop' t) x⟩
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open Matrix (ProjGenLinGroup)
open DerivedPatching.IwahoriCharacterSystem DerivedPatching.PGLTwoSmallLevel MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
section eqs
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
  {J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)}
theorem system_level_eq_iwahoriLevel (Z : DerivedPatching.PGL2IwahoriSystem S D c I ϖ) (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) : Z.L = iwahoriLevel hc := by
  obtain ⟨⟨K, χ⟩, hK, hχ, -, -⟩ := Z
  change K = _ at hK
  subst hK
  have e : χ = lvChi hc := MonoidHom.ext fun k => Units.ext (by
    obtain ⟨x, hx⟩ := k
    obtain ⟨g, hg, e⟩ := id hx
    subst e
    exact (hχ g hg hx).trans (chi_apply hc g hg hx).symm)
  subst e
  rfl
theorem smallSystem_level_eq (Z : SiegelHeckeSystem S D c I ϖ J) (hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) (hJ : ∀ w, J w ≤ DerivedPatching.IwahoriLevelOn D w)
    (hle : prodSubgroupPGL J ≤ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) : Z.L = lvJ hc hle := by
  obtain ⟨⟨K, χ⟩, hK, hχ, -, -⟩ := Z
  change K = _ at hK
  subst hK
  have e : χ = (lvChi hc).comp (Subgroup.inclusion hle) := MonoidHom.ext fun k => Units.ext (by
    obtain ⟨x, hx⟩ := k
    obtain ⟨g, hg, e⟩ := id hx
    subst e
    have h1 := hχ g hg
    rw [Level.chi, dif_pos hx] at h1
    exact h1.trans (chi_apply hc g (prod_mono hJ hg) (hle hx)).symm)
  subst e
  rfl
end eqs
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {D : Finset (AdelicSymplecticBasics.Pl F)} {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {I : Set (AdelicSymplecticBasics.Pl F)}
  {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {J J₁ : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)}
theorem chain (hAct : ActMk) (hLD : LevDesc) (hLI : LevInj) {R : Type} [CommRing R] {l r : ℕ}
    {c' : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → R} (hc' : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c' w)) (hl : l.Prime) (hr : (l : R) ^ r = 0)
    (hle : prodSubgroupPGL J ≤ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) (hle₁ : prodSubgroupPGL J₁ ≤ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) (hS : Small D I J) (hS₁ : Small D I J₁)
    (hI₁ : ∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn D w)
    (hJJ : ∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn D w))
    {Γ : Type} [Group Γ] (ι : Γ →* PGa F) :
    ∃ (aJ : (lvJ hc' hle).Act (MvPolynomial I R)) (aw : (iwahoriLevel hc').Act (MvPolynomial I R)),
      (∀ w : I, aJ.op (X w) = opJ D c' ϖ J w) ∧
      (∀ w : I, aw.op (X w) - doubleCosetOperator (localToAdelicPGL w.1) (DerivedPatching.IwahoriLevelOn D w.1) (heckeOperatorChar D c' w.1) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ (iwahoriLevel hc').ideal) ∧
      ∀ (A : Ideal (MvPolynomial I R)) (j : ℕ), (∀ i ≤ j, ∀ t ∈ A, ∀ x : coh aJ R ι i, t • x = 0) →
        ∀ t ∈ A ^ (j + 1), ∀ x : coh aw R ι j, t • x = 0 := by
  have hJ₁ := hS₁.2.1
  let o : I → MonoidAlgebra R (PGa F) := fun w => opJ D c' ϖ J w.1
  have hOJ : ∀ w : I, IsDoubleCosetAdmissible (lvJ hc' hle) (localToAdelicPGL w.1) (J w.1) (heckeOperatorChar D c' w.1) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) :=
    fun w => isDoubleCosetAdmissible_smallLevel hc' hle hS.2.1 w.1 (ϖ w) (fin_J hc' hS w.2 (ϖ w))
  have hcm : ∀ i i', o i * o i' = o i' * o i := fun w w' => by
    by_cases e : w = w'
    · rw [e]
    · exact doubleCosetOperator_mul_comm (hOJ w) (hOJ w') fun y y' =>
        (loc_comm (fun h => e (Subtype.ext h)) y y').map ProjGenLinGroup.mk
  have hz : ∀ (L : Level R (PGa F)) (i i' : I), o i * o i' - o i' * o i ∈ L.ideal := fun L i i' => by
    rw [hcm, sub_self]; exact zero_mem _
  have hmJ : ∀ i, o i ∈ (lvJ hc' hle).hecke := fun w => doubleCosetOperator_mem_hecke (hOJ w) (smallLevel_local_decomposition hc' hle _)
  have h1 := fun w : I => op_level (J := J) (ϖ := ϖ) (hI₁ w.1 w.2)
    (isDoubleCosetAdmissible_smallLevel hc' hle₁ hJ₁ w.1 (ϖ w) (fin_J hc' hS₁ w.2 (ϖ w))) (smallLevel_local_decomposition hc' hle₁ w.1)
    (hS.2.2.2 w.1 w.2) (hS.2.1 w.1) (fin_J hc' hS w.2 (ϖ w))
  have h2 := fun w : I => op_level (J := J) (ϖ := ϖ) (K := DerivedPatching.IwahoriLevelOn D w.1) rfl (isDoubleCosetAdmissible_iwahoriLevel hc' w.1 (ϖ w)) (iwahoriLevel_local_decomposition hc' w.1)
    (hS.2.2.2 w.1 w.2) (hS.2.1 w.1) (fin_J hc' hS w.2 (ϖ w))
  obtain ⟨aJ, eJ, eJ'⟩ := (hAct R (PGa F) I (lvJ hc' hle)).1 o hmJ (hz _)
  obtain ⟨a₁, e₁, -⟩ := (hAct R (PGa F) I (lvJ hc' hle₁)).1 o (fun w => (h1 w).2) (hz _)
  obtain ⟨aw, ew, ew'⟩ := (hAct R (PGa F) I (iwahoriLevel hc')).1 o (fun w => (h2 w).2) (hz _)
  refine ⟨aJ, aw, eJ', fun w => ?_, fun A j hA t ht x => ?_⟩
  · rw [ew']; exact (h2 w).1
  have hlJ : ∀ w, J w ≤ J₁ w := fun w => (hJJ w).1
  have hK : prodSubgroupPGL J ≤ prodSubgroupPGL J₁ := Subgroup.map_mono (prod_mono hlJ)
  have hd1 : {w | J w ≠ J₁ w}.Finite := (hS.1.2.union hS₁.1.2).subset fun w hw => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hw (h.1.trans h.2.symm)
  have hfi := finiteIndex_prodSubgroupPGL hlJ hd1 fun w => loc_fin (hS.1.1 w).1 (hlJ w) (hS₁.1.1 w).2
  have hnm := prodSubgroupPGL_subgroupOf_normal hlJ fun w => (hJJ w).2.1
  have hcomm : ∀ t (k : (lvJ hc' hle₁).K), aJ.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * aJ.op t ∈
      (lvJ hc' hle).ideal := fun t k => by
    rw [eJ]
    refine poly_comm o hmJ _ (fun w => ?_) t
    exact op_comm hc' hS hle hlJ (fun w => (hJJ w).2.1) hJ₁ hI₁ w.2 k.2
  have hD := (hLD R (MvPolynomial I R) Γ (PGa F) ι (lvJ hc' hle₁) (lvJ hc' hle) a₁ aJ R hK hnm hfi (fun k => rfl)
    (fun t => by rw [e₁, eJ]) hcomm).1 A j hA t ht
  have hd2 : {w | J₁ w ≠ DerivedPatching.IwahoriLevelOn D w}.Finite := (hS₁.1.2.union D.finite_toSet).subset fun w hw => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe] at h
    exact hw (h.1.trans ((iwahoriLevelOn_of_notMem h.2).trans (TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := w) (a := 2))).symm)
  have hK₂ : prodSubgroupPGL J₁ ≤ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D) := hle₁
  have hnd := not_dvd_index_prodSubgroupPGL hl hJ₁ hd2 fun w => (hJJ w).2.2
  have hfi₂ : ((prodSubgroupPGL J₁).subgroupOf (prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D))).FiniteIndex := ⟨fun e => hnd (by rw [e]; exact dvd_zero _)⟩
  obtain ⟨φ, hφ⟩ := hLI R (MvPolynomial I R) Γ (PGa F) ι (iwahoriLevel hc') (lvJ hc' hle₁) aw a₁ R hK₂ hfi₂ (unit_of hl hr hnd)
    (fun k => rfl) (fun t => by rw [e₁, ew]) j
  exact hφ (by rw [map_smul, hD, map_zero])
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open DerivedPatching.IwahoriCharacterSystem DerivedPatching.PGLTwoSmallLevel MvPolynomial
open ArithmeticGroupCohomology.PrimaryPartSmallLevel
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
theorem pglDescent_of_levelDescent (hAct : ArithmeticGroupCohomology.ActMk) (hLG : ArithmeticGroupCohomology.LocGlob) (hLC : ArithmeticGroupCohomology.LocComm) (hSy : ArithmeticGroupCohomology.SiegelSystemExists) (hLD : ArithmeticGroupCohomology.LevDesc)
    (hLI : ArithmeticGroupCohomology.LevInj) (hF : ArithmeticGroupCohomology.PGLCohomologyFinite) (hSM : ArithmeticGroupCohomology.SemiMap) : ArithmeticGroupCohomology.PGLLevelDescent := by
  intro l F _ _ S Λ Λ' κ _ _ _ _ _ _ D c I ϖ J J₁ Z Z' e a 𝔪 𝔞 hl hLrg hTm hfin hr hp he hSm hSm₁ hI₁ hJJ h𝔪 hkill j f hf x hx
  obtain ⟨hc, -⟩ := hTm
  have hc' : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (fun y => rr S Λ Λ' (c w y)) := fun w hw => tame_map _ (hc w hw)
  have hJw := hSm.2.1
  have hle := prodSubgroupPGL_le_iwahoriLevelOn hJw
  have hle₁ := prodSubgroupPGL_le_iwahoriLevelOn hSm₁.2.1
  obtain ⟨L, hK, hχ, aZ, hopZ⟩ := Z
  have eL : L = iwahoriLevel hc := system_level_eq_iwahoriLevel ⟨L, hK, hχ, aZ, hopZ⟩ hc
  subst eL
  obtain ⟨L', hK', hχ', aJ0, hopJ0⟩ := Z'
  have eL' : L' = lvJ hc' hle := smallSystem_level_eq (c := fun w y => rr S Λ Λ' (c w y)) ⟨L', hK', hχ', aJ0, hopJ0⟩ hc' hJw hle
  subst eL'
  obtain ⟨r, hr⟩ := hr
  obtain ⟨p, hp⟩ := hp
  have hr' : (l : Λ') ^ r = 0 := by simpa using congrArg (algebraMap Λ Λ') hr
  have hfinΛ : Finite Λ := Finite.of_injective (algebraMap Λ Λ') fun x y h => by rw [← hp x, h, hp y]
  have hx' : x ∈ DerivedPatching.PrimaryPart 𝔪 (coh aZ Λ (rationalToAdelicPGL F) j) := hx
  change f • (show coh aZ Λ (rationalToAdelicPGL F) j from x) = 0
  by_cases hj : 3 * Fintype.card (AutomorphicRepresentationsGL.CP F) < j
  · have := (hF l F S (MvPolynomial I S) (iwahoriLevel hc) aZ Λ j hl hLrg (isLevel_prodSubgroupPGL_iwahoriLevelOn hSm.1 hJw) hfinΛ
      ⟨r, fun y => by rw [nsmul_eq_mul]; push_cast; rw [hr, zero_mul]⟩).2 hj
    exact Subsingleton.elim _ _
  have hj' : j ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F) := not_lt.1 hj
  obtain ⟨aJ, aw, eJ, hw, hchain⟩ := chain (ϖ := ϖ) hAct hLD hLI hc' hl hr' hle hle₁ hSm hSm₁ hI₁ hJJ (rationalToAdelicPGL F)
  obtain ⟨β, hβ, hβt⟩ := compare hSM (rationalToAdelicPGL F) aZ aw hopZ hw p hp j
  let v : I → Λ' := fun w => rr S Λ Λ' (a w)
  have hpr : (RingHom.ker (eval₂Hom e fun w => e (v w))).IsPrime := RingHom.ker_isPrime _
  let A : Ideal (MvPolynomial I Λ') :=
    ⨅ q : Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1), Module.annihilator (MvPolynomial I Λ') (coh aJ Λ' (rationalToAdelicPGL F) q)
  have hiso : ∀ q, Nonempty (coh aJ0 Λ' (rationalToAdelicPGL F) q ≃ₗ[MvPolynomial I Λ'] coh aJ Λ' (rationalToAdelicPGL F) q) := fun q =>
    (hAct Λ' (PGa F) I (lvJ hc' hle)).2.2.2.2 (MvPolynomial I Λ') _ aJ0 aJ (rationalToAdelicPGL F) Λ' q
      ((hAct Λ' (PGa F) I (lvJ hc' hle)).2.1 aJ0 aJ fun w => by
        have h := hopJ0 w
        rw [hecke_eq_doubleCosetOperator_of_admissible (isDoubleCosetAdmissible_smallLevel hc' hle hJw w.1 (ϖ w) (fin_J hc' hSm w.2 (ϖ w)))] at h
        rw [eJ]; exact h)
  have hsat : ∀ f ∈ 𝔞, MvPolynomial.map (rr S Λ Λ') f ∈
      sat (RingHom.ker (eval₂Hom e fun w => e (v w))) hpr A := by
    intro f hf
    have hq : ∀ q : Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1), ∃ s ∉ RingHom.ker (eval₂Hom e fun w => e (v w)),
        ∀ x : coh aJ Λ' (rationalToAdelicPGL F) q, (s * MvPolynomial.map (rr S Λ Λ') f) • x = 0 := by
      intro q
      have hfq : Finite (coh aJ0 Λ' (rationalToAdelicPGL F) q) :=
        (hF l F Λ' (MvPolynomial I Λ') (lvJ hc' hle) aJ0 Λ' q hl hLrg (isLevel_prodSubgroupPGL hSm.1) hfin
          ⟨r, fun y => by rw [nsmul_eq_mul]; push_cast; rw [hr', zero_mul]⟩).1
      obtain ⟨s, hs, hk⟩ := ex_kill (M := coh aJ0 Λ' (rationalToAdelicPGL F) q) hpr
        (hkill f hf q (Nat.lt_succ_iff.1 q.2))
      obtain ⟨E⟩ := hiso q
      refine ⟨s, hs, fun x => E.symm.injective ?_⟩
      rw [map_smul, hk, map_zero]
    choose s hs hk using hq
    refine ⟨∏ q, s q, fun hm => ?_, (Submodule.mem_iInf _).2 fun q => Module.mem_annihilator.2 fun x => ?_⟩
    · obtain ⟨q, -, hq⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hpr)).1 hm
      exact hs q hq
    · rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ q), mul_comm (s q), mul_assoc, mul_smul, hk, smul_zero]
  have hmap : MvPolynomial.map (rr S Λ Λ') f ∈
      sat (RingHom.ker (eval₂Hom e fun w => e (v w))) hpr (A ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1)) := by
    have h1 : Ideal.map (MvPolynomial.map (rr S Λ Λ')) 𝔞 ≤ sat (RingHom.ker (eval₂Hom e fun w => e (v w))) hpr A :=
      Ideal.map_le_iff_le_comap.2 fun f hf => hsat f hf
    have h2 : MvPolynomial.map (rr S Λ Λ') f ∈
        Ideal.map (MvPolynomial.map (rr S Λ Λ')) (𝔞 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1)) := Ideal.mem_map_of_mem _ hf
    rw [Ideal.map_pow] at h2
    exact sat_pow _ _ _ _ (Ideal.pow_right_mono h1 _ h2)
  obtain ⟨s, hs, hsm⟩ := mem_sat.1 hmap
  have hkw := hchain A j (fun i hi t ht x => Module.mem_annihilator.1
      ((Submodule.mem_iInf _).1 ht ⟨i, by omega⟩) x) _ (Ideal.pow_le_pow_right (by omega) hsm)
  have hy : β x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom e fun w => e (v w))) (coh aw Λ' (rationalToAdelicPGL F) j) := by
    refine mem_primary_of_generators_pow_smul_eq_zero _ (ker_le e v) fun g hg => ?_
    rcases hg with ⟨c₀, h0, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨n, hn⟩ := he c₀ h0
      exact ⟨n, by rw [← map_pow, hn, map_zero, zero_smul]⟩
    · have hm : (X w - C (a w) : MvPolynomial I S) ∈ 𝔪 := by
        rw [h𝔪, RingHom.mem_ker]; simp
      obtain ⟨n, hn⟩ := mem_primaryPart_iff_pow_smul_eq_zero.1 hx' _ hm
      refine ⟨n, ?_⟩
      have := hβt ((X w - C (a w)) ^ n) x
      rw [hn, map_zero] at this
      rw [map_pow, map_sub, map_X, map_C] at this
      exact this.symm
  have hz : MvPolynomial.map (rr S Λ Λ') f • β x = 0 :=
    eq_zero_of_mem_primary_of_smul_eq_zero (fun s hs => ker_inv e v s hs) hs (Submodule.smul_mem _ _ hy) (by rw [smul_smul]; exact hkw _)
  refine hβ ?_
  rw [hβt, map_zero]
  exact hz
end ArithmeticGroupCohomology
end
end
section
open MonoidAlgebra
open scoped Classical
open DerivedPatching.IwahoriCharacterSystem
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H']
theorem mapDomain_res_hk (L : Level S 𝒢) (φ : H →* 𝒢) (j : H' →* H) (J : Subgroup H') (δ : H') (hJ : ∀ x ∈ J, j x ∈ (L.res φ).K) :
    mapDomain φ ((L.res φ).hk j J δ) = L.hk (φ.comp j) J δ := by
  unfold Level.hk
  let Jm : MonoidAlgebra S H →+ MonoidAlgebra S 𝒢 := (mapDomainAlgHom S S φ).toLinearMap.toAddMonoidHom
  let G : J ⧸ TameTaylorWilesSystems.cap J J δ → MonoidAlgebra S H := fun x =>
    single (j ((x.out : J) * δ)) ((L.res φ).chi (j (x.out : J)⁻¹.val))
  have term : ∀ x : J ⧸ TameTaylorWilesSystems.cap J J δ,
      single ((φ.comp j) ((x.out : J) * δ)) (L.chi ((φ.comp j) (x.out : J)⁻¹.val)) = Jm (G x) := fun x => by
    show _ = mapDomain φ (G x)
    simp only [G, mapDomain_single, MonoidHom.comp_apply]
    rw [PolynomialOperatorMap₂.chi_res L φ ⟨_, hJ _ (x.out : J)⁻¹.2⟩]
  simp only [term]
  show Jm (∑ᶠ x, G x) = _
  by_cases hf : (Function.support G).Finite
  · exact Jm.map_finsum hf
  · have hs : Function.support (fun x => Jm (G x)) = Function.support G := by
      ext x
      simp only [Function.mem_support, ne_eq, not_iff_not]
      show mapDomain φ (G x) = 0 ↔ G x = 0
      simp [G, mapDomain_single]
    rw [finsum_of_infinite_support hf, map_zero, finsum_of_infinite_support (by rwa [hs])]
theorem doubleCosetOperator_comp_sub_mem_ideal {L : Level S 𝒢} {j : H' →* 𝒢} (τ : H →* H') (hτ : Function.Bijective τ) {J : Subgroup H} {J' : Subgroup H'}
    (hJ : ∀ g, τ g ∈ J' ↔ g ∈ J) {δ : H} {ψ : H' → S} (h : IsDoubleCosetAdmissible L j J' ψ (τ δ)) :
    doubleCosetOperator (j.comp τ) J (ψ ∘ τ) δ - doubleCosetOperator j J' ψ (τ δ) ∈ L.ideal := by
  have := h.fin
  let tJ : J → J' := fun x => ⟨τ x, (hJ x).2 x.2⟩
  have key : ∀ x y : J, ((x : J ⧸ TameTaylorWilesSystems.cap J J δ) = y) ↔ ((tJ x : J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ)) = tJ y) := fun x y => by
    rw [QuotientGroup.eq, QuotientGroup.eq, PrimaryPartSmallLevel.mem_cap, PrimaryPartSmallLevel.mem_cap, ← hJ]
    have : (τ δ)⁻¹ * (((tJ x)⁻¹ * tJ y : J') : H') * τ δ = τ (δ⁻¹ * ((x⁻¹ * y : J) : H) * δ) := by
      simp [tJ]
    rw [this]
  let φ : J ⧸ TameTaylorWilesSystems.cap J J δ → J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ) := fun q => (tJ q.out : J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ))
  have hinj : Function.Injective φ := fun q q' e => by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact (key _ _).2 e
  have hsurj : Function.Surjective φ := fun r => by
    obtain ⟨y, hy⟩ := hτ.2 (r.out : H')
    have hyJ : y ∈ J := (hJ y).1 (hy ▸ r.out.2)
    refine ⟨((⟨y, hyJ⟩ : J) : J ⧸ TameTaylorWilesSystems.cap J J δ), ?_⟩
    have h1 : (((((⟨y, hyJ⟩ : J) : J ⧸ TameTaylorWilesSystems.cap J J δ)).out : J) : J ⧸ TameTaylorWilesSystems.cap J J δ) = (⟨y, hyJ⟩ : J) := QuotientGroup.out_eq' _
    have h2 := (key _ _).1 h1
    show (tJ _ : J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ)) = r
    rw [h2, ← QuotientGroup.out_eq' r]
    exact congrArg _ (Subtype.ext hy)
  have : Finite (J ⧸ TameTaylorWilesSystems.cap J J δ) := Finite.of_injective φ hinj
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  let := Fintype.ofFinite (J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ))
  let σ := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have e1 : doubleCosetOperator (j.comp τ) J (ψ ∘ τ) δ = ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j J' ψ (τ δ) (tJ q.out) := by
    rw [doubleCosetOperator_eq_sum₃]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [doubleCosetTerm, tJ, map_mul]
  have e2 : doubleCosetOperator j J' ψ (τ δ) = ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j J' ψ (τ δ) (σ q).out := by
    rw [doubleCosetOperator_eq_sum₃]
    exact (Equiv.sum_comp σ fun q => doubleCosetTerm j J' ψ (τ δ) q.out).symm
  rw [e1, e2, ← Finset.sum_sub_distrib]
  exact sum_mem fun q _ => doubleCosetTerm_sub_mem_ideal h (QuotientGroup.out_eq' (σ q))
def CommuteModIdeal (L : Level S 𝒢) (a b : MonoidAlgebra S 𝒢) : Prop := a * b - b * a ∈ L.ideal
variable {L : Level S 𝒢} {a b c : MonoidAlgebra S 𝒢}
theorem CommuteModIdeal.symm (h : CommuteModIdeal L a b) : CommuteModIdeal L b a := by
  have := L.ideal.neg_mem h
  rwa [neg_sub] at this
theorem CommuteModIdeal.add (h : CommuteModIdeal L a c) (h' : CommuteModIdeal L b c) : CommuteModIdeal L (a + b) c := by
  have := L.ideal.add_mem h h'
  unfold CommuteModIdeal
  convert this using 1
  noncomm_ring
theorem CommuteModIdeal.mul (ha : a ∈ L.hecke) (hb : b ∈ L.hecke) (h : CommuteModIdeal L a c) (h' : CommuteModIdeal L b c) : CommuteModIdeal L (a * b) c := by
  have := L.ideal.add_mem (L.ideal.mul_mem_left a h') (hb _ h)
  unfold CommuteModIdeal
  convert this using 1
  noncomm_ring
theorem CommuteModIdeal.smul (s : S) (h : CommuteModIdeal L a c) : CommuteModIdeal L (s • a) c := by
  have := L.ideal.mul_mem_left (algebraMap S _ s) h
  unfold CommuteModIdeal
  convert this using 1
  rw [Algebra.smul_def, mul_sub, mul_assoc, ← mul_assoc c, ← Algebra.commutes s c, mul_assoc]
theorem CommuteModIdeal.congr {a' : MonoidAlgebra S 𝒢} (hc : c ∈ L.hecke) (h : a - a' ∈ L.ideal) (h' : CommuteModIdeal L a' c) : CommuteModIdeal L a c := by
  have := L.ideal.add_mem h' (L.ideal.sub_mem (hc _ h) (L.ideal.mul_mem_left c h))
  unfold CommuteModIdeal
  convert this using 1
  noncomm_ring
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
