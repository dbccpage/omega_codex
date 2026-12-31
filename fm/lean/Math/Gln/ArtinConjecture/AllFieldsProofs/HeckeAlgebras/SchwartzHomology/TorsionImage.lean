import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Injective

set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.CongruenceUnimodularity

theorem extend_semi {O M N : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] (ι : O →+* ℂ) (hι : Function.Injective ι) (i : M →ₗ[O] N)
    (hi : Function.Injective i) (φ : M →ₛₗ[ι] ℂ) : ∃ η : N →ₛₗ[ι] ℂ, ∀ x, η (i x) = φ x := by
  let _ : Algebra O ℂ := ι.toAlgebra
  have hB : Module.Baer O ℂ := by
    intro I g
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).1
    rcases eq_or_ne a 0 with rfl | ha
    · refine ⟨0, fun x hx => ?_⟩
      have : (⟨x, hx⟩ : (Submodule.span O {(0 : O)} : Submodule O O)) = 0 := Subtype.ext (by simpa using hx)
      rw [this]; simp
    · have ha' : ι a ≠ 0 := (map_ne_zero_iff ι hι).2 ha
      refine ⟨LinearMap.toSpanSingleton O ℂ (g ⟨a, Submodule.mem_span_singleton_self a⟩ / ι a), fun x hx => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have e : (⟨c • a, hx⟩ : (Submodule.span O {a} : Submodule O O)) =
          c • ⟨a, Submodule.mem_span_singleton_self a⟩ := rfl
      rw [e, g.map_smul, LinearMap.toSpanSingleton_apply, Algebra.smul_def, Algebra.smul_def]
      show ι (c * a) * _ = ι c * _
      rw [map_mul]; field_simp
  obtain ⟨h, hh⟩ := hB.extension_property i hi
    { toFun := φ, map_add' := φ.map_add, map_smul' := fun r x => φ.map_smulₛₗ r x }
  exact ⟨{ toFun := h, map_add' := h.map_add, map_smul' := fun r x => h.map_smul r x },
    fun x => LinearMap.congr_fun hh x⟩

theorem semi_finset {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] (ι : O →+* ℂ)
    (φ : M →ₛₗ[ι] ℂ) {κ : Type} (s : Finset κ) (g : κ → M) : φ (∑ i ∈ s, g i) = ∑ i ∈ s, φ (g i) :=
  map_sum φ g s

variable {Γ O Tc : Type} [Group Γ] [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing Tc]
  (ι : O →+* ℂ) {A : Rep.{0} O Γ} {C : Rep.{0} Tc Γ}

def evC (P : C → (A →ₛₗ[ι] ℂ)) {n : ℕ} (φ : (Fin n → Γ) → C) : ((Fin n → Γ) →₀ A) →+ ℂ :=
  Finsupp.liftAddHom fun g => (P (φ g)).toAddMonoidHom

omit [IsDomain O] [IsPrincipalIdealRing O] in
@[simp]
theorem cochainChainPairing_single₃ (P : C → (A →ₛₗ[ι] ℂ)) {n : ℕ} (φ : (Fin n → Γ) → C) (g : Fin n → Γ) (a : A) :
    evC ι P φ (Finsupp.single g a) = P (φ g) a :=
  Finsupp.liftAddHom_apply_single _ _ _

omit [IsDomain O] [IsPrincipalIdealRing O] in
theorem cochainChainPairing_d₂ (P : C ≃+ (A →ₛₗ[ι] ℂ)) (hPρ : ∀ γ x a, P (C.ρ γ x) a = P x (A.ρ γ⁻¹ a)) {n : ℕ}
    (φ : (Fin n → Γ) → C) (c : (Fin (n + 1) → Γ) →₀ A) :
    evC ι P (inhomogeneousCochains.d C n φ) c = evC ι P φ (groupHomology.inhomogeneousChains.d A n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    rw [groupHomology.inhomogeneousChains.d_single, cochainChainPairing_single₃, map_add, map_sum, cochainChainPairing_single₃]
    change P (C.ρ (g 0) (φ fun i => g i.succ) +
      ∑ j : Fin (n + 1), (-1 : Tc) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j (· * ·) g)) a = _
    rw [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hPρ]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have e1 : ∀ x : C, (-1 : Tc) ^ ((j : ℕ) + 1) • x = ((-1 : ℤ) ^ ((j : ℕ) + 1)) • x := fun x => by
      rw [← Int.cast_smul_eq_zsmul Tc]; simp
    have e2 : ∀ x : (Fin n → Γ) →₀ A, (-1 : O) ^ ((j : ℕ) + 1) • x = ((-1 : ℤ) ^ ((j : ℕ) + 1)) • x := fun x => by
      rw [← Int.cast_smul_eq_zsmul O]; simp
    rw [e1, e2, map_zsmul, map_zsmul, cochainChainPairing_single₃, LinearMap.smul_apply]

theorem pair_rel (hι : Function.Injective ι) (P : C ≃+ (A →ₛₗ[ι] ℂ))
    (hPρ : ∀ γ x a, P (C.ρ γ x) a = P x (A.ρ γ⁻¹ a)) (n : ℕ) (u : Tc)
    (hu : ∀ x : groupCohomology C n, u • x = 0)
    {κ : Type} (s : Finset κ) (z : κ → ℂ) (f : κ → (A ⟶ A))
    (hPu : ∀ x a, P (u • x) a = ∑ i ∈ s, z i * P x ((f i).hom a))
    (ψ : groupHomology A n →ₗ[O] O) (y : groupHomology A n) :
    ∑ i ∈ s, z i * ι (ψ (((groupHomology.functor O Γ n).map (f i)).hom y)) = 0 := by
  let K := groupHomology.inhomogeneousChains A
  have hinj : Function.Injective (K.iCycles n).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  obtain ⟨η, hη⟩ := extend_semi ι hι (K.iCycles n).hom hinj
    { toFun := fun x => ι (ψ ((groupHomology.π A n).hom x))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun r x => by simp only [map_smul, smul_eq_mul, map_mul] }
  replace hη : ∀ x, η ((K.iCycles n).hom x) = ι (ψ ((groupHomology.π A n).hom x)) := hη
  have hbd : ∀ x : (Fin (n + 1) → Γ) →₀ A, η (groupHomology.inhomogeneousChains.d A n x) = 0 := by
    intro x
    have e : groupHomology.inhomogeneousChains.d A n x = (K.iCycles n).hom ((K.toCycles (n + 1) n).hom x) := by
      rw [← groupHomology.inhomogeneousChains.d_def, ← HomologicalComplex.toCycles_i]
      rfl
    rw [e, hη]
    have e2 : (groupHomology.π A n).hom ((K.toCycles (n + 1) n).hom x) = 0 := by
      change ((K.toCycles (n + 1) n) ≫ K.homologyπ n).hom x = 0
      rw [HomologicalComplex.toCycles_comp_homologyπ]; rfl
    rw [e2, map_zero, map_zero]
  let φ : (Fin n → Γ) → C := fun g => P.symm
    { toFun := fun a => η (Finsupp.single g a)
      map_add' := fun a b => by rw [Finsupp.single_add, map_add]
      map_smul' := fun r a => by rw [← Finsupp.smul_single, LinearMap.map_smulₛₗ] }
  have hφ : ∀ g a, P (φ g) a = η (Finsupp.single g a) := fun g a => by
    simp only [φ, AddEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hev : ∀ c, evC ι P φ c = η c := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g a => rw [cochainChainPairing_single₃, hφ]
  have hd : inhomogeneousCochains.d C n φ = 0 := funext fun g => by
    refine P.injective (LinearMap.ext fun a => ?_)
    rw [← cochainChainPairing_single₃ ι P (inhomogeneousCochains.d C n φ) g a, cochainChainPairing_d₂ ι P hPρ, hev, hbd]
    exact (LinearMap.congr_fun (map_zero P) a).symm
  induction y using groupHomology_induction_on with
  | h c =>
  let L := groupCohomology.inhomogeneousCochains C
  let zc : groupCohomology.cocycles C n := groupCohomology.cocyclesMk φ hd
  have hz : (groupCohomology.π C n).hom (u • zc) = 0 := by rw [map_smul]; exact hu _
  have hzi : (L.iCycles n).hom (u • zc) = u • φ := by
    rw [map_smul]
    exact congrArg (u • ·) (groupCohomology.iCocycles_mk φ hd)
  obtain ⟨β', hβ'⟩ : ∃ b, (L.toCycles ((ComplexShape.up ℕ).prev n) n).hom b = u • zc :=
    (ShortComplex.moduleCat_exact_iff _).1
      (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk _ _ (L.toCycles_comp_homologyπ ((ComplexShape.up ℕ).prev n) n))
        (L.homologyIsCokernel _ n rfl)) (u • zc) hz
  have hb : (L.d ((ComplexShape.up ℕ).prev n) n).hom β' = u • φ := by
    rw [← hzi, ← hβ', ← HomologicalComplex.toCycles_i]; rfl
  have key : evC ι P (u • φ) ((K.iCycles n).hom c) = 0 := by
    rw [← hb]
    cases n with
    | zero =>
      rw [L.shape _ _ (by simp)]
      have : ((0 : L.X ((ComplexShape.up ℕ).prev 0) ⟶ L.X 0).hom β' : (Fin 0 → Γ) → C) = 0 := rfl
      rw [this]
      induction ((K.iCycles 0).hom c : (Fin 0 → Γ) →₀ A) using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
      | single g a => rw [cochainChainPairing_single₃]; exact LinearMap.congr_fun (map_zero P) a
    | succ m =>
      have hp : (ComplexShape.up ℕ).prev (m + 1) = m := by simp
      revert β'
      rw [hp, groupCohomology.inhomogeneousCochains.d_def]
      intro β' _ _
      rw [cochainChainPairing_d₂ ι P hPρ]
      have : groupHomology.inhomogeneousChains.d A m ((K.iCycles (m + 1)).hom c) = 0 := by
        rw [← groupHomology.inhomogeneousChains.d_def]
        change ((K.iCycles (m + 1)) ≫ K.d (m + 1) m).hom c = 0
        rw [HomologicalComplex.iCycles_d]; rfl
      rw [this, map_zero]
  have hexp : ∀ x : (Fin n → Γ) →₀ A, evC ι P (u • φ) x =
      ∑ i ∈ s, z i * η (Finsupp.mapRange.linearMap (f i).hom.toLinearMap x) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
    | single g a =>
      rw [cochainChainPairing_single₃, Pi.smul_apply, hPu]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hφ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
      rfl
  rw [hexp] at key
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (z i * ·) ?_) key
  have e1 : ((groupHomology.functor O Γ n).map (f i)).hom ((groupHomology.π A n).hom c) =
      (groupHomology.π A n).hom ((groupHomology.cyclesMap (MonoidHom.id Γ) (f i) n).hom c) := by
    change (groupHomology.π A n ≫ groupHomology.map (MonoidHom.id Γ) (f i) n).hom c = _
    rw [groupHomology.π_map]; rfl
  rw [e1, ← hη, ← groupHomology.chainsMap_id_f_hom_eq_mapRange]
  refine congrArg η ?_
  exact congr(($(HomologicalComplex.cyclesMap_i
    (groupHomology.chainsMap (MonoidHom.id Γ) (f i)) n)).hom c)

omit [IsPrincipalIdealRing O] in
theorem regroup [IsPrincipalIdealRing O] (hι : Function.Injective ι) {κ : Type} (s : Finset κ) (a : κ → ℂ) :
    ∃ (m : ℕ) (e : Fin m → ℂ) (o : κ → Fin m → O),
      (∀ k ∈ s, a k = ∑ i, ι (o k i) * e i) ∧ ∀ w : Fin m → O, ∑ i, ι (w i) * e i = 0 → ∀ i, w i = 0 := by
  let _ : Algebra O ℂ := ι.toAlgebra
  have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective O ℂ).2 hι
  classical
  let M : Submodule O ℂ := Submodule.span O (s.image a : Set ℂ)
  obtain ⟨m, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := M)
  refine ⟨m, fun i => (b i : ℂ),
    fun k i => if hk : a k ∈ M then b.repr ⟨a k, hk⟩ i else 0, fun k hk => ?_, fun w hw => ?_⟩
  · have hk' : a k ∈ M := Submodule.subset_span (Finset.mem_image_of_mem a hk)
    simp only [dif_pos hk']
    have := congrArg Subtype.val (b.sum_repr ⟨a k, hk'⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
    exact this.symm
  · refine Fintype.linearIndependent_iff.1 b.linearIndependent w (Subtype.ext ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]
    exact hw

omit [IsPrincipalIdealRing O] in
theorem exists_functional [IsPrincipalIdealRing O] {H : Type} [AddCommGroup H] [Module O H] [Module.Finite O H]
    {z : H} (hz : z ∉ Submodule.torsion O H) : ∃ ψ : H →ₗ[O] O, ψ z ≠ 0 := by
  obtain ⟨m, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := H ⧸ Submodule.torsion O H)
  by_contra hc
  push Not at hc
  refine hz ((Submodule.Quotient.mk_eq_zero _).1 (b.forall_coord_eq_zero_iff.1 fun i => ?_))
  exact hc ((b.coord i) ∘ₗ (Submodule.torsion O H).mkQ)

omit [IsPrincipalIdealRing O] in
theorem kill_range {H H' : Type} [AddCommGroup H] [Module O H] [AddCommGroup H'] [Module O H'] [Module.Finite O H]
    (g : H →ₗ[O] H') (hg : ∀ y, g y ∈ Submodule.torsion O H') : ∃ r : O, r ≠ 0 ∧ ∀ y, r • g y = 0 := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := O) (M := H))
  choose r hr using fun y : H => (Submodule.mem_torsion_iff (g y)).1 (hg y)
  refine ⟨∏ y ∈ S, (r y : O), Finset.prod_ne_zero_iff.2 fun y _ => nonZeroDivisors.coe_ne_zero (r y), fun y => ?_⟩
  have : y ∈ Submodule.span O (S : Set H) := hS ▸ Submodule.mem_top
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun y => (r y : O)) hx
    rw [hd, mul_comm, mul_smul]
    change d • (r x : O) • g x = 0
    rw [show (r x : O) • g x = 0 from hr x, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, smul_comm, ha, smul_zero]

omit [IsPrincipalIdealRing O] in
theorem dvd_pow_p [IsDiscreteValuationRing O] {p r : O} (hp : ¬ IsUnit p) (hp0 : p ≠ 0) (hr : r ≠ 0) :
    ∃ c : ℕ, r ∣ p ^ c := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  obtain ⟨j, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact absurd (by rw [hw, pow_zero, mul_one]; exact w.isUnit) hp
  refine ⟨k, hv ▸ (Units.mul_left_dvd).2 ?_⟩
  refine pow_dvd_pow_of_dvd ?_ k
  rw [hw]
  exact (dvd_pow_self ϖ hj.ne').mul_left _

omit [IsPrincipalIdealRing O] in
theorem key [IsDiscreteValuationRing O] (hι : Function.Injective ι) (p : ℕ) [Fact p.Prime] (hp : ¬ IsUnit (p : O))
    [Algebra ℂ Tc] {T : Type} [CommRing T] [Algebra O T] (β : T →+* Tc)
    (hβ : ∀ o t, β (algebraMap O T o * t) = algebraMap ℂ Tc (ι o) * β t)
    (hspan : Submodule.span ℂ (Set.range β) = ⊤) (θ : Tc →ₐ[ℂ] ℂ)
    (P : C ≃+ (A →ₛₗ[ι] ℂ)) (hPρ : ∀ γ x a, P (C.ρ γ x) a = P x (A.ρ γ⁻¹ a))
    (hPs : ∀ (z : ℂ) x a, P (algebraMap ℂ Tc z • x) a = z * P x a)
    (f : T → (A ⟶ A)) (hPf : ∀ t x a, P (β t • x) a = P x ((f t).hom a))
    (n : ℕ) [Module.Finite O (groupHomology A n)]
    (hdie : ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (groupCohomology C n)) :
    ∃ t : T, θ (β t) ≠ 0 ∧ ∃ c : ℕ, ∀ y, (p : O) ^ c • ((groupHomology.functor O Γ n).map (f t)).hom y = 0 := by
  obtain ⟨u, hu0, hu⟩ := hdie
  rw [RingHom.mem_ker] at hu0
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan ▸ Submodule.mem_top : u ∈ Submodule.span ℂ (Set.range β))
  obtain ⟨m, e, o, ho, hind⟩ := regroup ι hι l.support l
  let s : Fin m → T := fun i => ∑ k ∈ l.support, algebraMap O T (o k i) * k
  have hu' : u = ∑ i, algebraMap ℂ Tc (e i) * β (s i) := by
    rw [← hl, Finsupp.sum]
    simp only [s, map_sum, hβ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Algebra.smul_def, ho k hk, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  obtain ⟨i₀, hi₀⟩ : ∃ i, θ (β (s i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hu0
    rw [hu', map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hc i, mul_zero]
  refine ⟨s i₀, hi₀, ?_⟩
  have hPu : ∀ x a, P (u • x) a = ∑ i, e i * P x ((f (s i)).hom a) := fun x a => by
    rw [hu', Finset.sum_smul, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, hPs, hPf]
  have htor : ∀ y, ((groupHomology.functor O Γ n).map (f (s i₀))).hom y ∈
      Submodule.torsion O (groupHomology A n) := fun y => by
    by_contra hz
    obtain ⟨ψ, hψ⟩ := exists_functional (H := groupHomology A n) hz
    refine hψ (hind (fun i => ψ (((groupHomology.functor O Γ n).map (f (s i))).hom y)) ?_ i₀)
    rw [← pair_rel ι hι P hPρ n u hu Finset.univ e (fun i => f (s i)) hPu ψ y]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let g₀ : groupHomology A n →ₗ[O] groupHomology A n := ((groupHomology.functor O Γ n).map (f (s i₀))).hom
  have hfin : Module.Finite O (groupHomology A n) := inferInstance
  obtain ⟨r, hr, hkill⟩ := @kill_range O _ _ _ _ _ _ _ _ hfin g₀ htor
  have hp0 : (p : O) ≠ 0 := fun h => (Fact.out : p.Prime).ne_zero (by
    have := congrArg ι h
    rw [map_natCast, map_zero] at this
    exact_mod_cast this)
  obtain ⟨c, d, hd⟩ := dvd_pow_p hp hp0 hr
  refine ⟨c, fun y => ?_⟩
  rw [hd, mul_comm, mul_smul]
  exact (congrArg (fun x : groupHomology A n => d • x) (hkill y)).trans (smul_zero (A := groupHomology A n) d)

end ArtinAllFieldsLemmas.CongruenceUnimodularity
