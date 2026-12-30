import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.LevelComparison
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology.DoubleCosetOrbitIsotypic (cmp_loc cmp_loc_ne)
open ArtinGaloisProofs.l1a (mem_prod loc_mem comm_of)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.c1
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem orb_fin' (v : Pl E) (K : Subgroup (GL (Fin N) (Fv E v))) (ho : IsOpen (K : Set (GL (Fin N) (Fv E v))))
    (hc : IsCompact (K : Set (GL (Fin N) (Fv E v)))) (δ : GL (Fin N) (Fv E v)) :
    (MulAction.orbit K (δ : GL (Fin N) (Fv E v) ⧸ K)).Finite := by
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset]
  exact UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite ho hc δ

theorem hecke_doubleCoset_sum_eq {V : Type} [AddCommGroup V] [Module ℂ V] (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (v : Pl E)
    (δ : GL (Fin N) (Fv E v))
    (hf : (MulAction.orbit (J v) (δ : GL (Fin N) (Fv E v) ⧸ J v)).Finite)
    (U : Subgroup (GLa E N)) (hU : ∀ g, g ∈ U ↔ g ∈ prodGL J)
    (f : GLa E N → V) (hinv : ∀ u ∈ U, ∀ g, f (g * u) = f g) (g : GLa E N) :
    ArithmeticGroupCohomology.transl V (dbl ℂ (localToAdelicGL v) (J v) δ) f g =
      ∑ᶠ h ∈ MulAction.orbit U (localToAdelicGL v δ : GLa E N ⧸ U), f (g * Quotient.out h) := by
  have e1 : ∀ x : GLa E N, f (g * Quotient.out (x : GLa E N ⧸ U)) = f (g * x) := fun x => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U x
    rw [hu, ← mul_assoc, hinv _ u.2]
  rw [← finsum_mem_eq_of_bijOn (fun c : GL (Fin N) (Fv E v) ⧸ J v => (localToAdelicGL v c.out : GLa E N ⧸ U))
    (s := MulAction.orbit (J v) (δ : GL (Fin N) (Fv E v) ⧸ J v)) (f := fun c => f (g * localToAdelicGL v c.out))
    ?_ (fun c _ => (e1 _).symm)]
  · rw [dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ArithmeticGroupCohomology.transl_single, one_smul]
  have key : ∀ k : GL (Fin N) (Fv E v), k ∈ J v → localToAdelicGL v k ∈ U := fun k hk => (hU _).2 (loc_mem hk)
  have cl : ∀ x : GL (Fin N) (Fv E v), ((localToAdelicGL v (Quotient.out (x : GL (Fin N) (Fv E v) ⧸ J v)) : GLa E N) : GLa E N ⧸ U)
      = (localToAdelicGL v x : GLa E N) := fun x => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (J v) x
    rw [hk, map_mul]
    exact QuotientGroup.mk_mul_of_mem _ (key _ k.2)
  refine ⟨?_, ?_, ?_⟩
  · rintro c ⟨k, rfl⟩
    refine ⟨⟨localToAdelicGL v k.1, key _ k.2⟩, ?_⟩
    show ((localToAdelicGL v k.1 * localToAdelicGL v δ : GLa E N) : GLa E N ⧸ U) = _
    rw [← map_mul]
    exact (cl _).symm
  · intro a _ b _ h
    rw [← a.out_eq, ← b.out_eq]
    refine QuotientGroup.eq.2 ?_
    have := mem_prod.1 ((hU _).1 (QuotientGroup.eq.1 h)) v
    rwa [← map_inv, ← map_mul, cmp_loc] at this
  · rintro _ ⟨u, rfl⟩
    have h1 := (hU _).1 u.2
    refine ⟨((localComponentGL v u.1 * δ : GL (Fin N) (Fv E v)) : GL (Fin N) (Fv E v) ⧸ J v),
      ⟨⟨localComponentGL v u.1, mem_prod.1 h1 v⟩, rfl⟩, ?_⟩
    show ((localToAdelicGL v (Quotient.out _) : GLa E N) : GLa E N ⧸ U) = ((u.1 * localToAdelicGL v δ : GLa E N) : GLa E N ⧸ U)
    rw [cl, map_mul]
    set y := u.1 * (localToAdelicGL v (localComponentGL v u.1))⁻¹ with hy
    have cy : Commute y (localToAdelicGL v δ) := comm_of (by rw [hy, map_mul, map_inv, cmp_loc, mul_inv_cancel]) δ
    have my : y ∈ U := U.mul_mem u.2 (U.inv_mem (key _ (mem_prod.1 h1 v)))
    have : u.1 * localToAdelicGL v δ = localToAdelicGL v (localComponentGL v u.1) * localToAdelicGL v δ * y := by
      have c2 : Commute y (localToAdelicGL v (localComponentGL v u.1) * localToAdelicGL v δ) :=
        (comm_of (by rw [hy, map_mul, map_inv, cmp_loc, mul_inv_cancel]) _).mul_right cy
      rw [← c2.eq, hy]; group
    rw [this]
    exact (QuotientGroup.mk_mul_of_mem _ my).symm

theorem orbit_inv {G V : Type} [Group G] [AddCommGroup V] (U : Subgroup G) (x : G) (f : G → V)
    (hinv : ∀ u ∈ U, ∀ g, f (g * u) = f g) (u : G) (hu : u ∈ U) (g : G) :
    ∑ᶠ h ∈ MulAction.orbit U (x : G ⧸ U), f (g * u * Quotient.out h) =
      ∑ᶠ h ∈ MulAction.orbit U (x : G ⧸ U), f (g * Quotient.out h) := by
  refine finsum_mem_eq_of_bijOn (fun h => (⟨u, hu⟩ : U) • h) ?_ fun h _ => ?_
  · refine ⟨fun h hh => ?_, fun a _ b _ hab => smul_left_cancel _ hab, fun h hh => ?_⟩
    · obtain ⟨k, rfl⟩ := hh
      exact ⟨⟨u, hu⟩ * k, mul_smul _ _ _⟩
    · refine ⟨(⟨u, hu⟩ : U)⁻¹ • h, ?_, smul_inv_smul _ _⟩
      obtain ⟨k, rfl⟩ := hh
      exact ⟨(⟨u, hu⟩ : U)⁻¹ * k, mul_smul _ _ _⟩
  · show f (g * u * Quotient.out h) = f (g * Quotient.out ((⟨u, hu⟩ : U) • h))
    have : ((⟨u, hu⟩ : U) • h : G ⧸ U) = ((u * Quotient.out h : G) : G ⧸ U) := by
      conv_lhs => rw [← Quotient.out_eq h]
      rfl
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u * Quotient.out h)
    rw [this, hk, ← mul_assoc, hinv _ k.2, mul_assoc]

abbrev LevelQuotientModule₃ {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢) : Type :=
  MonoidAlgebra ℂ 𝒢 ⧸ ((Level.triv ℂ K).ideal : Submodule (MonoidAlgebra ℂ 𝒢) (MonoidAlgebra ℂ 𝒢))
def universalLevelFunction {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢) : 𝒢 → LevelQuotientModule₃ K :=
  fun g => Submodule.Quotient.mk (MonoidAlgebra.single g (1 : ℂ))
theorem gen_mem {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} {k : 𝒢} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : ℂ) - 1 ∈ (Level.triv ℂ K).ideal := by
  have h : MonoidAlgebra.single k (1 : ℂ) - MonoidAlgebra.single 1 ((Level.triv ℂ K).χ ⟨k, hk⟩).val ∈
      (Level.triv ℂ K).ideal := Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  rwa [show ((Level.triv ℂ K).χ ⟨k, hk⟩).val = 1 from rfl, ← MonoidAlgebra.one_def] at h
theorem universalLevelFunction_mem {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢) : universalLevelFunction K ∈ (Level.triv ℂ K).sub (LevelQuotientModule₃ K) := by
  intro k g
  rw [show ((Level.triv ℂ K).χ k).val = 1 from rfl, one_smul]
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  have e : MonoidAlgebra.single (g * k.1) (1 : ℂ) - MonoidAlgebra.single g 1 =
      MonoidAlgebra.single g 1 * (MonoidAlgebra.single k.1 1 - 1) := by
    simp only [mul_sub, MonoidAlgebra.single_mul_single, mul_one]
  rw [e]
  exact Ideal.mul_mem_left _ _ (gen_mem k.2)
theorem transl_universalLevelFunction {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢) (x : MonoidAlgebra ℂ 𝒢) (g : 𝒢) :
    ArithmeticGroupCohomology.transl (LevelQuotientModule₃ K) x (universalLevelFunction K) g = Submodule.Quotient.mk (MonoidAlgebra.single g 1 * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, mul_add]; rfl
  | single h c =>
    rw [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.single_mul_single, one_mul, universalLevelFunction]
    rw [← Submodule.Quotient.mk_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
theorem hecke_of {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} {t : MonoidAlgebra ℂ 𝒢}
    (h : ArithmeticGroupCohomology.transl (LevelQuotientModule₃ K) t (universalLevelFunction K) ∈ (Level.triv ℂ K).sub (LevelQuotientModule₃ K)) : t ∈ (Level.triv ℂ K).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 := h k 1
    rw [show ((Level.triv ℂ K).χ k).val = 1 from rfl, one_smul, transl_universalLevelFunction, transl_universalLevelFunction, one_mul,
      Submodule.Quotient.eq] at h1
    show (MonoidAlgebra.single k.1 (1 : ℂ) - MonoidAlgebra.single 1 ((Level.triv ℂ K).χ k).val) * t ∈ _
    rw [show ((Level.triv ℂ K).χ k).val = 1 from rfl, ← MonoidAlgebra.one_def, sub_mul, one_mul]
    rwa [← MonoidAlgebra.one_def, one_mul] at h1
theorem mem_ideal_of {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} {x : MonoidAlgebra ℂ 𝒢}
    (h : ArithmeticGroupCohomology.transl (LevelQuotientModule₃ K) x (universalLevelFunction K) = 0) : x ∈ (Level.triv ℂ K).ideal := by
  have := congrFun h 1
  rw [transl_universalLevelFunction, ← MonoidAlgebra.one_def, one_mul] at this
  exact (Submodule.Quotient.mk_eq_zero _).1 this

theorem dbl_hecke (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (v : Pl E) (δ : GL (Fin N) (Fv E v))
    (hf : (MulAction.orbit (J v) (δ : GL (Fin N) (Fv E v) ⧸ J v)).Finite) :
    dbl ℂ (localToAdelicGL v) (J v) δ ∈ (Level.triv ℂ (prodGL J)).hecke := by
  refine hecke_of fun k g => ?_
  have hf' := universalLevelFunction_mem (prodGL J)
  set f := universalLevelFunction (prodGL J)
  have hinv : ∀ u ∈ prodGL J, ∀ g, f (g * u) = f g := fun u hu g => by
    have := hf' ⟨u, hu⟩ g
    rw [show ((Level.triv ℂ (prodGL J)).χ ⟨u, hu⟩).val = 1 from rfl, one_smul] at this
    exact this
  rw [show ((Level.triv ℂ (prodGL J)).χ k).val = 1 from rfl, one_smul]
  rw [hecke_doubleCoset_sum_eq J v δ hf _ (fun _ => Iff.rfl) f hinv, hecke_doubleCoset_sum_eq J v δ hf _ (fun _ => Iff.rfl) f hinv]
  exact orbit_inv _ _ f hinv k.1 k.2 g
end ArtinGaloisProofs.c1
