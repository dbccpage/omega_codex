import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LimitPointExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base}

def ru (B : Base) (N : ℕ) : Set (Ql B.p) := ((Polynomial.nthRoots N (1 : Ql B.p)).toFinset : Set (Ql B.p))

def CyclotomicCoefficientField (c : Coef B) (N : ℕ) : IntermediateField ℚ_[B.p] (Ql B.p) :=
  c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] (ru B N)

instance (c : Coef B) (N : ℕ) : FiniteDimensional ℚ_[B.p] (CyclotomicCoefficientField c N) := by
  have := c.fin
  have : Finite (ru B N) := (Finset.finite_toSet _).to_subtype
  have : FiniteDimensional ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] (ru B N)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  unfold CyclotomicCoefficientField
  infer_instance

theorem mem_Oof (E : IntermediateField ℚ_[B.p] (Ql B.p)) (x : Ql B.p) : x ∈ Oof B E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := by
  simp only [Oof, Subring.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩

theorem compact_Oof (E : IntermediateField ℚ_[B.p] (Ql B.p)) [FiniteDimensional ℚ_[B.p] E] :
    IsCompact (Oof B E : Set (Ql B.p)) := by
  let V : Submodule ℚ_[B.p] (Ql B.p) := Subalgebra.toSubmodule E.toSubalgebra
  have : FiniteDimensional ℚ_[B.p] V :=
    Subalgebra.finiteDimensional_toSubmodule.2 (inferInstanceAs (FiniteDimensional ℚ_[B.p] E))
  have : ProperSpace V := FiniteDimensional.proper ℚ_[B.p] V
  have hc : IsCompact ((fun v : V => (v : Ql B.p)) '' Metric.closedBall (0 : V) 1) :=
    (isCompact_closedBall (0 : V) 1).image continuous_subtype_val
  convert hc using 1
  ext x
  simp only [SetLike.mem_coe, mem_Oof, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩

theorem Oof_mono {E E' : IntermediateField ℚ_[B.p] (Ql B.p)} (h : E ≤ E') {x : Ql B.p} (hx : x ∈ Oof B E) :
    x ∈ Oof B E' := by
  rw [mem_Oof] at *; exact ⟨h hx.1, hx.2⟩

theorem mem_Oof_of_pow_eq_one (c : Coef B) {N : ℕ} (hN : 0 < N) {z : Ql B.p} (hz : z ^ N = 1) : z ∈ Oof B (CyclotomicCoefficientField c N) := by
  rw [mem_Oof]
  refine ⟨le_sup_right (a := c.Ep) (IntermediateField.subset_adjoin ℚ_[B.p] (ru B N) ?_), ?_⟩
  · simp only [ru, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots hN).2 hz
  · have h1 : ‖z‖ ^ N = 1 := by rw [← norm_pow, hz, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hN.ne').1 h1).le

theorem O_mem (c : Coef B) (N : ℕ) (o : c.O) : (o : Ql B.p) ∈ Oof B (CyclotomicCoefficientField c N) :=
  Oof_mono (le_sup_left (a := c.Ep)) o.2

theorem pow_of_finOrder {G : Type*} [Group G] (μ : G →* (Ql B.p)ˣ) (h : IsOfFinOrder μ) :
    ∃ N, 0 < N ∧ ∀ g, ((μ g : (Ql B.p)ˣ) : Ql B.p) ^ N = 1 := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine ⟨k, hk, fun g => ?_⟩
  have := congrArg (fun m : G →* (Ql B.p)ˣ => ((m g : (Ql B.p)ˣ) : Ql B.p)) hpow
  simpa using this

theorem iwasawa_ringHom_mem_closedSubring {O : Type} [CommRing O] {G : Type} [CommGroup G] [TopologicalSpace G] (S : Subring (Ql B.p))
    (hS : IsClosed (S : Set (Ql B.p))) (φ : ArtinSoluble.Iwasawa O G →+* Ql B.p)
    (h1 : ∀ o : O, φ (algebraMap O _ o) ∈ S) (h2 : ∀ g, φ (ArtinSoluble.Iwasawa.of O g) ∈ S)
    (h3 : ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖φ x‖ ≤ ((B.p : ℝ)⁻¹) ^ k)
    (x : ArtinSoluble.Iwasawa O G) : φ x ∈ S := by
  rw [← SetLike.mem_coe, ← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hp1 : ((B.p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
  obtain ⟨U, hU⟩ := h3 k
  have hlev : ∀ L : ArtinSoluble.Iwasawa.Level O U, ∃ x' : ArtinSoluble.Iwasawa O G, ArtinSoluble.Iwasawa.proj U x' = L ∧ φ x' ∈ S := by
    intro L
    induction L using ArtinSoluble.Iwasawa.Level.induction with
    | single g a =>
      refine ⟨algebraMap O (ArtinSoluble.Iwasawa O G) a * ArtinSoluble.Iwasawa.of O g, ?_, ?_⟩
      · rw [map_mul, ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.single_mul_single]
        simp
      · rw [map_mul]
        exact S.mul_mem (h1 a) (h2 g)
    | add L1 L2 h1 h2 =>
      obtain ⟨x1, e1, m1⟩ := h1
      obtain ⟨x2, e2, m2⟩ := h2
      exact ⟨x1 + x2, by rw [map_add, e1, e2], by rw [map_add]; exact S.add_mem m1 m2⟩
  obtain ⟨x', e', m'⟩ := hlev (ArtinSoluble.Iwasawa.proj U x)
  refine ⟨φ x', m', ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt (hU _ (by rw [map_sub, e', sub_self])) hk

theorem monoidAlgebra_ringHom_mem_subring {R : Type*} [CommRing R] {G : Type*} [CommMonoid G] (S : Subring (Ql B.p))
    (f : MonoidAlgebra R G →+* Ql B.p) (h1 : ∀ a : R, f (algebraMap R _ a) ∈ S)
    (h2 : ∀ g, f (MonoidAlgebra.of R G g) ∈ S) (s : MonoidAlgebra R G) : f s ∈ S := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | single d a =>
    have : MonoidAlgebra.single d a = algebraMap R (MonoidAlgebra R G) a * MonoidAlgebra.of R G d := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
        MonoidAlgebra.single_mul_single, one_mul, mul_one]; rfl
    rw [this, map_mul]
    exact S.mul_mem (h1 a) (h2 d)

variable {D : Datum B} {c : Coef B}

theorem levelEvaluation_mem_cyclotomicIntegers {χ : Arith D} {N : ℕ} (hN : 0 < N) (hμ : ∀ g, ((χ.μ g : (Ql B.p)ˣ) : Ql B.p) ^ N = 1)
    (hδ : ∀ g, ((χ.δ g : (Ql B.p)ˣ) : Ql B.p) ^ N = 1) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hf : EvS χ n f)
    (s : LevelWeightDiamondAlgebra D c n) : f s ∈ Oof B (CyclotomicCoefficientField c N) := by
  have hcl : IsClosed (Oof B (CyclotomicCoefficientField c N) : Set (Ql B.p)) := (compact_Oof _).isClosed
  have hW : IsIwasawaCharacterExtension χ (f.comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))) := hf.1
  have h1 : ∀ a : WeightIwasawaAlgebra D c, f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a) ∈ Oof B (CyclotomicCoefficientField c N) := fun a =>
    iwasawa_ringHom_mem_closedSubring (O := c.O) (G := WeightGroup D) _ hcl (f.comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)))
      (fun o => by rw [hW.1 o]; exact O_mem c N o) (fun g => by
        rw [show (ArtinSoluble.Iwasawa.of c.O g : WeightIwasawaAlgebra D c) = gl g from rfl, hW.2.1 g]; exact mem_Oof_of_pow_eq_one c hN (hμ g)) hW.2.2 a
  exact monoidAlgebra_ringHom_mem_subring (R := WeightIwasawaAlgebra D c) (G := DiamondGroupModPow D n) _ f h1 (fun d => by
    show f (LevelWeightDiamondAlgebra.of D c d) ∈ Oof B (CyclotomicCoefficientField c N)
    rw [hf.2 d]
    exact mem_Oof_of_pow_eq_one c hN (hδ _)) s

end ArtinGaloisProofs.LimitPointExistence
