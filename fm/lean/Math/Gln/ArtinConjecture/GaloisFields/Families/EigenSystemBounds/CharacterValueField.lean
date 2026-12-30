import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexRankBound
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem finite_range {G : Type} [Monoid G] {L : Type} [Field L] (μ : G →* Lˣ) (h : IsOfFinOrder μ) :
    (Set.range fun g => (μ g : L)).Finite := by
  obtain ⟨m, hm, hμ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine (Polynomial.nthRootsFinset m (1 : L)).finite_toSet.subset ?_
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe, Polynomial.mem_nthRootsFinset hm, ← Units.val_pow_eq_pow_val,
    show μ g ^ m = 1 from DFunLike.congr_fun hμ g, Units.val_one]

def characterValueField₂ (c : Coef B) (χ : Arith D) : IntermediateField ℚ_[B.p] (Ql B.p) :=
  c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] ((Set.range fun g => (χ.μ g : Ql B.p)) ∪ Set.range fun g => (χ.δ g : Ql B.p))

theorem finiteDimensional_characterValueField (c : Coef B) (χ : Arith D) (hμ : IsOfFinOrder χ.μ) : FiniteDimensional ℚ_[B.p] (characterValueField₂ c χ) := by
  have := c.fin
  have : Finite ↑((Set.range fun g => (χ.μ g : Ql B.p)) ∪ Set.range fun g => (χ.δ g : Ql B.p)) :=
    ((finite_range χ.μ hμ).union (finite_range χ.δ χ.fδ)).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[B.p])
    (S := (Set.range fun g => (χ.μ g : Ql B.p)) ∪ Set.range fun g => (χ.δ g : Ql B.p))
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact IntermediateField.finiteDimensional_sup _ _

theorem level_approx {O G L : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [CommRing L]
    (K : Subring L) (κ : O → L) (ν : G → L) (hκ : ∀ a, κ a ∈ K) (hν : ∀ g, ν g ∈ K) (U : OpenSubgroup G)
    (z : ArtinSoluble.Iwasawa.Level O U) :
    ∃ (y : ArtinSoluble.Iwasawa O G) (v : L), ArtinSoluble.Iwasawa.proj U y = z ∧ v ∈ K ∧
      ∀ f : ArtinSoluble.Iwasawa O G →+* L, (∀ a, f (algebraMap O _ a) = κ a) → (∀ g, f (ArtinSoluble.Iwasawa.of O g) = ν g) → f y = v := by
  induction z using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    refine ⟨algebraMap O _ a * ArtinSoluble.Iwasawa.of O g, κ a * ν g, ?_, mul_mem (hκ a) (hν g), fun f h1 h2 => ?_⟩
    · rw [map_mul, AlgHom.commutes,
        show ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of O g) = MonoidAlgebra.single (g : G ⧸ U.toSubgroup) (1 : O) from rfl,
        ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    · rw [map_mul, h1, h2]
  | add x y hx hy =>
    obtain ⟨a, u, ha, hu, ha'⟩ := hx
    obtain ⟨b, v, hb, hv, hb'⟩ := hy
    exact ⟨a + b, u + v, by rw [map_add, ha, hb], add_mem hu hv, fun f h1 h2 => by rw [map_add, ha' f h1 h2, hb' f h1 h2]⟩

theorem gen_approx {O G L : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [NormedField L]
    (K : Subring L) (κ : O → L) (ν : G → L) (hκ : ∀ a, κ a ∈ K) (hν : ∀ g, ν g ∈ K)
    (f f' : ArtinSoluble.Iwasawa O G →+* L) (h1 : ∀ a, f (algebraMap O _ a) = κ a) (h1' : ∀ a, f' (algebraMap O _ a) = κ a)
    (h2 : ∀ g, f (ArtinSoluble.Iwasawa.of O g) = ν g) (h2' : ∀ g, f' (ArtinSoluble.Iwasawa.of O g) = ν g) (ε : ℝ)
    (hU : ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ε)
    (hU' : ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f' x‖ ≤ ε) (x : ArtinSoluble.Iwasawa O G) :
    ∃ v ∈ K, ‖f x - v‖ ≤ ε ∧ ‖f' x - v‖ ≤ ε := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨U', hU'⟩ := hU'
  obtain ⟨y, v, hy, hv, hev⟩ := level_approx K κ ν hκ hν (U ⊓ U') (ArtinSoluble.Iwasawa.proj (U ⊓ U') x)
  have h0 : ArtinSoluble.Iwasawa.proj (U ⊓ U') (x - y) = 0 := by rw [map_sub, hy, sub_self]
  refine ⟨v, hv, ?_, ?_⟩
  · have := hU (x - y) (by rw [← ArtinSoluble.Iwasawa.transition_proj (inf_le_left : U ⊓ U' ≤ U), h0, map_zero])
    rwa [map_sub, hev f h1 h2] at this
  · have := hU' (x - y) (by rw [← ArtinSoluble.Iwasawa.transition_proj (inf_le_right : U ⊓ U' ≤ U'), h0, map_zero])
    rwa [map_sub, hev f' h1' h2'] at this

theorem exists_characterValueField_approx (χ : Arith D) {f f' : WeightIwasawaAlgebra D c →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) (hf' : IsIwasawaCharacterExtension χ f') (x : WeightIwasawaAlgebra D c)
    (k : ℕ) : ∃ v ∈ characterValueField₂ c χ, ‖f x - v‖ ≤ ((B.p : ℝ)⁻¹) ^ k ∧ ‖f' x - v‖ ≤ ((B.p : ℝ)⁻¹) ^ k :=
  gen_approx (characterValueField₂ c χ).toSubalgebra.toSubring (fun a : c.O => (a : Ql B.p)) (fun g => (χ.μ g : Ql B.p))
    (fun a => le_sup_left (a := c.Ep) a.2.1)
    (fun g => le_sup_right (a := c.Ep) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨g, rfl⟩)))
    f f' hf.1 hf'.1 hf.2.1 hf'.2.1 _ (hf.2.2 k) (hf'.2.2 k) x

theorem extension_mem_characterValueField (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {f : WeightIwasawaAlgebra D c →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) (x : WeightIwasawaAlgebra D c) :
    f x ∈ characterValueField₂ c χ := by
  have := finiteDimensional_characterValueField c χ hμ
  have : FiniteDimensional ℚ_[B.p] (characterValueField₂ c χ).toSubalgebra.toSubmodule := this
  have hcl : IsClosed ((characterValueField₂ c χ).toSubalgebra.toSubmodule : Set (Ql B.p)) := Submodule.closed_of_finiteDimensional _
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hp : ((B.p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp
  obtain ⟨v, hv, h, -⟩ := exists_characterValueField_approx χ hf hf x k
  exact ⟨v, hv, by rw [dist_eq_norm]; exact lt_of_le_of_lt h hk⟩

theorem characterExtension_unique (χ : Arith D) {f f' : WeightIwasawaAlgebra D c →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) (hf' : IsIwasawaCharacterExtension χ f') : f = f' := by
  ext x
  by_contra hne
  have hp : ((B.p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 hne)) hp
  obtain ⟨v, -, h, h'⟩ := exists_characterValueField_approx χ hf hf' x k
  have : ‖f x - f' x‖ ≤ ((B.p : ℝ)⁻¹) ^ k := by
    rw [show f x - f' x = (f x - v) + -(f' x - v) by ring]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h (by rwa [norm_neg]))
  linarith

theorem levelRing_induction_on {n : ℕ} {P : LevelWeightDiamondAlgebra D c n → Prop} (x : LevelWeightDiamondAlgebra D c n)
    (single : ∀ (d : DiamondGroupModPow D n) (a : WeightIwasawaAlgebra D c), P (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a * LevelWeightDiamondAlgebra.of D c d))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    have h := single 1 0
    rw [map_zero, zero_mul] at h
    exact h
  | add x y hx hy => exact add x y hx hy
  | single d a =>
    have e : (MonoidAlgebra.single d a : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) =
        algebraMap (WeightIwasawaAlgebra D c) _ a * MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d := by
      rw [← Algebra.smul_def]; simp [MonoidAlgebra.smul_single]
    exact (congrArg P e).mpr (single d a)

theorem evaluation_mem_characterValueField (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {n : ℕ} {g : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hg : EvS χ n g)
    (x : LevelWeightDiamondAlgebra D c n) : g x ∈ characterValueField₂ c χ := by
  induction x using levelRing_induction_on with
  | single d a =>
    rw [map_mul, hg.2]
    refine mul_mem (extension_mem_characterValueField χ hμ hg.1 a) (le_sup_right (a := c.Ep) ?_)
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨_, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem characterEvaluation_unique₂ (χ : Arith D) {n : ℕ} {g g' : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hg : EvS χ n g) (hg' : EvS χ n g') :
    g = g' := by
  ext x
  induction x using levelRing_induction_on with
  | single d a =>
    rw [map_mul, map_mul, hg.2, hg'.2, ← RingHom.comp_apply g, characterExtension_unique χ hg.1 hg'.1, RingHom.comp_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem degree_le (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {n r : ℕ} {g : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hg : EvS χ n g)
    (M : Matrix (Fin r) (Fin r) (LevelWeightDiamondAlgebra D c n)) (x : Ql B.p) (hx : (M.map g).charpoly.eval x = 0) :
    Module.finrank ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] {x}) ≤ Module.finrank ℚ_[B.p] (characterValueField₂ c χ) * r := by
  set E := characterValueField₂ c χ with hE
  have := finiteDimensional_characterValueField c χ hμ
  let M' : Matrix (Fin r) (Fin r) E := fun a b => ⟨g (M a b), evaluation_mem_characterValueField χ hμ hg _⟩
  have hM : M.map g = M'.map (algebraMap E (Ql B.p)) := rfl
  have hr : Polynomial.aeval x M'.charpoly = 0 := by
    rw [hM, Matrix.charpoly_map, Polynomial.eval_map] at hx
    rw [Polynomial.aeval_def]; exact hx
  have hi : IsIntegral E x := ⟨M'.charpoly, M'.charpoly_monic, hr⟩
  have : FiniteDimensional E (IntermediateField.adjoin E {x}) := IntermediateField.adjoin.finiteDimensional hi
  have hd : Module.finrank E (IntermediateField.adjoin E {x}) ≤ r := by
    rw [IntermediateField.adjoin.finrank hi]
    refine le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd E x hr) M'.charpoly_monic.ne_zero) ?_
    simp
  let X := (IntermediateField.adjoin E ({x} : Set (Ql B.p))).restrictScalars ℚ_[B.p]
  have hle : IntermediateField.adjoin ℚ_[B.p] {x} ≤ X :=
    IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.subset_adjoin E {x} hy
  have : FiniteDimensional ℚ_[B.p] (IntermediateField.adjoin E {x}) := FiniteDimensional.trans ℚ_[B.p] E _
  have : FiniteDimensional ℚ_[B.p] X.toSubalgebra.toSubmodule := this
  refine le_trans (Submodule.finrank_mono (s := (IntermediateField.adjoin ℚ_[B.p] {x}).toSubalgebra.toSubmodule)
    (t := X.toSubalgebra.toSubmodule) hle) ?_
  show Module.finrank ℚ_[B.p] (IntermediateField.adjoin E {x}) ≤ _
  rw [← Module.finrank_mul_finrank ℚ_[B.p] E (IntermediateField.adjoin E {x})]
  exact Nat.mul_le_mul_left _ hd

end ArtinGaloisProofs.ComplexRankBound
