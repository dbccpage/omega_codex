import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGeneratorsUnit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGenerators

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem existsUnique_gen_top_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) : ∃! ν, T.Gen ⊤ O ν :=
  ((hG X A T ⊤ isOpen_coe_top_subgroup_atEveryPrime).2.2.2.2.2.1 O).2

def canonicalCuspGeneratorAtEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (hF : T.Full) (c : Fin X.n) : X.F :=
  (existsUnique_gen_top_atEveryPrime hG T (cuspGroupPlaceAtEveryPrime T hF c)).exists.choose

theorem canonicalCuspGenerator_gen_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (hF : T.Full) (c : Fin X.n) :
    T.Gen ⊤ (cuspGroupPlaceAtEveryPrime T hF c) (canonicalCuspGeneratorAtEveryPrime hG T hF c) := (existsUnique_gen_top_atEveryPrime hG T (cuspGroupPlaceAtEveryPrime T hF c)).exists.choose_spec

theorem canonicalCuspGenerator_stab_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (hF : T.Full) (c : Fin X.n) (g : X.F) :
    g ∈ Cyc (canonicalCuspGeneratorAtEveryPrime hG T hF c) ↔ g ∈ Cyc (X.x c) := by
  rw [(canonicalCuspGenerator_gen_atEveryPrime hG T hF c).1 g, cuspGroupPlace_spec_atEveryPrime]
  exact ⟨fun h => h.2, fun h => ⟨Subgroup.mem_top _, h⟩⟩

theorem canonicalCuspGenerator_ne_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (hF : T.Full) (c : Fin X.n) (hx : X.x c ≠ 1) :
    canonicalCuspGeneratorAtEveryPrime hG T hF c ≠ 1 := by
  intro h
  have := (canonicalCuspGenerator_stab_atEveryPrime hG T hF c (X.x c)).2 (self_mem_cyc₅ _)
  rw [h] at this
  exact hx (eq_one_of_mem_cyc_one₃_atEveryPrime this)

theorem overC_cuspGroupPlace_of_canonicalCuspGenerator_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (hF : T.Full)
    (hcl : ∀ (c c' : Fin X.n) (t t' d : X.F), d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) → d ∈ Cyc (t' * X.x c' * t'⁻¹) →
      c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c)) (c : Fin X.n) (hx : X.x c ≠ 1)
    {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = X.x c) {h : ℤ_[p]}
    (hh : e (Multiplicative.ofAdd h) = canonicalCuspGeneratorAtEveryPrime hG T hF c) :
    T.BranchRepsOverCusp ⊤ (1 * X.x c * 1⁻¹) {cuspGroupPlaceAtEveryPrime T hF c} (fun _ => h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro O hO
    rw [Finset.mem_singleton] at hO
    subst hO
    exact ⟨canonicalCuspGeneratorAtEveryPrime hG T hF c, 1, Subgroup.mem_top _, canonicalCuspGenerator_gen_atEveryPrime hG T hF c, canonicalCuspGenerator_ne_atEveryPrime hG T hF c hx, e, he,
      by simp [he1], hh⟩
  · intro O hO O' hO' d _ _
    rw [Finset.mem_singleton] at hO hO'
    rw [hO, hO']
  · intro O ν v _ hgen hν hmem
    obtain ⟨c', t, hst⟩ := exists_stabilizer_eq_cyc_conj_of_gen_ne_one_atEveryPrime T hF O hgen hν
    have hν' : ν ∈ Cyc (t * X.x c' * t⁻¹) := (hst ν).1 ((hgen.1 ν).1 (self_mem_cyc₅ ν)).2
    have hmem' : ν ∈ Cyc (v * X.x c * v⁻¹) := by simpa using hmem
    obtain ⟨hcc, -⟩ := hcl c' c t v ν hν hν' hmem'
    rw [hcc] at hst
    exact ⟨cuspGroupPlaceAtEveryPrime T hF c, Finset.mem_singleton_self _, t, Subgroup.mem_top _, mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj_atEveryPrime T hF O c t hst⟩

theorem additive_apply_zpow_eq_zsmul_atEveryPrime {G : Type} [AddCommGroup G] {f : X.F → G} (hf : ∀ a b, f (a * b) = f a + f b) (g : X.F) (k : ℤ) :
    f (g ^ k) = k • f g := by
  let L : X.F →* Multiplicative G :=
    { toFun := fun y => Multiplicative.ofAdd (f y)
      map_one' := by rw [additive_map_one_eq_zero_atEveryPrime hf]; rfl
      map_mul' := fun a b => by rw [hf]; rfl }
  have := map_zpow L g k
  exact congrArg Multiplicative.toAdd this

theorem exists_unit_pw_canonicalCuspGenerator_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hL : GaussPointLambdaExistsAtEveryPrime p) (hC : Cus_Cut_atEveryPrime p) (T : PreAtEveryPrime A) (hF : T.Full) (h2 : 2 ≤ X.n) :
    ∃ la : ℤ_[p]ˣ, ∀ c, IsPadicPower₃ p (X.x c) la (canonicalCuspGeneratorAtEveryPrime hG T.toPre0AtEveryPrime hF c) := by
  have hcl := (hC X A ⊤ isOpen_coe_top_subgroup_atEveryPrime).1
  have hx := cusp_generator_ne_one_of_two_le_atEveryPrime A hC h2
  obtain ⟨la, hla⟩ := (hL X A T ⊤ isOpen_coe_top_subgroup_atEveryPrime).2.1.exists
  have hex : ∀ c, ∃ e : Multiplicative ℤ_[p] →* X.F, Continuous e ∧ e (Multiplicative.ofAdd 1) = X.x c ∧
      e (Multiplicative.ofAdd la) = canonicalCuspGeneratorAtEveryPrime hG T.toPre0AtEveryPrime hF c := by
    intro c
    obtain ⟨e, he, he1, -⟩ := A.marked c
    obtain ⟨h, hh⟩ := exists_apply_ofAdd_eq_of_mem_cyc_atEveryPrime he he1 ((canonicalCuspGenerator_stab_atEveryPrime hG T.toPre0AtEveryPrime hF c _).1 (self_mem_cyc₅ _))
    have hov := overC_cuspGroupPlace_of_canonicalCuspGenerator_atEveryPrime hG T.toPre0AtEveryPrime hF hcl c (hx c) he he1 hh
    have hs := hla c 1 _ _ hov
    simp only [Finset.sum_singleton, Subgroup.relIndex_top_left, Nat.cast_one, one_mul] at hs
    exact ⟨e, he, he1, by rw [← hs, hh]⟩
  have hu : IsUnit la := by
    have : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.2 h2
    obtain ⟨c0⟩ := (inferInstance : Nonempty (Fin X.n))
    obtain ⟨c1, hc1⟩ := exists_ne c0
    obtain ⟨⟨l, hl, hl2⟩, -⟩ := exists_hom_and_form_with_cusp_values_atEveryPrime (A := A) hC _ (sum_single_sub_single_eq_zero_atEveryPrime c0 c1)
    have hla' : ∀ a b, l (a * b) = l a + l b := fun a b => hl.2 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
    have hl0 : l (X.x c0) = 1 := by rw [hl2]; simp [hc1.symm]
    have hlc : Continuous l := by
      have := hl.1
      rw [Subgroup.coe_top] at this
      exact continuousOn_univ.1 this
    obtain ⟨e, he, he1, hela⟩ := hex c0
    have hf := padicInt_additive_apply_eq_mul_apply_one (RingHom.id ℤ_[p]) continuous_id (fun u => l (e (Multiplicative.ofAdd u)))
      (hlc.comp (he.comp continuous_ofAdd)) (fun a b => by simp only [ofAdd_add, map_mul, hla']) la
    simp only [RingHom.id_apply, he1, hl0, mul_one, hela] at hf
    have hcl2 : IsClosed (l ⁻¹' {z : ℤ_[p] | ‖z‖ ≤ ‖la‖}) :=
      (isClosed_le continuous_norm continuous_const).preimage hlc
    have hsub : ((Subgroup.zpowers (canonicalCuspGeneratorAtEveryPrime hG T.toPre0AtEveryPrime hF c0) : Subgroup X.F) : Set X.F) ⊆
        l ⁻¹' {z : ℤ_[p] | ‖z‖ ≤ ‖la‖} := by
      rintro _ ⟨k, rfl⟩
      show ‖l (_ ^ k)‖ ≤ ‖la‖
      rw [additive_apply_zpow_eq_zsmul_atEveryPrime hla', hf, zsmul_eq_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
    have hx0 : X.x c0 ∈ closure ((Subgroup.zpowers (canonicalCuspGeneratorAtEveryPrime hG T.toPre0AtEveryPrime hF c0) : Subgroup X.F) : Set X.F) := by
      rw [← Subgroup.topologicalClosure_coe]
      exact (canonicalCuspGenerator_stab_atEveryPrime hG T.toPre0AtEveryPrime hF c0 _).2 (self_mem_cyc₅ _)
    have h3 := closure_minimal hsub hcl2 hx0
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hl0, norm_one] at h3
    exact PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) h3)
  refine ⟨hu.unit, fun c => ?_⟩
  obtain ⟨e, he, he1, hela⟩ := hex c
  exact ⟨e, he, he1, by rw [IsUnit.unit_spec]; exact hela⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
