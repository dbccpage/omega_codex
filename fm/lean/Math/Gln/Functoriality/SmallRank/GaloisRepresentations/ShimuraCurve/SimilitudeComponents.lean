import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.ArchimedeanData
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.QuadraticExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.RightTranslationTrace
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Valuations
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2 θ pw IsSplitPlaceEmbedding U2)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs Opp)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsDiagonalGL2₂
variable {d : CMQuaternionData}

theorem far_ne {s w : Pl d.K} (h : Far {s} w) : s ≠ w ∧ s ≠ conjPlace d.K w := by
  obtain ⟨s', hs', h⟩ := h
  obtain rfl := Finset.mem_singleton.1 hs'
  obtain ⟨p, hp, hw⟩ := _root_.UnitarySimilitudeShimura.FromSplitPrimes.exists_prime_mem_asIdeal w
  exact ⟨by rintro rfl; exact h p hp hw hw, by rintro rfl; exact h p hp hw ((DefiniteUnitaryGroup.nat_c w p).2 hw)⟩

theorem far_opp {s w : Pl d.K} (h : Far {s} w) : ¬ Opp d.E₀ w s ∧ ¬ Opp d.E₀ w (conjPlace d.K s) := by
  obtain ⟨s', hs', h⟩ := h
  obtain rfl := Finset.mem_singleton.1 hs'
  exact ⟨fun ⟨⟨p, hp, a, b⟩, _⟩ => h p hp a b, fun ⟨⟨p, hp, a, b⟩, _⟩ => h p hp a ((DefiniteUnitaryGroup.nat_c _ p).1 b)⟩

theorem not_opp (E₀ : Fld) (w : Pl d.K) : ¬ Opp E₀ w w := fun ⟨_, _, a, _, b⟩ => b a

abbrev scQ (ν : (RationalFiniteAdeles d.K)ˣ) : FiniteAdelicGL2 d.K := GeneralLinearGroup.scalar _ (Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom ν)

theorem cp_scQ_eq_scalar (ν : (RationalFiniteAdeles d.K)ˣ) (u : Pl d.K) : (SimpleTraceFormula.cp u (scQ ν)).val = Matrix.scalar _ (((ν : RationalFiniteAdeles d.K) : Ad d.K) u) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [SimpleTraceFormula.cp, GeneralLinearGroup.scalar, scQ]; rfl
  · simp [SimpleTraceFormula.cp, GeneralLinearGroup.scalar, scQ, h]

theorem component_eq_twist_mul_scalar {g : FiniteAdelicGL2 d.K} {ν : (RationalFiniteAdeles d.K)ˣ} (h : S2 d g ν) {u w : Pl d.K} (e : conjPlace d.K w = u) :
    SimpleTraceFormula.cp u g = QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw d.C e (SimpleTraceFormula.cp w g) * SimpleTraceFormula.cp u (scQ ν) := by
  conv_lhs => rw [← h]
  rw [map_mul, QuaternionJacquetLanglands.UnitaryQuadraticExtension.localComponent_unitaryInvolution d.C e]

theorem s2_one {g : FiniteAdelicGL2 d.K} (h : S2 d g 1) {u w : Pl d.K} (e : conjPlace d.K w = u) :
    SimpleTraceFormula.cp u g = QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw d.C e (SimpleTraceFormula.cp w g) := by
  rw [component_eq_twist_mul_scalar h e]; simp [scQ]

theorem g_ext {g g' : G2 d} (h : ∀ u, p2 d u g = p2 d u g') : g = g' :=
  Subtype.ext (QuaternionJacquetLanglands.QuaternionStrongApproximation.finiteAdelicGL2_ext h)

variable {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)

theorem decomposition_awayInclusion_eq (x : H2 d s) : t.eG (t.iH x) = (x, 1) := by simp [InvolutiveAlgebraData.Tr.iH]
theorem decomposition_localInclusion_eq (x : A.LocalAlgebraUnits) : t.eG (t.iA x) = (1, x) := by simp [InvolutiveAlgebraData.Tr.iA]
theorem decomposition_localInclusion_GL2 (x : GLw s 2) : t.eΓ (t.iA' x) = (1, x) := by simp [InvolutiveAlgebraData.Tr.iA']

theorem iH_eq {δ : A.G} (h : (t.eG δ).2 = 1) : t.iH (t.eG δ).1 = δ := by
  apply t.eG.injective
  rw [decomposition_awayInclusion_eq]; exact Prod.ext rfl h.symm

theorem pr_eq_one_of_eG_snd_eq_one {δ : A.G} (h : (t.eG δ).2 = 1) : pr A.B s (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B).val = 1 := by
  have := t.G_s δ
  rw [h] at this
  exact (congrArg Units.val this).symm

theorem localComponent_eq_component_decomposition (δ : A.G) {u : Pl d.K} (h : u ≠ s) (h' : u ≠ conjPlace d.K s) :
    HilbertGaloisRepresentation.TwistedShimuraCohomology.cw (A.ψ u h h') δ = (p2 d u (t.eG δ).1.1).val := (t.G_u δ u h h').symm

theorem pr_cPl_eq_tmul_one {δ : A.G} (h : (t.eG δ).2 = 1) {a : Ew d.K (conjPlace d.K s)}
    (ha : (p2 d (conjPlace d.K s) (t.eG δ).1.1).val = Matrix.scalar _ a) :
    pr A.B (conjPlace d.K s) (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B).val = a ⊗ₜ[d.K] (1 : A.B) := by
  obtain ⟨ν, hν⟩ := δ.2
  have h2 := (t.G_ν δ ν).1 hν
  have h3 := component_eq_twist_mul_scalar h2 (rfl : conjPlace d.K s = conjPlace d.K s)
  have h4 : SimpleTraceFormula.cp s (t.eG δ).1.1.1 = 1 := (t.eG δ).1.2
  rw [h4, map_one, one_mul] at h3
  have h5 : a = ((ν : RationalFiniteAdeles d.K) : Ad d.K) (conjPlace d.K s) := by
    have := congrArg (fun m : GLw (conjPlace d.K s) 2 => m.val 0 0) h3
    simp only [cp_scQ_eq_scalar] at this
    have h6 := congrFun (congrFun ha 0) 0
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at this h6
    exact h6.symm.trans this
  have := congrArg (pr A.B (conjPlace d.K s)) (HilbertGaloisRepresentation.TwistedShimuraCohomology.auxiliary_characterisation.1 hν)
  rw [map_mul, pr_dag_twisted A.C rfl, pr_eq_one_of_eG_snd_eq_one t h, localDagger_one_t, one_mul, localComponent_tmul] at this
  rw [this, h5]

end HilbertGaloisRepresentation.IsDiagonalGL2₂

open UnitarySimilitudeShimura (HFn hk subgroupFixedVectors rt EigV DoubleCosetFunctions)
namespace HilbertGaloisRepresentation.IsDiagonalGL2₂
section abs
variable {G Γ H : Type} [Group G] [Group Γ] [Group H] (j : Γ →* G) (Δ L : Subgroup G) (f : Γ → ℂ)

def InDoubleCosetImage (g : G) : Prop := ∃ δ ∈ Δ, ∃ u, ∃ k ∈ L, g = δ * j u * k

def ye (g : G) : ℂ := if h : InDoubleCosetImage j Δ L g then f h.choose_spec.2.choose else 0

variable {j Δ L f}
def IsWellDefinedExtension (j : Γ →* G) (Δ L : Subgroup G) (f : Γ → ℂ) : Prop :=
  ∀ δ ∈ Δ, ∀ k ∈ L, ∀ u u', δ * j u * k = j u' → f u' = f u

theorem ye_mul_mul_eq (W : IsWellDefinedExtension j Δ L f) {δ k : G} {u : Γ} (hδ : δ ∈ Δ) (hk : k ∈ L) : ye j Δ L f (δ * j u * k) = f u := by
  have h : InDoubleCosetImage j Δ L (δ * j u * k) := ⟨δ, hδ, u, k, hk, rfl⟩
  have key : ∀ δ₁ u₁ k₁, δ₁ ∈ Δ → k₁ ∈ L → δ * j u * k = δ₁ * j u₁ * k₁ → f u₁ = f u := fun δ₁ u₁ k₁ h1 h3 h4 => by
    refine W (δ₁⁻¹ * δ) (mul_mem (inv_mem h1) hδ) (k * k₁⁻¹) (mul_mem hk (inv_mem h3)) u u₁ ?_
    calc δ₁⁻¹ * δ * j u * (k * k₁⁻¹) = δ₁⁻¹ * (δ * j u * k) * k₁⁻¹ := by group
      _ = j u₁ := by rw [h4]; group
  rw [ye, dif_pos h]
  exact key _ _ _ h.choose_spec.1 h.choose_spec.2.choose_spec.choose_spec.1 h.choose_spec.2.choose_spec.choose_spec.2

theorem ye_eq_zero_of_not_inS {g : G} (h : ¬ InDoubleCosetImage j Δ L g) : ye j Δ L f g = 0 := by rw [ye, dif_neg h]

theorem ye_apply_map (W : IsWellDefinedExtension j Δ L f) (u : Γ) : ye j Δ L f (j u) = f u := by
  have := ye_mul_mul_eq (u := u) W (one_mem Δ) (one_mem L)
  simpa using this

theorem ye_mul_left (W : IsWellDefinedExtension j Δ L f) {δ : G} (hδ : δ ∈ Δ) (x : G) : ye j Δ L f (δ * x) = ye j Δ L f x := by
  by_cases h : InDoubleCosetImage j Δ L x
  · obtain ⟨δ₁, h1, u, k, hk, rfl⟩ := h
    rw [ye_mul_mul_eq W h1 hk, show δ * (δ₁ * j u * k) = δ * δ₁ * j u * k by group, ye_mul_mul_eq W (mul_mem hδ h1) hk]
  · rw [ye_eq_zero_of_not_inS h, ye_eq_zero_of_not_inS]
    rintro ⟨δ₁, h1, u, k, hk, e⟩
    exact h ⟨δ⁻¹ * δ₁, mul_mem (inv_mem hδ) h1, u, k, hk, by
      rw [show δ⁻¹ * δ₁ * j u * k = δ⁻¹ * (δ₁ * j u * k) by group, ← e]; group⟩

theorem ye_mul_right (W : IsWellDefinedExtension j Δ L f) {k : G} (hk : k ∈ L) (x : G) : ye j Δ L f (x * k) = ye j Δ L f x := by
  by_cases h : InDoubleCosetImage j Δ L x
  · obtain ⟨δ₁, h1, u, k₁, hk₁, rfl⟩ := h
    rw [ye_mul_mul_eq W h1 hk₁, mul_assoc, ye_mul_mul_eq W h1 (mul_mem hk₁ hk)]
  · rw [ye_eq_zero_of_not_inS h, ye_eq_zero_of_not_inS]
    rintro ⟨δ₁, h1, u, k₁, hk₁, e⟩
    exact h ⟨δ₁, h1, u, k₁ * k⁻¹, mul_mem hk₁ (inv_mem hk), by rw [← mul_assoc, ← e]; group⟩

variable {I : H →* Γ} {pk : G →* H}

theorem ye_translate_eq_zero_or_eq (W : IsWellDefinedExtension j Δ L f) (hc : ∀ k ∈ L, ∀ h, k * j (I h) * k⁻¹ = j (I (pk k * h * (pk k)⁻¹)))
    (hf : ∀ k ∈ L, ∀ x, f (x * I (pk k)⁻¹) = f x) (x : G) :
    (∀ h, ye j Δ L f (x * j (I h)) = 0) ∨ ∃ u', ∀ h, ye j Δ L f (x * j (I h)) = f (u' * I h) := by
  by_cases hx : InDoubleCosetImage j Δ L x
  · obtain ⟨δ, hδ, u, k, hk, rfl⟩ := hx
    refine Or.inr ⟨u * I (pk k), fun h => ?_⟩
    have e : δ * j u * k * j (I h) = δ * j (u * I (pk k * h * (pk k)⁻¹)) * k := by
      rw [map_mul j, ← hc k hk]; group
    rw [e, ye_mul_mul_eq W hδ hk, map_mul, map_mul, ← mul_assoc, ← mul_assoc]
    exact hf k hk _
  · refine Or.inl fun h => ye_eq_zero_of_not_inS fun ⟨δ, hδ, u, k, hk, e⟩ => hx ?_
    refine ⟨δ, hδ, u * (I (pk k * h * (pk k)⁻¹))⁻¹, k, hk, ?_⟩
    have e1 : j (u * (I (pk k * h * (pk k)⁻¹))⁻¹) = j u * (k * j (I h) * k⁻¹)⁻¹ := by
      rw [map_mul, map_inv, hc k hk]
    rw [e1, show x = x * j (I h) * (j (I h))⁻¹ by group, e]; group

theorem rightTranslation_apply₆ {G : Type} [Group G] (g x : G) (y : G → ℂ) : rt G g y x = y (x * g) := rfl

theorem hecke_extensionByZero_eq_smul (W : IsWellDefinedExtension j Δ L f) (hc : ∀ k ∈ L, ∀ h, k * j (I h) * k⁻¹ = j (I (pk k * h * (pk k)⁻¹)))
    (hf : ∀ k ∈ L, ∀ x, f (x * I (pk k)⁻¹) = f x) {K : Subgroup H} {φ : H → ℤ} (hφ : HFn K φ) {a : ℂ}
    (h : hk K ((rt Γ).comp I) φ f = a • f) :
    hk K ((rt G).comp (j.comp I)) φ (ye j Δ L f) = a • ye j Δ L f := by
  have key : ∀ {X : Type} [Group X] (i : H →* X) (y : X → ℂ) (x : X), hk K ((rt X).comp i) φ y x =
      ∑ δ ∈ hφ.2.toFinset, (φ δ.out : ℂ) * y (x * i δ.out) := fun {X} _ i y x => by
    rw [hk, finsum_eq_sum_of_support_subset (s := hφ.2.toFinset)]
    · simp [rightTranslation_apply₆, LinearMap.sum_apply, Finset.sum_apply]
    · intro δ hδ
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      intro e
      exact hδ (by simp [e])
  funext x
  have h1 : ye j Δ L f x = ye j Δ L f (x * j (I 1)) := by simp
  rw [key, Pi.smul_apply, h1]
  rcases ye_translate_eq_zero_or_eq W hc hf x with h0 | ⟨u', hu⟩
  · simp only [MonoidHom.comp_apply, h0]; simp
  · have := congrFun h u'
    rw [key] at this
    simp only [MonoidHom.comp_apply, hu, Pi.smul_apply] at *
    simpa using this

end abs
end HilbertGaloisRepresentation.IsDiagonalGL2₂
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2 θ pw IsSplitPlaceEmbedding U2)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs Opp)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open HilbertGaloisRepresentation.TwistedShimuraCohomology (isTwistedLocalAtPlace_iff₂ cw)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsDiagonalGL2₂
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)

theorem sc_inj {u : Pl d.K} {a b : Ew d.K u} (h : (Matrix.scalar (Fin 2) a) = Matrix.scalar (Fin 2) b) : a = b := by
  simpa using congrFun (congrFun h 0) 0

theorem tmul_one_injective_localAlgebra {u : Pl d.K} {a b : Ew d.K u} (h : (a ⊗ₜ[d.K] (1 : A.B) : LocalAlgebraAt A.B u) = b ⊗ₜ[d.K] (1 : A.B)) : a = b :=
  (algebraMap (Ew d.K u) (LocalAlgebraAt A.B u)).injective h

theorem psi_tmul {u : Pl d.K} (ψ : Spl A.B 2 u) (a : Ew d.K u) : ψ (a ⊗ₜ[d.K] (1 : A.B)) = Matrix.scalar _ a := by
  have := ψ.commutes a
  rw [Algebra.TensorProduct.algebraMap_apply] at this
  rw [Algebra.algebraMap_self_apply] at this
  rw [this, Matrix.algebraMap_eq_diagonal]; rfl

theorem iH_val (x : H2 d s) (z : Ad d.K) (hz : ∀ u, (p2 d u x.1).val = Matrix.scalar _ (z u)) :
    (t.iH x).1.val = z ⊗ₜ[d.K] (1 : A.B) := by
  have h2 : (t.eG (t.iH x)) = (x, 1) := decomposition_awayInclusion_eq t x
  have e2 : (t.eG (t.iH x)).2 = 1 := by rw [h2]
  have e1 : (t.eG (t.iH x)).1 = x := by rw [h2]
  refine SimpleTraceFormula.DivisionAlgebraAdeles.ext_localProj fun u => ?_
  rw [localComponent_tmul]
  by_cases hs : u = s
  · subst hs
    have : z u = 1 := by
      have h3 : (p2 d u x.1).val = 1 := congrArg Units.val x.2
      rw [hz] at h3
      exact sc_inj (d := d) (h3.trans (by simp))
    rw [pr_eq_one_of_eG_snd_eq_one t e2, this]; rfl
  by_cases hc : u = conjPlace d.K s
  · subst hc
    exact pr_cPl_eq_tmul_one t e2 (by rw [e1]; exact hz _)
  · apply (A.ψ u hs hc).injective
    rw [psi_tmul (A := A), ← hz u]
    have := localComponent_eq_component_decomposition t (t.iH x) hs hc
    rw [e1] at this
    exact this

theorem decomposition_of_localAtPlace {w : Pl d.K} (hf : s ≠ w ∧ s ≠ conjPlace d.K w) {δ : A.G} (hA : HilbertGaloisRepresentation.TwistedShimuraCohomology.IsTwistedLocalAtPlace w δ) : (t.eG δ).2 = 1 ∧
    S2 d (t.eG δ).1.1.1 1 ∧ ∀ u, u ≠ w → u ≠ conjPlace d.K w → p2 d u (t.eG δ).1.1 = 1 := by
  obtain ⟨h1, h2⟩ := isTwistedLocalAtPlace_iff₂.1 hA
  have e2 : (t.eG δ).2 = 1 := by
    rw [t.G_s]; exact Units.ext (h2 s hf.1 hf.2)
  have e3 := (t.G_ν δ 1).1 h1
  refine ⟨e2, e3, fun u hu hu' => ?_⟩
  by_cases hs : u = s
  · subst hs; exact (t.eG δ).1.2
  by_cases hc : u = conjPlace d.K s
  · subst hc
    have := s2_one e3 (rfl : conjPlace d.K s = conjPlace d.K s)
    rw [show SimpleTraceFormula.cp s (t.eG δ).1.1.1 = 1 from (t.eG δ).1.2, map_one] at this
    exact this
  · apply Units.ext
    rw [← localComponent_eq_component_decomposition t δ hs hc]
    show (A.ψ u hs hc) (pr A.B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B).val) = 1
    rw [h2 u hu hu', map_one]

theorem localAtPlace_awayInclusion {w : Pl d.K} (x : H2 d s) (h1 : S2 d x.1.1 1) (h2 : ∀ u, u ≠ w → u ≠ conjPlace d.K w → p2 d u x.1 = 1) :
    HilbertGaloisRepresentation.TwistedShimuraCohomology.IsTwistedLocalAtPlace w (t.iH x) := by
  have h3 : (t.eG (t.iH x)) = (x, 1) := decomposition_awayInclusion_eq t x
  have e2 : (t.eG (t.iH x)).2 = 1 := by rw [h3]
  have e1 : (t.eG (t.iH x)).1 = x := by rw [h3]
  refine isTwistedLocalAtPlace_iff₂.2 ⟨(t.G_ν _ 1).2 (by rw [e1]; exact h1), fun u hu hu' => ?_⟩
  by_cases hs : u = s
  · subst hs; exact pr_eq_one_of_eG_snd_eq_one t e2
  by_cases hc : u = conjPlace d.K s
  · subst hc
    have := pr_cPl_eq_tmul_one t e2 (a := 1) (by
      have h4 := s2_one h1 (rfl : conjPlace d.K s = conjPlace d.K s)
      rw [show SimpleTraceFormula.cp s x.1.1 = 1 from x.2, map_one] at h4
      rw [e1]
      show (SimpleTraceFormula.cp _ x.1.1).val = _
      rw [h4]; simp)
    exact this
  · apply (A.ψ u hs hc).injective
    rw [map_one]
    have := localComponent_eq_component_decomposition t (t.iH x) hs hc
    rw [e1, h2 u hu hu'] at this
    exact this

variable {KH : Subgroup (H2 d s)} {KA : Subgroup A.LocalAlgebraUnits} {K' : Subgroup (GLw s 2)}

theorem H_K1 {x : H2 d s} (hx : x ∈ KH) : x.1 ∈ t.K₁' KH K' := by
  show t.eΓ x.1 ∈ KH.prod K'
  rw [t.Γ_H]; exact ⟨hx, one_mem _⟩

theorem K1_H {x : H2 d s} (h : x.1 ∈ t.K₁' KH K') : x ∈ KH := by
  have : t.eΓ x.1 ∈ KH.prod K' := h
  rw [t.Γ_H] at this; exact this.1

theorem c_scal {δ : A.G} (h : (t.eG δ).2 = 1) : ∃ a, (p2 d (conjPlace d.K s) (t.eG δ).1.1).val = Matrix.scalar _ a := by
  obtain ⟨ν, hν⟩ := δ.2
  have h3 := component_eq_twist_mul_scalar ((t.G_ν δ ν).1 hν) (rfl : conjPlace d.K s = conjPlace d.K s)
  rw [show SimpleTraceFormula.cp s (t.eG δ).1.1.1 = 1 from (t.eG δ).1.2, map_one, one_mul] at h3
  exact ⟨_, (congrArg Units.val h3).trans (cp_scQ_eq_scalar ν _)⟩

theorem good_of {w : Pl d.K} (h : w ≠ s) (h' : w ≠ conjPlace d.K s) (hf : Far {s} w) (kit : SimilitudeGroupFacts d) (hw : conjPlace d.K w ≠ w)
    (G : IsGoodSimilitudeLevel d (t.K₁' KH K') w) : HilbertGaloisRepresentation.TwistedShimuraCohomology.GoodAt d.E₀ (t.K₁ KH KA) (A.ψ w h h') := by
  have hne := far_ne hf
  have ho := far_opp hf
  refine ⟨fun δ hδ => ?_, fun δ hA h1 h2 => ?_, fun a δ ha hz => ?_⟩
  · have hx : (t.eG δ).1 ∈ KH := hδ.1
    have : _root_.UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (p2 d w (t.eG δ).1.1).val := ((UnitarySimilitudeShimura.LocalHeckeLift.mem_kos _).1 (G.1 _ (H_K1 t (K' := K') hx))).1
    rwa [← localComponent_eq_component_decomposition t δ h h'] at this
  · obtain ⟨a1, a2, a3⟩ := decomposition_of_localAtPlace t hne hA
    have hx : (t.eG δ).1 ∈ KH := by
      obtain ⟨i, hi, -, -, -, -⟩ := kit.inc w hw
      have hk : p2 d w (t.eG δ).1.1 ∈ KOs w 2 := by
        refine (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos _).2 ⟨?_, ?_⟩
        · rwa [← localComponent_eq_component_decomposition t δ h h']
        · have e : p2 d w (t.eG δ⁻¹).1.1 = (p2 d w (t.eG δ).1.1)⁻¹ := by
            rw [map_inv, Prod.fst_inv, Subgroup.coe_inv, map_inv]
          rw [← e, ← localComponent_eq_component_decomposition t δ⁻¹ h h']
          exact h2
      have e : (t.eG δ).1.1 = i (p2 d w (t.eG δ).1.1) := by
        refine g_ext fun u => ?_
        have I := hi (p2 d w (t.eG δ).1.1)
        by_cases hu : u = w
        · subst hu; exact I.1.symm
        by_cases hc : u = conjPlace d.K w
        · subst hc
          rw [show p2 d _ _ = _ from s2_one a2 (rfl : conjPlace d.K w = conjPlace d.K w),
            show p2 d _ (i _) = _ from s2_one I.2.1 (rfl : conjPlace d.K w = conjPlace d.K w)]
          exact congrArg _ I.1.symm
        · rw [a3 u hu hc, I.2.2 u hu hc]
      apply K1_H t (K' := K')
      rw [e]; exact G.2.1 i hi _ hk
    exact ⟨hx, by show (t.eG δ).2 ∈ KA; rw [a1]; exact one_mem _⟩
  · obtain ⟨z, hv, hc⟩ := hz
    have zs : z s = 1 := (hc s).trans (if_neg ho.1)
    have zc : z (conjPlace d.K s) = 1 := (hc _).trans (if_neg ho.2)
    have e2 : (t.eG δ).2 = 1 := by
      rw [t.G_s]; refine Units.ext ?_
      show pr A.B s (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B).val = 1
      rw [hv, localComponent_tmul, zs]; rfl
    have hc1 : (p2 d (conjPlace d.K s) (t.eG δ).1.1).val = 1 := by
      obtain ⟨b, hb⟩ := c_scal t e2
      have := pr_cPl_eq_tmul_one t e2 hb
      rw [hv, localComponent_tmul, zc] at this
      rw [hb, tmul_one_injective_localAlgebra (A := A) this.symm]; simp
    have hx : (t.eG δ).1.1 ∈ t.K₁' KH K' := G.2.2 a _ ha fun u => by
      by_cases hs : u = s
      · subst hs
        rw [if_neg ho.1, show p2 d _ _ = 1 from (t.eG δ).1.2]; simp
      by_cases hcc : u = conjPlace d.K s
      · subst hcc
        rw [if_neg ho.2, hc1]; simp
      · have := localComponent_eq_component_decomposition t δ hs hcc
        rw [← this]
        show (A.ψ u hs hcc) (pr A.B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B).val) = _
        rw [hv, localComponent_tmul, psi_tmul (A := A), hc]
        congr 1
    exact ⟨K1_H t hx, by show (t.eG δ).2 ∈ KA; rw [e2]; exact one_mem _⟩

theorem localComponentGL_awayInclusion {w : Pl d.K} (h : w ≠ s) (h' : w ≠ conjPlace d.K s) (x : H2 d s) :
    HilbertGaloisRepresentation.TwistedShimuraCohomology.cwG (A.ψ w h h') (t.iH x) = localProjection s w x := by
  refine Units.ext ?_
  have := localComponent_eq_component_decomposition t (t.iH x) h h'
  rw [show (t.eG (t.iH x)).1 = x by rw [decomposition_awayInclusion_eq]] at this
  exact this

theorem localComponentGL_localInclusion {w : Pl d.K} (h : w ≠ s) (h' : w ≠ conjPlace d.K s) (x : A.LocalAlgebraUnits) :
    HilbertGaloisRepresentation.TwistedShimuraCohomology.cwG (A.ψ w h h') (t.iA x) = 1 := by
  refine Units.ext ?_
  have := localComponent_eq_component_decomposition t (t.iA x) h h'
  rw [show (t.eG (t.iA x)).1 = 1 by rw [decomposition_localInclusion_eq]] at this
  exact this.trans (by simp)

end HilbertGaloisRepresentation.IsDiagonalGL2₂
namespace HilbertGaloisRepresentation
open HilbertGaloisRepresentation.IsDiagonalGL2₂
theorem gdT : GdT := by
  intro d s A t KH KA K' w h h' hs hw far kit
  have hcw : conjPlace d.K w ≠ w := (kit.cz w 1 hw one_ne_zero).1
  have hne := far_ne far
  have ho := far_opp far
  obtain ⟨i, hi, ic, pc, icm, iu⟩ := kit.inc w hcw
  refine ⟨good_of t h h' far kit hcw, ?_, fun a ha => ?_, fun q hq => ?_, fun q c hq hc => ?_, ?_⟩
  · exact ⟨i.codRestrict (p2 d s).ker fun g => (hi g).2.2 s hne.1 hne.2, fun g => hi g⟩
  · have ea : (p2 d s).ker.subtype.comp a = i := iu _ ha
    have hS : _root_.UnitarySimilitudeShimura.Cg.IsCommutingSplitting (localProjection s w) a := ⟨fun g => (ha g).1, fun g δ hδ =>
      Subtype.ext (by
        have := icm g δ.1 hδ
        rw [← ea] at this
        exact this)⟩
    refine ⟨Topology.IsEmbedding.subtypeVal.continuous_iff.2 (by
        show Continuous ((p2 d s).ker.subtype.comp a)
        rw [ea]; exact ic), pc.comp continuous_subtype_val, hS, fun g => ⟨localAtPlace_awayInclusion t (a g) (ha g).2.1 (ha g).2.2, ?_⟩,
      localComponentGL_awayInclusion t h h', localComponentGL_localInclusion t h h', fun G => ⟨hS.pa, hS.comm, fun g hg => ?_, fun δ hδ => ?_⟩⟩
    · show HilbertGaloisRepresentation.TwistedShimuraCohomology.cwG _ (t.iH (a g)) = g
      rw [localComponentGL_awayInclusion t h h']; exact (ha g).1
    · exact K1_H t (K' := K') (G.2.1 _ ha g hg)
    · exact G.1 _ (H_K1 t hδ)
  · obtain ⟨-, c, hc, -, -⟩ := kit.cz w q hw hq
    refine ⟨⟨c, Units.ext ((hc s).trans ?_)⟩, hc⟩
    rw [if_neg ho.1]; simp
  · obtain ⟨-, c0, -, descentField1, huq⟩ := kit.cz w q hw hq
    have e : c.1 = c0 := huq _ hc
    refine ⟨?_, Units.ext ((hc w).trans ?_), ?_, fun n u => ?_⟩
    · rw [Subgroup.mem_center_iff]
      intro y
      refine Subtype.ext ?_
      show y.1 * c.1 = c.1 * y.1
      rw [e]; exact (Subgroup.mem_center_iff.1 descentField1 y.1)
    · rw [if_neg (not_opp _ w)]; simp
    · have hz : ∀ u, (p2 d u c.1).val = Matrix.scalar _ ((c.1.1.val 0 0 : Ad d.K) u) := fun u => by
        have h1 := hc u
        have h2 : (c.1.1.val 0 0 : Ad d.K) u = (p2 d u c.1).val 0 0 := rfl
        rw [h2, h1]; simp
      refine ⟨c.1.1.val 0 0, iH_val t c _ hz, fun u => ?_⟩
      have h2 : (c.1.1.val 0 0 : Ad d.K) u = (p2 d u c.1).val 0 0 := rfl
      rw [h2, hc u]; simp; rfl
    · have h1 := hc u
      show (p2 d u (c.1 ^ n)).val = _
      rw [map_pow, Units.val_pow_eq_pow_val, h1, ← map_pow]
      congr 1
      split_ifs <;> simp
  · obtain ⟨s', hs', hh⟩ := far
    exact ⟨s', by simp [Finset.mem_singleton.1 hs'], hh⟩
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix Filter
open QuaternionJacquetLanglands (FiniteAdelicGL2 θ pw IsSplitPlaceEmbedding U2)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs Opp)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsDiagonalGL2₂
variable {d : CMQuaternionData}
theorem exists_place {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) : ∃ v : AdelicSymplecticBasics.Pl F, (p : 𝓞 F) ∈ v.asIdeal := by
  have hnu : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := by
    intro h
    have h1 := congrArg Ideal.absNorm h
    have e : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [Ideal.absNorm_top, Ideal.absNorm_span_singleton, e, Algebra.norm_algebraMap] at h1
    have hd : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
    rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.pow_eq_one] at h1
    rcases h1 with h1 | h1
    · exact hp.one_lt.ne' h1
    · omega
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hnu
  have hpm : (p : 𝓞 F) ∈ m := hle (Ideal.mem_span_singleton_self _)
  have hne : m ≠ ⊥ := by
    rintro rfl
    exact (Nat.cast_ne_zero.2 hp.ne_zero) ((Ideal.mem_bot).1 hpm)
  exact ⟨⟨m, hm.isPrime, hne⟩, hpm⟩

abbrev Mx (d : CMQuaternionData) : Subgroup (FiniteAdelicGL2 d.K) := QuaternionJacquetLanglands.productLevelSubgroup fun w : Pl d.K => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)

theorem mul_scalar_comm (ν : (RationalFiniteAdeles d.K)ˣ) (x : FiniteAdelicGL2 d.K) : x * scQ ν = scQ ν * x := QuaternionJacquetLanglands.UnitaryQuadraticExtension.sc_comm _ x

def nu (kit : SimilitudeGroupFacts d) : G2 d →* FiniteAdelicGL2 d.K where
  toFun g := (θ d.C g.1)⁻¹ * g.1
  map_one' := by simp
  map_mul' g h := by
    obtain ⟨ν, hν⟩ := (kit.mem _).1 g.2
    have e : (θ d.C g.1)⁻¹ * g.1 = scQ ν := inv_mul_eq_iff_eq_mul.2 hν.symm
    rw [Subgroup.coe_mul, map_mul, _root_.mul_inv_rev, e]
    calc (θ d.C h.1)⁻¹ * (θ d.C g.1)⁻¹ * (g.1 * h.1) = (θ d.C h.1)⁻¹ * ((θ d.C g.1)⁻¹ * g.1) * h.1 := by group
      _ = (θ d.C h.1)⁻¹ * scQ ν * h.1 := by rw [e]
      _ = scQ ν * ((θ d.C h.1)⁻¹ * h.1) := by rw [mul_scalar_comm, mul_assoc]

theorem nu_apply (kit : SimilitudeGroupFacts d) (g : G2 d) : nu kit g = (θ d.C g.1)⁻¹ * g.1 := rfl

theorem nu_of (kit : SimilitudeGroupFacts d) {g : G2 d} {ν : (RationalFiniteAdeles d.K)ˣ} (h : S2 d g.1 ν) : nu kit g = scQ ν :=
  inv_mul_eq_iff_eq_mul.2 h.symm

theorem nu_cont (kit : SimilitudeGroupFacts d) : Continuous (nu kit) :=
  ((QuaternionJacquetLanglands.UnitaryQuadraticExtension.th_cont d.C).comp continuous_subtype_val).inv.mul continuous_subtype_val

theorem unitaryInclusion_val (u : d.Γ) : (jU d u).1 = u.1 := rfl

theorem unitaryInclusion_injective : Function.Injective (jU d) := fun a b h =>
  Subtype.ext (show a.1 = b.1 by rw [← unitaryInclusion_val, ← unitaryInclusion_val, h])

theorem similitude_unitaryInclusion (kit : SimilitudeGroupFacts d) (u : d.Γ) : nu kit (jU d u) = 1 := by
  have h : θ d.C u.1 = u.1 := u.2
  rw [nu_apply, unitaryInclusion_val, h, inv_mul_cancel]

theorem nu_one (kit : SimilitudeGroupFacts d) {g : G2 d} (h : nu kit g = 1) : ∃ u, jU d u = g := by
  have e : θ d.C g.1 = g.1 := (inv_mul_eq_one.1 h)
  exact ⟨⟨g.1, e⟩, Subtype.ext rfl⟩

theorem similitude_mem_maximalCompact (kit : SimilitudeGroupFacts d) {g : G2 d} (h : g.1 ∈ Mx d) : nu kit g ∈ Mx d :=
  mul_mem (inv_mem (QuaternionJacquetLanglands.UnitaryQuadraticExtension.th_KL (C := d.C) h)) h

theorem c_one {c : ℚ} (h0 : 0 < c) (hv : ∀ u : Pl d.K, Valued.v (c : Ew d.K u) = 1) : c = 1 := by
  have key : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ c.num ∧ ¬ (p : ℤ) ∣ (c.den : ℤ) := fun p hp => by
    obtain ⟨u, hu⟩ := exists_place (F := d.K) hp
    exact (_root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_unit_iff hp hu c).1 (hv u)
  have h1 : c.num.natAbs = 1 := by
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    exact (key p hp).1 (Int.natCast_dvd.2 hd)
  have h2 : c.den = 1 := by
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    exact (key p hp).2 (by exact_mod_cast hd)
  have h3 : c.num = 1 := by
    have := Rat.num_pos.2 h0
    omega
  rw [← Rat.num_div_den c, h3, h2]; simp


theorem nu_D (kit : SimilitudeGroupFacts d) {δ : G2 d} (hδ : δ ∈ D2 d) : ∃ (c : ℚ) (z : (Ad d.K)ˣ), 0 < c ∧
    z.val = algebraMap d.K (Ad d.K) (c : d.K) ∧ nu kit δ = GeneralLinearGroup.scalar _ z := by
  obtain ⟨x, z, c, hc, hv, hn⟩ := (kit.memD δ).1 hδ
  have hfix : ∀ x, d.C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K).range := fun x => QuaternionJacquetLanglands.IdelicHilbertNinety.c_fix d.C d.two x
  have e : δ.1 = QuaternionJacquetLanglands.bc d.F d.K (d.Q.u x) * GeneralLinearGroup.scalar _ (QuaternionJacquetLanglands.UnitaryQuadraticExtension.uL z) := by
    refine Units.ext ?_
    rw [QuaternionJacquetLanglands.UnitaryQuadraticExtension.val_baseChange_unit_mul_scalar, hv]
    ext i j
    simp [Algebra.smul_def]
  have t := QuaternionJacquetLanglands.UnitaryQuadraticExtension.unitaryInvolution_mul_scalar_similitude hfix (d.Q.u x) (QuaternionJacquetLanglands.UnitaryQuadraticExtension.uL z)
  refine ⟨c, QuaternionJacquetLanglands.bcI d.F d.K (GeneralLinearGroup.det (d.Q.u x)) * (QuaternionJacquetLanglands.UnitaryQuadraticExtension.uL z * d.C.u (QuaternionJacquetLanglands.UnitaryQuadraticExtension.uL z)), hc, ?_, ?_⟩
  · have h1 : (GeneralLinearGroup.det (d.Q.u x)).val = algebraMap d.F (FiniteAdeles₄ d.F) (d.Q.reducedNorm₂ x) := QuaternionJacquetLanglands.UAlg.detι d.Q x.val
    have h2 : (QuaternionJacquetLanglands.bcI d.F d.K (GeneralLinearGroup.det (d.Q.u x))).val = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (GeneralLinearGroup.det (d.Q.u x)).val := rfl
    have h3 : (d.C.u (QuaternionJacquetLanglands.UnitaryQuadraticExtension.uL z)).val = d.C.c (algebraMap d.K (Ad d.K) z) := rfl
    rw [Units.val_mul, Units.val_mul, h2, h3, h1, QuaternionJacquetLanglands.UnitaryQuadraticExtension.finiteAdeleMap_algebraMap, QuaternionJacquetLanglands.UnitaryQuadraticExtension.c_alg, ← hn]
    simp only [map_mul]
    rfl
  · rw [nu_apply, e]
    exact inv_mul_eq_iff_eq_mul.2 t.symm

theorem nu_D_one (kit : SimilitudeGroupFacts d) {δ : G2 d} (hδ : δ ∈ D2 d) (hM : nu kit δ ∈ Mx d) : nu kit δ = 1 := by
  obtain ⟨c, z, h0, hz, e⟩ := nu_D kit hδ
  rw [e] at hM ⊢
  obtain ⟨h1, h2⟩ := (QuaternionJacquetLanglands.UnitaryQuadraticExtension.sc_KL z).1 hM
  have hc : c = 1 := c_one (d := d) h0 fun u => by
    have a1 : Valued.v (z.val u) ≤ 1 := h1 u
    have a2 : Valued.v ((z⁻¹).val u) ≤ 1 := h2 u
    have a3 : z.val u * (z⁻¹).val u = 1 := congrArg (fun y : Ad d.K => y u) z.mul_inv
    have a4 : Valued.v (z.val u) * Valued.v ((z⁻¹).val u) = 1 := by rw [← map_mul, a3, map_one]
    have a5 : z.val u = (c : Ew d.K u) := by rw [hz]; exact _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply c u
    rw [← a5]
    refine le_antisymm a1 ?_
    calc (1 : _) = Valued.v (z.val u) * Valued.v ((z⁻¹).val u) := a4.symm
      _ ≤ Valued.v (z.val u) * 1 := mul_le_mul_right a2 _
      _ = _ := mul_one _
  have : z = 1 := Units.ext (by rw [hz, hc]; simp)
  rw [this, map_one]

theorem G2_closed (kit : SimilitudeGroupFacts d) : IsClosed (G2 d : Set (FiniteAdelicGL2 d.K)) := by
  let T : Set (FiniteAdelicGL2 d.K) := {x | x.val 0 1 = 0 ∧ x.val 1 0 = 0 ∧ x.val 0 0 = x.val 1 1 ∧ x.val 0 0 ∈ RationalFiniteAdeles d.K ∧
    (x⁻¹).val 0 0 ∈ RationalFiniteAdeles d.K}
  have c1 : ∀ i j, Continuous fun x : FiniteAdelicGL2 d.K => x.val i j := fun i j => Units.continuous_val.matrix_elem i j
  have c2 : Continuous fun x : FiniteAdelicGL2 d.K => (x⁻¹).val 0 0 := Units.continuous_coe_inv.matrix_elem 0 0
  have hQ : IsClosed (RationalFiniteAdeles d.K : Set (Ad d.K)) := Subring.isClosed_topologicalClosure _
  have hT : IsClosed T := (isClosed_eq (c1 0 1) continuous_const).inter ((isClosed_eq (c1 1 0) continuous_const).inter
    ((isClosed_eq (c1 0 0) (c1 1 1)).inter ((hQ.preimage (c1 0 0)).inter (hQ.preimage c2))))
  have hφ : Continuous fun g : FiniteAdelicGL2 d.K => (θ d.C g)⁻¹ * g := (QuaternionJacquetLanglands.UnitaryQuadraticExtension.th_cont d.C).inv.mul continuous_id
  have key : ∀ x ∈ T, ∃ ν : (RationalFiniteAdeles d.K)ˣ, scQ ν = x := by
    rintro x ⟨h1, h2, h3, h4, h5⟩
    have a : (x⁻¹ * x).val 0 0 = 1 := by simp
    have a' : (x * x⁻¹).val 0 0 = 1 := by simp
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h2, mul_zero, add_zero] at a
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h1, zero_mul, add_zero] at a'
    let ν : (RationalFiniteAdeles d.K)ˣ := ⟨⟨_, h4⟩, ⟨_, h5⟩, Subtype.ext a', Subtype.ext a⟩
    have s : (scQ ν).val = Matrix.diagonal fun _ => x.val 0 0 := rfl
    refine ⟨ν, Units.ext (Matrix.ext fun i j => ?_)⟩
    rw [s]
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  have e : (G2 d : Set (FiniteAdelicGL2 d.K)) = (fun g : FiniteAdelicGL2 d.K => (θ d.C g)⁻¹ * g) ⁻¹' T := by
    ext g
    constructor
    · intro hg
      obtain ⟨ν, hν⟩ := (kit.mem g).1 hg
      have e1 : (θ d.C g)⁻¹ * g = scQ ν := inv_mul_eq_iff_eq_mul.2 hν.symm
      show (θ d.C g)⁻¹ * g ∈ T
      rw [e1]
      have e2 : (scQ ν)⁻¹ = scQ ν⁻¹ := by simp [scQ]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [scQ, GeneralLinearGroup.scalar]
      · simp [scQ, GeneralLinearGroup.scalar]
      · simp [scQ, GeneralLinearGroup.scalar]
      · simp [scQ, GeneralLinearGroup.scalar]
      · rw [e2]
        simp [scQ, GeneralLinearGroup.scalar]
    · intro h
      obtain ⟨ν, e3⟩ := key _ h
      refine (kit.mem g).2 ⟨ν, ?_⟩
      show θ d.C g * scQ ν = g
      rw [e3, mul_inv_cancel_left]
  rw [e]; exact hT.preimage hφ


theorem tw_cont {u v : Pl d.K} (e : conjPlace d.K u = v) : Continuous (QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw d.C e) := by
  have : (QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw d.C e : GLw u 2 → GLw v 2) = fun x => SimpleTraceFormula.cp v (θ d.C (QuaternionJacquetLanglands.localToFiniteAdelicGL2 u x)) := funext fun x => by
    rw [QuaternionJacquetLanglands.UnitaryQuadraticExtension.localComponent_unitaryInvolution d.C e, QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_self₂]
  rw [this]
  exact ((SimpleTraceFormula.soft d.K 2).continuousLocalComponent v).comp ((QuaternionJacquetLanglands.UnitaryQuadraticExtension.th_cont d.C).comp (QuaternionJacquetLanglands.QuaternionStrongApproximation.continuous_localEmbedding u))

structure IsControllingLevel (U : Subgroup d.Γ) (w₀ : Pl d.K) (J : ∀ u : Pl d.K, Subgroup (GLw u 2)) : Prop where
  lev : QuaternionJacquetLanglands.Lev J
  top : J w₀ = SymplecticTransfer.IntegralGLSubgroup w₀ (Fin 2)
  ex : ∃ (S : Finset (Pl d.K)) (V : ∀ v : Pl d.K, Set (GLw v 2)), (∀ v, 1 ∈ V v) ∧
    (∀ g : d.Γ, (∀ v ∈ S, pw d.C v g ∈ V v) → (∀ v ∉ S, pw d.C v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) → g ∈ U) ∧
    ∀ u, u ≠ w₀ → ∀ x ∈ J u, (u ∈ S → x ∈ V u) ∧ ∀ v (e : conjPlace d.K u = v), v ∈ S → QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw d.C e x ∈ V v

theorem exists_level_of_isOpen₂ {U : Subgroup d.Γ} (hU : IsOpen (U : Set d.Γ)) (w₀ : Pl d.K) : ∃ J, IsControllingLevel U w₀ J := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  have h1 : (1 : FiniteAdelicGL2 d.K) ∈ O := by
    have : (1 : d.Γ) ∈ (Subtype.val ⁻¹' O : Set d.Γ) := by rw [hOU]; exact one_mem U
    exact this
  obtain ⟨S, V, hV, hS⟩ := (SimpleTraceFormula.soft d.K 2).nhd O (hO.mem_nhds h1)
  let W : ∀ u : Pl d.K, Set (GLw u 2) := fun u =>
    {x | (u ∈ S → x ∈ V u) ∧ (conjPlace d.K u ∈ S → QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw d.C rfl x ∈ V (conjPlace d.K u))}
  have hW : ∀ u, W u ∈ 𝓝 (1 : GLw u 2) := fun u => by
    have a : {x : GLw u 2 | u ∈ S → x ∈ V u} ∈ 𝓝 (1 : GLw u 2) := by
      by_cases h : u ∈ S
      · exact Filter.mem_of_superset (hV u) fun x hx _ => hx
      · exact Filter.mem_of_superset Filter.univ_mem fun x _ a => absurd a h
    have b : {x : GLw u 2 | conjPlace d.K u ∈ S → QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw d.C rfl x ∈ V (conjPlace d.K u)} ∈ 𝓝 (1 : GLw u 2) := by
      by_cases h : conjPlace d.K u ∈ S
      · have := (tw_cont (d := d) (rfl : conjPlace d.K u = conjPlace d.K u)).continuousAt (x := 1)
        have c := this.preimage_mem_nhds (t := V (conjPlace d.K u)) (by rw [map_one]; exact hV _)
        exact Filter.mem_of_superset c fun x hx _ => hx
      · exact Filter.mem_of_superset Filter.univ_mem fun x _ a => absurd a h
    exact Filter.inter_mem a b
  choose m hm using fun u => SymplecticTransfer.exists_principalCongruenceSubgroupGL (hW u)
  let J : ∀ u : Pl d.K, Subgroup (GLw u 2) := fun u =>
    if u = w₀ ∨ (u ∉ S ∧ conjPlace d.K u ∉ S) then SymplecticTransfer.IntegralGLSubgroup u (Fin 2) else SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) (m u)
  refine ⟨J, ⟨fun v => ?_, ?_⟩, if_pos (Or.inl rfl), S, V, fun v => mem_of_mem_nhds (hV v), fun g a b => ?_, fun u hu x hx => ?_⟩
  · by_cases h : v = w₀ ∨ (v ∉ S ∧ conjPlace d.K v ∉ S)
    · simp only [J, if_pos h]; exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · simp only [J, if_neg h]; exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩
  · have hf : ((S : Set (Pl d.K)) ∪ conjPlace d.K ⁻¹' S).Finite := S.finite_toSet.union
      (Set.Finite.preimage (fun a _ b _ e => by rw [← AutomorphyLiftingStatement.cPl_cPl a, e, AutomorphyLiftingStatement.cPl_cPl]) S.finite_toSet)
    refine eventually_cofinite.2 (hf.subset fun v hv => ?_)
    by_contra h
    have h' : v ∉ S ∧ conjPlace d.K v ∉ S := by simpa [not_or] using h
    exact hv (if_pos (Or.inr h'))
  · have : g.1 ∈ O := hS g.1 a b
    have e : g ∈ (Subtype.val ⁻¹' O : Set d.Γ) := this
    rw [hOU] at e; exact e
  · by_cases h : u ∉ S ∧ conjPlace d.K u ∉ S
    · exact ⟨fun a => absurd a h.1, fun v e hv => absurd (e ▸ hv) h.2⟩
    · have hx' : x ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) (m u) := by
        have e : J u = SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) (m u) := if_neg (by simp [hu, h])
        rw [← e]; exact hx
      have := hm u x hx'
      refine ⟨this.1, fun v e hv => ?_⟩
      subst e
      exact this.2 hv

def Jst (w₀ : Pl d.K) (J : ∀ u : Pl d.K, Subgroup (GLw u 2)) : Subgroup (FiniteAdelicGL2 d.K) where
  carrier := {g | ∀ u, ¬ Opp d.E₀ w₀ u → SimpleTraceFormula.cp u g ∈ J u}
  one_mem' u _ := by rw [map_one]; exact one_mem _
  mul_mem' ha hb u h := by rw [map_mul]; exact mul_mem (ha u h) (hb u h)
  inv_mem' ha u h := by rw [map_inv]; exact inv_mem (ha u h)

theorem Jst_open {w₀ : Pl d.K} {J : ∀ u : Pl d.K, Subgroup (GLw u 2)} (hJ : QuaternionJacquetLanglands.Lev J) :
    IsOpen (Jst w₀ J : Set (FiniteAdelicGL2 d.K)) :=
  Subgroup.isOpen_mono (H₁ := QuaternionJacquetLanglands.productLevelSubgroup J) (fun _ hg u _ => ((QuaternionJacquetLanglands.RightTranslationTrace.mem_prodK_iff.1 hg) u).1) (QuaternionJacquetLanglands.RightTranslationTrace.oc_prodK_of_lev SimpleTraceFormula.soft hJ).1

variable {s : Pl d.K}
def KHs (kit : SimilitudeGroupFacts d) (s w₀ : Pl d.K) (J : ∀ u : Pl d.K, Subgroup (GLw u 2)) : Subgroup (H2 d s) :=
  ((Mx d).comap (nu kit) ⊓ (Jst w₀ J).comap (G2 d).subtype).comap (p2 d s).ker.subtype

variable {kit : SimilitudeGroupFacts d} {w₀ : Pl d.K} {J : ∀ u : Pl d.K, Subgroup (GLw u 2)}

theorem mem_awayLevel_iff {x : H2 d s} : x ∈ KHs kit s w₀ J ↔ nu kit x.1 ∈ Mx d ∧ ∀ u, ¬ Opp d.E₀ w₀ u → p2 d u x.1 ∈ J u := Iff.rfl

theorem mem_maximalCompact_of_mem_awayLevel (hw : SplitE d.E₀ w₀) (hJ : QuaternionJacquetLanglands.Lev J) {x : H2 d s} (hx : x ∈ KHs kit s w₀ J) : x.1.1 ∈ Mx d := by
  obtain ⟨h1, h2⟩ := mem_awayLevel_iff.1 hx
  refine QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_prod_integralGL2_iff.2 fun u => ?_
  by_cases ho : Opp d.E₀ w₀ u
  · obtain ⟨p, hp, a, b⟩ := ho.1
    have hn : ¬ Opp d.E₀ w₀ (conjPlace d.K u) := fun h => (_root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one d.base hw hp a b).2 ⟨ho, h⟩
    obtain ⟨ν, hν⟩ := (kit.mem _).1 x.1.2
    rw [component_eq_twist_mul_scalar hν (AutomorphyLiftingStatement.cPl_cPl u)]
    rw [nu_of kit hν] at h1
    exact mul_mem (QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw_K d.C _ ((hJ.1 _).2 (h2 _ hn))) (QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_prod_integralGL2_iff.1 h1 u)
  · exact (hJ.1 u).2 (h2 u ho)

theorem isOpen_awayLevel (hJ : QuaternionJacquetLanglands.Lev J) : IsOpen (KHs kit s w₀ J : Set (H2 d s)) := by
  refine IsOpen.preimage continuous_subtype_val (IsOpen.inter ?_ ?_)
  · exact QuaternionJacquetLanglands.UnitaryQuadraticExtension.isOpen_prod_integralGL2.preimage (nu_cont kit)
  · exact (Jst_open hJ).preimage continuous_subtype_val

theorem isCompact_awayLevel (hw : SplitE d.E₀ w₀) (hJ : QuaternionJacquetLanglands.Lev J) : IsCompact (KHs kit s w₀ J : Set (H2 d s)) := by
  have := kit.top
  have : T1Space (GLw s 2) := by
    set_option synthInstance.maxHeartbeats 400000 in infer_instance
  have hc : Continuous (p2 d s) := ((SimpleTraceFormula.soft d.K 2).continuousLocalComponent s).comp continuous_subtype_val
  have h1 : IsClosed ((p2 d s).ker : Set (G2 d)) := isClosed_singleton.preimage hc
  have h2 : Topology.IsClosedEmbedding (fun x : H2 d s => x.1.1) :=
    (G2_closed kit).isClosedEmbedding_subtypeVal.comp h1.isClosedEmbedding_subtypeVal
  refine (h2.isCompact_preimage QuaternionJacquetLanglands.UnitaryQuadraticExtension.isCompact_prod_integralGL2).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_awayLevel hJ)) fun x hx => mem_maximalCompact_of_mem_awayLevel hw hJ hx

end HilbertGaloisRepresentation.IsDiagonalGL2₂
end
end
