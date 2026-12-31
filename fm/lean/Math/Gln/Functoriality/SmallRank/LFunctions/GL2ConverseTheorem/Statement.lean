import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
section
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)
namespace Cp
variable {k : Fld} [NumberField k]
structure Dat (k : Fld) [NumberField k] where
  S : Finset (AutomorphicTensorProduct.Pl k)
  φ : CD S 2
  ω : Hecke k
  α : ℝ
  x₀ : ℝ
  𝒲R : RP k → Set (GL (Fin 2) ℝ → ℂ)
  𝒲C : CP k → Set (GL (Fin 2) ℂ → ℂ)
  γR : RP k → ℕ → ℝ → ℂ → ℂ
  γC : CP k → ℤ → ℝ → ℂ → ℂ
  ne : S.Nonempty
  a0 : 0 ≤ α
  a1 : α < 1 / 2
  uh : UH ω
  loc : ∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v
  re : ∀ w, LocW (ω.re w) α (𝒲R w) ∧ ∀ e (t : ℝ), FEk α (𝒲R w) (chR e (t * I)) (chR e (-(t * I))) (γR w e t)
  co : ∀ w, LocW (ω.co w) α (𝒲C w) ∧ ∀ l (t : ℝ), FEk α (𝒲C w) (chC l (t * I)) (chC (-l) (-(t * I))) (γC w l t)
  nice : Nice2 φ α x₀ γR γC
  WR : RP k → GL (Fin 2) ℝ → ℂ
  WC : CP k → GL (Fin 2) ℂ → ℂ
  hWR : ∀ w, WR w ∈ 𝒲R w ∧ WR w 1 ≠ 0
  hWC : ∀ w, WC w ∈ 𝒲C w ∧ WC w 1 ≠ 0
def rho {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S 2) (v : AutomorphicTensorProduct.Pl k) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v) := Classical.epsilon fun ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v) =>
  ρ.Good ∧ Generic ρ (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) ρ) = (φ.D v).bind supp
def WhittakerSpan {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S 2) : UnitaryConverseTheorem.LocalFunctionSpaces S 2 := fun v => Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (rho φ v.1) (ψv v.1))
abbrev G2 (k : Fld) [NumberField k] := GA k (Fin 2)
def GlobalWhittakerFunction (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := ((∏ w, D.WR w (g.1.1 w)) * ∏ w, D.WC w (g.1.2 w)) * ξ g.2
def SU (S : Finset (AutomorphicTensorProduct.Pl k)) : Set kˣ := {a | ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (a : k)‖ = 1}
def dk1 (a : k) : GL (Fin 2) k := toGL !![a, 0; 0, 1]
def nU (b : k) : GL (Fin 2) k := toGL !![1, b; 0, 1]
def lowerUnipotentGL2₂ (c : k) : GL (Fin 2) k := toGL !![1, 0; c, 1]
def U (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := ∑' a : SU D.S, GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)
def InP (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ) (c : k) : Prop := ∀ u ∈ S, Valued.v (AdelicSymplecticBasics.toV u c) ≤ WithZero.exp (-(r : ℤ))
def InCongruenceSubgroup (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ) (g : UnitaryConverseTheorem.GLFiniteAdeles k 2) : Prop := ∀ u ∈ S,
  ‖(Matrix.GeneralLinearGroup.map (ev u) g).val 0 0‖ = 1 ∧
  Valued.v ((Matrix.GeneralLinearGroup.map (ev u) g).val 0 1) ≤ WithZero.exp (-(r : ℤ)) ∧
  Valued.v ((Matrix.GeneralLinearGroup.map (ev u) g).val 1 0) ≤ WithZero.exp (-(r : ℤ)) ∧
  Valued.v ((Matrix.GeneralLinearGroup.map (ev u) g).val 1 1 - 1) ≤ WithZero.exp (-(r : ℤ))
def Phi (D : Dat k) (r : ℕ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ :=
  U D ξ ((rationalToAdelicGL₄ k (Fin 2) (Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2))⁻¹ * g)
def WhittakerSeriesConverges : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ),
  (∀ g, Summable fun a : SU D.S => ‖GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧ Continuous (U D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ)
def WhittakerSeriesLowerUnipotentInvariant : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ c : k,
  InP D.S r c → ∀ g, U D ξ (rationalToAdelicGL₄ k (Fin 2) (lowerUnipotentGL2₂ c) * g) = U D ξ g
def ExtensionIsAutomorphicFamily : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∃ Ψ : (UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) →ₗ[ℂ] (G2 k → ℂ),
  (∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), Continuous (Ψ ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Ψ ξ) ∧ (∀ γ a, Ψ ξ (rationalToAdelicGL₄ k _ γ * a) = Ψ ξ a) ∧
    (∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S 2, Ψ (SymplecticTransfer.rt h ξ) = SymplecticTransfer.rt ((1, h) : G2 k) (Ψ ξ)) ∧ ∀ g, InCongruenceSubgroup D.S r g.2 → Ψ ξ g = U D ξ g)
def NzD : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∃ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∃ g : G2 k, g.2 = 1 ∧ U D ξ g ≠ 0
def ClassE : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), UnitaryConverseTheorem.Concl (WhittakerSpan D.φ) →
  ∃ A : Isob k, rank A = 2 ∧ ∀ v ∉ D.S, isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
def WhittakerSpanIsLocalFamily : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)
end Cp
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.WeilRepresentationPresentation
variable {F : Type} [Field F] [NumberField F]
def Ap' (v : Pl F) (x : Fv F v) (q : F) : Prop := ‖toV v q - x‖ ≤ 1 ∧ ∀ w, w ≠ v → ‖toV w q‖ ≤ 1
theorem exists_ap' (v : Pl F) (x : Fv F v) : ∃ q, Ap' v x q := by
  classical
  obtain ⟨q, h1, h3⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single (M := fun v => Fv F v) v x)
    ((Set.finite_singleton v).subset fun w hw => by
      by_contra e; exact hw (by show ‖Pi.single (M := fun v => Fv F v) v x w‖ ≤ 1; rw [Pi.single_eq_of_ne (by simpa using e)]; simp)) {v} one_pos
  have a := h1 v (Finset.mem_singleton_self v)
  simp only [Pi.single_eq_same] at a
  refine ⟨q, by rw [norm_sub_rev]; exact a, fun w hw => ?_⟩
  have b := h3 w (by simpa using hw)
  rwa [Pi.single_eq_of_ne hw, zero_sub, norm_neg] at b
theorem ap_eq' {v : Pl F} {x : Fv F v} {q q' : F} (h : Ap' v x q) (h' : Ap' v x q') : eT (-q) = eT (-q') := by
  obtain ⟨a, ha⟩ := int_of (q := q - q') fun w => by
    by_cases e : w = v
    · subst e; simpa using norm_sub_le_of_le_local h.1 h'.1
    · simpa using norm_sub_le_of_le_local (h.2 w e) (h'.2 w e)
  have : -q' = -q + a := by rw [ha]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
def standardLocalAddChar (v : Pl F) : AddChar (Fv F v) Circle where
  toFun x := eT (-(exists_ap' v x).choose)
  map_zero_eq_one' := by
    rw [ap_eq' (exists_ap' v 0).choose_spec (q' := 0) ⟨by simp, by simp⟩]; simp
  map_add_eq_mul' x y := by
    have hx := (exists_ap' v x).choose_spec
    have hy := (exists_ap' v y).choose_spec
    rw [ap_eq' (exists_ap' v (x + y)).choose_spec (q' := (exists_ap' v x).choose + (exists_ap' v y).choose)
      ⟨by convert norm_add_le_of_le_local hx.1 hy.1 using 2; rw [map_add]; ring,
        fun w hw => by rw [map_add]; exact norm_add_le_of_le_local (hx.2 w hw) (hy.2 w hw)⟩, neg_add, AddChar.map_add_eq_mul]
theorem standardLocalAddChar_eq {v : Pl F} {x : Fv F v} {q : F} (h : Ap' v x q) : standardLocalAddChar v x = eT (-q) := by
  have := ap_eq' (exists_ap' v x).choose_spec h
  unfold standardLocalAddChar
  rw [AddChar.coe_mk]; exact this
theorem standardLocalAddChar_eq_one_of_integral (v : Pl F) (x : Fv F v) (h : ‖x‖ ≤ 1) : standardLocalAddChar v x = 1 := by
  rw [standardLocalAddChar_eq (q := 0) ⟨by simpa using h, by simp⟩]; simp
theorem std_eq' (x : WeilDeligneTheory.Pt) : WeilDeligneTheory.psi x = standardLocalAddChar x.v := by
  have e : ∀ a : x.k, eT (-a) = Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ x.k a : ℚ))) := fun a => by
    change Circle.exp _ = _
    congr 1; simp
  have h : WeilDeligneTheory.IsStd x (WeilDeligneTheory.psi x) := Classical.epsilon_spec ⟨standardLocalAddChar x.v, fun y hy => standardLocalAddChar_eq_one_of_integral _ _ ((mem_int_iff _).1 hy),
    fun a ha => by
      rw [← e]; exact standardLocalAddChar_eq ⟨by simp [toV], fun w hw => (norm_toV_le_one_iff w a).2 (ha w hw)⟩⟩
  ext y
  obtain ⟨q, hq⟩ := exists_ap' x.v y
  have a := h.1 (y - toV x.v q) ((mem_int_iff _).2 (by rw [norm_sub_rev]; exact hq.1))
  have b := h.2 q fun w hw => (norm_toV_le_one_iff w q).1 (hq.2 w hw)
  rw [standardLocalAddChar_eq hq, e, ← b, show y = (y - toV x.v q) + toV x.v q by ring, AddChar.map_add_eq_mul, a, one_mul]; rfl
theorem prod_standardLocalAddChar (T : Finset (Pl F)) (q : F) (h : ∀ v ∉ T, ‖toV v q‖ ≤ 1) :
    ∏ v ∈ T, standardLocalAddChar v (toV v q) = eT (-q) := by
  classical
  choose r hr using fun v => exists_ap' v (toV v q)
  obtain ⟨a, ha⟩ := int_of (q := ∑ v ∈ T, r v - q) fun w => by
    by_cases e : w ∈ T
    · rw [← Finset.add_sum_erase _ _ e, map_sub, map_add, add_sub_right_comm, map_sum]
      exact norm_add_le_of_le_local (hr w).1 (norm_sum_le_of_le_local _ _ zero_le_one fun v hv => (hr v).2 w (Finset.ne_of_mem_erase hv).symm)
    · rw [map_sub, map_sum]
      exact norm_sub_le_of_le_local (norm_sum_le_of_le_local _ _ zero_le_one fun v hv => (hr v).2 w (by rintro rfl; exact e hv)) (h w e)
  have : -q = ∑ v ∈ T, -r v + a := by rw [ha, Finset.sum_neg_distrib]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
  refine (Finset.prod_congr rfl fun v _ => standardLocalAddChar_eq (hr v)).trans ?_
  clear this ha h
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, AddChar.map_add_eq_mul, ih]
section
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem localAddChar_eq_standard (v : AutomorphicTensorProduct.Pl k) : ψv v = standardLocalAddChar v := std_eq' (ptV k v)
end
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
theorem re_fiber {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (φ : F →+* ℂ)
    (h : InfinitePlace.mk φ = w) (q : F) : (φ q).re = (w.embedding q).re := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.mk_eq_iff] at h
  rcases h with rfl | h
  · rfl
  · rw [← h, NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
theorem trace_mult {F : Type} [Field F] [NumberField F] (q : F) :
    ((Algebra.trace ℚ F q : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding q).re := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := q)
  have h2 : ((Algebra.trace ℚ F q : ℚ) : ℝ) = ∑ σ : F →+* ℂ, (σ q).re := by
    have := congrArg Complex.re h
    rw [Complex.re_sum] at this
    rw [show ((Algebra.trace ℚ F q : ℚ) : ℝ) = (algebraMap ℚ ℂ (Algebra.trace ℚ F q)).re by simp, this]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun σ => (σ q).re) _ fun σ => by simp [RingHom.equivRatAlgHom_apply]).symm
  rw [h2, ← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => re_fiber w φ (Finset.mem_filter.1 hφ).2 q, Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem trace_places (q : k) : ((Algebra.trace ℚ k q : ℚ) : ℝ) =
    ∑ w : RP k, reE w q + ∑ w : CP k, 2 * (coE w q).re := by
  have hR : ∑ w : RP k, reE w q = ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace k => w.IsReal),
      (w.mult : ℝ) * (w.embedding q).re := by
    rw [Finset.sum_subtype (p := fun w : InfinitePlace k => w.IsReal) _ (fun w => by simp)
      (fun w : InfinitePlace k => (w.mult : ℝ) * (w.embedding q).re)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [InfinitePlace.mult_isReal w, Nat.cast_one, one_mul, ← InfinitePlace.embedding_of_isReal_apply w.2 q,
      Complex.ofReal_re]; rfl
  have hC : ∑ w : CP k, 2 * (coE w q).re = ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace k => ¬ w.IsReal),
      (w.mult : ℝ) * (w.embedding q).re := by
    rw [Finset.sum_subtype (p := fun w : InfinitePlace k => w.IsComplex) _
      (fun w => by simp [InfinitePlace.not_isReal_iff_isComplex])
      (fun w : InfinitePlace k => (w.mult : ℝ) * (w.embedding q).re)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [InfinitePlace.mult_isComplex w]
    simp [coE]
  rw [trace_mult, hR, hC, Finset.sum_filter_add_sum_filter_not]
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)
namespace Cp
theorem inCongruenceSubgroup_one {k : Fld} [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ) : InCongruenceSubgroup S r (1 : UnitaryConverseTheorem.GLFiniteAdeles k 2) := by
  intro u _
  simp
end Cp
theorem cogdell_piatetski_shapiro_rank_two_of_automorphy (hs : UnitaryConverseTheorem.LeviDiscreteSpectrumComponents) (ha : UnitaryConverseTheorem.ExistsCuspidalRealisation₂) (hb : UnitaryConverseTheorem.HeckeRelationsLocalMaps₂) (hC : Cp.ExtensionIsAutomorphicFamily) (hD : Cp.NzD) (hF : Cp.WhittakerSpanIsLocalFamily)
    (hE : Cp.ClassE) : CPS2 := by
  intro k _ S φ ω α x₀ 𝒲R 𝒲C γR γC hS hα0 hα1 hω hloc hR hCo hN
  choose WR hWR using fun w => (hR w).1.ne
  choose WC hWC using fun w => (hCo w).1.ne
  let D : Cp.Dat k := ⟨S, φ, ω, α, x₀, 𝒲R, 𝒲C, γR, γC, hS, hα0, hα1, hω, hloc, hR, hCo, hN, WR, WC, hWR, hWC⟩
  obtain ⟨r₀, hr⟩ := hC k D
  obtain ⟨Ψ, hΨ⟩ := hr r₀ le_rfl
  obtain ⟨ξ, hξ, g, hg, hU⟩ := hD k D
  have hA : UnitaryConverseTheorem.AutFam (Cp.WhittakerSpan D.φ) Ψ := by
    refine ⟨fun ξ hξ => ⟨(hΨ ξ hξ).1, (hΨ ξ hξ).2.1, (hΨ ξ hξ).2.2.1, (hΨ ξ hξ).2.2.2.1⟩, ξ, hξ, fun h0 => hU ?_⟩
    rw [← (hΨ ξ hξ).2.2.2.2 g (by rw [hg]; exact Cp.inCongruenceSubgroup_one _ _), h0]; rfl
  obtain ⟨l, ρ, R, H, hH⟩ := ha hs k S 2 (Cp.WhittakerSpan D.φ) (by norm_num) (hF k D) Ψ hA
  obtain ⟨z, hz⟩ := hb k S 2 (Cp.WhittakerSpan D.φ) (by norm_num) (hF k D) l ρ R H hH
  exact hE k D ⟨l, ρ, z, fun i => ⟨0, rfl, R.cen i⟩, hz⟩
end BaseChangeAndInduction
end
end
