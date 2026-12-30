import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.LocalUnitaryGroups
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace OrbitalEulerProduct
open UnitaryTraceFormula
theorem closure_conj {G : Type} [Group G] {S S' : Set G} (k : G) (h : ∀ t, t ∈ S' ↔ k⁻¹ * t * k ∈ S) :
    Subgroup.closure S' = (Subgroup.closure S).map (MulAut.conj k).toMonoidHom := by
  rw [MonoidHom.map_closure]
  congr 1
  ext t
  rw [h]
  constructor
  · intro ht
    exact ⟨_, ht, by simp [mul_assoc]⟩
  · rintro ⟨s, hs, rfl⟩
    simpa [mul_assoc] using hs
theorem aeval_conj {K R : Type} [CommRing K] [Ring R] [Algebra K R] (k : Rˣ) (x : R) (A : K[X]) :
    aeval (k.val * x * (k⁻¹).val) A = k.val * aeval x A * (k⁻¹).val := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Units.conj_pow, ← mul_assoc, ← mul_assoc, ← mul_assoc, Algebra.commutes a k.val]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
def KUw (w : Pl E) (h : cP w = w) (N : ℕ) : Subgroup (GLv (Fin N) w) := IntegralUnitaryGroup₂ (InertCompletion w h) N
def T0w (w : Pl E) (h : cP w = w) (x : GLv (Fin N) w) : Subgroup (GLv (Fin N) w) := T0 (K := InertCompletion w h) x
def tk {w : Pl E} (h : cP w = w) (x : GLv (Fin N) w) : GL (Fin N) (InertCompletion w h) := x
def InertSplitLocalSubgroup (w : Pl E) (N : ℕ) : Subgroup (GLv (Fin N) w) := if h : cP w = w then KUw w h N else Kw w N
def CentraliserMaximalCompact (w : Pl E) (x : GLv (Fin N) w) : Subgroup (GLv (Fin N) w) := if h : cP w = w then T0w w h x else T0s x
def ix (w : Pl E) (x : GLv (Fin N) w) : ℕ := (InertSplitLocalSubgroup w N).relIndex (CentraliserMaximalCompact w x)
theorem unit_iff {w : Pl E} (h : cP w = w) (x : GLv (Fin N) w) :
    (tk h x).valᴴ * (tk h x).val = 1 ↔ ConjugateTransposeInverse h x = x := by
  constructor
  · intro e1
    have e2 : (ConjugateTransposeInverse h x)⁻¹ * x = 1 := Units.ext (show ((ConjugateTransposeInverse h x)⁻¹).val * x.val = 1 from e1)
    exact inv_mul_eq_one.1 e2
  · intro e1
    have e2 : (ConjugateTransposeInverse h x)⁻¹ * x = 1 := inv_mul_eq_one.2 e1
    exact (show ((ConjugateTransposeInverse h x)⁻¹).val * x.val = 1 from Units.ext_iff.1 e2)
theorem det_one_of {w u : Pl E} (h : cP w = w) {x : GLv (Fin N) w} (hx : ConjugateTransposeInverse h x = x) : ‖x.val.det‖ = 1 := by
  have e := norm_det_conjugateTransposeInverse h x
  rw [hx] at e
  have p : 0 < ‖x.val.det‖ := norm_pos_iff.2 (fun h0 => by
    have := x.isUnit
    rw [Matrix.isUnit_iff_isUnit_det, h0] at this
    exact not_isUnit_zero this)
  have := mul_inv_cancel₀ p.ne'
  rw [← e] at this
  nlinarith
section
variable (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
include hF hL hO
theorem mem_localGroup_iff_of_inert {w : Pl E} (h : cP w = w) {x : GLv (Fin N) w} : x ∈ InertSplitLocalSubgroup w N ↔ ConjugateTransposeInverse h x = x ∧ x ∈ Kw w N := by
  obtain ⟨q, ϖ, hq⟩ := hL w h
  have c := (hF (InertCompletion w h) q ϖ hq N).1 (tk h x)
  have k := (hO E w N).1 x
  rw [InertSplitLocalSubgroup, dif_pos h]
  constructor
  · intro hx
    obtain ⟨u, i⟩ := c.1 hx
    have u' := (unit_iff h x).1 u
    exact ⟨u', k.2 ⟨i, det_one_of (u := w) h u'⟩⟩
  · rintro ⟨u, kk⟩
    exact c.2 ⟨(unit_iff h x).2 u, (k.1 kk).1⟩
theorem Lg_le_Kw (w : Pl E) : InertSplitLocalSubgroup w N ≤ Kw w N := fun x hx => by
  by_cases h : cP w = w
  · exact ((mem_localGroup_iff_of_inert hF hL hO h).1 hx).2
  · rwa [InertSplitLocalSubgroup, dif_neg h] at hx
theorem mem_centraliserMaximalCompact_iff_of_inert {w : Pl E} (h : cP w = w) {x : GLv (Fin N) w} (hu : ConjugateTransposeInverse h x = x) (hs : x.val.charpoly.Separable)
    (t : GLv (Fin N) w) : t ∈ CentraliserMaximalCompact w x ↔ ConjugateTransposeInverse h t = t ∧ Commute t x ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1 := by
  obtain ⟨q, ϖ, hq⟩ := hL w h
  have c := ((hF (InertCompletion w h) q ϖ hq N).2.1 (tk h x) ((unit_iff h x).2 hu) hs).2.2 (tk h t)
  rw [CentraliserMaximalCompact, dif_pos h]
  exact c.trans (and_congr_left (fun _ => unit_iff h t))
theorem mem_centraliserMaximalCompact_iff_of_split {w : Pl E} (h : cP w ≠ w) {x : GLv (Fin N) w} (hs : x.val.charpoly.Separable)
    (t : GLv (Fin N) w) : t ∈ CentraliserMaximalCompact w x ↔ Commute t x ∧ (∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) ∧ ‖t.val.det‖ = 1 := by
  rw [CentraliserMaximalCompact, dif_neg h]
  exact ((hO E w N).2.2.2.2.2.2.2.1 x hs).2.2 t
end
theorem comm_conj {G : Type} [Group G] (k t x : G) : Commute t (k * x * k⁻¹) ↔ Commute (k⁻¹ * t * k) x := by
  simp only [Commute, SemiconjBy]
  constructor <;> intro h
  · have : k⁻¹ * (t * (k * x * k⁻¹)) * k = k⁻¹ * (k * x * k⁻¹ * t) * k := by rw [h]
    simpa [mul_assoc] using this
  · have : k * (k⁻¹ * t * k * x) * k⁻¹ = k * (x * (k⁻¹ * t * k)) * k⁻¹ := by rw [h]
    simpa [mul_assoc] using this
theorem charpoly_inv_mul_mul₃ {R : Type} [CommRing R] (k t : GL (Fin N) R) : (k⁻¹ * t * k).val.charpoly = t.val.charpoly := by
  simp
theorem map_self {G : Type} [Group G] (L : Subgroup G) {k : G} (hk : k ∈ L) : L.map (MulAut.conj k).toMonoidHom = L := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mul_mem (mul_mem hk hz) (inv_mem hk)
  · intro hy
    exact ⟨k⁻¹ * y * k, mul_mem (mul_mem (inv_mem hk) hy) hk, by simp [mul_assoc]⟩
theorem kap_half {K : Type} [NormedField K] [StarRing K] (A : K[X]) (k x : GL (Fin N) K) (hk : k.valᴴ * k.val = 1)
    (e : ∃ B : Matrix (Fin N) (Fin A.natDegree) K, Bᴴ * B = 1 ∧ aeval x.val A * B = 0) :
    ∃ B : Matrix (Fin N) (Fin A.natDegree) K, Bᴴ * B = 1 ∧ aeval (k * x * k⁻¹).val A * B = 0 := by
  obtain ⟨B, h1, h2⟩ := e
  refine ⟨k.val * B, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ k.val, hk, Matrix.one_mul, h1]
  · rw [Units.val_mul, Units.val_mul, aeval_conj, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (k⁻¹).val,
      Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_zero]
theorem kap_conj {K : Type} [NormedField K] [StarRing K] (A : K[X]) (k x : GL (Fin N) K) (hk : k.valᴴ * k.val = 1) :
    kap A (k * x * k⁻¹) = kap A x := by
  have hi : (k⁻¹).val = k.valᴴ := Units.inv_eq_of_mul_eq_one_left hk
  have hk' : (k⁻¹).valᴴ * (k⁻¹).val = 1 := by
    rw [hi, Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.1 hk
  have e : (∃ B : Matrix (Fin N) (Fin A.natDegree) K, Bᴴ * B = 1 ∧ aeval (k * x * k⁻¹).val A * B = 0) ↔
      ∃ B : Matrix (Fin N) (Fin A.natDegree) K, Bᴴ * B = 1 ∧ aeval x.val A * B = 0 := by
    refine ⟨fun h => ?_, kap_half A k x hk⟩
    have := kap_half A k⁻¹ _ hk' h
    simpa [mul_assoc] using this
  simp only [kap, e]
theorem centraliserMaximalCompact_conj (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
    {w : Pl E} {k : GLv (Fin N) w} (hk : k ∈ InertSplitLocalSubgroup w N) (x : GLv (Fin N) w) :
    CentraliserMaximalCompact w (k * x * k⁻¹) = (CentraliserMaximalCompact w x).map (MulAut.conj k).toMonoidHom := by
  by_cases h : cP w = w
  · have hj := ((mem_localGroup_iff_of_inert hF hL hO h).1 hk).1
    rw [CentraliserMaximalCompact, CentraliserMaximalCompact, dif_pos h, dif_pos h]
    have := closure_conj (G := GLv (Fin N) w)
      (S := {t | (tk h t).valᴴ * (tk h t).val = 1 ∧ Commute t x ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1})
      (S' := {t | (tk h t).valᴴ * (tk h t).val = 1 ∧ Commute t (k * x * k⁻¹) ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1}) k (fun t => by
        simp only [Set.mem_ofPred_eq, unit_iff h]
        rw [comm_conj, charpoly_inv_mul_mul₃, map_mul, map_mul, map_inv, hj, mul_left_inj, mul_right_inj])
    exact this
  · rw [CentraliserMaximalCompact, CentraliserMaximalCompact, dif_neg h, dif_neg h]
    have := closure_conj (G := GLv (Fin N) w)
      (S := {t | Commute t x ∧ (∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) ∧ ‖t.val.det‖ = 1})
      (S' := {t | Commute t (k * x * k⁻¹) ∧ (∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) ∧ ‖t.val.det‖ = 1}) k (fun t => by
        simp only [Set.mem_ofPred_eq]
        have e : (k⁻¹ * t * k).val.det = t.val.det := by
          rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, Units.mul_inv,
            Matrix.det_one, one_mul]
        rw [comm_conj, charpoly_inv_mul_mul₃, e])
    exact this
section
variable (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
include hF hL hO
theorem ix_conj_of_mem_Lg {w : Pl E} {k : GLv (Fin N) w} (hk : k ∈ InertSplitLocalSubgroup w N) (x : GLv (Fin N) w) : ix w (k * x * k⁻¹) = ix w x := by
  have := Subgroup.relIndex_map_map_of_injective (InertSplitLocalSubgroup w N) (CentraliserMaximalCompact w x) (f := (MulAut.conj k).toMonoidHom) (MulAut.conj k).injective
  rw [map_self _ hk] at this
  rw [ix, ix, centraliserMaximalCompact_conj hF hL hO hk]
  exact this
end
def kp (A : E[X]) (w : Pl E) (x : GLv (Fin N) w) : ℂ :=
  if h : cP w = w then ((kap (K := InertCompletion w h) (A.map (toInertCompletion w h)) x : ℤ) : ℂ) else 1
def fv (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (w : Pl E) (x : GLv (Fin N) w) : ℂ := if w ∈ W.W then τ.f w x else 1
def ph (A : E[X]) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (w : Pl E) (x : GLv (Fin N) w) : ℂ := kp A w x * ix w x * fv W τ w x
def IsLocallyConjugate (w : Pl E) (x y : GLv (Fin N) w) : Prop := ∃ k ∈ InertSplitLocalSubgroup w N, y = k * x * k⁻¹
theorem IsLocallyConjugate.refl {w : Pl E} (x : GLv (Fin N) w) : IsLocallyConjugate w x x := ⟨1, one_mem _, by simp⟩
theorem IsLocallyConjugate.symm {w : Pl E} {x y : GLv (Fin N) w} : IsLocallyConjugate w x y → IsLocallyConjugate w y x := fun ⟨k, hk, h⟩ => ⟨k⁻¹, inv_mem hk, by rw [h]; group⟩
theorem IsLocallyConjugate.trans {w : Pl E} {x y z : GLv (Fin N) w} : IsLocallyConjugate w x y → IsLocallyConjugate w y z → IsLocallyConjugate w x z := fun ⟨k, hk, h⟩ ⟨k', hk', h'⟩ =>
  ⟨k' * k, mul_mem hk' hk, by rw [h', h]; group⟩
def LocalClassCondition (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (P : E[X]) (w : Pl E) (x : GLv (Fin N) w) : Prop :=
  x.val.charpoly = Pw w P ∧ if cP w = w then x ∈ InertSplitLocalSubgroup w N else τ.f w x ≠ 0
theorem Lg_eq_Kw_of_cP_ne {w : Pl E} (h : cP w ≠ w) : InertSplitLocalSubgroup w N = Kw w N := dif_neg h
section
variable (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
include hF hL hO
theorem kp_eq_of_Rl (A : E[X]) {w : Pl E} {x y : GLv (Fin N) w} (r : IsLocallyConjugate w x y) : kp A w y = kp A w x := by
  obtain ⟨k, hk, rfl⟩ := r
  by_cases h : cP w = w
  · rw [kp, kp, dif_pos h, dif_pos h]
    exact congrArg (Int.cast) (kap_conj (K := InertCompletion w h) (A.map (toInertCompletion w h)) (tk h k) (tk h x)
      ((unit_iff h k).2 ((mem_localGroup_iff_of_inert hF hL hO h).1 hk).1))
  · rw [kp, kp, dif_neg h, dif_neg h]
theorem fv_eq_of_Rl (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {w : Pl E} {x y : GLv (Fin N) w} (r : IsLocallyConjugate w x y) : fv W τ w y = fv W τ w x := by
  obtain ⟨k, hk, rfl⟩ := r
  by_cases h : w ∈ W.W
  · rw [fv, fv, if_pos h, if_pos h]
    rw [Lg_eq_Kw_of_cP_ne (W_ne W h)] at hk
    exact (τ.cj w).2 k hk x
  · rw [fv, fv, if_neg h, if_neg h]
theorem ix_eq_of_Rl {w : Pl E} {x y : GLv (Fin N) w} (r : IsLocallyConjugate w x y) : ix w y = ix w x := by
  obtain ⟨k, hk, rfl⟩ := r
  exact ix_conj_of_mem_Lg hF hL hO hk x
theorem ph_eq_of_Rl (A : E[X]) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {w : Pl E} {x y : GLv (Fin N) w} (r : IsLocallyConjugate w x y) :
    ph A W τ w y = ph A W τ w x := by
  rw [ph, ph, kp_eq_of_Rl hF hL hO A r, fv_eq_of_Rl hF hL hO W τ r, ix_eq_of_Rl hF hL hO r]
theorem localClassCondition_of_isLocallyConjugate (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (P : E[X]) {w : Pl E} (hw : IsInertOrChosenSplit W w) {x y : GLv (Fin N) w} (r : IsLocallyConjugate w x y)
    (hx : LocalClassCondition W τ P w x) : LocalClassCondition W τ P w y := by
  obtain ⟨k, hk, rfl⟩ := r
  obtain ⟨h1, h2⟩ := hx
  have c : (k * x * k⁻¹).val.charpoly = x.val.charpoly := by simp
  refine ⟨c.trans h1, ?_⟩
  by_cases h : cP w = w
  · rw [if_pos h] at h2 ⊢
    exact mul_mem (mul_mem hk h2) (inv_mem hk)
  · rw [if_neg h] at h2 ⊢
    rw [Lg_eq_Kw_of_cP_ne h] at hk
    rwa [(τ.cj w).2 k hk x]
end
end OrbitalEulerProduct
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace OrbitalEulerProduct
open UnitaryTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem mem_cl {t : SimpleTraceFormula.GF E N} : t ∈ Subgroup.closure (EverywhereIntegralSet E N) ↔ ∀ w, cp w t ∈ Kw w N := by
  constructor
  · intro h
    have : Subgroup.closure (EverywhereIntegralSet E N) ≤ ⨅ w, (Kw w N).comap (cp w) :=
      (Subgroup.closure_le _).2 fun x hx => Subgroup.mem_iInf.2 hx
    exact Subgroup.mem_iInf.1 (this h)
  · exact fun h => Subgroup.subset_closure h
section
variable (hS : SimpleTraceFormula.Soft E N) (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
  (W : UnitaryTraceComparison.Half E)
include hF hL hO
theorem cp_mem_Lg_of_mem_UF_of_mem_Kw {g : SimpleTraceFormula.GF E N} (hg : g ∈ FiniteAdelicUnitaryGroup₂ E N) {w : Pl E} (hK : cp w g ∈ Kw w N) : cp w g ∈ InertSplitLocalSubgroup w N := by
  by_cases h : cP w = w
  · exact (mem_localGroup_iff_of_inert hF hL hO h).2 ⟨(mem_finiteAdelicUnitary_iff_localComponent.1 hg w w h).symm, hK⟩
  · rwa [Lg_eq_Kw_of_cP_ne h]
theorem mem_closure_KA_of_mem_UF_of_cp_mem_Lg {g : SimpleTraceFormula.GF E N} (hg : g ∈ FiniteAdelicUnitaryGroup₂ E N) (hK : ∀ w, IsInertOrChosenSplit W w → cp w g ∈ InertSplitLocalSubgroup w N) : g ∈ Subgroup.closure (EverywhereIntegralSet E N) := by
  refine mem_cl.2 fun w => ?_
  by_cases hw : IsInertOrChosenSplit W w
  · exact Lg_le_Kw hF hL hO w (hK w hw)
  · rw [mem_finiteAdelicUnitary_iff_localComponent.1 hg _ _ (AutomorphyLiftingStatement.cPl_cPl w)]
    exact conjugateTransposeInverse_mem_maximalCompact _ (Lg_le_Kw hF hL hO _ (hK _ (Or.inr (conjPlace_mem_of_not_isInertOrChosenSplit W hw))))
theorem isLocallyConjugate_of_adelic_conj {γ γ' : FiniteAdelicUnitaryGroup₂ E N} (h : (cjA E N).r γ γ') {w : Pl E} : IsLocallyConjugate w (cp w γ.1) (cp w γ'.1) := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨cp w k.1, cp_mem_Lg_of_mem_UF_of_mem_Kw hF hL hO k.2 (mem_cl.1 hk w), ?_⟩
  rw [e]
  simp
include hS
theorem adelic_conj_of_isLocallyConjugate {γ γ' : FiniteAdelicUnitaryGroup₂ E N} (h : ∀ w, IsInertOrChosenSplit W w → IsLocallyConjugate w (cp w γ.1) (cp w γ'.1)) : (cjA E N).r γ γ' := by
  have : ∀ w, ∃ k : GLv (Fin N) w, k ∈ InertSplitLocalSubgroup w N ∧ (IsInertOrChosenSplit W w → cp w γ'.1 = k * cp w γ.1 * k⁻¹) := fun w => by
    by_cases hw : IsInertOrChosenSplit W w
    · obtain ⟨k, hk, e⟩ := h w hw
      exact ⟨k, hk, fun _ => e⟩
    · exact ⟨1, one_mem _, fun h => absurd h hw⟩
  choose z hz e using this
  obtain ⟨g, hg, hg'⟩ := exists_unitary_localComponent_eq hS W z (fun w h => ((mem_localGroup_iff_of_inert hF hL hO h).1 (hz w)).1)
    (Eventually.of_forall fun w => Lg_le_Kw hF hL hO w (hz w))
  refine ⟨⟨g, hg⟩, mem_closure_KA_of_mem_UF_of_cp_mem_Lg hF hL hO W hg fun w hw => by rw [hg' w hw]; exact hz w, Subtype.ext ?_⟩
  refine unitary_ext_of_isInertOrChosenSplit W γ'.2 (mul_mem (mul_mem hg γ.2) (inv_mem hg)) fun w hw => ?_
  rw [e w hw]
  simp [hg' w hw]
end
theorem det_pos {w : Pl E} (x : GLv (Fin N) w) : 0 < ‖x.val.det‖ := norm_pos_iff.2 (fun h0 => by
  have := x.isUnit
  rw [Matrix.isUnit_iff_isUnit_det, h0] at this
  exact not_isUnit_zero this)
theorem coef_det {w : Pl E} (t : GLv (Fin N) w) (h : ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) : ‖t.val.det‖ ≤ 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff]
  simpa using h 0
theorem productTestFunction_eq_prod_local (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {g : SimpleTraceFormula.GF E N} (hI : ∀ w, cP w = w → cp w g ∈ Kw w N) (S : Finset (Pl E))
    (hs : ∀ w ∉ S, fv W τ w (cp w g) = 1) : fG W τ g = ∏ w ∈ S, fv W τ w (cp w g) := by
  rw [fG, if_pos hI, finprod_mem_def]
  have e : (fun w => Set.mulIndicator W.W (fun w => τ.f w (cp w g)) w) = fun w => fv W τ w (cp w g) := funext fun w => by
    by_cases h : w ∈ W.W <;> simp [Set.mulIndicator, fv, h]
  rw [e]
  exact finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
    by_contra h
    exact hw (hs w h)
theorem adelicKappa_eq_prod_local (A : E[X]) (γ : FiniteAdelicUnitaryGroup₂ E N) (S : Finset (Pl E)) (hs : ∀ w ∉ S, kp A w (cp w γ.1) = 1) :
    adelicKappa A γ = ∏ w ∈ S, kp A w (cp w γ.1) := by
  have e : ∀ w, (∏ᶠ (h : cP w = w), (kap (K := InertCompletion w h) (A.map (toInertCompletion w h)) (cp w γ.1) : ℂ)) = kp A w (cp w γ.1) :=
    fun w => finprod_eq_dif _
  simp only [adelicKappa, e]
  exact finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
    by_contra h
    exact hw (hs w h)
theorem f_ae (hS : SimpleTraceFormula.Soft E N) (τ : ProductTestFunction₅ E N) (g : SimpleTraceFormula.GF E N) : ∀ᶠ w in cofinite, τ.f w (cp w g) = 1 := by
  filter_upwards [τ.ae, hS.ae g] with w h1 h2
  rw [h1, UnitaryTraceFormula.one, if_pos h2]
theorem charpoly_localComponent (w : Pl E) (g : SimpleTraceFormula.GF E N) : (cp w g).val.charpoly = g.val.charpoly.map (AutomorphicRepresentationsGL.ev w) :=
  Matrix.charpoly_map _ _
theorem ev_alg (w : Pl E) : (AutomorphicRepresentationsGL.ev w).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = algebraMap E (Fv E w) := RingHom.ext fun _ => rfl
section
variable (hS : SimpleTraceFormula.Soft E N) (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
  (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N)
include hS hF hL hO
theorem good_iff {P : E[X]} (hP : IsUnitCircleSeparable N P) (γ : FiniteAdelicUnitaryGroup₂ E N) :
    (HasRationalCharpoly P γ ∧ fG W τ γ.1 ≠ 0) ↔ ∀ w, IsInertOrChosenSplit W w → LocalClassCondition W τ P w (cp w γ.1) := by
  have fin := Filter.eventually_cofinite.1 (f_ae hS τ γ.1)
  let S : Finset (Pl E) := fin.toFinset
  have hSf : ∀ w ∉ S, fv W τ w (cp w γ.1) = 1 := fun w hw => by
    have : τ.f w (cp w γ.1) = 1 := by_contra fun hc => hw (fin.mem_toFinset.2 hc)
    by_cases h : w ∈ W.W <;> simp [fv, h, this]
  constructor
  · rintro ⟨h1, h2⟩ w hw
    have hI : ∀ w, cP w = w → cp w γ.1 ∈ Kw w N := by
      by_contra hc
      exact h2 (by rw [fG, if_neg hc])
    refine ⟨by rw [charpoly_localComponent, h1, Polynomial.map_map, ev_alg], ?_⟩
    by_cases h : cP w = w
    · rw [if_pos h]
      exact cp_mem_Lg_of_mem_UF_of_mem_Kw hF hL hO γ.2 (hI w h)
    · rw [if_neg h]
      have hW : w ∈ W.W := hw.resolve_left h
      rw [productTestFunction_eq_prod_local W τ hI S hSf, Finset.prod_ne_zero_iff] at h2
      by_cases hm : w ∈ S
      · simpa [fv, hW] using h2 w hm
      · have : τ.f w (cp w γ.1) = 1 := by_contra fun hc => hm (fin.mem_toFinset.2 hc)
        simp [this]
  · intro h
    have hI : ∀ w, cP w = w → cp w γ.1 ∈ Kw w N := fun w e => by
      have := (h w (Or.inl e)).2
      rw [if_pos e] at this
      exact Lg_le_Kw hF hL hO w this
    refine ⟨?_, ?_⟩
    · have all : ∀ v, (cp v γ.1).val.charpoly = Pw v P := fun v => by
        by_cases hv : IsInertOrChosenSplit W v
        · exact (h v hv).1
        · rw [mem_finiteAdelicUnitary_iff_localComponent.1 γ.2 _ _ (AutomorphyLiftingStatement.cPl_cPl v)]
          exact P_sym _ hP (h _ (Or.inr (conjPlace_mem_of_not_isInertOrChosenSplit W hv))).1
      refine Polynomial.ext fun n => AutomorphicRepresentationsGL.ext_ev fun v => ?_
      have := congrArg (fun p => p.coeff n) (all v)
      simp only [charpoly_localComponent, coeff_map] at this
      rw [this, coeff_map]
      rfl
    · rw [productTestFunction_eq_prod_local W τ hI S hSf, Finset.prod_ne_zero_iff]
      intro w _
      by_cases hw : w ∈ W.W
      · have := (h w (Or.inr hw)).2
        rw [if_neg (W_ne W hw)] at this
        simpa [fv, hw] using this
      · simp [fv, hw]
include W
theorem commute_and_integral_of_mem_centraliserMaximalCompact {γ : FiniteAdelicUnitaryGroup₂ E N} (hs : ∀ w, IsInertOrChosenSplit W w → (cp w γ.1).val.charpoly.Separable) {w : Pl E} (hw : IsInertOrChosenSplit W w)
    {t : GLv (Fin N) w} (ht : t ∈ CentraliserMaximalCompact w (cp w γ.1)) : Commute t (cp w γ.1) ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1 := by
  by_cases h : cP w = w
  · have := (mem_centraliserMaximalCompact_iff_of_inert hF hL hO h (mem_finiteAdelicUnitary_iff_localComponent.1 γ.2 w w h).symm (hs w hw) t).1 ht
    exact this.2
  · have := (mem_centraliserMaximalCompact_iff_of_split hF hL hO h (hs w hw) t).1 ht
    exact ⟨this.1, this.2.1⟩
theorem mem_adelicCompactCentraliser_iff {γ : FiniteAdelicUnitaryGroup₂ E N} (hs : ∀ w, IsInertOrChosenSplit W w → (cp w γ.1).val.charpoly.Separable) (t : SimpleTraceFormula.GF E N) :
    t ∈ T0A γ ↔ t ∈ FiniteAdelicUnitaryGroup₂ E N ∧ ∀ w, IsInertOrChosenSplit W w → cp w t ∈ CentraliserMaximalCompact w (cp w γ.1) := by
  constructor
  · intro ht
    have : T0A γ ≤ (FiniteAdelicUnitaryGroup₂ E N) ⊓ ⨅ w, ⨅ (_ : IsInertOrChosenSplit W w), (CentraliserMaximalCompact w (cp w γ.1)).comap (cp w) := by
      refine (Subgroup.closure_le _).2 ?_
      rintro t ⟨h1, h2, h3⟩
      refine Subgroup.mem_inf.2 ⟨h1, ?_⟩
      refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => ?_
      show cp w t ∈ CentraliserMaximalCompact w (cp w γ.1)
      by_cases h : cP w = w
      · exact (mem_centraliserMaximalCompact_iff_of_inert hF hL hO h (mem_finiteAdelicUnitary_iff_localComponent.1 γ.2 w w h).symm (hs w hw) _).2
          ⟨(mem_finiteAdelicUnitary_iff_localComponent.1 h1 w w h).symm, h2.map (cp w), h3 w⟩
      · refine (mem_centraliserMaximalCompact_iff_of_split hF hL hO h (hs w hw) _).2 ⟨h2.map (cp w), h3 w, le_antisymm (coef_det _ (h3 w)) ?_⟩
        have a := coef_det _ (h3 (cP w))
        rw [mem_finiteAdelicUnitary_iff_localComponent.1 h1 w (cP w) rfl, norm_det_conjugateTransposeInverse] at a
        exact (inv_le_one₀ (det_pos _)).1 a
    have := this ht
    exact ⟨(Subgroup.mem_inf.1 this).1, fun w hw => Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 this).2 w) hw⟩
  · rintro ⟨h1, h2⟩
    refine Subgroup.subset_closure ⟨h1, ?_, fun v n => ?_⟩
    · show t * γ.1 = γ.1 * t
      refine finiteAdelicGL_ext₂ fun v => ?_
      rw [map_mul, map_mul]
      by_cases hv : IsInertOrChosenSplit W v
      · exact (commute_and_integral_of_mem_centraliserMaximalCompact hS hF hL hO W hs hv (h2 v hv)).1.eq
      · have hu : IsInertOrChosenSplit W (cP v) := Or.inr (conjPlace_mem_of_not_isInertOrChosenSplit W hv)
        rw [mem_finiteAdelicUnitary_iff_localComponent.1 h1 _ _ (AutomorphyLiftingStatement.cPl_cPl v), mem_finiteAdelicUnitary_iff_localComponent.1 γ.2 _ _ (AutomorphyLiftingStatement.cPl_cPl v)]
        exact ((commute_and_integral_of_mem_centraliserMaximalCompact hS hF hL hO W hs hu (h2 _ hu)).1.map (ConjugateTransposeInverse _)).eq
    · by_cases hv : IsInertOrChosenSplit W v
      · exact (commute_and_integral_of_mem_centraliserMaximalCompact hS hF hL hO W hs hv (h2 v hv)).2 n
      · have hu : IsInertOrChosenSplit W (cP v) := Or.inr (conjPlace_mem_of_not_isInertOrChosenSplit W hv)
        rw [mem_finiteAdelicUnitary_iff_localComponent.1 h1 _ _ (AutomorphyLiftingStatement.cPl_cPl v), charpoly_Jm_eq_map_charpoly_inv, coeff_map, UnitaryConverseTheorem.norm_cL]
        exact (commute_and_integral_of_mem_centraliserMaximalCompact hS hF hL hO W hs hu (inv_mem (h2 _ hu))).2 n
theorem idx_eq {γ : FiniteAdelicUnitaryGroup₂ E N} (hs : ∀ w, IsInertOrChosenSplit W w → (cp w γ.1).val.charpoly.Separable) (S : Finset (Pl E)) (hSY : ∀ w ∈ S, IsInertOrChosenSplit W w)
    (hout : ∀ w, IsInertOrChosenSplit W w → w ∉ S → CentraliserMaximalCompact w (cp w γ.1) ≤ InertSplitLocalSubgroup w N) : adelicTorusIndex γ = ∏ w ∈ S, ix w (cp w γ.1) := by
  rw [← Finset.prod_coe_sort S (fun w => ix w (cp w γ.1))]
  have M := mem_adelicCompactCentraliser_iff hS hF hL hO W hs
  refine relIndex_prod (T0A γ) (Subgroup.closure (EverywhereIntegralSet E N)) (fun i : S => cp i.1) (fun i => CentraliserMaximalCompact i.1 (cp i.1 γ.1))
    (fun i => InertSplitLocalSubgroup i.1 N) (fun t ht i => ((M t).1 ht).2 _ (hSY _ i.2)) (fun t ht h => ?_) (fun t ht h i => ?_) (fun y hy => ?_)
  · obtain ⟨u, v⟩ := (M t).1 ht
    refine mem_closure_KA_of_mem_UF_of_cp_mem_Lg hF hL hO W u fun w hw => ?_
    by_cases hm : w ∈ S
    · exact h ⟨w, hm⟩
    · exact hout w hw hm (v w hw)
  · exact cp_mem_Lg_of_mem_UF_of_mem_Kw hF hL hO ((M t).1 ht).1 (mem_cl.1 h i.1)
  · let z : ∀ w : Pl E, GLv (Fin N) w := fun w => if hw : w ∈ S then y ⟨w, hw⟩ else 1
    have z1 : ∀ w (hw : w ∈ S), z w = y ⟨w, hw⟩ := fun w hw => dif_pos hw
    have z0 : ∀ w, w ∉ S → z w = 1 := fun w hw => dif_neg hw
    have hz : ∀ w (h : cP w = w), ConjugateTransposeInverse h (z w) = z w := fun w h => by
      by_cases hw : w ∈ S
      · rw [z1 w hw]
        exact ((mem_centraliserMaximalCompact_iff_of_inert hF hL hO h (mem_finiteAdelicUnitary_iff_localComponent.1 γ.2 w w h).symm (hs w (Or.inl h)) _).1 (hy ⟨w, hw⟩)).1
      · rw [z0 w hw, map_one]
    have hK : ∀ᶠ w in cofinite, z w ∈ Kw w N := by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with w hw
      rw [z0 w hw]; exact one_mem _
    obtain ⟨g, hg, e⟩ := exists_unitary_localComponent_eq hS W z hz hK
    refine ⟨g, (M g).2 ⟨hg, fun w hw => ?_⟩, fun i => ?_⟩
    · rw [e w hw]
      by_cases hm : w ∈ S
      · rw [z1 w hm]; exact hy ⟨w, hm⟩
      · rw [z0 w hm]; exact one_mem _
    · rw [e i.1 (hSY _ i.2), z1 i.1 i.2]
end
end OrbitalEulerProduct
end
end
