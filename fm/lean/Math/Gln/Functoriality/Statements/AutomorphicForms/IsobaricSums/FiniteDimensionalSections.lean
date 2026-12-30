import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace KTypeSectionsFinite
theorem lagrange_exists_uniform_bound_of_finiteDimensional {X : Type} (T : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ T]
    (hb : ∀ F ∈ T, ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B) (C : X → ℝ) :
    ∃ C' : ℝ, ∀ e : ℝ, 0 ≤ e → ∀ F ∈ T, (∀ x, ‖F x‖ ≤ C x * e) → ∀ x, ‖F x‖ ≤ C' * e := by
  have e : Submodule.span ℂ (Set.range fun F : T => F.1) = T := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun F hF => Submodule.subset_span ⟨⟨F, hF⟩, rfl⟩
    rintro _ ⟨F, rfl⟩; exact F.2
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun F : T => F.1)) := by rw [e]; infer_instance
  obtain ⟨n, t, c, h⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion (fun F : T => F.1)
  choose B hB using fun j => hb (t j).1 (t j).2
  refine ⟨∑ j, (∑ x ∈ (c j).support, ‖c j x‖ * C x) * |B j|, fun a ha F hF hC x => ?_⟩
  have h1 := congrFun (h F (by rw [e]; exact hF)) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have h2 : ‖(c j).sum fun x a => a * F x‖ ≤ (∑ x ∈ (c j).support, ‖c j x‖ * C x) * a := by
    rw [Finsupp.sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
  have h3 : ‖(t j).1 x‖ ≤ |B j| := (hB j x).trans (le_abs_self _)
  calc _ ≤ ((∑ x ∈ (c j).support, ‖c j x‖ * C x) * a) * |B j| :=
        mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
    _ = _ := by ring
theorem prods_bd {r : ℕ} {H : Fin r → Type} (V : ∀ i, Set (H i → ℂ)) (L : ∀ i, H i → ℝ)
    (hV : ∀ i, ∀ φ ∈ V i, ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C * Real.exp (L i g)) :
    ∀ Φ ∈ prods V, ∃ C : ℝ, ∀ y, ‖Φ y‖ ≤ C * Real.exp (∑ i, L i (y i)) := by
  intro Φ hΦ
  induction hΦ using Submodule.span_induction with
  | mem Φ h =>
    obtain ⟨φ, hφ, rfl⟩ := h
    choose C hC using fun i => hV i _ (hφ i)
    refine ⟨∏ i, C i, fun y => ?_⟩
    rw [norm_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hC i _
  | zero => exact ⟨0, fun y => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    exact ⟨A + B, fun y => by
      rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hA y) (hB y))⟩
  | smul c a _ ha =>
    obtain ⟨A, hA⟩ := ha
    refine ⟨‖c‖ * A, fun y => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA y) (norm_nonneg _)
theorem prods_mono {r : ℕ} {H : Fin r → Type} {V V' : ∀ i, Set (H i → ℂ)} (h : ∀ i, V i ⊆ V' i) :
    prods V ≤ prods V' :=
  Submodule.span_mono fun _ ⟨φ, hφ, e⟩ => ⟨φ, fun i => h i (hφ i), e⟩
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def logModulusRho (y : ∀ i, G K (m i)) : ℝ := ∑ i, rho m i * LogAbsDet (y i)
def NormalizedLeviRestriction (f : Fa K (∑ i, m i)) (k : G K (∑ i, m i)) (y : ∀ i, G K (m i)) : ℂ :=
  exp (-(logModulusRho y : ℂ)) * f (adelicBlockDiagonal y * k)
theorem logModulusRho_update (hm : ∀ i (a b : G K (m i)), LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b) (y : ∀ i, G K (m i)) (i : Fin r)
    (h : G K (m i)) : logModulusRho (Function.update y i h) = rho m i * LogAbsDet h + logModulusRho (Function.update y i 1) := by
  have h1 : LogAbsDet (1 : G K (m i)) = 0 := by
    have := hm i 1 1
    rw [mul_one] at this; linarith
  have h2 : ∀ j, rho m j * LogAbsDet (Function.update y i h j) =
      (if j = i then rho m i * LogAbsDet h else 0) + rho m j * LogAbsDet (Function.update y i 1 j) := fun j => by
    by_cases e : j = i
    · subst e; simp [h1]
    · simp [e]
  simp only [logModulusRho]
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
  simp
theorem adelicBlockDiagonal_update (lm : ∀ y y' : ∀ i, G K (m i), adelicBlockDiagonal (y * y') = adelicBlockDiagonal y * adelicBlockDiagonal y') (y : ∀ i, G K (m i)) (i : Fin r)
    (h : G K (m i)) : adelicBlockDiagonal (Function.update y i h) = adelicBlockDiagonal (Pi.mulSingle i h) * adelicBlockDiagonal (Function.update y i 1) := by
  rw [← lm]
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp
  · simp [e]
theorem lev_comm (lm : ∀ y y' : ∀ i, G K (m i), adelicBlockDiagonal (y * y') = adelicBlockDiagonal y * adelicBlockDiagonal y') (y : ∀ i, G K (m i)) (i : Fin r)
    (h : G K (m i)) : adelicBlockDiagonal (Pi.mulSingle i h) * adelicBlockDiagonal (Function.update y i 1) =
      adelicBlockDiagonal (Function.update y i 1) * adelicBlockDiagonal (Pi.mulSingle i h) := by
  rw [← lm, ← lm]
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp
  · simp [e]
theorem slice_eq (hm : ∀ i (a b : G K (m i)), LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b)
    (lm : ∀ y y' : ∀ i, G K (m i), adelicBlockDiagonal (y * y') = adelicBlockDiagonal y * adelicBlockDiagonal y') (f : Fa K (∑ i, m i))
    (k : G K (∑ i, m i)) (y : ∀ i, G K (m i)) (i : Fin r) :
    (fun h => NormalizedLeviRestriction f k (Function.update y i h)) = exp (-(logModulusRho (Function.update y i 1) : ℂ)) • fun h : G K (m i) =>
      exp (-((1 + 0) * rho m i * LogAbsDet h)) * f (adelicBlockDiagonal (Pi.mulSingle i h) * (adelicBlockDiagonal (Function.update y i 1) * k)) := by
  funext h
  simp only [NormalizedLeviRestriction, Pi.smul_apply, smul_eq_mul]
  have e : exp (-((rho m i * LogAbsDet h + logModulusRho (Function.update y i 1) : ℝ) : ℂ)) =
      exp (-(logModulusRho (Function.update y i 1) : ℂ)) * exp (-((1 + 0) * rho m i * LogAbsDet h)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [logModulusRho_update hm, adelicBlockDiagonal_update lm y i h, e, mul_assoc (adelicBlockDiagonal (Pi.mulSingle i h)), mul_assoc (exp _)]
def SliceKTypeMap (hK : ∀ y : ∀ i, G K (m i), (∀ i, y i ∈ StandardMaximalCompactAdelic K _) → adelicBlockDiagonal y ∈ StandardMaximalCompactAdelic K _) (i : Fin r) (k : StandardMaximalCompactAdelic K (∑ i, m i)) :
    (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ) →ₗ[ℂ] (StandardMaximalCompactAdelic K (m i) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun κ => ⟨adelicBlockDiagonal (Pi.mulSingle i κ.1) * k.1, mul_mem (hK _ fun j => by
    by_cases e : j = i
    · subst e; simp
    · simp [e, one_mem]) k.2⟩
theorem levi_slice_of_hasKTypes (hm : ∀ i (a b : G K (m i)), LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b)
    (h0 : ∀ i, ∀ k ∈ StandardMaximalCompactAdelic K (m i), LogAbsDet k = 0)
    (lm : ∀ y y' : ∀ i, G K (m i), adelicBlockDiagonal (y * y') = adelicBlockDiagonal y * adelicBlockDiagonal y')
    (hK : ∀ y : ∀ i, G K (m i), (∀ i, y i ∈ StandardMaximalCompactAdelic K _) → adelicBlockDiagonal y ∈ StandardMaximalCompactAdelic K _)
    {T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)} {f : Fa K (∑ i, m i)} (hf : HasKTypesIn T f) (k : StandardMaximalCompactAdelic K (∑ i, m i))
    (y : ∀ i, G K (m i)) (i : Fin r) : HasKTypesIn (T.map (SliceKTypeMap hK i k)) fun h : G K (m i) =>
      exp (-((1 + 0) * rho m i * LogAbsDet h)) * f (adelicBlockDiagonal (Pi.mulSingle i h) * (adelicBlockDiagonal (Function.update y i 1) * k.1)) := by
  intro a
  have key : (fun κ : StandardMaximalCompactAdelic K (m i) => exp (-((1 + 0) * rho m i * LogAbsDet (a * κ.1))) *
      f (adelicBlockDiagonal (Pi.mulSingle i (a * κ.1)) * (adelicBlockDiagonal (Function.update y i 1) * k.1))) =
      exp (-((1 + 0) * rho m i * LogAbsDet a)) • SliceKTypeMap hK i k
        (fun κ' => f ((adelicBlockDiagonal (Pi.mulSingle i a) * adelicBlockDiagonal (Function.update y i 1)) * κ'.1)) := by
    funext κ
    have e : adelicBlockDiagonal (Pi.mulSingle i (a * κ.1)) * (adelicBlockDiagonal (Function.update y i 1) * k.1) =
        (adelicBlockDiagonal (Pi.mulSingle i a) * adelicBlockDiagonal (Function.update y i 1)) * (adelicBlockDiagonal (Pi.mulSingle i κ.1) * k.1) := by
      rw [Pi.mulSingle_mul, lm, mul_assoc, mul_assoc, ← mul_assoc (adelicBlockDiagonal (Pi.mulSingle i κ.1)), lev_comm lm, mul_assoc]
    show _ = exp _ * f _
    rw [e, hm i, h0 i _ κ.2, add_zero, add_zero]
  exact key ▸ Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hf _))
theorem f_eq (li : ∀ (p p' : G K (∑ i, m i)) y y', HasAdelicLeviComponent p y → HasAdelicLeviComponent p' y' → HasAdelicLeviComponent (p * p') (y * y'))
    (l1 : ∀ y : ∀ i, G K (m i), HasAdelicLeviComponent (adelicBlockDiagonal y) y)
    (linv : ∀ (p : G K (∑ i, m i)) y, HasAdelicLeviComponent p y → HasAdelicLeviComponent p⁻¹ y⁻¹)
    {f : Fa K (∑ i, m i)} (hf : ∀ u, HasAdelicLeviComponent u (1 : ∀ i, G K (m i)) → ∀ g, f (u * g) = f g) {p : G K (∑ i, m i)}
    {y : ∀ i, G K (m i)} (h : HasAdelicLeviComponent p y) (k : G K (∑ i, m i)) : f (p * k) = f (adelicBlockDiagonal y * k) := by
  have h1 : HasAdelicLeviComponent (p * (adelicBlockDiagonal y)⁻¹) (1 : ∀ i, G K (m i)) := by
    have := li _ _ _ _ h (linv _ _ (l1 y))
    rwa [mul_inv_cancel] at this
  have := hf _ h1 (adelicBlockDiagonal y * k)
  rwa [show p * (adelicBlockDiagonal y)⁻¹ * (adelicBlockDiagonal y * k) = p * k by group] at this
theorem delta_eq (y : ∀ i, G K (m i)) : (∏ i, abI (adelicDet (y i)) ^ rho m i : ℝ) = Real.exp (logModulusRho y) := by
  simp only [logModulusRho, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (ideleNorm_pos₂ _), LogAbsDet, mul_comm]
theorem f_Phi (li : ∀ (p p' : G K (∑ i, m i)) y y', HasAdelicLeviComponent p y → HasAdelicLeviComponent p' y' → HasAdelicLeviComponent (p * p') (y * y'))
    (l1 : ∀ y : ∀ i, G K (m i), HasAdelicLeviComponent (adelicBlockDiagonal y) y)
    (linv : ∀ (p : G K (∑ i, m i)) y, HasAdelicLeviComponent p y → HasAdelicLeviComponent p⁻¹ y⁻¹)
    {f : Fa K (∑ i, m i)} (hf : ∀ u, HasAdelicLeviComponent u (1 : ∀ i, G K (m i)) → ∀ g, f (u * g) = f g) {p : G K (∑ i, m i)}
    {y : ∀ i, G K (m i)} (h : HasAdelicLeviComponent p y) (k : G K (∑ i, m i)) : f (p * k) = (Real.exp (logModulusRho y) : ℂ) * NormalizedLeviRestriction f k y := by
  rw [f_eq li l1 linv hf h, NormalizedLeviRestriction, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]
def LeftInvariantKTypeSpace (T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)) : Submodule ℂ (Fa K (∑ i, m i)) where
  carrier := {w | HasKTypesIn T w ∧ ∀ u, HasAdelicLeviComponent u (1 : ∀ i, G K (m i)) → ∀ g, w (u * g) = w g}
  zero_mem' := ⟨fun a => zero_mem _, fun _ _ _ => rfl⟩
  add_mem' a b := ⟨fun x => add_mem (a.1 x) (b.1 x), fun u hu g => by simp [a.2 u hu g, b.2 u hu g]⟩
  smul_mem' c w a := ⟨fun x => Submodule.smul_mem _ c (a.1 x), fun u hu g => by simp [a.2 u hu g]⟩
def LamMap (P : Finset (StandardMaximalCompactAdelic K (∑ i, m i))) : Fa K (∑ i, m i) →ₗ[ℂ] (P → (∀ i, G K (m i)) → ℂ) where
  toFun w k y := NormalizedLeviRestriction w k.1.1 y
  map_add' a b := by
    funext k y
    simp [NormalizedLeviRestriction, mul_add]
  map_smul' c a := by
    funext k y
    simp only [NormalizedLeviRestriction, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
end KTypeSectionsFinite
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
open KTypeSectionsFinite in
theorem kType_sections_finiteDimensional_of_basics : KTypeSectionsFiniteOfInputs := by
  intro hB hL hBig hP K _ _ r m π hm T hT
  obtain ⟨l1, lm, -, -, li, l6, -, hK, iw, -⟩ := hL hB K r m hm
  have hmul : ∀ i (a b : G K (m i)), LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b := fun i => (hB K (m i)).2.1
  have h0 : ∀ i, ∀ k ∈ StandardMaximalCompactAdelic K (m i), LogAbsDet k = 0 := fun i => (hB K (m i)).2.2.2.1
  have linv : ∀ (p : G K (∑ i, m i)) y, HasAdelicLeviComponent p y → HasAdelicLeviComponent p⁻¹ y⁻¹ := fun p y h => (l6 p y h).1
  have hW : ∀ (k : StandardMaximalCompactAdelic K (∑ i, m i)) (i : Fin r), ∃ W : Submodule ℂ (Fa K (m i)), FiniteDimensional ℂ W ∧
      (W : Set (Fa K (m i))) ⊆ (π i).fin ∧ ∀ φ ∈ (π i).1, HasKTypesIn (T.map (SliceKTypeMap hK i k)) φ → φ ∈ W := fun k i =>
    (hBig hB K (m i) (hm i) (π i)).2.2 _ inferInstance
  choose W hW1 hW2 hW3 using hW
  have memP : ∀ f, IsContinuousInducedSection π 0 f → HasKTypesIn T f → ∀ k : StandardMaximalCompactAdelic K (∑ i, m i),
      NormalizedLeviRestriction f k.1 ∈ prods fun i => (W k i : Set (G K (m i) → ℂ)) := fun f hf hTf k =>
    (hP r (fun i => G K (m i)) (W k) (hW1 k)).2 _ fun i y => by
      rw [slice_eq hmul lm]
      exact Submodule.smul_mem _ _ (hW3 k i _ (hf.2.2 i _) (levi_slice_of_hasKTypes hmul h0 lm hK hTf k y i))
  refine ⟨?_, fun f hf hTf => ⟨fun k hk => ⟨NormalizedLeviRestriction f k, prods_mono (fun i => hW2 ⟨k, hk⟩ i) (memP f hf hTf ⟨k, hk⟩),
    fun p y hpy => ?_⟩, fun hc x hx => ?_⟩⟩
  · obtain ⟨P, hPt⟩ := UnitaryWhittaker.CuspidalAdmissibility.pts T
    let Y : Submodule ℂ (P → (∀ i, G K (m i)) → ℂ) :=
      Submodule.pi Set.univ fun k => prods fun i => (W k.1 i : Set (G K (m i) → ℂ))
    have hY : FiniteDimensional ℂ Y := (Submodule.fg_iff_finiteDimensional _).1
      (Submodule.fg_pi fun k => (Submodule.fg_iff_finiteDimensional _).2
        (hP r (fun i => G K (m i)) (W k.1) (hW1 k.1)).1)
    have inj : ∀ w ∈ LeftInvariantKTypeSpace (m := m) T, LamMap P w = 0 → w = 0 := fun w hw e0 => by
      funext g
      obtain ⟨p, y, k, hk, hpy, rfl⟩ := iw g
      rw [f_eq li l1 linv hw.2 hpy]
      have h1 : (fun κ : StandardMaximalCompactAdelic K (∑ i, m i) => w (adelicBlockDiagonal y * κ.1)) = 0 := hPt _ (hw.1 _) fun x hx => by
        have h2 : NormalizedLeviRestriction w x.1 y = 0 := congrFun (congrFun e0 ⟨x, hx⟩) y
        exact (mul_eq_zero.1 h2).resolve_left (Complex.exp_ne_zero _)
      exact congrFun h1 ⟨k, hk⟩
    have : FiniteDimensional ℂ ↥(LeftInvariantKTypeSpace (m := m) T ⊓ Y.comap (LamMap P)) := Module.Finite.of_injective
      (((LamMap P).comp (LeftInvariantKTypeSpace (m := m) T ⊓ Y.comap (LamMap P)).subtype).codRestrict Y fun x => x.2.2) fun x y hxy => by
        have h : LamMap P x.1 = LamMap P y.1 := congrArg Subtype.val hxy
        have : x.1 - y.1 = 0 := inj _ (sub_mem x.2.1 y.2.1) (by rw [map_sub, h, sub_self])
        exact Subtype.ext (sub_eq_zero.1 this)
    refine ⟨LeftInvariantKTypeSpace (m := m) T ⊓ Y.comap (LamMap P), this, fun f hf hTf => ⟨⟨hTf, hf.2.1⟩, fun k _ => ?_⟩⟩
    exact memP f hf hTf k.1
  · rw [delta_eq]
    exact f_Phi li l1 linv hf.2.1 hpy k
  · have hcp : CompactSpace (StandardMaximalCompactAdelic K (∑ i, m i)) := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB K (∑ i, m i)
      exact isCompact_iff_compactSpace.1 h
    have hb : ∀ F ∈ T, ∃ B : ℝ, ∀ κ, ‖F κ‖ ≤ B := fun F hF => by
      obtain ⟨B, h⟩ := isCompact_univ.exists_bound_of_continuousOn (hc F hF).continuousOn
      exact ⟨B, fun κ => h κ (Set.mem_univ _)⟩
    have hpt : ∀ κ : StandardMaximalCompactAdelic K (∑ i, m i), ∃ C : ℝ, ∀ (p : G K (∑ i, m i)) y, HasAdelicLeviComponent p y →
        ‖f (p * κ.1)‖ ≤ C * Real.exp (∑ i, (x i + rho m i) * LogAbsDet (y i)) := fun κ => by
      obtain ⟨C, hC⟩ := prods_bd (fun i => (π i).fin) (fun i g => x i * LogAbsDet g) (fun i φ hφ => (hx i).1 φ hφ)
        (NormalizedLeviRestriction f κ.1) (prods_mono (fun i => hW2 κ i) (memP f hf hTf κ))
      refine ⟨C, fun p y hpy => ?_⟩
      rw [f_Phi li l1 linv hf.2.1 hpy κ.1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have e : Real.exp (∑ i, (x i + rho m i) * LogAbsDet (y i)) =
          Real.exp (logModulusRho y) * Real.exp (∑ i, x i * LogAbsDet (y i)) := by
        rw [← Real.exp_add, logModulusRho, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hC y) (Real.exp_pos _).le
    choose C hC using hpt
    obtain ⟨C', h⟩ := lagrange_exists_uniform_bound_of_finiteDimensional T hb C
    exact ⟨C', fun p y k hk hpy => h _ (Real.exp_pos _).le (fun κ => f (p * κ.1)) (hTf p)
      (fun κ => hC κ p y hpy) ⟨k, hk⟩⟩
end IsobaricSumTheory
end
end
