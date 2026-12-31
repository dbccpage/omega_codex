import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.FiniteCodimensionFamily
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.EqualIndex
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {C : CoordinateChart K} [Fact C.p.Prime] {T : Finset (P ka K)} {S : ValuationSubringSet K} {Y : ConstantExtensionFamily ka K}

theorem polynomial_family_finsum_bx (H : DefinabilityHypotheses ka C S T) {D : WeightData ka K HR.Qb k} (hD : D.IsValidWeightData) (r : ℤ) {x} (hx : x ∈ D.T) (W : ∀ γ, P ka K → G (Y.X γ) k → HR.Qb) (hW : ∀ γ, IsNormTraceLift₂ _ D x (W γ x))
    {σ : Type} {s₀ : K} (h0 : s₀ ≠ 0) (f : Option (Fin k × Fin k) → (X : Ce ka K) → (σ → X.kb) → X.L) (hf : ∀ o, IsPolynomialFamily₂ ka σ (f o)) :
    IsCharacterSumOn C Y σ (fun γ a => ∀ V, liesOverPlace₄ _ x V → V.1.valuation (f none _ a) = V.1.valuation (algebraMap K (Y.X γ).L s₀))
      fun γ a => ∑ᶠ (δ : G (Y.X γ) k) (_ : ∀ i j, f none _ a * δ.val i j = f (some (i, j)) _ a), bx _ D r (W γ) x δ := by
  obtain ⟨e, b, p, hp⟩ := exists_common_polyFamily_coords hf
  obtain ⟨h, h1, h2⟩ := H.wr ka K C S T H.ok H.hT k D r x hx e b s₀ hD h0
  refine isCharacterSumOn_mono (isCharacterSumOn_comp_aeval (G := fun _ _ => True) H h1 p) fun γ a g => ⟨trivial, ?_⟩
  simp only [hp _ _ a (Y.ok γ)] at g ⊢
  exact h2 _ _ _ _ (Y.ok γ) (hW γ) g

theorem finsum_module_iso_family (H : DefinabilityHypotheses ka C S T) {D : WeightData ka K HR.Qb k} (hD : D.IsValidWeightData) (hT : D.T = T) {r : ℤ} (W : ∀ γ, P ka K → G (Y.X γ) k → HR.Qb) (hW : ∀ γ, ∀ x ∈ T, IsNormTraceLift₂ _ D x (W γ x))
    {ζ : Type} (a₀ : ∀ γ, ζ → (Y.X γ).kb) {c c' : ℕ} (hc : (c : ℤ) - c' = D.b * r) :
    IsCharacterSumInFamilies C T Y a₀ c c' fun γ A B => ∑ᶠ (δ : G (Y.X γ) k) (_ : ∀ v : Fin k → (Y.X γ).L, δ.val *ᵥ v ∈ A ↔ v ∈ B), ∏ x ∈ T, bx _ D r (W γ) x δ := by
  rintro σ _ ε Q M Q' M' ⟨_, -, ⟨-, -, h5⟩, h6⟩ ⟨s₀, h0, ⟨-, ⟨n, g, s, h2, h3, h4⟩, -⟩, h6'⟩
  let gg : (X : Ce ka K) → (σ → X.kb) → Fin k ⊕ Fin n → Fin k → X.L := fun X a => Sum.elim (fun j => Pi.single j (s X a)) (g X a)
  obtain ⟨u, hu, hb⟩ := exists_boundedAtSubmodule_polynomialFamily T (f := fun (o : (Fin k ⊕ Fin n) × Fin k) X a => gg X a o.1 o.2) (by
    rintro ⟨j | j, i⟩
    · by_cases e : i = j
      · exact polyFamily_pc h3 fun X a _ => by simp [gg, e]
      · exact polyFamily_pc polynomialFamily_zero fun X a _ => by simp [gg, e]
    · exact h2 j i)
  obtain ⟨e, b, hB⟩ := exists_basis_boundedAtSubmodule H ((fun x => if x = D.z then (D.t : K) ^ (-(D.M * r)) else 1) * u) fun x => mul_ne_zero (by
    dsimp only; split_ifs; exacts [zpow_ne_zero _ D.t.ne_zero, one_ne_zero]) (hu x)
  let ρ := ((Fin k ⊕ Fin n) × Fin k) × Fin e
  let co : (X : Ce ka K) → (ρ → X.kb) → Fin k ⊕ Fin n → Fin k → X.L := fun X y o i => ∑ v, y ((o, i), v) • algebraMap K X.L (b v)
  have hco : ∀ o i, IsPolynomialFamily₂ ka (σ ⊕ ρ) fun X a => co X (a ∘ Sum.inr) o i := fun o i =>
    polynomialFamily_sum H _ fun v => polyFamily_pc (polynomialFamily_aeval_smul (MvPolynomial.X (Sum.inr ((o, i), v))) (b v)) fun X a _ => by simp
  have d1 := definable_forall_fintype H fun l : Fin n × Fin k => definable_eq_of_polyFamily H (polynomialFamily_mul H (polyFamily_rename h3 Sum.inl) (hco (.inr l.1) l.2))
    (polynomialFamily_sum H Finset.univ fun j => polynomialFamily_mul H (hco (.inl j) l.2) (polyFamily_rename (h2 l.1 j) Sum.inl))
  have d2 := definable_forall_fintype H fun l => h5 _ Sum.inl (fun X a => co X (a ∘ Sum.inr) (.inr l)) (hco _)
  have h1 := (isCharacterSumOn_sum_and_prod (G := fun γ a => Q' _ (a ∘ Sum.inl)) H T _ fun x hx => isCharacterSumOn_mono
    (polynomial_family_finsum_bx H hD r (hT ▸ hx) W (fun γ => hW γ x hx) h0 (fun o X a => o.elim (s X (a ∘ Sum.inl)) fun ij => co X (a ∘ Sum.inr) (.inl ij.2) ij.1)
      (by rintro (_ | ij); exacts [polyFamily_rename h3 Sum.inl, hco _ _])) fun γ a q => ⟨(h4 _ _ (Y.ok γ) q).2.2 x hx, rfl⟩).2
  refine isCharacterSumOn_mono (isCharacterSumOn_finsum (G := fun γ a => Q' _ a) H (isCharacterSumOn_ite H (definable_and H d1 d2) (isCharacterSumOn_mono h1 fun γ a g => ⟨g.1, rfl⟩)))
    fun γ a qq => ⟨qq.2.2, ?_⟩
  obtain ⟨-, q, q'⟩ := qq
  clear d1 d2 h1 hco
  beta_reduce
  have hX := Y.ok γ
  generalize W γ = W'
  generalize Y.X γ = X at *
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Option.elim, finsum_eq_if]
  obtain ⟨k1, k2, k3⟩ := h4 X a hX q'
  have hz : D.z ∈ T := hT ▸ hD.1
  have hs : s X a ≠ 0 := fun e0 => by
    obtain ⟨V, hV⟩ := (localExtensionProperties_of_isUnif H.e0 hX hD.2.1).ex
    have := (k3 _ hz V hV).symm
    simp [e0, h0] at this
  have hl : ∀ (δ : G X k) i j, (δ.val *ᵥ gg X a (.inl j)) i = s X a * δ.val i j := fun δ i j => by simp [gg, mul_comm]
  have hu1 : ∀ δ δ' : G X k, (∀ i j, s X a * δ.val i j = s X a * δ'.val i j) → δ = δ' := fun δ δ' h =>
    Units.ext (Matrix.ext fun i j => mul_left_cancel₀ hs (h i j))
  have hr : ∀ (δ : G X k) l i, s X a * (δ.val *ᵥ gg X a (.inr l)) i = ∑ j, s X a * δ.val i j * g X a l j := fun δ l i => by
    simp [gg, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hg : ∀ o, gg X a o ∈ M' X a := by
    rintro (j | l)
    · have := k2 _ (Submodule.subset_span ⟨j, rfl⟩)
      rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this
    · rw [k1]; exact Submodule.subset_span ⟨l, rfl⟩
  refine finsum_eq_finsum_of_rel (fun y (δ : G X k) => ∀ o, co X y o = δ.val *ᵥ gg X a o) _ _ (fun y δ h => ?_) (fun y h => ?_) (fun δ h => ?_)
    (fun y δ δ' h h' => hu1 _ _ fun i j => by rw [← hl, ← hl, ← h, h'])
    fun y y' δ h h' => funext fun w => congrFun ((hB X hX).1 (a₁ := fun v => y (w.1, v)) (a₂ := fun v => y' (w.1, v)) (congrFun ((h w.1.1).trans (h' w.1.1).symm) w.1.2)) w.2
  · simp only [h, hl]
    rw [Finset.prod_congr rfl fun x _ => (finsum_eq_single _ δ fun δ' e => if_neg fun h => e (hu1 _ _ h)).trans (if_pos fun _ _ => rfl)]
    by_cases hw : ∏ x ∈ T, bx X D r W' x δ = 0
    · simp [hw]
    refine hasCodimension_if ⟨fun h => mulVec_mem_iff_of_hasCodimension H hX hD hT (Finset.prod_ne_zero_iff.1 hw) (h6 X a hX q) (h6' X a hX q') hc fun v hv => ?_,
      fun h => ⟨fun l => hr δ _ _, fun l => ⟨q, (h _).2 (hg _)⟩⟩⟩
    rw [k1] at hv
    refine (Submodule.span_le (p := (M X a).comap (δ.val.mulVecLin.restrictScalars (RegularFunctionsOff X T)))).2 ?_ hv
    rintro _ ⟨l, rfl⟩
    exact (h.2 l).2
  · obtain ⟨⟨h7, -⟩, h8⟩ := ite_ne_right_iff.1 h
    have h9 := Finset.prod_ne_zero_iff.1 h8 _ hz
    by_contra hn
    refine h9 (finsum_eq_zero_of_forall_eq_zero fun δ => if_neg fun h => hn ⟨δ, ?_⟩)
    rintro (j | l) <;> funext i
    · rw [hl, h]
    · refine mul_left_cancel₀ hs ?_
      rw [hr, h7 (l, i)]; simp only [h]
  · obtain ⟨h7, h8⟩ := ite_ne_right_iff.1 h
    choose y hy using fun o : (Fin k ⊕ Fin n) × Fin k => (hB X hX).2 _ (mem_standardModule_iff.1 ((h6 X a hX q).1 ((h7 _).2 (hg o.1))) o.2)
      (show ∑ j, δ.val o.2 j * gg X a o.1 j ∈ _ from sum_mem fun j _ => mul_mem_boundedAtSubmodule (fun x hx V hV => (bounded_and_valuation_det_of_weightData H.e0 hX hD (hT ▸ hx) (Finset.prod_ne_zero_iff.1 h8 x hx) hV).1 o.2 j) (hb (o.1, j) X a hX))
    exact ⟨fun w => y w.1 w.2, fun o => funext fun i => hy (o, i)⟩

theorem polynomialFamilies_of_premises : E0 → E1 → PointsAreDegreeOnePlaces → FreeVariableSumClosure → K1 → CodimensionModuleCharts → ModuleIndexDegree → BaseWeightInCoordinates → C2 := by
  intro e0 e1 pt kit k1 ms ix wr ka K _ _ _ C _ S T ok hT k D r s c up dn hD hDT hl
  have H : DefinabilityHypotheses ka C S T := ⟨e0, e1, pt, kit, k1, ms, ix, wr, ok, hT⟩
  let Y : ConstantExtensionFamily ka K :=
    { Γ := {y : Σ X : Ce ka K, (X.L →ₐ[K] Cl K) × (P ka K → G X k → HR.Qb) × (Fin s × Fin C.m → X.kb) × (Fin s → P X.kb X.L) //
        y.1.IsValidConstantExtension ∧ (∀ x ∈ T, IsNormTraceLift₂ y.1 D x (y.2.2.1 x)) ∧ ∀ i, (∀ x ∈ T, ¬ liesOverPlace₄ y.1 x (y.2.2.2.2 i)) ∧ IsPlaceOfPoint C y.1 y.2.1 (y.2.2.2.2 i) (cv y.1 y.2.1 ∘ y.2.2.2.1 ∘ Prod.mk i)}
      X := fun γ => γ.1.1
      ι := fun γ => γ.1.2.1
      ok := fun γ => γ.2.1 }
  have h1 := finsum_module_iso_family (Y := Y) H hD hDT (r := r) (fun γ => γ.1.2.2.1) (fun γ => γ.2.2.1) (fun γ => γ.1.2.2.2.1) (c := c + up.length) (c' := c + dn.length)
    (by rw [← hl]; push_cast; ring)
  have h2 := isCharacterSumInFamilies_cn (Y := Y) H (fun γ => γ.1.2.2.2.2) Prod.mk (fun i γ => (γ.2.2.2 i).1) (fun i γ => (γ.2.2.2 i).2) dn (hasCodimension_swap h1)
  have h3 := isCharacterSumInFamilies_cn (Y := Y) H (fun γ => γ.1.2.2.2.2) Prod.mk (fun i γ => (γ.2.2.2 i).1) (fun i γ => (γ.2.2.2 i).2) up (hasCodimension_swap h2)
  obtain ⟨h, h4, h5⟩ := hasCodimension_top H h3
  refine ⟨_, (kit ka K C S T ok hT).1 s _ h h4 fun _ _ => rfl, fun X ι W' z V hX hz hW => ?_⟩
  obtain ⟨p1, p2⟩ := (pt ka K C S T ok hT).2.2 X ι hX
  choose a ha using fun u : Fin s × Fin C.m => (Set.ext_iff.1 p1 (z u.1 u.2)).2 ((hz u.1).1.2 u.2)
  have := h5 ⟨⟨X, ι, W', a, V⟩, hX, hW, fun i => ⟨fun x hx ho => ((p2 _ (hz i).1).2 _ x (hz i).2 ho).2.1 hx, by
    convert (hz i).2; exact funext fun j => ha (i, j)⟩⟩ a rfl
  rw [← show cv X ι ∘ a = fun u => z u.1 u.2 from funext ha]
  exact this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
