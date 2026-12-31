import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

structure ConstantExtensionFamily (ka K : Type) [Field ka] [Field K] [Algebra ka K] where
  Γ : Type 1
  X : Γ → Ce ka K
  ι : ∀ γ, (X γ).L →ₐ[K] Cl K
  ok : ∀ γ, (X γ).IsValidConstantExtension

structure DefinabilityHypotheses (ka : Type) {K : Type} [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (T : Finset (P ka K)) : Prop where
  e0 : E0
  e1 : E1
  pt : PointsAreDegreeOnePlaces
  kit : FreeVariableSumClosure
  k1 : K1
  ms : CodimensionModuleCharts
  ix : ModuleIndexDegree
  wr : BaseWeightInCoordinates
  ok : IsAdmissibleCurveCoordinates C ka S
  hT : ∀ x, x ∈ T ↔ x.1 ∈ S

theorem finsum_eq_finsum_of_rel {Y Z M : Type} [AddCommMonoid M] (R : Y → Z → Prop) (F : Y → M) (H : Z → M) (h1 : ∀ y z, R y z → F y = H z)
    (h2 : ∀ y, F y ≠ 0 → ∃ z, R y z) (h3 : ∀ z, H z ≠ 0 → ∃ y, R y z) (h4 : ∀ y z z', R y z → R y z' → z = z')
    (h5 : ∀ y y' z, R y z → R y' z → y = y') : ∑ᶠ y, F y = ∑ᶠ z, H z := by
  rw [← finsum_mem_support F, ← finsum_mem_support H, ← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem]
  choose e he using h2
  refine finsum_eq_of_bijective (fun y => ⟨e y.1 y.2, fun h => y.2 ((h1 _ _ (he y.1 y.2)).trans h)⟩) ⟨fun y y' h => ?_, fun z => ?_⟩ fun y => h1 _ _ (he y.1 y.2)
  · have h : e y.1 y.2 = e y'.1 y'.2 := congrArg Subtype.val h
    exact Subtype.ext (h5 _ _ _ (he y.1 y.2) (h ▸ he y'.1 y'.2))
  · obtain ⟨y, hy⟩ := h3 z.1 z.2
    have : F y ≠ 0 := by rw [h1 _ _ hy]; exact z.2
    exact ⟨⟨y, this⟩, Subtype.ext (h4 _ _ _ (he y this) hy)⟩

variable (C : CoordinateChart K) [Fact C.p.Prime] (Y : ConstantExtensionFamily ka K)
def IsCharacterSumOn (σ : Type) (G : ∀ γ, (σ → (Y.X γ).kb) → Prop) (h : ∀ γ, (σ → (Y.X γ).kb) → HR.Qb) : Prop :=
  ∃ h', R0 C σ h' ∧ ∀ γ a, G γ a → h' (Y.X γ).n (cv (Y.X γ) (Y.ι γ) ∘ a) = h γ a
variable {C Y} {S : ValuationSubringSet K} {T : Finset (P ka K)} {σ τ : Type} {G G' : ∀ γ, (σ → (Y.X γ).kb) → Prop} {h h' : ∀ γ, (σ → (Y.X γ).kb) → HR.Qb}

theorem isCharacterSumOn_mono (H : IsCharacterSumOn C Y σ G h) (e : ∀ γ a, G' γ a → G γ a ∧ h γ a = h' γ a) : IsCharacterSumOn C Y σ G' h' := by
  obtain ⟨f, h1, h2⟩ := H
  exact ⟨f, h1, fun γ a g => (h2 γ a (e γ a g).1).trans (e γ a g).2⟩

theorem isCharacterSumOn_ite (H : DefinabilityHypotheses ka C S T) {Q} (hQ : D1 ka C σ Q) (hh : IsCharacterSumOn C Y σ (fun γ a => G γ a ∧ Q (Y.X γ) a) h) :
    IsCharacterSumOn C Y σ G fun γ a => if Q (Y.X γ) a then h γ a else 0 := by
  obtain ⟨f, h1, h2⟩ := hQ
  obtain ⟨g, h3, h4⟩ := hh
  refine ⟨f * g, (((H.kit ka K C S T H.ok H.hT).2 σ Unit).1 f g h1 h3).2, fun γ a hg => ?_⟩
  simp only [Pi.mul_apply, h2 _ _ a (Y.ok γ)]
  split_ifs with q
  · rw [one_mul, h4 γ a ⟨hg, q⟩]
  · rw [zero_mul]

theorem isCharacterSumOn_sum_and_prod (H : DefinabilityHypotheses ka C S T) {I : Type} (s : Finset I) (f : I → ∀ γ, (σ → (Y.X γ).kb) → HR.Qb) (hf : ∀ i ∈ s, IsCharacterSumOn C Y σ G (f i)) :
    IsCharacterSumOn C Y σ G (fun γ a => ∑ i ∈ s, f i γ a) ∧ IsCharacterSumOn C Y σ G fun γ a => ∏ i ∈ s, f i γ a := by
  have k := (H.kit ka K C S T H.ok H.hT).2 σ Unit
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨_, k.2.1 0 1 (zero_mem _), by simp⟩, ⟨_, k.2.1 1 1 (one_mem _), by simp⟩⟩
  | insert i s hi ih =>
    obtain ⟨⟨g, g1, g2⟩, g', g3, g4⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨u, u1, u2⟩ := hf i (Finset.mem_insert_self _ _)
    exact ⟨⟨_, (k.1 u g u1 g1).1, fun γ a hg => by simp only [Finset.sum_insert hi, Pi.add_apply, u2 γ a hg, g2 γ a hg]⟩,
      ⟨_, (k.1 u g' u1 g3).2, fun γ a hg => by simp only [Finset.prod_insert hi, Pi.mul_apply, u2 γ a hg, g4 γ a hg]⟩⟩

theorem cv_injective₂ (X : Ce ka K) (ι) : Function.Injective (cv X ι) :=
  (ι : X.L →+* Cl K).injective.comp (algebraMap X.kb X.L).injective

theorem isCharacterSumOn_finsum (H : DefinabilityHypotheses ka C S T) [Fintype τ] {f} (hf : IsCharacterSumOn C Y (σ ⊕ τ) (fun γ a => G γ (a ∘ Sum.inl)) f) :
    IsCharacterSumOn C Y σ G fun γ a => ∑ᶠ z : τ → (Y.X γ).kb, f γ (Sum.elim a z) := by
  obtain ⟨g, g1, g2⟩ := hf
  refine ⟨_, ((H.kit ka K C S T H.ok H.hT).2 σ τ).2.2.2 g g1, fun γ a hg => ?_⟩
  have hr := ((H.pt ka K C S T H.ok H.hT).2.2 _ (Y.ι γ) (Y.ok γ)).1
  have hm : ∀ w, Fx C (Y.X γ).n w ↔ ∃ c, cv _ (Y.ι γ) c = w := fun w => (Set.ext_iff.1 hr w).symm
  refine finsum_eq_finsum_of_rel (fun y z => y = cv _ (Y.ι γ) ∘ z) _ _ ?_ ?_ (fun z _ => ⟨_, rfl⟩) ?_ ?_
  · rintro _ z rfl
    rw [finsum_eq_if, if_pos (by exact fun i => (hm _).2 ⟨_, rfl⟩), ← g2 γ (Sum.elim a z) hg, Sum.comp_elim]
  · intro y hy
    rw [finsum_eq_if] at hy
    choose z hz using fun i => (hm _).1 ((ite_ne_right_iff.1 hy).1 i)
    exact ⟨z, (funext hz).symm⟩
  · rintro _ z z' rfl e
    exact funext fun i => cv_injective₂ _ _ (congrFun e i)
  · rintro _ _ _ rfl rfl; rfl

theorem isCharacterSumOn_comp_aeval (H : DefinabilityHypotheses ka C S T) [Fintype τ] {g} (hg : R0 C τ g) (p : τ → MvPolynomial σ ka) :
    IsCharacterSumOn C Y σ G fun γ a => g (Y.X γ).n (cv _ (Y.ι γ) ∘ fun i => MvPolynomial.aeval a (p i)) := by
  let φ : ka →+* Cl K := (algebraMap K (Cl K)).comp (algebraMap ka K)
  have := H.ok.2.2.1
  have := Fintype.ofFinite ka
  refine ⟨_, (((H.kit ka K C S T H.ok H.hT).2 σ τ).2.2.1 (fun i => (p i).map φ) fun i u => ?_).2 g hg, fun γ a _ => ?_⟩
  · rw [CompatibilityTheory.MvPolynomial.coeff_map, Fx, mul_one, ← H.ok.2.1, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · congr 1
    funext i
    simp only [Function.comp]
    induction p i using MvPolynomial.induction_on with
    | C c => simp [cv, φ, (Y.ok γ).2.2.2.2.1]
    | add p q hp hq => simp only [map_add, cv] at *; rw [hp, hq]
    | mul_X p n hp => simp only [map_mul, cv] at *; rw [hp]; simp [cv]

theorem d1_congr {Q Q'} (h : D1 ka C σ Q) (e : ∀ X a, X.IsValidConstantExtension → (Q X a ↔ Q' X a)) : D1 ka C σ Q' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1, fun X ι a hX => by rw [h2 X ι a hX]; simp only [e X a hX]⟩

theorem definable_and (H : DefinabilityHypotheses ka C S T) {Q Q'} (h : D1 ka C σ Q) (h' : D1 ka C σ Q') : D1 ka C σ fun X a => Q X a ∧ Q' X a := by
  obtain ⟨f, h1, h2⟩ := ((H.k1 ka K C S T H.ok H.hT σ Unit).1 _ _ h h').2
  exact ⟨f, h1, fun X ι a hX => by rw [h2 X ι a hX]; by_cases q : Q X a <;> by_cases q' : Q' X a <;> simp [q, q']⟩

theorem polynomialFamily_zero : IsPolynomialFamily₂ ka σ fun (_ : Ce ka K) _ => 0 := ⟨[], fun _ _ _ => rfl⟩

theorem definable_forall_fintype (H : DefinabilityHypotheses ka C S T) {I : Type} [Fintype I] {Q : I → _} (h : ∀ i, D1 ka C σ (Q i)) : D1 ka C σ fun X a => ∀ i, Q i X a := by
  suffices ∀ s : Finset I, D1 ka C σ fun X a => ∀ i ∈ s, Q i X a from d1_congr (this Finset.univ) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact d1_congr ((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ polynomialFamily_zero).2.2.1 (by simp)
  | insert i s _ ih => exact d1_congr (definable_and H (h i) ih) (by simp)

theorem polyFamily_pc {f f' : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (e : ∀ X a, X.IsValidConstantExtension → f' X a = f X a) : IsPolynomialFamily₂ ka σ f' := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, fun X a hX => (e X a hX).trans (hl X a hX)⟩

theorem polynomialFamily_aeval_smul (p : MvPolynomial σ ka) (b : K) : IsPolynomialFamily₂ ka σ fun (X : Ce ka K) a => MvPolynomial.aeval a p • algebraMap K X.L b :=
  ⟨[(p, b)], fun _ _ _ => by simp⟩

theorem polyFamily_padd (H : DefinabilityHypotheses ka C S T) {f f' : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (h' : IsPolynomialFamily₂ ka σ f') : IsPolynomialFamily₂ ka σ fun X a => f X a + f' X a :=
  (((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ h).1 _ h').1
theorem polynomialFamily_mul (H : DefinabilityHypotheses ka C S T) {f f' : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (h' : IsPolynomialFamily₂ ka σ f') : IsPolynomialFamily₂ ka σ fun X a => f X a * f' X a :=
  (((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ h).1 _ h').2

theorem polynomialFamily_sum (H : DefinabilityHypotheses ka C S T) {I : Type} (s : Finset I) {f : I → (X : Ce ka K) → (σ → X.kb) → X.L} (h : ∀ i, IsPolynomialFamily₂ ka σ (f i)) :
    IsPolynomialFamily₂ ka σ fun X a => ∑ i ∈ s, f i X a := by
  induction s using Finset.induction_on with
  | empty => exact polynomialFamily_zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using polyFamily_padd H (h i) ih

theorem definable_eq_of_polyFamily (H : DefinabilityHypotheses ka C S T) {f f' : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (h' : IsPolynomialFamily₂ ka σ f') : D1 ka C σ fun X a => f X a = f' X a :=
  d1_congr ((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ (polyFamily_padd H h (polynomialFamily_mul H (polynomialFamily_aeval_smul 1 (-1)) h'))).2.2.1 fun X a _ => by
    simp [add_neg_eq_zero]

theorem polyFamily_rename {f : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (e : σ → τ) : IsPolynomialFamily₂ ka τ fun X a => f X (a ∘ e) := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l.map fun y => (y.1.rename e, y.2), fun X a hX => by
    simp only [hl X _ hX, List.map_map, Function.comp_def, MvPolynomial.aeval_rename]⟩

theorem exists_common_polyFamily_coords {I : Type} [Fintype I] {f : I → (X : Ce ka K) → (σ → X.kb) → X.L} (h : ∀ i, IsPolynomialFamily₂ ka σ (f i)) :
    ∃ (e : ℕ) (b : Fin e → K) (p : I × Fin e → MvPolynomial σ ka), ∀ i X a, X.IsValidConstantExtension → f i X a = ∑ u, MvPolynomial.aeval a (p (i, u)) • algebraMap K X.L (b u) := by
  choose l hl using h
  let ε := (Fintype.equivFin (Σ i, Fin (l i).length)).symm
  refine ⟨_, fun u => ((l (ε u).1).get (ε u).2).2, fun y => if (ε y.2).1 = y.1 then ((l (ε y.2).1).get (ε y.2).2).1 else 0, fun i X a hX => ?_⟩
  rw [hl i X a hX, ε.sum_comp fun w => MvPolynomial.aeval a (if w.1 = i then ((l w.1).get w.2).1 else 0) • algebraMap K X.L ((l w.1).get w.2).2,
    Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), ← Fin.sum_univ_fun_getElem]
  simp
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
