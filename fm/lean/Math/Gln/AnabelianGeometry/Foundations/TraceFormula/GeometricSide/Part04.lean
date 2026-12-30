import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.TwistedConjugationAction
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part01
noncomputable section
open Classical Polynomial Matrix MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {Om : Type} [Field Om]

theorem orbitSum_indicator_eq_index_div_card_mul_prod [CharZero Om] (hV : OrbitVolumeFormula) (hP : RestrictedProductOrbitSum) {I Z : Type} [hZ : Group Z] (hc : ∀ a b : Z, a * b = b * a) {Y : I → Type} [∀ i, MulAction Z (Y i)] (U : I → Subgroup Z)
    (x₀ : ∀ i, Y i) (f : ∀ i, Y i → Om) (T : Finset I) (A : Subgroup (I → Z)) (h1 : ∀ i, HasFiniteOrbitSupport (U i) (f i))
    (h2 : ∀ i ∉ T, U i ≤ stabilizer _ (x₀ i) ∧ f i = (orbit Z (x₀ i)).indicator 1) (h3 : ∀ a, a ∈ A ↔ {i | a i ∉ U i}.Finite) (F : (∀ i, Y i) → Om)
    (hF : F = {x : ∀ i, Y i | {i | x i ≠ x₀ i}.Finite}.indicator fun x => ∏ᶠ i, f i (x i)) (W Γ : Subgroup A) (hW : W = (Subgroup.pi Set.univ U).subgroupOf A)
    (dg : A →* Multiplicative ℤ) (dX : (∀ i, Y i) → ℤ) (a : A) (h4 : ∀ c x, F x ≠ 0 → dX (c • x) = dX x + (dg c).toAdd) (h5 : 1 ≤ (dg a).toAdd) (h6 : W ⊔ Γ ≤ dg.ker)
    (h7 : Finite ↥(W ⊓ Γ)) (h8 : (W ⊔ Γ ⊔ Subgroup.zpowers a).index ≠ 0) : (∀ d, IsInvariantFiniteStabilizers Γ ({x | dX x = d}.indicator F)) ∧
      ∑ d ∈ Finset.Ico 0 (dg a).toAdd, gs Γ ({x | dX x = d}.indicator F) = ((W ⊔ Γ ⊔ Subgroup.zpowers a).index : Om) / (Nat.card ↥(W ⊓ Γ) : Om) * ∏ i ∈ T, os (U i) (f i) := by
  subst hF hW
  let _ : CommGroup Z := { hZ with mul_comm := hc }
  obtain ⟨p1, p2⟩ := hP I Om (fun _ => Z) Y U x₀ f T A h1 h2 h3
  rw [← p2]
  exact hV A _ Om _ Γ dg dX a _ p1 h4 h5 h6 h7 h8

theorem exists_bijective_to_twistedCentralizer (h0 : E0) (hN : TwistedClassNorms) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {γ : GL (Fin k) K} {δ} (hP : IsEllipticNormPair X γ δ) : ∃ φ : TwistedCentralizer₂ (one ka K) γ →* TwistedCentralizer₂ X δ, Function.Bijective φ ∧
    (∀ e, (φ e).1 = io X e.1) ∧ ∀ x e, φ e ∈ TwistedCentralizerUnits X x δ ↔ e ∈ TwistedCentralizerUnits (one ka K) x γ := by
  have hZ := (((hN ka K X ℚ k hX hk _).2 γ hP.1).2 hP).1
  let φ : TwistedCentralizer₂ (one ka K) γ →* TwistedCentralizer₂ X δ := ((io X).comp (TwistedCentralizer₂ (one ka K) γ).subtype).codRestrict _ fun e => (hZ _).2 ⟨e.1, mem_centralizer_iff_commute.1 e.2, rfl⟩
  have hφ : ∀ e, (φ e).1 = io X e.1 := fun _ => rfl
  have hs : Function.Surjective φ := fun c => by
    obtain ⟨e, he, e2⟩ := (hZ _).1 c.2
    exact ⟨⟨e, mem_centralizer_iff_commute.2 he⟩, Subtype.ext e2⟩
  have hi : Function.Injective φ := fun a b h => Subtype.ext (Units.ext (matrixBaseChangeHom_injective (X := X) (congrArg (fun c : TwistedCentralizer₂ X δ => c.1.val) h)))
  refine ⟨φ, ⟨hi, hs⟩, hφ, fun x e => ?_⟩
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hX.2.1 x
  have H := localExtensionProperties_of_isUnif h0 hX ht
  have hU : (TwistedCentralizerUnits (one ka K) x γ).map φ = TwistedCentralizerUnits X x δ := by
    rw [TwistedCentralizerUnits, MonoidHom.map_closure, TwistedCentralizerUnits]
    congr 1
    ext c
    obtain ⟨e, rfl⟩ := hs c
    rw [hi.mem_set_image]
    refine ⟨fun ⟨g, hg⟩ => ⟨io X g, ?_⟩, fun ⟨g, hg⟩ => ?_⟩
    · have := io_mem_kb_zero H (mem_level_zero_iff_mem_integral.1 hg)
      rwa [map_mul, map_mul, map_inv] at this
    · obtain ⟨v, hv⟩ := lattice_exists_conj_mem_maximalCompact_of_baseChange H (c := e.1) hg
      exact ⟨v, mem_level_zero_iff_mem_integral.2 hv⟩
  rw [← hU, Subgroup.mem_map_iff_mem hi]

theorem isDeg_baseChange_family (h0 : E0) (h1 : E1) (hX : X.IsValidConstantExtension) {b : P X.kb X.L → P ka K} (hb : ∀ V, liesOverPlace₄ X (b V) V) {g : Fam ka K k} {d} (h : IsDeg g d) :
    IsDeg (fun V => io X (g (b V)) : ExtendedMatrixFamily X k) d := by
  obtain ⟨D, rfl, hD⟩ := h
  obtain ⟨D', p, e, -⟩ := (h1 ka K X ℚ 1 hX le_rfl).1 D
  refine ⟨D', e, fun V s hs => ?_⟩
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hX.2.1 (b V)
  have u := (localExtensionProperties_of_isUnif h0 hX ht).up V (hb V)
  have key : ∀ (a : K) (n : ℤ), (b V).1.valuation a ≤ (b V).1.valuation t ^ n → V.1.valuation (algebraMap K X.L a) ≤ V.1.valuation (algebraMap K X.L t) ^ n := fun a n h => by
    rw [valuation_le_unif_zpow_iff_div_mem ht, ← hb V, ValuationSubring.mem_comap, map_div₀, map_zpow₀] at h
    exact (valuation_le_unif_zpow_iff_div_mem u _ _).2 h
  rw [le_antisymm (u.2 _ hs.1) (hs.2 _ u.1), p _ V (hb V), show (io X (g (b V))).val.det = _ from ((algebraMap K X.L).map_det _).symm]
  refine le_antisymm (key _ _ (hD _ t ht).le) ?_
  have := key (g (b V)).val.det⁻¹ (-D (b V)) (by rw [map_inv₀, hD _ t ht, _root_.zpow_neg])
  rwa [map_inv₀, map_inv₀, _root_.zpow_neg, inv_le_inv₀ (by simp [pos_iff_ne_zero, (g (b V)).det_ne_zero]) (zpow_pos (valuation_unif_pos₃ u) _)] at this

theorem bi_un_zero (x : P ka K) : IsBiinvariantCompactSupport X x 0 (un X x : G X k → Om) :=
  ⟨fun _ _ hh => ⟨if_congr (mul_mem_cancel_left hh) rfl rfl, if_congr (mul_mem_cancel_right hh) rfl rfl⟩, {1}, fun u hu => ⟨1, by simp, by
    simpa using (ite_ne_right_iff.1 hu).1⟩⟩

theorem product_twistedConj_eq_finprod_local (h0 : E0) (hX : X.IsValidConstantExtension) {b : P X.kb X.L → P ka K} (hb : ∀ x V, liesOverPlace₄ X x V ↔ b V = x) {N T} {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) (δ : G X k)
    (c : P ka K → G X k) (ha : IsAdelicFamily (fun V => c (b V) : ExtendedMatrixFamily X k))
    (hf : (Function.mulSupport fun x => (if x ∈ T then Φx x else un X x) ((c x)⁻¹ * δ * tg X (c x))).Finite) :
    Φ ((fun V => c (b V) : ExtendedMatrixFamily X k)⁻¹ * cst δ * tf X fun V => c (b V)) = ∏ᶠ x, (if x ∈ T then Φx x else un X x) ((c x)⁻¹ * δ * tg X (c x)) := by
  have := hX.1
  rw [H.2.2.2 _ (fun x => (c x)⁻¹ * δ * tg X (c x)) (isAdelicFamily_mul₂ (isAdelicFamily_mul₂ (isAdelicFamily_inv₂ ha) (isAdelicFamily_const hX.2.2.1 δ)) (ad_tf h0 hX ha)) fun x V hV => by
    show Cong _ _ (_ * ((c (b V))⁻¹ * δ * tg X (c (b (pl X V)))))
    rw [(hb _ _).1 hV, (hb _ _).1 (ov_pl_of_e0 h0 hX hV), inv_mul_cancel]; exact one_mem (LocalCongruenceSubgroup k V _)]
  by_cases h : ∀ x ∉ T, (c x)⁻¹ * δ * tg X (c x) ∈ Kb X x 0
  · rw [if_pos h, finprod_eq_prod_of_mulSupport_subset (s := T) _ fun x hx => by_contra fun e => hx (by
      have e : x ∉ T := e
      simp only [if_neg e, un, if_pos (h x e)])]
    exact Finset.prod_congr rfl fun x hx => by rw [if_pos hx]
  · rw [if_neg h]
    push Not at h
    obtain ⟨x, e, hx⟩ := h
    exact (finprod_eq_zero _ x (by simp only [if_neg e, un, if_neg hx]) hf).symm

def AlmostEverywhereUnitFamilies (ka : Type) [Field ka] [Algebra ka K] (γ : GL (Fin k) K) : Subgroup (P ka K → TwistedCentralizer₂ (one ka K) γ) where
  carrier := {a | {x | a x ∉ TwistedCentralizerUnits (one ka K) x γ}.Finite}
  one_mem' := Set.finite_empty.subset fun _ h => h (one_mem _)
  mul_mem' := fun ha hb => (Set.Finite.union ha hb).subset fun _ h => not_and_or.1 fun e => h (mul_mem e.1 e.2)
  inv_mem' := fun ha => Set.Finite.subset ha fun _ h e => h (inv_mem e)

theorem exists_centralizer_family_isDeg (γ : GL (Fin k) K) (z : P ka K) (M : ℕ) : ∃ a : AlmostEverywhereUnitFamilies ka γ, B.IsFunField ka K → IsDeg (fun x => (a.1 x).1 : Fam ka K k) (k * M * z.deg : ℕ) := by
  by_cases hK : B.IsFunField ka K
  swap
  · exact ⟨1, fun h => absurd h hK⟩
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hK z
  let s : TwistedCentralizer₂ (one ka K) γ := ⟨sc k (Units.mk0 t (ne_zero_of_isUnif₁₂ ht) ^ M), mem_centralizer_iff_commute.2 (Commute.units_val_iff.1 (Matrix.scalar_commute _ (Commute.all _) _).symm)⟩
  refine ⟨⟨Pi.mulSingle z s, (Set.finite_singleton z).subset fun x hx => by_contra fun e => hx ?_⟩, fun _ => ⟨Finsupp.single z (k * M : ℕ), ?_, fun V u hu => ?_⟩⟩
  · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
  · rw [B.HDiv.deg, Finsupp.sum_single_index (zero_mul _), Nat.cast_mul (k * M)]
  · by_cases e : V = z
    · subst e
      rw [le_antisymm (ht.2 _ hu.1) (hu.2 _ ht.1), Finsupp.single_eq_same, zpow_natCast]
      simp [s, sc, pow_mul]
    · simp [e]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
