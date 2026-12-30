import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.SubsetMean.Identity

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Matrix Filter PowerSeries Finset Nat
open scoped Classical
theorem exists_decomposition_subsetSeries {p : ℕ} [Fact p.Prime] {U I : Type} [Group U] [TopologicalSpace U] [Fintype I] {k : ℕ} (hI : Fintype.card I = k + 1) {N : Set (U → U)} {P : Finset I} {i₀ : I} (P0 : i₀ ∈ P)
    {χ g : I → U → ℂ_[p]} {ω : Pt p U} {W : Subgroup U} {E : U → ℂ_[p]⟦X⟧} {Y : Submodule ℂ_[p] (U → ℂ_[p])} {M' : ∀ i : I, Submodule ℂ_[p] (U → Icc ({i} : Finset I) univ → ℂ_[p])}
    {o : ∀ i : I, Icc ({i} : Finset I) univ} (ho : ∀ i, (o i).1 = {i}) (H1 : ∀ i ∈ P, IsInvariantSectionGraph (mt χ g _) N (o i) Y (M' i)) (cP : ∀ i ∈ P, χ i = ω)
    (kI : ∀ i ∈ P, ∀ y ∈ W, ∀ v, X ^ k ∣ subsetSeriesOn (Icc {i} univ) (mt χ g _ y *ᵥ v) - E y * subsetSeriesOn _ v) :
    ∃ (c₀ : ℂ_[p]) (M : Submodule ℂ_[p] (U → ℂ_[p]⟦X⟧)), (∀ c, c ∈ Y ↔ ∃ b ∈ M, constantCoeff ∘ b = c) ∧ ∀ b ∈ M, (∀ n, Continuous fun y => coeff n (b y)) ∧
      (∀ y ∈ W, ∀ z, X ^ k ∣ b (y * z) - b y - E y * b z) ∧ (∀ u ∈ N, b ∘ u ∈ M) ∧ (constantCoeff ∘ b ∈ TwistedCoboundaries ω → ∃ r : ℂ_[p]⟦X⟧, ∀ y ∈ W, X ^ k ∣ b y - r * (E y - 1)) ∧
      ∃ β : ∀ i : I, U → Icc ({i} : Finset I) univ → ℂ_[p], (∀ i ∈ P, β i ∈ M' i ∧ (β i · (o i)) = constantCoeff ∘ b) ∧ ∀ y, b y = C c₀ * ∑ i ∈ P, subsetSeriesOn _ (β i y) := by
  let c₀ : ℂ_[p] := (#P * k !)⁻¹
  let L : (∀ i : I, U → Icc ({i} : Finset I) univ → ℂ_[p]) → U → ℂ_[p]⟦X⟧ := fun β y => C c₀ * ∑ i ∈ P, subsetSeriesOn _ (β i y)
  have cL : ∀ β c, (∀ i ∈ P, β i ∈ M' i ∧ (β i · (o i)) = c) → constantCoeff ∘ L β = c := fun β c h => funext fun y => by
    have : (#P * k ! : ℂ_[p]) ≠ 0 := by exact_mod_cast _root_.mul_ne_zero (card_ne_zero_of_mem P0) (factorial_ne_zero k)
    rw [Function.comp_apply, map_mul, map_sum, sum_congr rfl fun i m => (constantCoeff_subsetSeriesOn i _ (o i) (ho i)).trans (congrArg _ (congrFun (h i m).2 y)), sum_const, hI, constantCoeff_C, nsmul_eq_mul, ← mul_assoc (#P : ℂ_[p])]
    exact inv_mul_cancel_left₀ this _
  refine ⟨c₀, ⟨⟨⟨{b | ∃ (c : U → ℂ_[p]) (β : ∀ i : I, U → Icc ({i} : Finset I) univ → ℂ_[p]), (∀ i ∈ P, β i ∈ M' i ∧ (β i · (o i)) = c) ∧ L β = b}, ?_⟩, 0, 0, fun i _ => ⟨zero_mem _, rfl⟩, funext fun y => by simp [L]⟩, ?_⟩, fun c => ⟨fun h => ?_, ?_⟩, ?_⟩
  · rintro _ _ ⟨c, β, h, rfl⟩ ⟨c', β', h', rfl⟩
    exact ⟨c + c', β + β', fun i m => ⟨add_mem (h i m).1 (h' i m).1, congrArg₂ (· + ·) (h i m).2 (h' i m).2⟩, funext fun y => by simp [L, sum_add_distrib, mul_add]⟩
  · rintro r _ ⟨c, β, h, rfl⟩
    exact ⟨r • c, r • β, fun i m => ⟨Submodule.smul_mem _ r (h i m).1, congrArg (r • ·) (h i m).2⟩, funext fun y => by simp [L, ← smul_sum]⟩
  · choose! β h using fun i (m : i ∈ P) => ((H1 i m).2.2.1 c).1 h
    exact ⟨_, ⟨c, β, h, rfl⟩, cL β c h⟩
  · rintro ⟨_, ⟨c, β, h, rfl⟩, rfl⟩
    rw [cL β c h]
    exact ((H1 _ P0).2.2.1 c).2 ⟨_, h _ P0⟩
  rintro _ ⟨c, β, h, rfl⟩
  have z := fun i m => continuous_and_cocycle_of_mem_zr ((H1 i m).2.1 (h i m).1)
  rw [cL β c h]
  refine ⟨fun n => ?_, fun y m x => ?_, fun u m => ⟨c ∘ u, fun i => β i ∘ u, fun i n => ⟨((H1 i n).2.2.2 _ (h i n).1).2 u m, congrArg (· ∘ u) (h i n).2⟩, rfl⟩, fun m => ?_, β, h, fun _ => rfl⟩
  · simp only [L, coeff_C_mul, map_sum]
    exact continuous_const.mul (continuous_finsetSum _ fun i m => (LinearMap.continuous_on_pi (coeff n ∘ₗ subsetSeriesOn _)).comp (z i m).1)
  · simp only [L]
    rw [mul_left_comm, ← mul_sub, ← mul_sub, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact (dvd_sum fun i n => by rw [(z i n).2, map_add, add_sub_cancel_left]; exact kI i n y m _).mul_left _
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 m
    have : ∀ i ∈ P, β i ∈ MatrixCoboundaries₂ (mt χ g (Icc ({i} : Finset I) univ)) := fun i n => by
      have B := mem_bo_iff_exists_mulVec_sub.2 ⟨Pi.single (o i) r, fun x => (rfl : mt χ g (Icc ({i} : Finset I) univ) x *ᵥ _ - _ = _)⟩
      refine (Submodule.sub_mem_iff_left _ B).1 (((H1 i n).2.2.2 _ (sub_mem (h i n).1 ((H1 i n).1 B))).1 (funext fun x => ?_))
      have := congrFun (h i n).2 x
      simp only [Pi.sub_apply, mulVec_single, Pi.single_eq_same, Pi.smul_apply, col_apply, mt, of_apply, ho, subset_refl, if_true, prod_singleton, Finset.sdiff_self, prod_empty, cP i n] at this ⊢
      simp [this, mul_sub, mul_comm]
    choose! v hv using fun i n => mem_bo_iff_exists_mulVec_sub.1 (this i n)
    refine ⟨C c₀ * ∑ i ∈ P, subsetSeriesOn _ (v i), fun y m => ?_⟩
    simp only [L]
    rw [mul_assoc, ← mul_sub, sum_mul, ← sum_sub_distrib]
    refine (dvd_sum fun i n => ?_).mul_left _
    convert kI i n y m (v i) using 1
    rw [hv i n, map_sub]; ring
theorem exists_product_character_pow {p : ℕ} [Fact p.Prime] {U I : Type} [Group U] [TopologicalSpace U] [Fintype I] {ψ : ContinuousCharacterPoint p U} (lc : ψ.1 ∈ FiniteOrderCharacters₂ p U) (i₀ : I) (a : ℕ) :
    ∃ Ψ : ContinuousCharacterPoint p (I → U), Ψ.1 ∈ FiniteOrderCharacters₂ p _ ∧ ∀ i, co Ψ.1 i = ψ.1 ^ if i = i₀ then a else 1 := by
  let Ψ : Pt p (I → U) := ∏ i, (ψ.1 ^ if i = i₀ then a else 1).comp (Pi.evalMonoidHom _ i)
  have e : ∀ u, Ψ u = ∏ i, ψ.1 (u i) ^ if i = i₀ then a else 1 := fun u => MonoidHom.finsetProd_apply ..
  have l : IsLocallyConstant Ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun u => (eventually_all.2 fun i => (lc.comp_continuous (continuous_apply i)).eventually_eq u).mono fun v h => by
    rw [e, e]; exact prod_congr rfl fun i _ => congrArg (· ^ _) (h i)
  exact ⟨⟨Ψ, l.continuous⟩, l, fun i => MonoidHom.ext fun y => (e _).trans ((prod_eq_single i (fun j _ n => by simp [n]) (by simp)).trans (by split_ifs <;> simp))⟩

theorem subset_mean_of_lemmas (_ : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist) (xs : FamilySectionsRegularAtGoodPoints) : XL' := by
  intro p _ Q _ _ _ _ _ _ g₀ a₀ b₀ G₀ h1 h2 h3 h4 h5 E₀ _ _ _ _ κ cκ sm U₀ inn cr Y m pe ym tt X' n px xy U le o
  refine ev_mono₃ (xs p Q g₀ a₀ b₀ G₀ h1 h2 h3 h4 h5 E₀ κ cκ sm U₀ inn cr Y m pe ym tt X' n px xy U le o) fun N H ψ lc s hs a k E R ok hE hR => ?_
  obtain ⟨I, _, hI, ⟨i₀⟩⟩ : ∃ (I : Type) (_ : Fintype I), Fintype.card I = k + 1 ∧ Nonempty I := ⟨Fin (k + 1), _, Fintype.card_fin _, inferInstance⟩
  obtain ⟨⟨_, -⟩, -, fv⟩ := kf_holds p Q g₀ a₀ b₀ G₀ h1 h2 h3 h4 h5 U U o o
  choose f₀ f₀1 f₀2 using fun y => exists_boundedFunction_eq_value (s y)
  obtain ⟨g, hg⟩ : ∃ g : I → U → Br p (I → U), ∀ i Ψ (ψ : ContinuousCharacterPoint p U), ψ.1 = co Ψ.1 i → vl Ψ ∘ g i = vl ψ ∘ s := ⟨fun i y => bq ((boundedRingNoetherianFactorial_holds p _ (fv I)).2.2.2.2.2 U (MonoidHom.mulSingle (fun _ => U) i) (co · i) 1
    (IsLocallyConstant.const _) (show Continuous fun x : U => Function.update (1 : I → U) i x from continuous_const.update i continuous_id) (fun Ψ u => (mul_one (co Ψ i u)).symm) _ (f₀1 y)), fun i Ψ ψ e => funext fun y => show f₀ y (co Ψ.1 i) = vl ψ (s y) by rw [← e, f₀2]⟩
  obtain ⟨Ψ, lΨ, cΨ⟩ := exists_product_character_pow lc i₀ a
  obtain ⟨M, H⟩ := H I (fun _ => s) _ g (fun i => ⟨hs, rfl, hg i⟩) univ
  obtain ⟨M', hM⟩ : ∃ M' : ∀ i : I, Submodule ℂ_[p] (U → Icc {i} univ → ℂ_[p]), ∀ i, M' i = Submodule.span _ ((fun b x => vl Ψ ∘ b x) '' (M i : Set (U → _ → Br p (I → U)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨H1, H2⟩ := H Ψ lΨ M' hM
  clear hM H
  obtain ⟨P, hP⟩ : ∃ P : Finset I, ∀ i, i ∈ P ↔ a = 1 ∨ i = i₀ := ⟨univ.filter fun i => a = 1 ∨ i = i₀, by simp⟩
  have P0 := (hP i₀).2 (.inr rfl)
  have cP : ∀ i ∈ P, co Ψ.1 i = ψ.1 ^ a := fun i m => by
    rw [cΨ]; rcases (hP i).1 m with rfl | rfl <;> simp
  have gγ : ∀ j, a = 1 ∨ j ≠ i₀ → ∀ y, vl Ψ (g j y) = vl ψ (s y) := fun j h => congrFun (hg j Ψ ψ (by rw [cΨ]; rcases h with h | h <;> simp [h]))
  let o : ∀ i : I, Icc {i} univ := fun i => ⟨{i}, left_mem_Icc.2 (subset_univ _)⟩
  have key : ∀ D : Finset (Finset I), (∀ J ∈ D, J ≠ ∅ ∧ ∀ T, J ⊆ T → T ∈ D) → (a = 1 ∨ ∀ J ∈ D, i₀ ∈ J) → ∀ y ∈ ψ.1.ker, ∀ v,
      X ^ k ∣ subsetSeriesOn D (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) D y *ᵥ v) - E y * subsetSeriesOn D v := fun D up h y m v => by
    rw [hE]
    refine (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_subsetSeriesOn_mulVec_sub up (fun T J => ite_congr rfl (fun _ => ?_) fun _ => rfl) v)
    rw [prod_eq_one fun i _ => by simp only [cΨ, MonoidHom.pow_apply, MonoidHom.mem_ker.1 m, one_pow], one_mul, ← prod_const]
    exact prod_congr rfl fun j n => gγ j (h.imp_right fun h e => (mem_sdiff.1 n).2 (e ▸ h _ J.2)) y
  have kI := fun i (m : i ∈ P) => key (Icc {i} univ) (fun J n => ⟨fun e => by simp [e] at n, fun T l => mem_Icc.2 ⟨(mem_Icc.1 n).1.trans l, subset_univ _⟩⟩)
    (((hP i).1 m).imp_right fun e J n => by simpa [e] using n)
  obtain ⟨c₀, M, m1, m2⟩ := exists_decomposition_subsetSeries hI P0 (Y := Y U (ψ.1 ^ a)) (o := o) (fun _ => rfl) (fun i m => by rw [← cP i m]; exact (H1 i (o i) rfl).2 (by rwa [cP i m])) (fun i m => congrArg DFunLike.coe (cP i m)) kI
  refine ⟨M, m1, fun b m => ?_⟩
  obtain ⟨n1, n2, n3, n4, β, h, hb⟩ := m2 b m
  refine ⟨n1, n2, n3, fun m => (hR _).2 (n4 m), fun a1 e => (hR _).2 ?_⟩
  · have al : ∀ i, i ∈ P := fun i => (hP i).2 (.inl a1)
    obtain ⟨v, hv⟩ := mem_bo_iff_exists_mulVec_sub.1 (H2 (fun i => ⟨β i, (h i (al i)).1⟩) fun i w e' => ⟨(cP i (al i)).symm ▸ ok, by
      obtain rfl : w = o i := Subtype.ext e'
      exact ((h i (al i)).2.trans e).trans (funext fun y => (gγ i (.inl a1) y).symm)⟩)
    refine ⟨C c₀ * (X * subsetSeriesOn _ v + C ((k + 1)! : ℂ_[p])), fun y m => ?_⟩
    have f1 := key (Ioc ∅ univ) (fun J n => ⟨(mem_Ioc.1 n).1.ne', fun T l => mem_Ioc.2 ⟨(mem_Ioc.1 n).1.trans_le l, subset_univ _⟩⟩) (.inl a1) y m v
    have f2 := (subsetSeriesOn_Ioc (∑ i, Function.extend Subtype.val (β i y) 0 - fun T : Finset I => if (∅ : Finset I) ⊆ T then vl ψ (s y) ^ #(T \ ∅) else 0)).symm.trans
      (congrArg (subsetSeriesOn _) ((funext fun T => by simp [gγ _ (.inl a1)]).trans (hv y)))
    have f3 := (pow_dvd_pow _ (show k ≤ _ by omega)).trans (X_pow_dvd_sum_sub_rescale_exp (I := I) (vl ψ (s y)) ∅)
    rw [← X_mul_subsetSeries_add, ← hE, hI, smul_eq_C_mul] at f3
    rw [map_sub, map_sub, map_sum, sub_eq_iff_eq_add] at f2
    simp only [hb, Pi.smul_apply, smul_eq_mul, eq_univ_of_forall al, subsetSeriesOn_apply (Icc _ _), f2]
    convert ((f1.mul_left X).add f3).mul_left (C c₀) using 1
    simp only [subset_refl, if_true, Finset.sdiff_self, card_empty, _root_.pow_zero, one_mul, Nat.sub_zero]
    ring
end ProPGrothendieck.VirtuallySolubleAction
