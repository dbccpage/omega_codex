import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.InertiaConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module
theorem lm_inv {P E : Type} [Group P] [Group E] (j : P →* E) (ji : Function.Injective j) (nj : j.range.Normal) (U : Subgroup P) (fi : U.index ≠ 0) (e : E)
    (h : ∀ x ∈ U, ∃ y ∈ U, j y = e * j x * e⁻¹) : ∀ x ∈ U, ∃ y ∈ U, j y = e⁻¹ * j x * e⁻¹⁻¹ := by
  let c : E →* E := (MulAut.conj e).toMonoidHom
  have hc : ∀ x, c x = e * x * e⁻¹ := fun _ => rfl
  have ci : Function.Injective c := (MulAut.conj e).injective
  have hB : j.range.map c = j.range := by
    ext x
    constructor
    · rintro ⟨y, m, rfl⟩
      exact nj.conj_mem y m e
    · intro m
      exact ⟨e⁻¹ * x * e, by simpa using nj.conj_mem x m e⁻¹, by simp [hc, mul_assoc]⟩
  have le : (U.map j).map c ≤ U.map j := by
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    obtain ⟨y, o, w⟩ := h x m
    exact ⟨y, o, w⟩
  have AB : U.map j ≤ j.range := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have r0 : (U.map j).relIndex j.range = U.index := by
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ ji, Subgroup.relIndex_top_right]
  have r1 : ((U.map j).map c).relIndex j.range = (U.map j).relIndex j.range := by
    conv_lhs => rw [← hB]
    exact Subgroup.relIndex_map_map_of_injective _ _ ci
  have r2 := Subgroup.relIndex_mul_relIndex _ _ _ le AB
  rw [r1, r0] at r2
  have ge : U.map j ≤ (U.map j).map c := Subgroup.relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fi) (by rw [r2, one_mul]))
  intro x m
  obtain ⟨_, ⟨y, o, rfl⟩, w⟩ := ge ⟨x, m, rfl⟩
  exact ⟨y, o, by rw [← w]; simp [hc, mul_assoc]⟩
theorem lm_lin {k V H G D : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H] [Group G] [Group D] {d : ℕ} (T : Fin d → H →ₗ[k] V) (ε : End k V)
    (η : G →* End k H) (ρ : G → End k V) (ψ : D →* k) [Finite (D ⧸ ψ.ker)] (g : D →* G) (Z : Subfield k) (inj : Function.Injective fun v : Fin d → H => ∑ i, T i (v i)) (e1 : ε * ε = ε)
    (rg : ε.range = ⨆ B ∈ Set.range T, B.range) (cm : ∀ e, Commute ε (ρ e)) (tw : ∀ e i, T i ∘ₗ η e = ρ e ∘ₗ T i) (g1 : ∀ y, ψ y = 1 → g y = 1) (hZ : ∀ y, ψ y ∈ Z) :
    ∃ ε' : End k V, ε' ∈ Submodule.span Z (Set.range fun y => ε * ρ (g y)) ∧ ε' * ε' = ε' ∧ (∀ e, (∀ y, Commute e (g y)) → Commute ε' (ρ e)) ∧
      (∀ w ∈ ε'.range, ∃ v : Fin d → H, (∀ i y, ψ y • η (g y) (v i) = v i) ∧ w = ∑ i, T i (v i)) ∧ ∀ i x, (∀ y, ψ y • η (g y) x = x) → ε' (T i x) = T i x := by
  let S : (Fin d → H) →ₗ[k] V := ∑ i, T i ∘ₗ LinearMap.proj i
  have hS : ∀ v, S v = ∑ i, T i (v i) := fun v => by simp [S, LinearMap.sum_apply]
  have Si : Function.Injective S := fun v w h => inj (by simpa only [hS] using h)
  have S1 : ∀ i x, S (Pi.single i x) = T i x := fun i x => by
    rw [hS, Finset.sum_eq_single i (fun b _ o => by rw [Pi.single_eq_of_ne o, map_zero]) (fun o => (o (Finset.mem_univ i)).elim), Pi.single_eq_same]
  have rS : ε.range = S.range := by
    rw [rg]
    refine le_antisymm (iSup₂_le ?_) ?_
    · rintro _ ⟨i, rfl⟩ _ ⟨x, rfl⟩
      exact ⟨_, S1 i x⟩
    · rintro _ ⟨v, rfl⟩
      rw [hS]
      exact sum_mem fun i _ => Submodule.mem_iSup_of_mem (T i) (Submodule.mem_iSup_of_mem ⟨i, rfl⟩ ⟨_, rfl⟩)
  have εS : ∀ v, ε (S v) = S v := fun v => by
    obtain ⟨w, e⟩ := rS.ge ⟨v, rfl⟩
    rw [← e]
    exact LinearMap.congr_fun e1 w
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective S (LinearMap.ker_eq_bot.2 Si)
  let L : V →ₗ[k] (Fin d → H) := L₀ ∘ₗ ε
  have LS : ∀ v, L (S v) = v := fun v => (congrArg L₀ (εS v)).trans (LinearMap.congr_fun hL₀ v)
  have SL : ∀ v, S (L v) = ε v := fun v => by
    obtain ⟨w, e⟩ := rS.le ⟨v, rfl⟩
    show S (L₀ (ε v)) = ε v
    rw [← e]
    exact congrArg S (LinearMap.congr_fun hL₀ w)
  let R : G →* End k (Fin d → H) :=
    { toFun := fun e => LinearMap.pi fun i => η e ∘ₗ LinearMap.proj i
      map_one' := LinearMap.ext fun v => funext fun i => by simp
      map_mul' := fun a b => LinearMap.ext fun v => funext fun i => by simp }
  have hR : ∀ e v i, R e v i = η e (v i) := fun _ _ _ => rfl
  have SR : ∀ e v, S (R e v) = ρ e (S v) := fun e v => by
    simp only [hS, hR, map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (tw e i) (v i)
  have LR : ∀ e v, L (ρ e v) = R e (L v) := fun e v => Si (by
    rw [SL, SR, SL]
    exact LinearMap.congr_fun (cm e) v)
  obtain ⟨A, a, b, c⟩ := exists_idempotent_mean_twisted_action Z ψ (R.comp g) (fun y m => by rw [MonoidHom.comp_apply, g1 y m, map_one]) hZ
  have AA : ∀ v, A (A v) = A v := LinearMap.congr_fun b
  refine ⟨S ∘ₗ A ∘ₗ L, ?_, LinearMap.ext fun v => ?_, fun e h => LinearMap.ext fun v => ?_, ?_, fun i x h => ?_⟩
  · refine Submodule.span_induction (p := fun X _ => S ∘ₗ X ∘ₗ L ∈ Submodule.span Z (Set.range fun y => ε * ρ (g y))) ?_ ?_ (fun X Y _ _ hx hy => ?_) (fun z X _ hx => ?_) a
    · rintro _ ⟨y, rfl⟩
      refine Submodule.subset_span ⟨y, LinearMap.ext fun v => ?_⟩
      show ε (ρ (g y) v) = S (R (g y) (L v))
      rw [SR, SL]
      exact LinearMap.congr_fun (cm _) v
    · simp
    · rw [LinearMap.add_comp, LinearMap.comp_add]
      exact add_mem hx hy
    · have : S ∘ₗ (z • X) ∘ₗ L = z • (S ∘ₗ X ∘ₗ L) := LinearMap.ext fun v => map_smul S z.1 _
      rw [this]
      exact Submodule.smul_mem _ z hx
  · show S (A (L (S (A (L v))))) = S (A (L v))
    rw [LS, AA]
  · have k : Commute A (R e) := by
      refine Submodule.span_induction (p := fun X _ => Commute X (R e)) ?_ (Commute.zero_left _) (fun _ _ _ _ => Commute.add_left) (fun z _ _ h => h.smul_left z) a
      rintro _ ⟨y, rfl⟩
      exact ((h y).map R).symm
    show S (A (L (ρ e v))) = ρ e (S (A (L v)))
    rw [LR, ← SR]
    exact congrArg S (LinearMap.congr_fun k (L v))
  · rintro _ ⟨u, rfl⟩
    exact ⟨A (L u), fun i y => congrFun ((c _).1 ⟨_, rfl⟩ y) i, hS _⟩
  · obtain ⟨u, e⟩ := (c (Pi.single i x)).2 fun y => funext fun t => by
      show ψ y • η (g y) ((Pi.single i x : Fin d → H) t) = _
      by_cases o : t = i
      · subst o
        simpa using h y
      · simp [Pi.single_eq_of_ne o]
    show S (A (L (T i x))) = T i x
    rw [← S1, LS, ← e, AA]
section
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] {r : ℕ} {C : Fin r → IntermediateField Ω Ω'}
theorem exists_intertwining_geometric_element {g σ a} {ρ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ a ρ) (i) (v : Ge (C (σ i))) : ∃ u : Ge (C i), ∀ z, v.1 (a i z) = a i (u.1 z) := by
  let e : Ω' ≃+* Ω' := (a i).trans (v.1.toRingEquiv.trans (a i).symm)
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := e) fun z => ?_, algEquiv_mem_geometricGroup _⟩, fun z => ?_⟩
  · show (a i).symm (v.1 (a i z.1)) = z.1
    rw [RingEquiv.symm_apply_eq]
    exact v.1.commutes ⟨a i z.1, ((h i).2.1 _).2 z.2⟩
  · show v.1 (a i z) = a i ((a i).symm (v.1 (a i z)))
    rw [RingEquiv.apply_symm_apply]
theorem lm_co {g σ a} {ρ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ a ρ) (hg : ∀ c, g c = c) {B} (hB : B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C) : B * ρ ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C := by
  obtain ⟨i, j, α, N, f, hf, hB⟩ := hB
  obtain ⟨i, rfl⟩ := σ.surjective i
  choose X hX using exists_intertwining_geometric_element h i
  let α' : Ω' ≃ₐ[Ω] Ω' := AlgEquiv.ofRingEquiv (f := α.toRingEquiv.trans (a i).symm) fun c => by
    show (a i).symm (α (algebraMap Ω Ω' c)) = algebraMap Ω Ω' c
    rw [α.commutes, RingEquiv.symm_apply_eq, (h i).1, hg]
  refine ⟨i, j, α', N, fun u => X (f u), fun u z => (a i).injective ?_, fun l => ⟨fun k hk => (hB (ρ l)).1 k hk, fun u => ?_⟩⟩
  · rw [← hX]
    show (f u).1 (a i ((a i).symm (α z))) = a i ((a i).symm (α (u.1.1 z)))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hf]
  · refine ((hB (ρ l)).2 u).trans (finsum_congr fun t => ?_)
    exact (h i).2.2 l _ _ (hX _)
theorem mul_mem_span_correspondences {g σ a} {ρ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ a ρ) (hg : ∀ c, g c = c) (Z : Subfield ℂ_[p]) {ε} (hε : ε ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C)) :
    ε * ρ ∈ Submodule.span Z (AbsoluteGenusZero.CurveCorrespondenceOperators p C) := by
  refine Submodule.span_induction (p := fun X _ => X * ρ ∈ Submodule.span Z (AbsoluteGenusZero.CurveCorrespondenceOperators p C)) (fun B m => Submodule.subset_span (lm_co h hg m)) ?_ (fun X Y _ _ hx hy => ?_) (fun z X _ hx => ?_) hε
  · rw [zero_mul]
    exact zero_mem _
  · rw [add_mul]
    exact add_mem hx hy
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ (⟨z.1, bot_le (a := Z) z.2⟩ : Z) hx
end
open Multiplicative in
theorem lm_cusp {p : ℕ} [Fact p.Prime] {g r : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {χ : B →* ℤ_[p]ˣ} (X : Mx χ g r P E) (e : E) (x : P) (m : x ∈ ⋃₀ CuspGroups₄ X.S) : ∃ y ∈ ⋃₀ CuspGroups₄ X.S, X.j y = e * X.j x * e⁻¹ := by
  have ex : ∀ q, ∃ y, X.j y = e * X.j q * e⁻¹ := fun q => (X.ex _).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  choose σ hσ using ex
  obtain ⟨_, rfl | ⟨i, q, rfl⟩, m⟩ := m
  · exact ⟨1, ⟨_, Or.inl rfl, rfl⟩, by simp [show x = 1 from m]⟩
  obtain ⟨t, rfl⟩ := m
  obtain ⟨i', k⟩ := (X.mark e σ hσ).1 i
  obtain ⟨s, k⟩ := isConj_iff.1 k
  have c := fun i => (X.S.c i).continuous
  have d := X.j.continuous
  have w : ∀ t : ℤ_[p], e * X.j (X.S.c i (ofAdd t)) * e⁻¹ = X.j (s * X.S.c i' (ofAdd (χ (X.π e) * t)) * s⁻¹) := fun t => by
    refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq ((continuous_const.mul (d.comp ((c i).comp continuous_ofAdd))).mul continuous_const) (d.comp (by
      have := (c i').comp (continuous_ofAdd.comp (continuous_const_mul (χ (X.π e) : ℤ_[p])))
      exact (continuous_const.mul this).mul continuous_const))) fun n => ?_
    rw [mul_comm _ (n : ℤ_[p]), ← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, map_pow, ← conj_pow, ← conj_pow, k, map_pow, hσ]
  refine ⟨σ q * s * X.S.c i' (ofAdd (χ (X.π e) * toAdd t)) * (σ q * s)⁻¹, ⟨_, Or.inr ⟨i', σ q * s, rfl⟩, _, rfl⟩, ?_⟩
  have := w (toAdd t)
  rw [ofAdd_toAdd] at this
  rw [mul_inv_rev, mul_assoc, mul_assoc, map_mul, ← mul_assoc s, ← mul_assoc (s * _), map_mul, ← this, map_inv, hσ]
  simp [mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions
