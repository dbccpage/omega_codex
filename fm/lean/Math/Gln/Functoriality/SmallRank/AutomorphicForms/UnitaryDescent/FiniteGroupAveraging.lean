import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SystemOfLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Twisting
section

open scoped Matrix

namespace AutomorphicTensorProduct
noncomputable section

theorem avg_proj {W Q : Type} [AddCommGroup W] [Module ℂ W] [Group Q] [Finite Q]
    (A : Q →* Module.End ℂ W) (V : Submodule ℂ W) (hV : ∀ q, ∀ v ∈ V, A q v ∈ V) :
    ∃ P : W →ₗ[ℂ] W, (∀ x, P x ∈ V) ∧ (∀ v ∈ V, P v = v) ∧ ∀ q x, P (A q x) = A q (P x) := by
  have := Fintype.ofFinite Q
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
  let P0 : W →ₗ[ℂ] W := V.subtype ∘ₗ V.projectionOnto V' hV'
  have h1 : ∀ x, P0 x ∈ V := fun x => Submodule.coe_mem _
  have h2 : ∀ v ∈ V, P0 v = v := fun v hv => by
    have := Submodule.projectionOnto_apply_left hV' (⟨v, hv⟩ : V)
    exact congrArg Subtype.val this
  have hA : ∀ (q : Q) (x : W), A q⁻¹ (A q x) = x := fun q x => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hA' : ∀ (q : Q) (x : W), A q (A q⁻¹ x) = x := fun q x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  let c : ℂ := (Fintype.card Q : ℂ)⁻¹
  have hc : c * (Fintype.card Q : ℂ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hP : ∀ x, (c • ∑ q : Q, (A q : W →ₗ[ℂ] W) ∘ₗ P0 ∘ₗ (A q⁻¹ : W →ₗ[ℂ] W)) x =
      c • ∑ q : Q, A q (P0 (A q⁻¹ x)) := fun x => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  refine ⟨c • ∑ q : Q, (A q : W →ₗ[ℂ] W) ∘ₗ P0 ∘ₗ (A q⁻¹ : W →ₗ[ℂ] W), fun x => ?_, fun v hv => ?_, fun q x => ?_⟩
  · rw [hP]
    exact V.smul_mem _ (sum_mem fun q _ => hV q _ (h1 _))
  · rw [hP]
    have e : ∀ q : Q, A q (P0 (A q⁻¹ v)) = v := fun q => by rw [h2 _ (hV _ _ hv), hA']
    simp only [e, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, one_smul]
  · rw [hP, hP, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft q⁻¹) _ _ fun p => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
    rw [hA']

def coordinatewiseMulVec (ι : Type) {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) : (ι → Fin d → ℂ) →ₗ[ℂ] (ι → Fin d → ℂ) where
  toFun x i := m *ᵥ x i
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]

theorem coordinatewiseMulVec_apply (ι : Type) {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) (x : ι → Fin d → ℂ) (i : ι) :
    coordinatewiseMulVec ι m x i = m *ᵥ x i := rfl

theorem s4core {M K ι : Type} [AddCommGroup M] [Module ℂ M] [Group K] [Fintype ι] [DecidableEq ι]
    {d₀ d : ℕ} (R : K →* Matrix (Fin d₀) (Fin d₀) ℂ) (hR : (Set.range R).Finite)
    (ρ : K → Matrix (Fin d) (Fin d) ℂ) (a : K → M →ₗ[ℂ] M) (H : ι → M →ₗ[ℂ] M)
    (hc : ∀ i k x, H i (a k x) = a k (H i x))
    (j₀ : (Fin d₀ → ℂ) →ₗ[ℂ] M) (h₀ : ∀ k y, j₀ (R k *ᵥ y) = a k (j₀ y))
    (j j' : (Fin d → ℂ) →ₗ[ℂ] M) (hj : Function.Injective j) (hj' : Function.Injective j') (hd : 0 < d)
    (he : ∀ k y, j (ρ k *ᵥ y) = a k (j y)) (he' : ∀ k y, j' (ρ k *ᵥ y) = a k (j' y))
    (hr : ∀ y, ∃ x : ι → Fin d₀ → ℂ, j y = ∑ i, H i (j₀ (x i))) :
    ∃ t : (Fin d₀ → ℂ) →ₗ[ℂ] M, t ≠ 0 ∧ (∀ y, t y ∈ LinearMap.range j') ∧
      ∀ k y, t (R k *ᵥ y) = a k (t y) := by
  let Φ : (ι → Fin d₀ → ℂ) →ₗ[ℂ] M := ∑ i, H i ∘ₗ j₀ ∘ₗ LinearMap.proj i
  have hΦ : ∀ x, Φ x = ∑ i, H i (j₀ (x i)) := fun x => by
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hΦk : ∀ k x, Φ (coordinatewiseMulVec ι (R k) x) = a k (Φ x) := fun k x => by
    simp only [hΦ, map_sum, coordinatewiseMulVec_apply, h₀, hc]
  let U : K →* (Matrix (Fin d₀) (Fin d₀) ℂ)ˣ := R.toHomUnits
  have hU : ∀ k, ((U k : (Matrix (Fin d₀) (Fin d₀) ℂ)ˣ) : Matrix (Fin d₀) (Fin d₀) ℂ) = R k := fun k =>
    MonoidHom.coe_toHomUnits R k
  have hQ : Finite U.range := by
    have : Finite (Set.range R) := hR.to_subtype
    refine Finite.of_injective (β := Set.range R)
      (fun q => ⟨(q.1 : Matrix (Fin d₀) (Fin d₀) ℂ), ?_⟩) ?_
    · obtain ⟨k, hk⟩ := q.2
      exact ⟨k, by rw [← hk, hU]⟩
    · intro p q h
      exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  let A : U.range →* Module.End ℂ (ι → Fin d₀ → ℂ) :=
    { toFun := fun q => coordinatewiseMulVec ι (q.1 : Matrix (Fin d₀) (Fin d₀) ℂ)
      map_one' := by
        refine LinearMap.ext fun x => ?_
        funext i
        simp [coordinatewiseMulVec_apply]
      map_mul' := fun p q => by
        refine LinearMap.ext fun x => ?_
        funext i
        simp [coordinatewiseMulVec_apply, Matrix.mulVec_mulVec] }
  have hAU : ∀ (k : K) x, A ⟨U k, k, rfl⟩ x = coordinatewiseMulVec ι (R k) x := fun k x => by
    show coordinatewiseMulVec ι ((U k : (Matrix (Fin d₀) (Fin d₀) ℂ)ˣ) : Matrix (Fin d₀) (Fin d₀) ℂ) x = _
    rw [hU]
  let V : Submodule ℂ (ι → Fin d₀ → ℂ) := (LinearMap.range j).comap Φ
  have hV : ∀ q, ∀ v ∈ V, A q v ∈ V := by
    rintro ⟨_, k, rfl⟩ v ⟨y, hy⟩
    refine ⟨ρ k *ᵥ y, ?_⟩
    rw [hAU, hΦk, he, hy]
  obtain ⟨P, hP1, hP2, hP3⟩ := avg_proj A V hV
  obtain ⟨L, hL⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hLj : ∀ y, L (j y) = y := fun y => LinearMap.congr_fun hL y
  let T : (ι → Fin d₀ → ℂ) →ₗ[ℂ] (Fin d → ℂ) := L ∘ₗ Φ ∘ₗ P
  have hT : ∀ x, j (T x) = Φ (P x) := fun x => by
    obtain ⟨y, hy⟩ := hP1 x
    show j (L (Φ (P x))) = _
    rw [← hy, hLj]
  have hTk : ∀ k x, T (coordinatewiseMulVec ι (R k) x) = ρ k *ᵥ T x := fun k x => by
    apply hj
    rw [hT, he, hT, ← hAU, hP3, hAU, hΦk]
  let y₀ : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
  have hy₀ : y₀ ≠ 0 := fun h => by
    have := congrFun h ⟨0, hd⟩
    simp [y₀] at this
  obtain ⟨x, hx⟩ := hr y₀
  rw [← hΦ] at hx
  have hxV : x ∈ V := ⟨y₀, hx⟩
  have hTx : T x = y₀ := hj (by rw [hT, hP2 x hxV, hx])
  have hne : j' (T x) ≠ 0 := fun h => hy₀ (by
    rw [← hTx]; exact hj' (by rw [h, map_zero]))
  obtain ⟨i, hi⟩ : ∃ i, j' (T (Pi.single i (x i))) ≠ 0 := by
    by_contra! h
    apply hne
    rw [← Finset.univ_sum_single x, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  refine ⟨j' ∘ₗ T ∘ₗ LinearMap.single ℂ (fun _ : ι => Fin d₀ → ℂ) i, fun h => hi ?_, fun y => ⟨_, rfl⟩,
    fun k y => ?_⟩
  · exact LinearMap.congr_fun h (x i)
  · simp only [LinearMap.comp_apply, LinearMap.single_apply]
    have e : (Pi.single i (R k *ᵥ y) : ι → Fin d₀ → ℂ) = coordinatewiseMulVec ι (R k) (Pi.single i y) := by
      funext u
      rw [coordinatewiseMulVec_apply]
      by_cases h : u = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [e, hTk, he']

end
end AutomorphicTensorProduct
end
section

open scoped NumberField TensorProduct Matrix Topology Classical DefiniteUnitaryGroup UnitaryBaseChange
open NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum act)

namespace AutomorphicTensorProduct
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {A : UnitaryTraceComparison.Arch N (E := E) B}

theorem mem_KD_iff_mem_inf {F : DefiniteUnitaryGroup.Frame N B C S} (FF : DefiniteUnitaryGroup.FrameFacts F) (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) {u : AutomorphyLiftingStatement.Pl E} (hu : u ∈ S)
    (g : FiniteAdelicUnitaryGroup₄ B C) : g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C u ↔ g ∈ (F.K ⊓ LocalUnitarySubgroup₂ B C u : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  have hv : ∀ {g : FiniteAdelicUnitaryGroup₄ B C}, g ∈ F.K → Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E u) (prG C u g : DefiniteUnitaryGroup.LocalAlgebraAt B u)) ≤ 1 := fun {g} hg =>
    (F.O_div u hu _).1 ((FF.mem_K g).1 hg u)
  have hm : ∀ g : FiniteAdelicUnitaryGroup₄ B C, Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E u) (prG C u g : DefiniteUnitaryGroup.LocalAlgebraAt B u)) *
      Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E u) (prG C u g⁻¹ : DefiniteUnitaryGroup.LocalAlgebraAt B u)) = 1 := fun g => by
    rw [← map_mul, ← nf.mul, ← Units.val_mul, ← map_mul]; simp [nf.one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(FF.mem_K _).2 fun w' => ?_, h1⟩
    by_cases e1 : w' = u
    · subst e1; exact (F.O_div _ hu _).2 h2.le
    by_cases e2 : w' = AutomorphyLiftingStatement.conjPlace E u
    · subst e2
      have c := hm g
      rw [h2, one_mul] at c
      have := F.stab u _ ((F.O_div _ hu (prG C u g⁻¹ : DefiniteUnitaryGroup.LocalAlgebraAt B u)).2 c.le)
      have e : DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc C) ((g⁻¹ : FiniteAdelicUnitaryGroup₄ B C).1 : _) = g.1 := by
        have := (g⁻¹).2
        exact Units.mul_inv_eq_one.1 this
      exact (congrArg (fun z => DefiniteUnitaryGroup.pr B (AutomorphyLiftingStatement.conjPlace E u) z ∈ F.O _) e).mp this
    · rw [DefiniteUnitaryGroup.mem_Gv'.1 h1 w' e1 e2]; exact one_mem _
  · intro hg
    refine ⟨hg.2, le_antisymm (hv hg.1) ?_⟩
    have h2 := hv (inv_mem hg.1)
    exact (hm g).symm.le.trans (mul_le_of_le_one_right' h2)

theorem fin_image {F : DefiniteUnitaryGroup.Frame N B C S} (FF : DefiniteUnitaryGroup.FrameFacts F) {w : AutomorphyLiftingStatement.Pl E} {d : ℕ}
    {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ} (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) :
    (Set.range (r.comp ((prG C w).comp (F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C)).subtype))).Finite := by
  have := FF.top
  have : CompactSpace F.K := isCompact_iff_compactSpace.1 FF.K_cpt
  let Rk : F.K →* Mat d ℂ := r.comp ((prG C w).comp F.K.subtype)
  have hko : IsOpen (r.ker : Set (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) := hr.1
  have ho : IsOpen (Rk.ker : Set F.K) :=
    hko.preimage ((FF.projectionContinuous₂ w).comp continuous_subtype_val)
  have hq : Finite (F.K ⧸ Rk.ker) := Subgroup.quotient_finite_of_isOpen _ ho
  refine (Set.finite_range fun q : F.K ⧸ Rk.ker => Rk (Quotient.out q)).subset ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Rk.ker (⟨k.1, k.2.1⟩ : F.K)
  refine ⟨QuotientGroup.mk ⟨k.1, k.2.1⟩, ?_⟩
  show Rk (Quotient.out _) = _
  rw [hh, map_mul, MonoidHom.mem_ker.1 h.2, mul_one]
  rfl

section
variable {F : DefiniteUnitaryGroup.Frame N B C S} (FF : DefiniteUnitaryGroup.FrameFacts F) {w : AutomorphyLiftingStatement.Pl E}
  (ι : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* FiniteAdelicUnitaryGroup₄ B C) (hι : ∀ x, prG C w (ι x) = x) (hιr : ι.range = LocalUnitarySubgroup₂ B C w)

theorem exists_fin (l : UnitaryBaseChange.HighestWeightDatum A) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (hπ : UnitaryBaseChange.ConstA l π)
    {d₀ d : ℕ} (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d₀ ℂ) (j₀ : (Fin d₀ → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (h00 : j₀ ≠ 0)
    (h0π : ∀ y, j₀ y ∈ π) (h0 : ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, j₀ (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j₀ y))
    (j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hjπ : ∀ y, j y ∈ π) :
    ∃ t : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ y, ∃ x : t → Fin d₀ → ℂ,
      j y = ∑ i, act UnitaryBaseChange.t1 (TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr i.1) (j₀ (x i)) := by
  let hm := TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr
  let s : FiniteAdelicUnitaryGroup₄ B C → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) := fun g => LinearMap.range ((act UnitaryBaseChange.t1 (hm g) : _ →ₗ[ℂ] _) ∘ₗ j₀)
  have h1 : (⨆ g, s g) ≤ π := iSup_le fun g => by
    rintro _ ⟨y, rfl⟩
    exact hπ.2.2.1 _ _ (h0π y)
  have hst : ∀ g, ∀ f ∈ (⨆ g, s g), act UnitaryBaseChange.t1 g f ∈ (⨆ g, s g) := fun g f hf => by
    have : (⨆ g, s g).map (act UnitaryBaseChange.t1 g : _ →ₗ[ℂ] _) ≤ ⨆ g, s g := by
      rw [Submodule.map_iSup]
      refine iSup_le fun h => ?_
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem (g * h) ⟨r (prG C w g) *ᵥ y, ?_⟩
      have e : g * hm h = hm (g * h) * ι (prG C w g) := by
        have c := TameTaylorWilesSystems.UnitaryFormsExistence.awayPart_mul_comm FF ι hι hιr (g * h) (prG C w g)
        have a1 : hm (g * h) = (ι (prG C w (g * h)))⁻¹ * (g * h) := rfl
        rw [← a1] at c
        rw [c, map_mul]
        have a2 : hm g = (ι (prG C w g))⁻¹ * g := rfl
        rw [a2]
        group
      simp only [LinearMap.comp_apply]
      have e2 := h0 (ι (prG C w g)) (hιr ▸ ⟨_, rfl⟩) y
      rw [hι] at e2
      rw [e2, ← Module.End.mul_apply, ← map_mul, ← e]
      rw [map_mul, Module.End.mul_apply]
    exact this ⟨f, hf, rfl⟩
  have h2 : (⨆ g, s g) ≠ ⊥ := fun hb => h00 (LinearMap.ext fun y => by
    have : j₀ y ∈ ⨆ g, s g := Submodule.mem_iSup_of_mem 1 ⟨y, by simp [hm]⟩
    rw [hb] at this
    simpa using this)
  have h3 : (⨆ g, s g) = π := (hπ.2.2.2 _ h1 hst).resolve_left h2
  have hfg : (LinearMap.range j).FG := by
    rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _
  obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
      ((Submodule.fg_iff_compact _).1 hfg) s (h3 ▸ by
    rintro _ ⟨y, rfl⟩; exact hjπ y)
  refine ⟨t, fun y => ?_⟩
  let Φ : (t → Fin d₀ → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) :=
    ∑ i, (act UnitaryBaseChange.t1 (hm i.1) : _ →ₗ[ℂ] _) ∘ₗ j₀ ∘ₗ LinearMap.proj i
  have hΦ : ∀ x, Φ x = ∑ i, act UnitaryBaseChange.t1 (hm i.1) (j₀ (x i)) := fun x => by
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have h4 : (⨆ i ∈ t, s i) ≤ LinearMap.range Φ := iSup₂_le fun g hg => by
    rintro _ ⟨z, rfl⟩
    refine ⟨Pi.single ⟨g, hg⟩ z, ?_⟩
    rw [hΦ, Finset.sum_eq_single ⟨g, hg⟩ (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  obtain ⟨x, hx⟩ := h4 (ht ⟨y, rfl⟩)
  exact ⟨x, by rw [← hΦ, hx]⟩

end

theorem soft4 : TameTaylorWilesSystems.Soft4 := by
  intro E _ _ B _ _ _ _ _ N C S A hU hO h1 hD l π π' hπ hπ' w hw σ hL d ρ j j' hj hj' hd hjπ hjK
  obtain ⟨F, -⟩ := TameTaylorWilesSystems.soft2 E B N C S A hU hO h1 hD
  have FF := DefiniteUnitaryGroup.tFacts _ _ _ _ _ F
  have nf : DefiniteUnitaryGroup.ReducedNormProperties N E B := DefiniteUnitaryGroup.reducedNormStatement_holds N E B (by omega) hD.central hD.dim
  obtain ⟨hσ, d₀, r, hr, hJL, j₀, h00, h0π, h0⟩ := hL
  obtain ⟨ι, -, hιr, hι, -⟩ := FF.iota w (hD.spl w hw).1
  obtain ⟨t, ht⟩ := exists_fin FF ι hι hιr l hπ r j₀ h00 h0π h0 j fun y => (hjπ y).1
  let G₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := F.K ⊓ LocalUnitarySubgroup₂ B C w
  have hk : ∀ k : G₀, (k : FiniteAdelicUnitaryGroup₄ B C) ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w := fun k => (mem_KD_iff_mem_inf FF nf hw _).2 k.2
  obtain ⟨u, hu0, hur, hue⟩ := s4core (r.comp ((prG C w).comp G₀.subtype)) (fin_image FF hr)
    (fun k : G₀ => ρ k.1) (fun k : G₀ => (act UnitaryBaseChange.t1 k.1 : _ →ₗ[ℂ] _))
    (fun i : t => (act UnitaryBaseChange.t1 (TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr i.1) : _ →ₗ[ℂ] _))
    (fun i k x => by
      obtain ⟨z, hz⟩ : (k : FiniteAdelicUnitaryGroup₄ B C) ∈ ι.range := hιr ▸ k.2.2
      have c := TameTaylorWilesSystems.UnitaryFormsExistence.awayPart_mul_comm FF ι hι hιr i.1 z
      have a1 : TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr i.1 = (ι (prG C w i.1))⁻¹ * i.1 := rfl
      rw [← a1] at c
      rw [← hz, ← Module.End.mul_apply, ← map_mul, c, map_mul]
      rfl)
    j₀ (fun k y => h0 _ k.2.2 y) j j' hj hj' hd (fun k y => (hjK _ (hk k) y).1) (fun k y => (hjK _ (hk k) y).2) ht
  refine TameTaylorWilesSystems.soft4'' E B N C S A hU hO h1 hD l π' hπ' w hw σ hσ d₀ r hr hJL u hu0 (fun y => ?_) fun g hg y => ?_
  · obtain ⟨z, hz⟩ := hur y
    exact hz ▸ (hjπ z).2
  · exact hue ⟨g, (mem_KD_iff_mem_inf FF nf hw _).1 hg⟩ y

theorem ubsoft : UnitaryBaseChange.UnitaryBasicFacts := by
  intro E _ _ B _ _ _ _ _ N C S A hU hO h1 hD
  exact ⟨TameTaylorWilesSystems.highestWeightDatumExists₂ E B N C S A hU hO h1 hD, TameTaylorWilesSystems.soft2 E B N C S A hU hO h1 hD,
    TameTaylorWilesSystems.soft3' E B N C S A hU hO h1 hD, soft4 E B N C S A hU hO h1 hD⟩

theorem soft4c : UnitarySimilitudeShimura.Cl.Soft4' := TameTaylorWilesSystems.soft4''

end
end AutomorphicTensorProduct
end
