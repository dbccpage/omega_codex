import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part07


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Module Matrix Function MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D
open ProPGrothendieck.IR (ContinuousTwistedCocycles mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology

theorem point_statement_of_formsOnDisc_atEveryPrime (fa : FormsOnDisc) (fk : D.ConeFrameCocyclesAtEveryPrime) (cl : D.StableModuleVectorLinearAtOneAtEveryPrime) (bl : S.DecomposableVectorStatement) : NPAtEveryPrime := by
  intro p hp G _ _ _ W X A _ _ B γ h0 sm nd mu tw F sb st
  have := Fintype.ofFinite A
  have : NeZero X.h := ⟨h0⟩
  obtain ⟨ca, ct, su, k, ad, -, -, hd, ke, -⟩ := X.ok
  have an : ∀ {R : Type} [CommRing R] (v w : Fin X.U.g ⊕ Fin X.U.g → R), SurfaceGroupOuterActions.mu v w = w ᵥ* J _ _ ⬝ᵥ v ∧ v ᵥ* J _ _ ⬝ᵥ v = 0 := by simp [vecMul_J_dotProduct_neg_mu, SurfaceGroupOuterActions.mu, mul_comm]
  have ax : ∀ ξ, (fun y => ξ ⬝ᵥ zC p ∘ (X.τ y).toAdd) ∘ X.x = nAAtEveryPrime X ξ := fun ξ => funext fun l => by simp [Fintype.linearCombination_apply, FdAtEveryPrime.a, dotProduct]
  let Φ : (_ → ℂ_[p]) →ₗ[ℂ_[p]] Fin X.h → ℂ_[p] := (of fun i => X.a i ᵥ* J _ _).mulVecLin
  have hΦ : ∀ η v, nAAtEveryPrime X η ᵥ* J _ _ ⬝ᵥ v = η ⬝ᵥ Φ v := fun η v => by
    simp only [Fintype.linearCombination_apply, sum_vecMul, sum_dotProduct, smul_vecMul, smul_dotProduct]; rfl
  have mL : ∀ v, v ∈ Φ.ker ↔ ∀ η, nAAtEveryPrime X η ᵥ* J _ _ ⬝ᵥ v = 0 := by simp [hΦ, dotProduct_comm _ (Φ _), dotProduct_eq_zero_iff]
  have Z : ∀ ξ, nAAtEveryPrime X ξ ∈ Φ.ker → ξ = 0 := fun ξ o => funext fun i => by
    obtain ⟨y, e⟩ := su (.ofAdd (Pi.single i 1))
    simpa [e, dotProduct, Pi.single_apply, apply_ite] using congrFun (nd _ ((fa p _ _ X.τ _ ct su).1.2 ⟨ξ, fun _ => rfl⟩) fun m t => by
      obtain ⟨η, t⟩ := (fa p _ _ X.τ _ ct su).1.1 t
      rw [funext t, ax, ax, (an _ _).1, (mL _).1 o]) y
  have sj := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (Φ ∘ₗ nAAtEveryPrime X)).2 Z)
  have dL := Φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (Surjective.of_comp (f := Φ) (g := nAAtEveryPrime X) sj)] at dL
  simp only [finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_sum] at dL
  have dj : Disjoint Φ.ker (nAAtEveryPrime X).range := Submodule.disjoint_def.2 (by rintro _ o ⟨ξ, rfl⟩; rw [Z ξ o, map_zero])
  have ni : X.LayerChainCondition := by
    obtain ⟨i, o⟩ := not_forall.1 (mt (fun o => Z (Pi.single 0 1) (funext o)) (by simp))
    rw [← single_one_dotProduct i (Φ _), ← hΦ, Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single, one_smul, one_smul] at o
    exact ⟨Fin.nontrivial_iff_two_le.1 ⟨i, 0, fun t => o (t ▸ (an _ 0).2)⟩, i, 0, o⟩
  have t0 : ∀ e ξ, nTAtEveryPrime X e ξ = 0 → ξ = 0 := fun e ξ o => Z ξ (by rw [← (cocyclePower_s_atEveryPrime X e ξ).2.2.2.1, o]; simp)
  have jw : ∀ e ξ v, nAAtEveryPrime X (nTAtEveryPrime X e ξ) ᵥ* J _ _ ⬝ᵥ v = 0 → nAAtEveryPrime X ξ ᵥ* J _ _ ⬝ᵥ auxObjectOfElementAtEveryPrime X e *ᵥ v = 0 := fun e ξ v o => by
    rw [dotProduct_mulVec, (cocyclePower_s_atEveryPrime X e ξ).2.2.2.2.choose_spec, smul_dotProduct, o, smul_zero]
  have d1 : e0 p _ ∘ X.d = 0 := funext fun i => by rw [hd, Function.comp_apply, RingHom.map_vecMul, (cocyclePower_s_atEveryPrime X 1 0).2.2.1, zero_vecMul]
  have jz : ∀ e, ∀ c ∈ ContinuousTwistedCocycles 1, auxObjectOfElementAtEveryPrime X e *ᵥ (c ∘ X.x) = (c ∘ X.α e⁻¹) ∘ X.x := fun e c m => ((ke e).2 _ _ level_zero_origin.1 c (by convert m; ext y; simp [(k y).1, ((ad _).2.2 e).2, origin_groupLike])).symm
  let ρ : Representation ℂ_[p] A _ := toLinAlgEquiv'.toMulEquiv.toMonoidHom.comp ((Units.coeHom _).comp (.mk' (fun a => GeneralLinearGroup.map (e0 p _) (X.J (γ a))) fun a b => Units.ext (ext_iff_mulVec.2 fun v => by
    obtain ⟨c, ⟨m, rfl⟩, -⟩ := (((fk p G W X).2.2.2.1 _ ⟨0, level_zero_origin⟩).2 v).1 (by simp [d1])
    replace m : c ∈ ContinuousTwistedCocycles 1 := by convert m; ext y; simp [(k y).1, origin_groupLike]
    obtain ⟨y, e⟩ := mu a b
    have q := (mem_Zc_iff_continuous_cocycle.1 m).2
    have i := q y⁻¹ y
    refine (jz _ c m).trans (Eq.trans ?_ (((jz (γ a) _ (mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (ca.comp (Continuous.prodMk_right _)), by simp [q]⟩)).symm.trans (congrArg _ (jz (γ b) c m).symm)).trans (mulVec_mulVec _ _ _)))
    rw [inv_mul_cancel, show c 1 = 0 by simpa using q 1 1] at i
    ext l
    simp [e, q] at i ⊢
    linear_combination -i)))
  let N : Bool → _ → Submodule ℂ_[p] _ := fun b ξ => bif b then (nAAtEveryPrime X).range ⊓ (dotProductBilin ℂ_[p] ℂ_[p] (nAAtEveryPrime X ξ ᵥ* J _ _)).ker else ℂ_[p] ∙ nAAtEveryPrime X ξ
  have nM : ∀ b ξ, N b ξ ≤ (nAAtEveryPrime X).range := fun b ξ => b.rec ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨ξ, rfl⟩) inf_le_left
  choose ξ n y h1 h2 h3 using tw
  have x0 : ∀ a m, zC p ∘ ξ a m ≠ 0 := fun a m o => h3 a m (by simp [show ξ a m = 0 from funext fun i => continuous_and_injective_zC₂.2 (by simpa using congrFun o i)])
  have x1 : ∀ a m, nTAtEveryPrime X (γ a) (zC p ∘ ξ a m) = zC p ∘ ξ a m := fun a m => funext fun i => by rw [nTAtEveryPrime, ← RingHom.map_dotProduct, h2]; simp
  have x2 : ∀ a m, ρ a (nAAtEveryPrime X (zC p ∘ ξ a m)) = nAAtEveryPrime X (zC p ∘ ξ a m) := fun a m => by have := (cocyclePower_s_atEveryPrime X (γ a) (zC p ∘ ξ a m)).2.2.2.1; rwa [x1] at this
  have sN : ∀ b a m, ∀ v ∈ N b (zC p ∘ ξ a m), ρ a v ∈ N b (zC p ∘ ξ a m) := fun b a m v o => by
    cases b
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 o
      rwa [map_smul, x2]
    obtain ⟨⟨η, rfl⟩, o⟩ := o
    obtain ⟨η, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (vecMulLinear (of fun j i => zC p (X.g (γ a) (Pi.single i 1) j)))).2 (t0 _)) η
    exact ⟨⟨η, (cocyclePower_s_atEveryPrime X _ η).2.2.2.1.symm⟩, jw _ _ _ ((x1 a m).symm ▸ o)⟩
  have key : ∀ F, K.IsSaturatedBetween X.ρ X.d F → (∀ e, ∀ w ∈ F, (X.J e).1 *ᵥ (X.σ e ∘ w) ∈ F) → ∃ (S : Submodule ℂ_[p] _) (s : ∀ a, S ≤ S.comap (ρ a)) (b : _), finrank ℂ_[p] S < B.index ∧ finrank (padicIntMvPowerSeries p X.h) F = finrank ℂ_[p] S + finrank ℂ_[p] (N b 1) ∧
      ∀ a m, LinearMap.trace _ _ (ρ.subrepresentation S s a) + LinearMap.trace _ _ ((ρ a).restrict (sN b a m)) = 1 := fun F sb st => by
    obtain ⟨r, δ, c, rk, we, -, dm, od, ml, -, d0m, c3⟩ := cl p G W X F ni sb st
    simp only [funext (lf_one_eq_d0 _)] at d0m c3
    have z : e0 p _ ∘ δ = 0 := funext fun s => by simpa [e0] using coeff_of_lt_order (d := 0) (f := X.φ (δ s)) (lt_of_lt_of_le (by simp) (od.ge.trans (iInf_le _ s)))
    let δ₀ : (Fin X.h → ℂ_[p]) →ₗ[ℂ_[p]] _ := ⟨⟨fun ξ => d0 ξ ∘ δ, fun a b => funext fun _ => add_dotProduct a b _⟩, fun a b => funext fun _ => smul_dotProduct a b _⟩
    obtain ⟨b1, b2⟩ := bl _ _ _ r _ (nAAtEveryPrime X) δ₀ (J_transpose _ _) (fun o => let ⟨ξ, _, t⟩ := c3 ⊥ bot_ne_top (fun a => by simp [hp.out.ne_zero]) (by simp); t (DFunLike.congr_fun o _)) fun ξ => d0m ξ _ rfl
    obtain ⟨b2, ⟨S, b3⟩, -⟩ := b2 {ξ | ξ ≠ 0} (Set.ext fun ξ => ⟨fun o => not_forall.1 (mt (mL _).2 (mt (Z ξ) o)), fun ⟨η, o⟩ t => o (by simp [t])⟩)
    obtain ⟨b, hb⟩ : ∃ b, ∀ ξ ≠ 0, MonodromyTensorLemmas.S.DecomposableVectorSpace (δ₀ ξ) = S ⊓ Φ.ker ⊔ N b ξ := b3.elim (fun o => ⟨false, by rw [inf_eq_left.2 fun v m => (mL v).2 (o.1 v m)]; exact o.2⟩) fun o => ⟨true, fun ξ t => le_antisymm (fun v m => by
      obtain ⟨η, e⟩ := sj (Φ v)
      have l : v - nAAtEveryPrime X η ∈ Φ.ker := LinearMap.sub_mem_ker_iff.2 e.symm
      rw [o.2 ξ t] at m
      exact sub_add_cancel v _ ▸ Submodule.add_mem_sup ⟨sub_mem m.1 (o.1 ⟨η, rfl⟩), l⟩ ⟨⟨η, rfl⟩, by simpa [m.2] using (mL _).1 l ξ⟩) (sup_le (fun v m => (o.2 ξ t v).2 ⟨m.1, (mL v).1 m.2 ξ⟩) fun v m => (o.2 ξ t v).2 ⟨o.1 m.1, m.2⟩)⟩
    have mv : ∀ e ξ, ∀ v ∈ MonodromyTensorLemmas.S.DecomposableVectorSpace (δ₀ (nTAtEveryPrime X e ξ)), auxObjectOfElementAtEveryPrime X e *ᵥ v ∈ MonodromyTensorLemmas.S.DecomposableVectorSpace (δ₀ ξ) := fun e ξ v m => mem_fw_iff_we.2 fun s => by
      have q := (cocyclePower_s_atEveryPrime X e ξ).1 (D.tp _ (X.J e).1) δ z
      rw [(ml.2 e).1, show (D.tp _ (X.J e).1).map (e0 p _) = D.tp _ (auxObjectOfElementAtEveryPrime X e) from Matrix.ext fun _ _ => by simp only [D.tp, Matrix.map_apply, of_apply, map_prod]] at q
      have := we_tp_mulVec (auxObjectOfElementAtEveryPrime X e) (mem_fw_iff_we.1 m) s
      rw [← show _ = D.tp _ (auxObjectOfElementAtEveryPrime X e) *ᵥ δ₀ (nTAtEveryPrime X e ξ) from q] at this
      refine (mul_eq_zero.1 ?_).resolve_left (left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← (ml.2 e).2 e⁻¹, mul_inv_cancel, ml.1, map_one]) : e0 p _ (c e) ≠ 0)
      simpa [d0_mul₂, show ∀ s, e0 p _ (δ s) = 0 from congrFun z, Finset.mul_sum, mul_left_comm, δ₀] using this
    have dS := fun ξ => dj.mono (inf_le_right (a := S)) (nM b ξ)
    have s : ∀ a, S ⊓ Φ.ker ≤ (S ⊓ Φ.ker).comap (ρ a) := fun a v m => by
      have := (sup_inf_assoc_of_le (N b 1) (inf_le_right (a := S) (b := Φ.ker))).le ⟨hb 1 one_ne_zero ▸ mv (γ a) 1 v ((hb _ (mt (t0 _ _) one_ne_zero)).ge (Submodule.mem_sup_left m)), (mL _).2 fun η => jw _ _ _ ((mL _).1 m.2 _)⟩
      rwa [(dj.mono_right (nM b 1)).symm.eq_bot, sup_bot_eq] at this
    refine ⟨_, s, b, (Submodule.finrank_mono inf_le_right).trans_lt (lt_of_add_lt_add_left (dL.trans_lt (two_mul X.U.g ▸ sm))), rk.trans ((b1 _ (b2 1 one_ne_zero)).symm.trans (trace_restrict_add_and_finrank_add (f := 0) (dS 1) (hb 1 one_ne_zero) (by simp) (by simp) (by simp)).2), fun a m => ?_⟩
    obtain ⟨t, o⟩ := ne_iff.1 (b2 _ (x0 a m))
    exact (trace_restrict_add_and_finrank_add (dS _) (hb _ (x0 a m)) (s a) _ fun v u => mv _ _ v ((x1 a m).symm ▸ u)).1.symm.trans (mul_left_cancel₀ o ((trace_restrict_decomposable (d0m _ _ rfl) _ _ t).trans ((trace_eq_one_along_fixed_curve_atEveryPrime X fk dm z sb we (st _) (h1 a m) (h2 a m) (h3 a m) o).trans (mul_one _).symm)))
  have n1 : ∀ ξ ≠ 0, finrank ℂ_[p] (N false ξ) = 1 := fun ξ o => finrank_span_singleton fun t => o (Z ξ (t ▸ zero_mem _))
  have sz : ∀ (S : Submodule ℂ_[p] _) s, finrank ℂ_[p] S < B.index → (∀ a m, LinearMap.trace _ _ (ρ.subrepresentation S s a) + LinearMap.trace _ _ ((ρ a).restrict (sN false a m)) = 1) → finrank (padicIntMvPowerSeries p X.h) F ≤ finrank ℂ_[p] S + finrank ℂ_[p] (N false 1) →
      ∀ w ∈ F, K.wg X.ρ w = 0 := fun S s l t e w m => by
    rw [finrank_eq_of_trace_eq_off_subgroup (ρ.subrepresentation S s) (.trivial _ _ PUnit) B (fun a m => by
      have := t a m
      rw [show (ρ a).restrict _ = .id from LinearMap.ext fun ⟨v, o⟩ => Subtype.ext (by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 o; simp [x2])] at this
      simpa [n1 _ (x0 a m)] using this) l (finrank_zero_of_subsingleton.trans_lt (Nat.zero_lt_of_lt l)), n1 1 one_ne_zero, finrank_zero_of_subsingleton (M := PUnit)] at e
    obtain ⟨a, o, q⟩ := (finrank_le_and_exists_smul_mem ((Submodule.span_singleton_le_iff_mem _ _).2 sb.1)).2 (by
      rw [← (LinearEquiv.toSpanNonzeroSingleton _ _ X.ρ fun o => one_ne_zero (Z 1 (by rw [← (cocyclePower_s_atEveryPrime X 1 1).2.1, o]; simp [comp_def, ← Pi.zero_def]))).finrank_eq]; simpa using e) m
    obtain ⟨c, q⟩ := Submodule.mem_span_singleton.1 q
    refine funext fun i => mul_left_cancel₀ o ?_
    have := congrFun q
    simp [K.wg, -mul_eq_zero, -Sum.forall] at this ⊢
    linear_combination X.ρ i.2 * this i.1 - X.ρ i.1 * this i.2
  have le : F ≤ (dotProductBilin ℤ _ X.d).ker := fun w => (sb.2 w).1
  obtain ⟨⟨S, s, _ | _, l, e, t⟩, S', s', b, l', e', t'⟩ := And.intro (key F sb st) (key _ ⟨le sb.1, fun w => ⟨id, fun f o => by simp [o]⟩⟩ fun e w => M.dotProduct_mulVec_eq_zero_of_ke (σ := (X.σ e).toRingHom) (ke e).1)
  · exact .inl (sz S s l t e.le)
  cases b
  · exact .inl (sz S' s' l' t' (e' ▸ (finrank_le_and_exists_smul_mem (w := 0) le).1))
  exact .inr fun w m => let ⟨a, o, q⟩ := (finrank_le_and_exists_smul_mem le).2 (by rw [e, e', finrank_eq_of_trace_eq_off_subgroup _ _ B (fun a m => add_right_cancel ((t a m).trans (t' a m).symm)) l l']) m; (sb.2 w).2 a o q

end ProPGrothendieck.MonodromyTensorLemmas.P
