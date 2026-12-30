import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.CharacteristicLevelsCofinal

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime]
theorem h2_b {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I] {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ) {b : V}
    (hb : ∀ l : V →* Multiplicative ℤ_[p], Continuous l → l b = 1) {ψ : Pt p V} (c : Continuous ψ) : ψ b = 1 := by
  have h2 := u.2.2.2.1
  have h3 := u.2.2.2.2.1
  choose w cw w1 using fun i : I => exists_padic_power_one_add_X (p := p) i
  have c1 : ∀ v, constantCoeff (χ v) = 1 := mem_closed_subgroup_of_generators_mem₄ u (((constantCoeff (σ := I) (R := ℤ_[p])).toMonoidHom.comp χ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp h2) continuous_const) fun i =>
    show constantCoeff (χ _) = 1 by simp [h3]
  have ad : ∀ (i : I) (a b : MvPowerSeries I ℤ_[p]), constantCoeff a = 1 → constantCoeff b = 1 → coeff (.single i 1) (a * b) = coeff (.single i 1) a + coeff (.single i 1) b := fun i a b s t => by
    simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, s, t, add_comm]
  let l : I → V →* Multiplicative ℤ_[p] := fun i => .mk' (fun v => ofAdd (coeff (.single i 1) (χ v))) fun a b => by rw [map_mul, ad i _ _ (c1 a) (c1 b), ofAdd_add]
  have cl : ∀ i, Continuous (l i) := fun i => continuous_ofAdd.comp ((WithPiTopology.continuous_coeff _ _).comp h2)
  have lx : ∀ i j, l i (x j) = if i = j then ofAdd 1 else 1 := fun i j => by
    show ofAdd (coeff (.single i 1) (χ _)) = _
    split_ifs with h <;> simp [h3, coeff_X, coeff_one, Finsupp.single_left_inj, h]
  let ω : V →* MvPowerSeries I ℤ_[p] := ∏ i, (w i).comp (l i)
  have ωe : ∀ t, ω t = ∏ i, w i (l i t) := fun t => MonoidHom.finsetProd_apply ..
  have e : χ b = ω b := mem_closed_subgroup_of_generators_mem₄ u (χ.eqLocus ω) (isClosed_eq h2 ((continuous_finsetProd _ fun i _ => (cw i).comp (cl i)).congr fun t => (ωe t).symm)) (fun i => show χ _ = ω _ by
    rw [ωe, Finset.prod_eq_single i (fun j _ n => by simp [lx, n]) (by simp), h3, lx, if_pos rfl, w1]) b
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter u
  rw [← (k ψ c).2, e, ωe]
  simp [hb _ (cl _)]
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem exists_characteristic_le_of_topologically_fg {I : Type} [Finite I] {x : I → Q} (h : ∀ D : Subgroup Q, IsClosed (D : Set Q) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) (O : OpenSubgroup Q) : ∃ N ≤ O.toSubgroup, IsOpenCharacteristicSubgroup N := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ O.isClosed)
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ O.toSubgroup.normalCore // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => t.1 ∘ x) fun t t' e => Subtype.ext (MonoidHom.ext (h (t.1.eqLocus t'.1) (isClosed_eq t.2.continuous t'.2.continuous) (congrFun e)))
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩⟩
theorem h2_ad {G : Subgroup (MulAut Q)} {O U : Subgroup Q} (le : O ≤ U) (cr : IsOpenCharacteristicSubgroup O) {k : MulAut Q} (ck : Continuous k) (m : k ∈ HomologyTrivialStabilizer p G O) {k' : U → U} (e : ∀ y, (k' y : Q) = k y)
    {c : U → ℂ_[p]} (cc : Continuous c) (ad : ∀ a b, c (a * b) = c a + c b) (y) : c (k' y) = c y := by
  have h : ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l := Subgroup.closure_induction (p := fun (k : MulAut Q) _ => ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l) (fun _ h => h.2) (fun _ _ => rfl)
    (fun a b _ _ s t l o => by rw [MulAut.coe_mul, ← Function.comp_assoc, s l o, t l o]) (fun a _ s l o => funext fun y => by
      simpa using (congrFun (s l o) (a⁻¹ y)).symm) m.2
  let l : Q → ℂ_[p] := fun q => if h : q ∈ O then c ⟨q, le h⟩ else 0
  have lo : ∀ q (h : q ∈ O), l q = c ⟨q, le h⟩ := fun q h => dif_pos h
  have hl : IsZeroExtendedHom O l := ⟨continuous_of_cover_nhds (s := fun t : Prop => {q | q ∈ O ↔ t}) (fun q => ⟨q ∈ O, IsOpen.mem_nhds (by
      by_cases o : q ∈ O
      · simpa [o] using cr.1
      · simp only [o, iff_false]; exact (O.isClosed_of_isOpen cr.1).isOpen_compl) Iff.rfl⟩) fun t => by
      by_cases o : t
      · exact continuousOn_iff_continuous_domRestrict.2 ((cc.comp (continuous_subtype_val.subtype_mk fun q => le (q.2.2 o))).congr fun q => (lo _ (q.2.2 o)).symm)
      · exact continuousOn_const.congr fun q h => dif_neg fun a => o (h.1 a),
    fun q h => dif_neg h, fun a s b t => by rw [lo _ s, lo _ t, lo _ (mul_mem s t), ← ad]; rfl⟩
  have : Finite (Q ⧸ O) := Subgroup.quotient_finite_of_isOpen _ cr.1
  obtain ⟨n, n0, -, hn⟩ := O.exists_pow_mem_of_index_ne_zero (Subgroup.finiteIndex_of_finite_quotient (H := O)).index_ne_zero y.1
  have pw := fun u : U => MarkedSurfaceGroups.additive_map_pow_of_mem (O := ⊤) (fun a _ b _ => ad a b) (u := u) trivial n
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') ?_
  have := congrFun (h l hl) (y.1 ^ n)
  rw [Function.comp_apply, lo _ hn, lo _ (cr.2 k ck _ hn)] at this
  rw [← pw, ← pw]
  exact (congrArg c (Subtype.ext (by simp [e]))).trans this

theorem h2_of (_ : BoundedFunctionRingProperties) (_ : SpansStabiliseUniformly) (tr : CommutatorsUnipotentOfSubtorus) (m2 : M2) : H2 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ cκ sm U₀ inn cr P gP cP nP nd Y pe ym
  by_contra ns
  refine (m2 p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm P U₀ gP inn cP nP cr (fun U le o ψ m => ?_) ns).elim nd
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  have ub := ub_of_uv h2 u
  have := tr p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm U₀ inn cr U le o {y | ∀ l : U →* Multiplicative ℤ_[p], Continuous l → l y = 1} U (fun y n => by
    obtain ⟨l, n⟩ := not_forall.1 n
    exact ⟨l, (Classical.not_imp.1 n).1, (Classical.not_imp.1 n).2, fun b m => m l (Classical.not_imp.1 n).1⟩) o le_rfl ?_ ψ m fun b hb => h2_b ub hb m.continuous
  · rwa [inf_idem] at this
  obtain ⟨O, d, co, H⟩ := (ym U le o).2
  obtain ⟨N, nl, cn⟩ := exists_characteristic_le_of_topologically_fg (x := Sum.elim a b) (SurfaceGroupOuterActions.M.mk_dense h2 h3) ⟨O ⊓ U, co.1.inter o⟩
  refine ⟨N, d, cn, fun O' l d' dd c' ψ m _ k' hk c hc => ⟨2, ?_⟩⟩
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U (fv_holds₂ ub)
  obtain ⟨f, f0, th⟩ := Th_iff_exists_ne_zero_function.1 (Th_and_of_isDomain (H O' (l.trans (nl.trans inf_le_left)) d' dd c') (pe.2 U le o))
  have ad : ∀ {c : U → ℂ_[p]}, Continuous c → (∀ a b, c (a * b) = c a + c b) → ∀ y, c (k' y) = c y := by
    obtain ⟨_, ⟨k, -, rfl⟩, e⟩ := hk
    exact h2_ad (l.trans (nl.trans inf_le_right)) c' (cP _ (gP k.2.1)) k.2 e
  have fx : ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (k' y) = ψ y := fun ψ c y => by
    rw [← inv_mul_cancel_right (k' y) y, map_mul, h2_b ub (fun l cl => ?_) c, one_mul]
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective (ad (c := fun y => zC p (l y).toAdd) (continuous_padicInt_to_padicComplex₃.comp (continuous_toAdd.comp cl)) (by simp) y)
  have one : ∀ c ∈ ContinuousTwistedCocycles (1 : Pt p U), ∀ y, c (k' (k' y)) - c (k' y) - (c (k' y) - c y) = 0 := fun c hc y => by
    have := ad (mem_Zc_iff_continuous_cocycle.1 hc).1 (by simpa using (mem_Zc_iff_continuous_cocycle.1 hc).2)
    simp [this]
  funext y
  show c (k' (k' y)) - c (k' y) - (c (k' y) - c y) = 0
  by_cases n : ψ = 1
  · exact one c (n ▸ hc) y
  have kz := (sectionsFoxVectorsFibres_holds p Q g a b G₀ h1 h2 h3 h4 h5 U h x χ U u (fv_holds₂ ub) (uc p U) ⟨id, 1, continuous_id, IsLocallyConstant.const _, fun _ _ => (mul_one _).symm⟩).2.2
  rw [((kz ⟨ψ, m.continuous⟩ ψ rfl).2.1 n).1] at hc
  refine Submodule.span_induction (p := fun c _ => c (k' (k' y)) - c (k' y) - (c (k' y) - c y) = 0) ?_ (by simp) (fun u v _ _ s t => by simp only [Pi.add_apply]; linear_combination s + t)
    (fun r v _ s => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r * s) hc
  rintro _ ⟨s, hs, rfl⟩
  have : f * (s (k' (k' y)) - s (k' y) - (s (k' y) - s y)) = 0 := boundedFunctionRing_ext fun Ψ => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro n
    obtain ⟨t1, t2⟩ := th Ψ n
    have z := (kz Ψ Ψ.1 rfl).1 s hs
    simp only [map_sub]
    by_cases o : Ψ.1 = 1
    · exact one _ (o ▸ z) y
    have : FiniteDimensional ℂ_[p] (Y U Ψ.1) := .of_finrank_eq_succ t2
    have e : TwistedCoboundaries Ψ.1 = Y U Ψ.1 := Submodule.eq_of_le_of_finrank_eq (t1 ▸ le_sup_left) (by
      rw [t2, zero_mul, zero_add]
      exact finrank_span_singleton fun e => o (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun e y)))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((t1.trans e.symm).le (Submodule.mem_sup_right (Submodule.subset_span ⟨k', hk, _, z, rfl⟩)))
    have e1 := congrFun hr (k' y)
    have e2 := congrFun hr y
    simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, fx _ Ψ.2] at e1 e2
    rw [← e1, ← e2, sub_self]
  simpa using congrArg (vl ⟨ψ, m.continuous⟩) ((mul_eq_zero.1 this).resolve_left f0)
end ProPGrothendieck.VirtuallySolubleAction
