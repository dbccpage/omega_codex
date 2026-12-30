import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.IwahoriFixedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem uEig_ixE_eq_sum_elim (z : Fin n → ℂˣ) (a) : uEig z (ixE n a) = Sum.elim (symplecticEigenvalues z) (fun _ => 1) a := by simp [uEig]
theorem mid_eq_indexEquiv_inr : mid n = ixE n (.inr ()) := rfl
theorem unitaryEigenvalues_symmetric (z : Fin n → ℂˣ) : Sym (uEig z) := ⟨fun a => by
  obtain ⟨a, rfl⟩ := (ixE n).surjective a
  rw [← indexEquiv_swap_eq_rev₂, uEig_ixE_eq_sum_elim, uEig_ixE_eq_sum_elim]; rcases a with (a | a) | a <;> simp [UnitaryLift.sw, symplecticEigenvalues], by rw [mid_eq_indexEquiv_inr, uEig_ixE_eq_sum_elim]; rfl⟩
theorem Sym.ex {α : FlagIndex n → ℂ} (h : Sym α) : ∃ z, uEig z = α := ⟨fun i => Units.mk0 _ (h.ne (ixE n (.inl (.inl i)))),
  funext fun a => by
    obtain ⟨a, rfl⟩ := (ixE n).surjective a
    rw [uEig_ixE_eq_sum_elim]
    rcases a with (a | a) | a
    · rfl
    · have := h.1 (ixE n (.inl (.inl a)))
      rw [← indexEquiv_swap_eq_rev₂] at this
      simpa [symplecticEigenvalues, UnitaryLift.sw] using (eq_inv_of_mul_eq_one_right this).symm
    · exact h.2.symm⟩
theorem forall_Sg_self_iff_isDiag {t : LocalOddUnitary n v} : (∀ a, Wh.Sg t a a) ↔ (mat t).IsDiag :=
  ⟨fun S i j e => (flagMatrix_apply_index t i j).symm.trans (S _ _ ((ixE n).injective.ne e.symm)),
    fun d a b e => d ((ixE n).symm.injective.ne (Ne.symm e))⟩
theorem torusElement_diagonal_support (μ : LocalCocharacter n v) : ∀ a, Wh.Sg (mG (tA μ) : LocalOddUnitary n v) a a := forall_Sg_self_iff_isDiag.2 (by
  rintro ((i | i) | i) ((j | j) | j) e <;> simp_all [mat_oddLevi, cocharacterTorusElement_eq_diagonal, dg, diagonal_apply, eq_comm])
theorem nv_mG_tA (μ : LocalCocharacter n v) (h : ¬ Split v) (i) : nv (mG (tA μ) : LocalOddUnitary n v) (ixE n (.inl (.inl i))) = μ (chosenPlaceAbove₂ v) i := nu_eq (by
  rw [flagMatrix_apply_index, semilocalCompletion_norm_eq_of_not_split h (chosenPlaceAbove₂ v)]
  simpa [mat_oddLevi, cocharacterTorusElement_eq_diagonal, dg, semilocalEval_cocharacterUnit, residueCardAbove] using norm_unif_zpow (chosenPlaceAbove₂ v).1 (μ (chosenPlaceAbove₂ v) i))
theorem lt_mid {a : FlagIndex n} (l : a < mid n) : ∃ i, a = ixE n (.inl (.inl i)) := ⟨⟨a, l⟩, rfl⟩
theorem borelCharacter_torusElement (h : ¬ Split v) (z : Fin n → ℂˣ) (μ : LocalCocharacter n v) :
    cw v (uEig z) (nv (mG (tA μ) : LocalOddUnitary n v)) = (∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * (δG μ : ℂ) := by
  have a : ∀ i : Fin n, ¬ ixE n (.inl (.inr i)) < mid n := fun i => by simp [ixE, mid, Fin.lt_def]; omega
  have b : ∀ i : Unit, ¬ ixE n (.inr i) < mid n := fun i => by simp [ixE, mid]
  rw [cw, ← (ixE n).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, δG, prod_placesOver_of_not_split h (chosenPlaceAbove₂ v)]
  simp only [a, b, if_false, Finset.prod_const_one, mul_one]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (by simp [ixE, mid, Fin.lt_def]), nv_mG_tA μ h, be, uEig_ixE_eq_sum_elim, mul_zpow, ← _root_.zpow_mul]
  simp [ixE, symplecticEigenvalues, residueCardAbove]
theorem torus_mul_mul_unipotent_mem_borel_and_character (h : ¬ Split v) (z : Fin n → ℂˣ) {u} (hu : u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (μ : LocalCocharacter n v) {k} (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v)
    (d : (mat k).IsDiag) : mG (tA μ) * k * u ∈ UpperTriangularSubgroup₂ n v ∧
      cw v (uEig z) (nv (mG (tA μ) * k * u)) = (∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * (δG μ : ℂ) := by
  have a := mem_BG_of_Sg_diagonal (torusElement_diagonal_support μ); have b := mem_BG_of_Sg_diagonal (forall_Sg_self_iff_isDiag.2 d)
  exact ⟨mul_mem (mul_mem a b) (N_le_B hu), by
    rw [borelValuation_mul h (mul_mem a b) (N_le_B hu), borelValuation_mul h a b, nv_eq_zero_of_mem_NG hu, nv_eq_zero_of_mem_KG h b hk, add_zero, add_zero, borelCharacter_torusElement h]⟩
theorem span_unramifiedPrincipalSeries_eq (h : ¬ Split v) (z : Fin n → ℂˣ) : Submodule.span ℂ (unramifiedPrincipalSeriesInert v z) = PSa v (uEig z) := by
  rw [← Submodule.span_eq (PSa v (uEig z))]; congr 1; ext f
  refine and_congr_right fun _ => ⟨fun H b hb g => ?_, fun H u hu μ k hk d g => by
    rw [H _ (torus_mul_mul_unipotent_mem_borel_and_character h z hu μ hk d).1, (torus_mul_mul_unipotent_mem_borel_and_character h z hu μ hk d).2]⟩
  obtain ⟨u, hu, t, S, rfl⟩ := B_dec hb
  let μ : LocalCocharacter n v := fun _ i => nv t (ixE n (.inl (.inl i)))
  have a := mem_BG_of_Sg_diagonal (torusElement_diagonal_support μ)
  have S' : ∀ x, Wh.Sg ((mG (tA μ))⁻¹ * t) x x := fun x => (torusElement_diagonal_support μ x).inv.mul (S x)
  have i := borelValuation_mul h a (mem_BG_of_Sg_diagonal S')
  rw [mul_inv_cancel_left] at i
  have z1 : ∀ x < mid n, nv ((mG (tA μ))⁻¹ * t) x = 0 := fun x l => by
    obtain ⟨j, rfl⟩ := lt_mid l
    have := congrFun i (ixE n (.inl (.inl j)))
    rw [Pi.add_apply, nv_mG_tA μ h] at this; exact left_eq_add.1 this
  have z2 : ∀ x, nv ((mG (tA μ))⁻¹ * t) x = 0 := fun x => by
    have := nv_rev_eq_neg h (mem_BG_of_Sg_diagonal S') x
    rcases lt_trichotomy x (mid n) with l | rfl | l
    · exact z1 x l
    · rw [rev_mid] at this; omega
    · have := z1 x.rev (by rwa [Fin.rev_lt_iff, rev_mid]); omega
  have K : (mG (tA μ))⁻¹ * t ∈ UnitaryLift.OddUnitaryIntegralPoints n v := mem_K.2 fun x y => by
    by_cases e : y = x
    · rw [e, nu_spec h (B_ne (mem_BG_of_Sg_diagonal S') x), show nu _ = 0 from z2 x]; simp
    · rw [S' x y e]; simp
  have e1 := H u hu 0 1 (one_mem _) (forall_Sg_self_iff_isDiag.1 fun a b e => by rw [M_one, one_apply_ne e.symm]) (t * g)
  have e2 := H 1 (one_mem _) μ _ K (forall_Sg_self_iff_isDiag.1 S') g
  have e3 := (torus_mul_mul_unipotent_mem_borel_and_character h z (one_mem _) μ K (forall_Sg_self_iff_isDiag.1 S')).2
  rw [mul_one, mul_inv_cancel_left] at e2 e3
  rw [borelValuation_mul h (N_le_B hu) (mem_BG_of_Sg_diagonal S), nv_eq_zero_of_mem_NG hu, zero_add, e3, ← e2, mul_assoc]
  have : (mG 1 : LocalOddUnitary n v) = 1 := by rw [mG, map_one, map_one]
  simpa [δG, this] using e1
theorem MI_eq_MA_uEig (h : ¬ Split v) (z : Fin n → ℂˣ) : UnramifiedSeriesIwahoriFixed v z = PrincipalSeriesIwahoriFixed (UnitaryIwahoriSubgroup₂ n v) (uEig z) := by
  ext f
  rw [UnramifiedSeriesIwahoriFixed, span_unramifiedPrincipalSeries_eq h]
  exact and_congr_right fun _ => ⟨fun H i hi g => congrFun (H ⟨i, hi⟩) g, fun H i => funext (H i.1 i.2)⟩
def outS {J : Subgroup (LocalOddUnitary n v)} {s : Set (LocalOddUnitary n v ⧸ J)} (h : s.Finite) : Finset (LocalOddUnitary n v) :=
  h.toFinset.map (⟨fun c : LocalOddUnitary n v ⧸ J => c.out, Quotient.out_injective⟩ : (LocalOddUnitary n v ⧸ J) ↪ LocalOddUnitary n v)
theorem hk_eq (σ : AutomorphicComparison.Rp (LocalOddUnitary n v)) {J : Subgroup (LocalOddUnitary n v)} {t} (h : (UnitaryTraceComparison.dc J t).Finite) (y) :
    hk σ J t y = ∑ c ∈ outS h, σ.π c y := by rw [hk, finsum_mem_eq_finite_toFinset_sum _ h, outS, Finset.sum_map]; rfl
theorem continuousAt_torusCharacter (t : UnitaryBaseChange.LocalInvolutionMatrixUnits n v) (β : ℂ → FlagIndex n → ℂ) (c : ∀ a, ContinuousAt (fun u => β u a) 1) (s : Sym (β 1)) :
    ContinuousAt (fun u => chT (β u) t) 1 := tendsto_finset_prod _ fun a _ =>
  (((c a).mul continuousAt_const).zpow₀ _ (.inl (mul_ne_zero (s.ne a) (zpow_ne_zero _ qC)))).tendsto
theorem exK {I : Subgroup (LocalOddUnitary n v)} (hI : IsIwahoriSubgroup₂ I) : ∃ SK : Finset (LocalOddUnitary n v), (∀ c ∈ SK, c ∈ UnitaryLift.OddUnitaryIntegralPoints n v) ∧
    (∀ f : Fn n v, (∀ i ∈ I, ∀ g, f (g * i) = f g) → ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, ∀ g, op SK f (g * k) = op SK f g) ∧
    ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, ∃ c ∈ SK, ∃ i ∈ I, c = k * i := by
  have := QuotientGroup.discreteTopology (I_open hI)
  have fin : ((QuotientGroup.mk : _ → LocalOddUnitary n v ⧸ I) '' UnitaryLift.OddUnitaryIntegralPoints n v).Finite :=
    isCompact_iff_finite.1 (isCompact_oddIntegralSubgroup.image QuotientGroup.continuous_mk)
  refine ⟨outS fin, fun c hc => ?_, fun f hf k hk g => ?_, fun k hk => ?_⟩
  · obtain ⟨_, x, rfl⟩ := Finset.mem_map.1 hc
    obtain ⟨k, hk, rfl⟩ := fin.mem_toFinset.1 x
    obtain ⟨i, e⟩ := QuotientGroup.mk_out_eq_mul I k
    show Quotient.out _ ∈ _
    rw [e]; exact mul_mem hk ((hI _).1 i.2).1
  · simp only [op_apply, outS, Finset.sum_map]
    refine Finset.sum_equiv (MulAction.toPerm k) (fun c => ?_) fun c _ => ?_
    · simp only [Set.Finite.mem_toFinset]
      refine ⟨?_, fun ⟨x, a, b⟩ => ⟨k⁻¹ * x, mul_mem (inv_mem hk) a, ?_⟩⟩
      · rintro ⟨x, a, rfl⟩; exact ⟨k * x, mul_mem hk a, rfl⟩
      · rw [← inv_smul_smul k c]; exact congrArg (k⁻¹ • ·) b
    · obtain ⟨i, e⟩ := QuotientGroup.mk_out_eq_mul I (k * c.out)
      have : ((k * c.out : LocalOddUnitary n v) : LocalOddUnitary n v ⧸ I) = k • c := by rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
      rw [this] at e
      show f (g * k * c.out) = f (g * (k • c).out)
      rw [e, ← mul_assoc, hf _ i.2, mul_assoc]
  · obtain ⟨i, e⟩ := QuotientGroup.mk_out_eq_mul I k
    exact ⟨_, Finset.mem_map.2 ⟨_, fin.mem_toFinset.2 ⟨k, hk, rfl⟩, rfl⟩, i, i.2, e⟩
theorem setup (ev : IwahoriOperatorEigenvalues) (br : IwahoriSemigroupProperties) (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (hU : Unr E)
    (h : ¬ Split v) (hn : 1 ≤ n) : IsIwahoriSubgroup₂ (UnitaryIwahoriSubgroup₂ n v) ∧ (∃ ψ : Psi v, IsUnramifiedAdditiveDatum ψ) ∧ Nonempty (IwahoriHeckeData (UnitaryIwahoriSubgroup₂ n v)) ∧
    ∀ t ∈ ΛI n v, ∃ S, ActsByScalarOnEigenfunctionals (UnitaryIwahoriSubgroup₂ n v) (op S) (fun β => chT β t) ∧ ∀ f, hk (RR n v) (UnitaryIwahoriSubgroup₂ n v) (nG t) f = op S f := by
  obtain ⟨e1, e2⟩ := ev E n v hU h hn
  obtain ⟨-, t0, b1, b2⟩ := br E n v hU h hn
  obtain ⟨ψ, -⟩ := tPsi E
  have k : ∀ t ∈ ΛI n v, ∃ S, ActsByScalarOnEigenfunctionals (UnitaryIwahoriSubgroup₂ n v) (op S) (fun β => chT β t) ∧
      ∀ f, hk (RR n v) (UnitaryIwahoriSubgroup₂ n v) (nG t) f = op S f := fun t ht => by
    obtain ⟨a, b⟩ := e2 t ht
    have c : ∀ f : Fn n v, hk (RR n v) (UnitaryIwahoriSubgroup₂ n v) (nG t) f = op (outS a) f := fun f =>
      (hk_eq (RR n v) a f).trans (LinearMap.sum_apply _ (fun c => AutomorphicComparison.rtR _ ℂ c) f).symm
    refine ⟨outS a, ⟨fun α x f hf => ⟨⟨op_mem _ (principalSeries_rightInvariant₂ α) hf.1, fun i hi g => ?_⟩, fun β y L e => ?_⟩,
      fun W w f => op_mem _ w⟩, c⟩
    · exact congrFun (((c f) ▸ (b (RR n v) f fun i => funext (hf.2 i.1 i.2)).1) ⟨i, hi⟩) g
    · obtain ⟨z, rfl⟩ := y.ex
      have := (b (AutomorphicComparison.invariantSubrepresentation _ (principalSeries_rightInvariant₂ α)) ⟨f, hf.1⟩ fun i => Subtype.ext (funext (hf.2 i.1 i.2))).2 z
        (L ∘ₗ (PSa v α).subtype) fun u hu μ k hk d y =>
          (e y.1 y.2 _ (torus_mul_mul_unipotent_mem_borel_and_character h z hu μ hk d).1).trans (by rw [(torus_mul_mul_unipotent_mem_borel_and_character h z hu μ hk d).2]; rfl)
      refine Eq.trans ?_ ((congrArg (L ∘ₗ (PSa v α).subtype) (hk_eq (AutomorphicComparison.invariantSubrepresentation _ (principalSeries_rightInvariant₂ α)) a ⟨f, hf.1⟩)).symm.trans this)
      rw [op, LinearMap.sum_apply, map_sum]
      exact (map_sum (L ∘ₗ (PSa v α).subtype) (fun c => πP v α c ⟨f, hf.1⟩) _).symm
  choose t c1 c c2 c3 using b2
  choose! S s1 s2 using k
  refine ⟨fun g => (e1 g).trans (and_congr_right fun _ => ⟨fun H a b l => H _ _ (by simpa using l),
    fun H a b l => flagMatrix_apply_index g a b ▸ H _ _ l⟩), ⟨_, tOK E ψ hU v⟩, ⟨⟨S t0, fun i => S (t i), fun β => chT β t0, c, c2,
    fun β s => Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (mul_ne_zero (s.ne a) (zpow_ne_zero _ qC)),
    continuousAt_torusCharacter t0, s1 t0 b1, fun i => ⟨fun α x f hf => ⟨((s1 _ (c1 i)).1 α x f hf).1, fun β y L e => ?_⟩, (s1 _ (c1 i)).2⟩⟩⟩,
    fun t ht => ⟨S t, s1 t ht, s2 t ht⟩⟩
  rw [((s1 _ (c1 i)).1 α x f hf).2 β y L e]; simp only [c3 i β y.ne]
theorem c1 (ev : IwahoriOperatorEigenvalues) (br : IwahoriSemigroupProperties) : C1 := fun E _ _ n v hU h hn z => by
  obtain ⟨hI, ⟨ψ, o⟩, ⟨H⟩, k⟩ := setup ev br E n v hU h hn
  refine ⟨MI_eq_MA_uEig h z ▸ FiniteDimensional.of_injective _ (ev_inj hI h _), fun t ht U e => ?_⟩
  obtain ⟨S, a, b⟩ := k t ht
  have : ∀ M : Submodule ℂ (Fn n v), M = PrincipalSeriesIwahoriFixed (UnitaryIwahoriSubgroup₂ n v) (uEig z) → ∀ U : Module.End ℂ M, (∀ f, (U f).1 = op S f.1) →
      LinearMap.trace ℂ _ U = ∑ w : UnitaryWeylGroup n, chT (uEig z ∘ w.1) t := by
    rintro _ rfl
    exact trace_all hI h o H a (continuousAt_torusCharacter t) (unitaryEigenvalues_symmetric z)
  exact this _ (MI_eq_MA_uEig h z) U fun f => (e f).trans (b _)
theorem c2 (ev : IwahoriOperatorEigenvalues) (br : IwahoriSemigroupProperties) : C2 := fun E _ _ n v hU h hn z N A _ hA f f1 f2 f3 => by
  obtain ⟨hI, ⟨ψ, o⟩, ⟨H⟩, -⟩ := setup ev br E n v hU h hn
  obtain ⟨SK, K1, K2, K3⟩ := exK hI
  rw [MI_eq_MA_uEig h] at f2
  exact ⟨_, op_mem SK hA ((Sc_AA_prod H (uEig z)).2 A hA f f1), sph hI h o H K1 K2 (unitaryEigenvalues_symmetric z) N K3 f2 f3,
    fun k hk => funext (K2 _ ((Sc_AA_prod H (uEig z)).1 _ (unitaryEigenvalues_symmetric z) f f2).1.2 k hk)⟩
end UnitaryBaseChange.SphericalIntertwinerFunctionals
