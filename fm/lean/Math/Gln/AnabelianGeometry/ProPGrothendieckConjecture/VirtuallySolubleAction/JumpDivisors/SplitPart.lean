import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.ComponentsFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.DeepGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FibreGenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule MonoidHom Module
open scoped Classical
theorem jF_of_fv {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) : fibreFunctionsProperty p V := by
  rintro ψ _ c rfl a m
  refine ⟨fibreFunction_eq_zero_of_finiteOrderCharacters c f f m, fun b n h => by_contra fun o => ?_⟩
  push Not at o
  obtain ⟨χ, d, k⟩ := exists_common_point_ne_zero_on_fibre c f f (fun t : Bool => cond t a b) (by rintro (_ | _); exacts [n, m]) (by rintro (_ | _); exacts [o.2, o.1])
  exact mul_ne_zero (k true) (k false) (h χ d)
theorem vs_zs_le_sat_cocycles {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsDomain (Br p V)] (Ψ : ContinuousCharacterPoint p V) : vs (vl Ψ) (CocycleSectionsAlongFamily (uc p V)) ≤ sat ContinuousTwistedCocycles Ψ.1 := by
  have : CocycleSectionsAlongFamily (uc p V) ≤ sc ContinuousTwistedCocycles := fun s m => mem_sc_iff.2 ⟨m, Th_of_forall_continuous fun ψ _ c => mem_zs_uc_iff.1 m ⟨ψ, c⟩⟩
  rw [sat_eq_coboundaries_sup_vs]
  exact le_sup_of_le_right (vs_mono₂ _ this)
set_option maxHeartbeats 400000 in
theorem jumpDivisorsFiniteContainPolar_of_splittingSymmetries (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (cx : SplittingsReadOnFiniteRegularForms) (ft : FT) (p1 : P1) : JumpDivisorsFiniteContainPolar := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m pe ym tt M n pm hM hc U le op
  obtain ⟨-, -, -, pE, sw, -, yi⟩ := h
  obtain ⟨f, f', -, ne, ⟨ψ₁, g₁⟩, fi, z3, ⟨h, x, θ, u, jx⟩, pz, ly⟩ := layer_cocycles_eq_vs_and_exists_uv p Q g a b G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨f₀, -, -, ne₀, ⟨ψ₀, g₀⟩, -, -, -, pz₀, ly₀⟩ := layer_cocycles_eq_vs_and_exists_uv p Q g a b G₀ h1 h2 h3 h4 h5 U₀ h9.1
  have dp := exists_deep_group p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  replace pE := fun M m k => ((pE p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 M).2 m k).1
  replace sw := sw p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  replace yi := yi p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  replace p1 := p1 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  replace cx := cx p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op h x θ
  replace ft : ∀ S (Φ : Pt p (U × U)), IsPrimeDivisorOfDisc S ∨ S = Set.univ → IsGenericPointOf {Ψ | Ψ.comp (.inl _ _) ∈ S} Φ → HoldsForDeepGroups p κ.range U fun N => TensorHasNoCommonConstituent N (jl Φ) (jr Φ) (Y U (jr Φ)) := fun S Φ k l =>
    ev_mono₃ (ft p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op U ⟨op, le_rfl, Subgroup.commutator_le.2 fun _ a _ b => mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)⟩ Y m S Φ pe (hM U le op).1 k l)
      fun _ k => k _ _ (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl)
  generalize κ.range = G at *
  obtain ⟨_, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U f
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f'
  have fb := jF_of_fv f
  have n1 := holdsOffThinSet_ne_one₂ g₁.2.1 (ne _ ⟨_, .inr rfl, g₁⟩)
  have ra : ∀ {M : ∀ U : Subgroup Q, Fa p U} {n}, IsPersistentOfRank G U₀ M n → IsRationalStableFamily G (M U) := fun k => (k.1.2 U le op).1
  obtain ⟨n', pe'⟩ := pE Y m pe
  have rY := ra pe
  have rZ := ra pe'
  have tZ := pe'.2 U le op
  beta_reduce at rZ tZ
  have gZ : ∀ ψ, Gd ψ → finrank ℂ_[p] (pp (Y U) ψ) = n' * U.relIndex U₀ + 1 := by
    obtain ⟨r, k, l⟩ := (ly _ rZ.1).1
    exact fun ψ o => (l ψ o).trans ((g₁.2.2 _ k).symm.trans (g₁.2.2 _ tZ))
  obtain ⟨r, tY, gY⟩ := (ly _ rY.1).1
  have gs : HoldsForDeepGroups p G U fun N => IsCharacterFixingGroup p N ∧ SplittingRotationSymmetry p N := ev_mono₃ dp fun N ⟨k, ⟨K, l, e⟩, _⟩ => ⟨k, sw N (e ▸ fun _ ⟨t, o, w⟩ => ⟨t, l o, w⟩)⟩
  replace cx : HoldsForDeepGroups p G U fun N => jY N (Y U) x r := ev_mono₃ (ev_and₂ dp rY.2) fun N ⟨⟨k, ⟨K, l, e⟩, _⟩, s⟩ Φ c a1 a2 a3 a4 a5 => by
    subst e
    obtain ⟨n, σ, φ, b1, b2, b3, b4⟩ := cx K (Y U) jl jr Φ u l rY.1 s (fun _ => ⟨rfl, rfl⟩) c a1 a2 a3 (a4 ▸ tY) a5
    exact ⟨n, σ, φ, b2, b1, b3, fun Ψ d o A C a c l => splitting_coboundaries_iff_exists_witness.symm.trans (((b4 Ψ d).2 o A C _ a c l (k.z (continuous_jl_jr_mul d).2.2).2).trans (by simp only [jm_apply₂]))⟩
  have du : ∀ {M : ∀ U : Subgroup Q, Fa p U} {n}, IsPersistentOfRank G U₀ M n → Tm G (M U) → SplitsOffThinSet G (pp (M U)) TwistedCoboundaries (M U) TwistedCoboundaries := fun k t =>
    splitting_rotation f f' n1 gs (ev_mono₃ (ev_and₂ gs (ra k).2) fun _ o ψ c => ⟨(o.1.1.z c).1, o.2 ψ c, o.2 ψ c⟩) (Th_of_forall_continuous fun ψ c => (pz ψ c).1) (ly _ (ra k).1).2.2.2.1 (p1 _ _ k t)
  have low : ∀ {A C A' C' : Fa p U}, IsRationalStableFamily G A → IsRationalStableFamily G C → IsRationalStableFamily G A' → IsRationalStableFamily G C' → C ≤ Y U → C' ≤ Y U → HoldsOffThinSet (fun χ => Y U χ ≤ C χ ⊔ C' χ) → SplitsOffThinSet G A TwistedCoboundaries C TwistedCoboundaries → SplitsOffThinSet G A' TwistedCoboundaries C' TwistedCoboundaries → ∀ ψ, Gd ψ → A ψ ⊓ A' ψ ≤ LargestSplitPart G (Y U) ψ :=
    fun a c a' c' l l' t s s' ψ ⟨S, d, e⟩ => by
      obtain ⟨Φ, k1, k2, k3, k4, k5⟩ := exists_generic_point_over_generic_point f f' fb d e
      refine le_sSup (Set.mem_ofPred.2 (ev_mono₃ (ev_and₂ (ev_and₂ (ev_and₂ cx (ft S Φ d k1)) (ev_and₂ s s')) (ev_and₂ (ev_and₂ a.2 c.2) (ev_and₂ (ev_and₂ a'.2 c'.2) rY.2))) fun N ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ => ?_))
      obtain ⟨_, σ, φ, o, q⟩ := q1 Φ k1.2.1 (ne _ k3) (ne _ k4) (ne _ k5) (gY _ k4) q2
      obtain ⟨χ, w⟩ := not_forall.1 (mt (k2 φ q.1).2 o)
      exact q.lo f f' fb n1 e.2.1 (of_not_imp w) (not_of_not_imp w) a.1 c.1 a'.1 c'.1 (fun ψ c => ⟨⟨q4.1.1 ψ c, q4.1.2 ψ c⟩, ⟨q4.2.1.1 ψ c, q4.2.1.2 ψ c⟩, q4.2.2 ψ c⟩) l l' t q3.1 q3.2
  have dY := du pe (ym U le op).1
  have lo : ∀ ψ, Gd ψ → pp (Y U) ψ ≤ LargestSplitPart G (Y U) ψ := fun ψ o => (le_inf le_rfl le_rfl).trans (low rZ rY rZ rY le_rfl le_rfl (Th_of_forall_continuous fun _ _ => le_sup_left) dY dY ψ o)
  have ex : ∀ {R}, HoldsForDeepGroups p G U R → ∃ N, R N := fun ⟨O, d, c, k⟩ => ⟨_, k O le_rfl d le_rfl c⟩
  have up : HoldsOffThinSet fun ψ => Gd ψ → LargestSplitPart G (Y U) ψ ≤ pp (Y U) ψ := by
    obtain ⟨Φ, k1, -, k3, k4, k5⟩ := exists_generic_point_over_generic_point f f' fb (.inr rfl) g₁
    obtain ⟨N, ⟨⟨q1, q2⟩, q3, -, q4⟩, q5, q6, q7⟩ := ex (ev_and₂ (ev_and₂ (ev_and₂ cx (ft _ Φ (.inr rfl) k1)) dp) (ev_and₂ dY (ev_and₂ rY.2 rZ.2)))
    obtain ⟨_, σ, φ, o, q⟩ := q1 Φ k1.2.1 (ne _ k3) (ne _ k4) (ne _ k5) (gY _ k4) q2
    obtain ⟨y, w⟩ := exists_apply_sub_one_ne_zero_of_ne_one (ne _ k5)
    obtain ⟨I, c⟩ := q.c f f' rY.1 q6 y
    have o' := mul_ne_zero o w
    obtain ⟨T, k⟩ := commonKernel_ker (ψ := jl Φ) (χ := jr Φ) f f' fb jx c q3.1 (fun k a l b => let ⟨_, e, _, _, _, t⟩ := q3.2 k a; e ▸ t l b) (fun ψ c => (q3.z c).1) rZ.1 q7 (by rw [coprod_unique]; exact k1)
      (by rw [coprod_unique]; exact o') (sq_top_iff_sq_coboundaries.2 (k1.2.2 _ q5 _ _ rfl rfl))
    obtain ⟨χ, c1, c2, c3⟩ := exists_ch_coprod_slice_ne_zero f fb c.1 k1.2.1 o'
    have t := holdsOffThinSubset_mono (S := Set.univ) (R' := fun ψ => ∀ c, IsGreatest {A | jrS N (Y U) ψ A} (jK x T ⟨ψ, c⟩)) ⟨_, c2, ⟨_, trivial, (continuous_jl_jr_mul k1.2.1).1, c3⟩, fun _ _ _ => _root_.id⟩ fun ψ (_ : ψ ∈ Set.univ) _ o c => ((k ⟨ψ, c⟩).2 ⟨χ, c1.continuous, o⟩).1
    obtain ⟨A, a1, a2, a3⟩ := exists_sat_st_th_eq_jK f n1 z3 q3 T (holdsOffThinSubset_mono t fun _ _ _ o c => (o c).1.1)
    have mo : ∀ {M : Fa p U}, (∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ)) → HoldsForDeepGroups p G U fun N => ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ) := fun s => ev_mono₃ q4 fun _ l ψ c => ⟨(s ψ c).1, (s ψ c).2.1, fun k m => (s ψ c).2.2 k (l.1 m)⟩
    have s : SplitsOffThinSet G A TwistedCoboundaries (Y U) TwistedCoboundaries := ev_mono₃ q4 fun N' l => holdsOffThinSubset_mono (Th_and_of_isDomain (th_inl_inr_mul f f' a3).1 ⟨_, c.1, ⟨Φ, trivial, k1.2.1, o'⟩, fun _ _ _ => _root_.id⟩) (by
      rintro Ψ - d ⟨e, o⟩ _ _ rfl rfl
      rw [← coprod_unique Ψ] at o
      obtain ⟨S, w⟩ := splitting_top_iff_exists_witness.1 (((k ⟨_, (continuous_jl_jr_mul d).1⟩).2 ⟨_, (continuous_jl_jr_mul d).2.1, o⟩).2 _ (continuous_jl_jr_mul d).2.1 o)
      rw [e (continuous_jl_jr_mul d).1]
      exact splitting_coboundaries_iff_exists_witness.2 ⟨S, fun v a c b => ⟨(w v a c b).1, (w v a c b).2.1, (w v a c b).2.2.1, fun k m => (w v a c b).2.2.2 k (l.1 m)⟩⟩)
    have l := (ly A a1).2.1.ge.trans (annihilatorFamily_anti (yi _ _ rY ⟨(ly A a1).2.2.1, mo fun _ => q3.pp a2⟩ (tt U le op) (splitting_rotation f f' n1 gs (ev_mono₃ (ev_and₂ gs (ev_and₂ (mo a2) rY.2)) fun _ o ψ c => ⟨o.2.1 ψ c, o.2.2 ψ c, (o.1.1.z c).2⟩)
      (ly A a1).2.2.2.1 (Th_of_forall_continuous fun ψ c => (pz ψ c).2) s)))
    refine holdsOffThinSubset_mono (Th_and_of_isDomain t a3) fun ψ _ c ⟨e1, e2⟩ ⟨S, d, e⟩ => sSup_le fun B v => ?_
    obtain ⟨Φ, k1, k2, -⟩ := exists_generic_point_over_generic_point f f' fb d e
    obtain ⟨N', ⟨v1, v2⟩, v3, v4⟩ := ex (ev_and₂ (ev_and₂ cx (ft S Φ d k1)) (ev_and₂ q4 (Set.mem_ofPred.1 v)))
    obtain ⟨A', b1, b2⟩ := exists_st_ge_ti_sq f f' fb n1 v1 tY rY.1 (fun ψ c n => (z3 ⟨ψ, c⟩ n).trans_le (vs_zs_le_sat_cocycles ⟨ψ, c⟩))
      q3 v3.1 v3.2 q6 c (ne _ ⟨S, d, e⟩) k1.2.1 k2 v2 v4.1 v4.2
    exact b1.trans (((e1 c).2 b2).trans ((e2 c).ge.trans (l ψ)))
  replace hc : M = Y ∨ n' = 0 := hc.imp_right fun t => by
    have := g₀.2.2 _ (pe'.2 U₀ le_rfl h9.1)
    beta_reduce at this
    rw [g₀.2.2 _ (ly₀ _ (pe.1.2 U₀ le_rfl h9.1).1.1).2.2.2.1, g₀.2.2 _ (ti_preimage_jv f₀ t), ← (pz₀ _ g₀.2.1).1, finrank_coboundaries_eq_one₄ (ne₀ _ ⟨_, .inr rfl, g₀⟩)] at this
    simpa using this
  have tB : n' = 0 → HoldsOffThinSet fun ψ => pp (Y U) ψ ≤ TwistedCoboundaries ψ := fun o => holdsOffThinSubset_mono (Th_and_of_isDomain n1 tZ) fun ψ _ _ k => (eq_of_le_of_finrank_eq_succ (r := 0) (coboundaries_le_of_sat_eq rZ.1 ψ) (finrank_coboundaries_eq_one₄ k.1) (by simpa [o] using k.2)).ge
  have tI : HoldsOffThinSet fun ψ => pp (Y U) ψ ⊓ Y U ψ ≤ TwistedCoboundaries ψ := hc.elim (by rintro rfl; exact holdsOffThinSubset_mono (hM U le op).2 fun ψ _ _ k => (inf_comm _ _).trans_le k.le) fun o => holdsOffThinSubset_mono (tB o) fun _ _ _ => inf_le_left.trans
  refine ⟨(finite_divisors_genericPoint_not_of_holdsOffThinSet f (Th_and_of_isDomain (Th_and_of_isDomain up (ti_preimage_jv f up)) (Th_and_of_isDomain tI (ly _ rZ.1).2.2.2.1))).subset ?_, fun S ⟨d, t⟩ => ⟨d, ?_⟩⟩
  · rintro S ⟨d, ψ, ω, e, o, k⟩
    obtain rfl := eq_jv_of_mul_eq_one (mul_comm ψ ω ▸ o)
    have i : Gd ψ := ⟨S, .inl d, e⟩
    refine ⟨d, ψ, e, fun ⟨⟨a1, a2⟩, a3, a4⟩ => k ?_⟩
    rw [(a1 i).antisymm (lo _ i), (a2 (i.inverseCharacter₆ f)).antisymm (lo _ (i.inverseCharacter₆ f)), ← a4, (ly _ rY.1).2.1, gZ _ i, gZ _ (i.inverseCharacter₆ f)]
    exact ⟨a3.antisymm (le_inf (coboundaries_le_of_sat_eq rZ.1 ψ) (coboundaries_le_of_sat_eq rY.1 ψ)), holdsOffThinSubset_mono tZ fun _ _ _ k => ⟨k.symm, k.symm⟩⟩
  obtain ⟨ψ, e⟩ : ∃ ψ, IsGenericPointOf S ψ := by
    obtain ⟨q, u, rfl⟩ := ((boundedRingNoetherianFactorial_holds p U f).2.2.2.2.1 S).1 d
    obtain ⟨Ψ, e⟩ := (boundedRingNoetherianFactorial_holds p U f).2.2.1 _ ((Ideal.span_singleton_prime u.ne_zero).2 u)
    have : Ψ.1 ∈ Subtype.val '' {Ψ | vl Ψ q = 0} := ⟨Ψ, e.ge (Ideal.mem_span_singleton_self q), rfl⟩
    refine ⟨_, this, Ψ.2, fun R k => ?_⟩
    obtain ⟨a, ⟨Φ, ⟨Φ', m, o⟩, n⟩, k⟩ := Ti_iff_exists_nonvanishing_function.1 k
    obtain rfl := Subtype.ext o
    exact k Ψ this fun o => n (Ideal.mem_of_dvd (RingHom.ker (vl Φ')) (Ideal.mem_span_singleton.1 (e.le o)) m)
  have i : Gd ψ := ⟨S, .inl d, e⟩
  obtain ⟨_, pm'⟩ := pE M n pm
  have rM := ra pm
  have rM' := ra pm'
  beta_reduce at rM'
  refine ⟨ψ, inverseCharacterByInversion ψ, e, mul_comm _ ψ ▸ jv_mul_self ψ, fun ⟨k1, k2⟩ => e.2.2 _ t (le_antisymm ?_ (le_inf (coboundaries_le_of_sat_eq rM.1 ψ) (coboundaries_le_of_sat_eq rM'.1 ψ)))⟩
  replace k2 := g₁.2.2 _ k2
  rw [g₁.2.2 _ tZ] at k2
  rw [← eq_of_le_of_finrank_eq_succ (lo _ i) (gZ _ i) k2.1, ← eq_of_le_of_finrank_eq_succ (lo _ (i.inverseCharacter₆ f)) (gZ _ (i.inverseCharacter₆ f)) k2.2] at k1
  obtain rfl | o := hc
  · exact (le_inf inf_le_right (inf_le_left.trans ((congrFun (ly _ rY.1).2.1 ψ).ge.trans ((ly _ rZ.1).2.2.2.2.1 ψ e.2.1)))).trans k1.le
  have t1 := (ly _ rY.1).2.2.2.2.2.1 (tB o)
  have t2 := (hM U le op).2
  have t3 := (ly _ rM.1).2.2.2.2.2.2 (holdsOffThinSubset_mono t2 fun _ _ _ k => k.le)
  have l : ∀ {A : Fa p U}, IsRationalStableFamily G A → A ≤ Y U := fun a => a.1.ge.trans ((sat_le_sat_of_th_le (holdsOffThinSubset_mono t1 fun ψ _ c => (le_cocycles_of_saturated a.1 c).trans)).trans rY.1.le)
  have tm := ev_mono₃ (ev_and₂ (ym U le op).2 (ev_and₂ rM.2 rM'.2)) (R' := fun N => HoldsOffThinSet fun ψ => yk N ψ (M U ψ) = M U ψ ∧ yk N ψ (pp (M U) ψ) = pp (M U) ψ) fun N k => holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain k.1 t1) (Th_and_of_isDomain t2 t3)) fun ψ _ c ⟨⟨a1, a2⟩, a3, a4⟩ =>
    ⟨yk_eq_self_of_complement (k.2.1 ψ c) (k.2.2 ψ c) ((inf_comm _ _).trans_le a3.le) a4 (a2.trans a1.ge), yk_eq_self_of_complement (k.2.2 ψ c) (k.2.1 ψ c) a3.le (a4.trans_eq (sup_comm _ _)) (a2.trans a1.ge)⟩
  have d2 := du pm' (ev_mono₃ tm fun _ k => holdsOffThinSubset_mono k fun _ _ _ => And.right)
  beta_reduce at d2
  rw [(ly _ rM.1).2.1] at d2
  exact (low rM rM' rM' rM (l rM') (l rM) (holdsOffThinSubset_mono t3 fun ψ _ c k => ((le_cocycles_of_saturated rY.1 c).trans k).trans_eq (sup_comm _ _)) d2 (du pm (ev_mono₃ tm fun _ k => holdsOffThinSubset_mono k fun _ _ _ => And.left)) ψ i).trans
    (eq_of_le_of_finrank_eq_succ (r := 0) ((coboundaries_le_of_sat_eq rZ.1 ψ).trans (lo _ i)) (finrank_coboundaries_eq_one₄ (ne _ i)) (by simpa [o] using k2.1)).ge
end ProPGrothendieck.VirtuallySolubleAction
