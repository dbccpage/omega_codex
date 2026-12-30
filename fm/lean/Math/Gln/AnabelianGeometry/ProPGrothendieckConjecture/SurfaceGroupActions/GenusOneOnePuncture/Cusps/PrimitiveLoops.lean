import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Cusps.CuspLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.Commutation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.LocallyPolynomialDerivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {M : OnePunctureMarking X} {V : Subgroup X.Q}
theorem exists_locallyConstant_loop_conj_ne_zero (h : M.O1 V) (g : X.Q) : ∃ l : X.Q → ZMod p, IsLocallyConstant l ∧ (∀ v ∈ V, ∀ w, l (v * w) = l v + l w) ∧ l (g * M.x * g⁻¹) ≠ 0 := by
  obtain ⟨n, i, o, k, h⟩ := h
  have := V.quotient_finite_of_isOpen o
  have P : IsPGroup p (X.Q ⧸ V) := .of_card (n := 1) (by rw [pow_one]; exact i)
  obtain ⟨t, ⟨a, b⟩, -⟩ := X.fr (RegularWreathProduct (Multiplicative (ZMod p)) (X.Q ⧸ V)) (.of_card (n := p + 1) (by
    rw [RegularWreathProduct.card, ← V.index_eq_card, i, pow_succ]; simp)) fun j => ⟨if j = M.e (.inr k) then Pi.mulSingle 1 (.ofAdd 1) else 1, X.z j⟩
  replace b : ∀ j, t (X.z j) = _ := congrFun b
  have e : RegularWreathProduct.rightHom.comp t = QuotientGroup.mk' V := (X.fr _ P _).unique ⟨a.comp (·.right), funext fun j => by simp [b]⟩ ⟨isLocallyConstant_quotient_mk_of_isOpen₅ o, rfl⟩
  have u : (M.z (.inl k) : X.Q ⧸ V) ≠ 1 := fun u => (Fact.out : p.Prime).one_lt.ne' (i ▸ Subgroup.index_eq_one.2 (top_le_iff.1 fun y _ =>
    mem_closed_subgroup_of_frame_generators V (V.isClosed_of_isOpen o) (fun j => by
      obtain ⟨j, rfl⟩ := M.e.surjective j
      exact if c : j = .inl k then c ▸ (QuotientGroup.eq_one_iff _).1 u else h j c) y))
  have w (j) (c : j ≠ .inl k) : (X.z (M.e j) : X.Q ⧸ V) = 1 := (QuotientGroup.eq_one_iff _).2 (h j c)
  refine ⟨fun y => ((t (g⁻¹ * y * g)).left 1).toAdd, (a.comp_continuous (by fun_prop)).comp fun s => (s.left 1).toAdd, fun v m y => ?_, ?_⟩ <;> beta_reduce
  · have : (t (g⁻¹ * v * g)).right = 1 := (DFunLike.congr_fun e _).trans ((QuotientGroup.eq_one_iff _).2 (by simpa using n.conj_mem v m g⁻¹))
    rw [show g⁻¹ * (v * y) * g = g⁻¹ * v * g * (g⁻¹ * y * g) by group, map_mul, RegularWreathProduct.mul_left, this]; simp
  · rw [show g⁻¹ * (g * M.x * g⁻¹) * g = M.x by group, OnePunctureMarking.x, M.lop.1, ProSigmaSurfaceGroups.map_surfaceRel, rel, List.ofFn_eq_map, List.prod_map_eq_pow_single k _ fun j c _ => by
      simp only [Function.comp, b, w (.inr j) (by simp), if_neg (show M.e (.inr j) ≠ M.e (.inr k) by simpa using c)]
      exact show _ * 1 * _ * 1⁻¹ = _ by simp]
    simp [b, w, Pi.mulSingle_apply, show ¬ (X.z (M.e (.inl k)) : X.Q ⧸ V) = 1 from u]
theorem le_I1 : I0 → I1 := by
  have an := unipotent_an_holds
  intro i0 p _ X M H s Θ Θ' pt rg pt' uu T0 V N θ o0 o1 cv oN t le nm ⟨g, v, e, tv⟩ f ⟨h, i⟩ ne z ev
  have nt := pt.2.2.2.1
  have ⟨nV, _, oV, _⟩ := o1
  obtain ⟨T, oT, hT, -⟩ := unipotent_op_holds p X 1 Θ nt
  have pf : IsKilledByIteratedDifferences N 2 f := ⟨h.1, iteratedDifference_two_eq_zero_of_hom h⟩
  replace ev : T f = z • f := by
    obtain ⟨d, ρ, φ, t, -, h, -⟩ := ((an p X).2 N 2 oN).2.2
    obtain ⟨x, rfl⟩ := h f pf
    rw [← ev, o0 _ ρ φ t, oT _ ρ φ t]
  have kl (G : X.F) (a : ∀ n ∈ N, ∀ x, G (n * x) = G x) : T G = 0 :=
    have c := isLocallyConstant_of_left_invariant_open oN N.one_mem a
    have : IsKilledByIteratedDifferences N 1 G := ⟨c.continuous, fun l u m => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
      exact funext fun y => sub_eq_zero.2 (a x (m x (by simp)) y)⟩
    (hT N 1 G G oN this this).2.2 c
  have kt (ψ : ℂ_[p] → ℂ_[p]) : T (ex V (ψ ∘ θ)) = 0 := kl _ fun n m x => by
    lift n to V using le m
    by_cases a : x ∈ V
    · lift x to V using a
      simp only [← V.coe_mul, extendByZero_apply_coe₃, Function.comp, map_mul, t n m, one_mul]
    · simp [ex, a, V.mul_mem_cancel_left n.2]
  have cut (S : Subgroup X.Q) (a : N ≤ S) (f) (pl : IsKilledByIteratedDifferences N 2 f) : T (subgroupCharFunction S * f) = subgroupCharFunction S * T f := by
    obtain ⟨-, c, b⟩ := hT N 2 (subgroupCharFunction S) f oN (unipotent_mono (degreeBelow_subgroupCharFunction₂ (Subgroup.isOpen_mono a oN) 1) a le_rfl) pl
    rw [c, b (isLocallyConstant_subgroupCharFunction₂ (Subgroup.isOpen_mono a oN)), zero_mul, zero_add]
  have ad {f} (a : f ∈ zeroExtendedCocycles θ) (n) (m : n ∈ N) (x) : f (n * x) = (if x ∈ V then f n else 0) + f x := by
    split_ifs with b
    · simpa [t ⟨n, le m⟩ m] using a.2.2 ⟨n, le m⟩ x b
    · rw [a.2.1 x b, a.2.1 _ (by rwa [V.mul_mem_cancel_left (le m)]), add_zero]
  have pl {f} (a : f ∈ zeroExtendedCocycles θ) : IsKilledByIteratedDifferences N 2 f := ⟨a.1, fun l u m => by
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 u
    funext q
    simp [IteratedDifference₂, ad a y (m y (by simp)), V.mul_mem_cancel_left (le (m x (by simp)))]⟩
  have st (f) (a : f ∈ zeroExtendedCocycles θ) : T f ∈ zeroExtendedCocycles θ := ⟨(hT N 2 f f oN (pl a) (pl a)).1.1, fun x n => by
      rw [show f = subgroupCharFunction V * f from funext fun y => if k : y ∈ V then by simp [subgroupCharFunction, k] else by simp [a.2.1 y k], cut V le f (pl a)]; simp [subgroupCharFunction, n], fun x y m => by
    rw [(unipotent_cm_holds p X 1 Θ T N 2 f nt oT oN (pl a)).2, show (fun q => f (q * y)) = f + f y • ex V (id ∘ θ) from funext fun q => if k : q ∈ V then
      by simpa [ex, k, mul_comm] using a.2.2 ⟨q, k⟩ y m else by simp [ex, k, a.2.1, V.mul_mem_cancel_right m],
      show (fun q => f (x * q)) = θ x • f + f x • ex V ((fun _ => 1) ∘ θ) from funext fun q => if k : q ∈ V then by simp [ex, k, a.2.2 x q k, add_comm] else by simp [ex, k, a.2.1, V.mul_mem_cancel_left x.2]]
    simp only [map_add, map_smul, kt, smul_zero, add_zero]; rfl⟩
  obtain ⟨d, y, uc⟩ := universalCharacter_of_RP unipotent_rp_holds p X V oV
  obtain ⟨ch, c, u, e0⟩ := uc θ (isLocallyConstant_of_left_invariant_open (G := V) (oN.preimage continuous_subtype_val) N.one_mem fun n m x => by rw [map_mul, t n m, one_mul])
  obtain ⟨b, sp⟩ := zeroExtendedCocycles_eq_span u e0
  rcases locallyPolynomialDerivation_of_AN_OP_CM_ZS an unipotent_op_holds unipotent_cm_holds (weightCommutation_of_AN_LI_DC_OP an unipotent_li_holds unipotent_dc_holds unipotent_op_holds) p X Θ T _ V y ch c M.cen nt rg oT u (cv _ y ch c u) (i0 p X M H s Θ Θ' pt rg pt' uu T V oT oV
    (loop_normalClosure_le M V (V.isClosed_of_isOpen oV) (by simpa [e, mul_assoc] using nV.conj_mem _ v.2 g⁻¹))) _ sp with zi | zi
  · obtain ⟨F, a, k, k0, r⟩ := exists_zeroExtendedCocycle_eq_mul_on oN t le nm h i
    obtain rfl | z0 := eq_or_ne z 0
    · exact ⟨0, by simp⟩
    have w (n) (m : n ∈ N) : T F n = z * (k * f n) := by
      have := congrFun (cut N le_rfl F (pl a)) n
      rw [show subgroupCharFunction N * F = k • f from funext fun q => if j : q ∈ N then by simp [subgroupCharFunction, j, r] else by simp [subgroupCharFunction, j, h.2.1], map_smul, ev] at this
      simpa [subgroupCharFunction, m, mul_left_comm] using this.symm
    refine zi _ (st F a) (fun j => ne (hom_eq_zero_of_eq_zero_on_open oN h fun n m => by simpa [j, z0, k0] using w n m)) z ?_
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    exact kl _ fun n m x => by rw [ad (sub_mem (st F a) ((zeroExtendedCocycles θ).smul_mem z a)) n m]; simp [w n m, r n m]
  · obtain ⟨l, l1, l2, l3⟩ := exists_locallyConstant_loop_conj_ne_zero o1 g
    obtain ⟨m, hm⟩ := X.pro N oN nm
    obtain ⟨F, a, r⟩ := exists_zeroExtendedCocycle_ne_zero oV u.2.1 b (fun q => SurfaceActionWeightCriterion.norm_sub_one_lt_one_of_pow_prime_pow (m := m) (by rw [← map_pow, ← hm]; exact t _ (N.pow_index_mem q.1))) l1 l2 (e ▸ l3)
    have : FiniteDimensional ℂ_[p] (zeroExtendedCocycles θ) := sp ▸ FiniteDimensional.span_of_finite _ (Set.finite_range _)
    obtain ⟨G, j⟩ := LinearMap.surjective_of_injective (f := T.restrict st + 1) ((injective_iff_map_eq_zero _).2 fun G j => by
      replace j : T G + G = 0 := congrArg Subtype.val j
      obtain ⟨q, w⟩ := zi G G.2 (-1) 1 (by simpa using j)
      rw [show T G = 0 by rw [w, map_smul, show (ch · 0 - 1) = (· - 1) ∘ θ from funext fun x => by simp [e0], kt, smul_zero], zero_add] at j
      exact Subtype.ext j) ⟨F, a⟩
    obtain rfl : T G + G = F := congrArg Subtype.val j
    let K := θ.ker.map V.subtype
    have k : N ≤ K := fun n w => ⟨⟨n, le w⟩, t _ w, rfl⟩
    have w : g * M.x * g⁻¹ ∈ K := ⟨v, tv, e⟩
    have := apply_cusp_line_eq_neg_weight_mul_of_hom M an nt oT (Subgroup.isOpen_mono k oN) (f := subgroupCharFunction K * G) ⟨(isLocallyConstant_subgroupCharFunction₂ (Subgroup.isOpen_mono k oN)).continuous.mul G.2.1, fun x n => by simp [subgroupCharFunction, n], fun x n q o => by
      simp only [subgroupCharFunction, Pi.mul_apply, n, o, K.mul_mem n o, if_true, one_mul]
      obtain ⟨x, n, rfl⟩ := n
      simpa [show θ x = 1 from n] using G.2.2.2 x q (V.map_subtype_le _ o)⟩ g 1 w
    rw [cut K k _ (pl G.2)] at this
    simp only [subgroupCharFunction, Pi.mul_apply, w, if_true] at this
    exact (r (by rw [e, Pi.add_apply]; linear_combination this)).elim
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
