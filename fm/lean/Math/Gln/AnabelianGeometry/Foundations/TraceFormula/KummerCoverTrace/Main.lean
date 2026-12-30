import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.PicardTorsionRank
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.GaloisActionOnPlaces
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.PermutationPart
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.PermutationTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.NontrivialCover
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open PadicSections.B Polynomial KummerReductionSourceData PicZeroTorsionModule ConstantCompositumField GeometricGaloisGroup PlaceBelowKummerCover ConstantPreservingAutPower KummerCoverFibreCount PermutationTraceCharacterSum KummerGaloisCharacter PicTorsionGaloisRepresentation PlacesOverPermutation

attribute [local instance] PicZeroTorsionZModModule

theorem sum_character_mul_eq_mul_neg_trace_add {R G : Type} [CommRing R] [Fintype G] (ch t f : G → R) (c q gG trA trP : R)
    (hsum : ∑ σ, ch σ = 0) (hproj : ∑ σ, ch σ * t σ = gG * trA)
    (hPs : gG * trP = c * ∑ σ, ch σ * f σ) :
    ∑ σ, (1 + q - t σ - f σ) * (ch σ * c) = gG * -(c * trA + trP) := by
  have e : ∀ σ, (1 + q - t σ - f σ) * (ch σ * c) =
      c * (1 + q) * ch σ - c * (ch σ * t σ) - c * (ch σ * f σ) := fun σ => by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum, hproj, ← hPs]
  ring

theorem teichmuller_reduction_map_sum {p : ℕ} [Fact p.Prime] {kk : Type} [Field kk] {om : TeichmullerMapData kk p} {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) {X : Type} (F : Finset X) (x : X → PadicAlgCl p)
    (hx : ∀ V ∈ F, x V ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) (h : ∑ V ∈ F, x V ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) :
    io ⟨∑ V ∈ F, x V, h⟩ = ∑ V ∈ F, ioT io (x V) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact map_zero io
  | insert a F ha ih =>
    have hxa := hx a (Finset.mem_insert_self a F)
    have hxF : ∀ V ∈ F, x V ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) := fun V hV => hx V (Finset.mem_insert_of_mem hV)
    have hF' := Subring.sum_mem _ hxF
    have e1 : (⟨∑ V ∈ insert a F, x V, h⟩ : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) =
        ⟨x a, hxa⟩ + ⟨∑ V ∈ F, x V, hF'⟩ :=
      Subtype.ext (by rw [Subring.coe_add]; exact Finset.sum_insert ha)
    rw [e1, map_add, ih hxF hF', Finset.sum_insert ha, ioT_mem io _ hxa]


theorem tr_of (htf : PadicSections.G.FrobeniusTraceFormula.TraceFormulaModPrimePower) (hbr : PadicSections.G.ConstantBaseChange.ConstantBaseChangeProperties) (hp : PadicSections.G.LFunctionModPrime.CharacterProjectionTrace) :
    PadicSections.G.LFunctionModPrime.GeometricTraceStatement := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSn hSP om n hn b hb hbS hram L hBL L1 _ _ ι y s hOD hd
  classical
  obtain ⟨hF, hι, hy, hgen, hsι, hsQ⟩ := hOD
  set Q := Nat.card kk ^ n with hQdef
  haveI := Fintype.ofFinite kk
  obtain ⟨r, -, hr⟩ := FiniteField.card kk p
  have hr1 : 1 ≤ (r : ℕ) := r.pos
  have hcard : Nat.card kk = p ^ (r : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hr
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hQp : Q = p ^ ((r : ℕ) * n) := by rw [hQdef, hcard, pow_mul]
  have hQ2 : 2 ≤ Q := by
    rw [hQp]
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ ((r : ℕ) * n) := Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (by positivity))
  haveI hchar : CharP (AlgebraicClosure kk) p :=
    charP_of_injective_algebraMap (algebraMap kk (AlgebraicClosure kk)).injective p
  have hringChar : ringChar (AlgebraicClosure kk) = p := ringChar.eq (AlgebraicClosure kk) p
  have hQ0 : ((Q - 1 : ℕ) : AlgebraicClosure kk) ≠ 0 := by
    have h0 : ((Q : ℕ) : AlgebraicClosure kk) = 0 := by
      rw [CharP.cast_eq_zero_iff (AlgebraicClosure kk) p, hQp]
      exact dvd_pow_self p (by positivity)
    rw [Nat.cast_sub (by omega), h0, Nat.cast_one, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  have hdQ : ∀ a : AlgebraicClosure kk, a ^ (Q - 1) = 1 → a ^ Q = a := fun a h => pow_eq_self_of_pow_sub_one_eq_one Q hQ2 a h
  have hd1 : 1 ≤ Q - 1 := by omega
  have hfd := finiteDimensional_over_constantCompositum (kk := kk) ι y b (Q - 1) hd1 hy hgen
  have hgal := isGalois_over_constantCompositum (kk := kk) ι y b hb (Q - 1) hd1 hQ0 hy hgen
  haveI := hfd
  letI : Fintype (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) := Fintype.ofFinite _
  set s0 := ConstantCompositumRestrict ι hι s hsι with hs0
  obtain ⟨hF0, -, horb0, hval0, hPl0, hfinS0, -, hsm0⟩ := hbr p kk K hK S hSf hSP n hn
    (ConstantFieldCompositum (kk := kk) ι) (ConstantCompositumEmbedding ι) s0 (isConstantBaseChange_constantCompositum Q ι hι s hsι hsQ)
  obtain ⟨v, hvS, hvram⟩ := hram
  have hyL0 := root_notMem_constantCompositum ι hι y b hb Q hQ2 hy hval0 v (hSP hvS).1 (hSP hvS).2 hvram
  obtain ⟨σ0, hσ0⟩ := kummerGaloisCharacter_nontriv ι y b hb Q hQ2 hy hF hfd hgal hyL0
  have hbS' : ∀ W : HPlace (AlgebraicClosure kk) L1, W.1.comap ι ∉ S →
      (W.1.comap ι).valuation b = 1 := fun W hW => hbS _ (by
        rw [← kummerCoverFibreCount_comap ι hfd W]; exact hPl0 _) hW
  have hXS := placesOverPermutation_placesOver_finite ι hfd hgal S hfinS0
  letI : Fintype {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S} := hXS.fintype
  set act := GaloisPermPlacesOver ι S (kk := kk) with hact
  set π := AutPermPlacesOver ι S s hsι with hπ
  obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base (AlgebraicClosure kk) L1 hF
  refine ⟨(Q - 1) * orderOf π, ?_, max (2 * g0) (Fintype.card {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S}),
    Q + p + 2, fun l hl hll hl1 io M _ _ e he hre T hT => ?_⟩
  · exact Nat.mul_pos (by omega) (orderOf_pos π)
  haveI hlF : Fact l.Prime := ⟨hl⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hl0 : (l : AlgebraicClosure kk) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure kk) p]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h
    omega
  set chZ := GaloisCharacterZMod om ι y b hb Q hQ2 hy hF io with hchZ
  set cs : ZMod l := ioT io (om.om (chL y s)) with hcs
  have hs1 := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) hd1 hy hF s hsι).2
  have hcs1 : cs ^ (Q - 1) = 1 := by
    rw [hcs, ← ioT_om_pow io _ (hdQ _ hs1), hs1, ioT_om_one]
  have hchne : (chZ σ0 : ZMod l) ≠ 1 := by
    rw [galoisCharacterZMod_val]
    exact ioT_om_ne_one_of_ne_one hQ2 hl (by omega) io _
      (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) hd1 hy hF _ (galoisToKAut_geo ι σ0).1).2 hσ0
  have hsum0 := sum_character_eq_zero_of_apply_ne_one chZ σ0 hchne
  have hGle := kummerGaloisCharacter_card ι y b hb Q hQ2 hy hF hgen
  have hGne : ((Fintype.card (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) : ℕ) : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd Fintype.card_pos h
    omega
  obtain ⟨hVfin, hVrank⟩ := finite_and_finrank_pic0Tors_eq_two_mul_genus kk hF l hl0 g0 hg0
  set ρ := PicTorsionGaloisAction (kk := kk) hd l ι with hρ
  set U := PicTorsionCharacterPart hd l ι chZ with hUdef
  have hU : (U : Set _) = Jch hd om io ι y := picTorsionCharacterPart_eq hd l om io ι hι y chZ (fun σ => rfl)
  set Ls := PicTorsionPushLinear hd l s.inv with hLs
  have hcommL : ∀ σ, Ls * ρ σ = ρ σ * Ls := fun σ =>
    picTorsionGaloisRepresentation_comm hd l ι y b hb (Q - 1) hd1 hy hF hgen s hsι Q hsQ hdQ σ
  have hLsU : ∀ x ∈ U, Ls x ∈ U := fun x hx σ => by
    rw [← Module.End.mul_apply, ← hcommL σ, Module.End.mul_apply, hx σ, map_smul]
  obtain ⟨W, _, _, _, Ps, hWdim, hPsN, hPstr⟩ := PermutationModuleCharacterPart.perm_of hp (ZMod l)
    {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S} (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) act π
    (fun σ => placesOverPermutation_comm ι y b hb (Q - 1) hd1 hy hF hgen S s hsι Q hsQ hdQ σ) chZ cs (Q - 1) hd1
    hcs1 hGne
  set e' := e.toZModLinearMap l with he'
  set torsionEndo : Module.End (ZMod l) (Pic0Tors (AlgebraicClosure kk) L1 l) := ((Q : ZMod l) * cs) • Ls
    with hTorsionEndo
  have hPh : ∀ x, PhJ hd om io y s x = torsionEndo x := PhJ_eq_smul_picTorsionPushLinear hd l om io y s
  have hTm : ∀ m x, e' ((T ^ m) x) = (torsionEndo ^ m) (e' x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      congr 1
      change e (T x) = torsionEndo (e x)
      rw [hT, hPh]
  have hPU1 : ∀ x ∈ U, torsionEndo x ∈ U := fun x hx => U.smul_mem _ (hLsU x hx)
  have hPU : ∀ m, ∀ x ∈ U, (torsionEndo ^ m) x ∈ U := by
    intro m
    induction m with
    | zero => intro x hx; exact hx
    | succ m ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hPU1 x hx)
  have hrange : Set.range e' = (U : Set _) := by rw [hU]; exact hre
  have htrT : ∀ m, LinearMap.trace (ZMod l) M (T ^ m) =
      LinearMap.trace (ZMod l) U ((torsionEndo ^ m).restrict (hPU m)) :=
    fun m => trace_eq_trace_restrict_of_intertwining e' he U hrange (T ^ m) (torsionEndo ^ m) (hPU m) (hTm m)
  have hQl : ((Q : ℕ) : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hcs0 : cs ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hcs1; exact zero_ne_one hcs1
  have hTinj : ∀ x, T x = 0 → x = 0 := by
    intro x hx
    apply he
    have h1 : torsionEndo (e' x) = 0 := by
      have := hTm 1 x
      rw [pow_one, pow_one] at this
      rw [← this]; change e (T x) = 0; rw [hx, map_zero]
    rw [hTorsionEndo, LinearMap.smul_apply] at h1
    have h2 : Ls (e' x) = 0 := (smul_eq_zero.1 h1).resolve_left (mul_ne_zero hQl hcs0)
    have h3 : (PicTorsionPushLinear hd l s * Ls) (e' x) = 0 := by rw [Module.End.mul_apply, h2, map_zero]
    rw [hLs, picTorsionPushLinear_comp_inv, Module.End.one_apply] at h3
    rw [map_zero]
    exact h3
  haveI : Module.Finite (ZMod l) M := Module.Finite.of_injective e' he
  have hFamilyDimensionConstant : Module.finrank (ZMod l) M ≤ 2 * g0 := by
    rw [← hVrank]; exact LinearMap.finrank_le_finrank_of_injective (f := e') he
  refine ⟨hTinj, inferInstance, hFamilyDimensionConstant.trans (le_max_left _ _), W, inferInstance, inferInstance,
    inferInstance, Ps, hWdim.trans (le_max_right _ _), hPsN, fun m hm => ?_⟩
  have hQm : 1 ≤ Q ^ m := Nat.one_le_pow _ _ (by omega)
  set em := (Q ^ m - 1) / (Q - 1) with hem
  have hde : (Q - 1) * em = Q ^ m - 1 :=
    Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one Q m)
  have hem1 : 1 ≤ em := by
    have : Q ≤ Q ^ m := Nat.le_self_pow (by omega) Q
    rcases Nat.eq_zero_or_pos em with h | h
    · rw [h, mul_zero] at hde; omega
    · exact h
  set τ : (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) → ConstantPreservingAut₃ (AlgebraicClosure kk) L1 :=
    fun σ => PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) (KAutPower s m) with hτdef
  have hτι : ∀ σ x, (τ σ).σ (ι x) = ι x := fun σ x => by
    change (GaloisToKAut ι σ).σ ((KAutPower s m).σ (ι x)) = _
    rw [kAutPower_ι ι s hsι m, (galoisToKAut_geo ι σ).1]
  have hτQ : ∀ σ (a : AlgebraicClosure kk), (τ σ).σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ (Q ^ m) :=
    fun σ a => by
      change (GaloisToKAut ι σ).σ ((KAutPower s m).σ (algebraMap _ L1 a)) = _
      rw [kAutPower_const s Q hsQ m, ← map_pow, (galoisToKAut_geo ι σ).2, map_pow]
  have hs0iter : ∀ (j : ℕ) (z : ConstantFieldCompositum (kk := kk) ι), (((⇑s0.σ)^[j] z : _) : L1) = (⇑s.σ)^[j] (z : L1) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have hτorb : ∀ σ (x : L1), {w | ∃ j : ℕ, (⇑(τ σ).σ)^[j] x = w}.Finite := by
    intro σ
    apply constantPreservingAutPower_orb ι hι y b hb (Q - 1) hd1 hy hF hgen (τ σ) (hτι σ)
    intro z
    apply finite_orbit_of_eq_iterate _ s0 m _ horb0 z
    intro w
    apply Subtype.ext
    rw [hs0iter, constantCompositumRestrict_apply]
    change σ ((KAutPower s m).σ (w : L1)) = _
    rw [kAutPower_apply, ← hs0iter]
    exact σ.commutes _
  have hQ' : ∃ d : ℕ, 1 ≤ d ∧ Q ^ m = ringChar (AlgebraicClosure kk) ^ d :=
    ⟨(r : ℕ) * n * m, Nat.one_le_iff_ne_zero.2 (by positivity), by rw [hringChar, hQp, ← pow_mul]⟩
  have htfσ := fun σ => traceFormula_mod_prime_single_frobenius hd l htf hF (Q ^ m) (τ σ) hQ' (hτQ σ) (hτorb σ) hl hl0
  have hfin : ∀ σ, {W : HPlace (AlgebraicClosure kk) L1 |
      HPlace.push (τ σ) W = W ∧ W.1.comap ι ∉ S}.Finite :=
    fun σ => (htfσ σ).1.subset (fun W hW => hW.1)
  obtain ⟨hY, hcount⟩ := sum_fixed_pairs_character (R := ZMod l) ι hι y b hb (Q - 1) hd1 hy hF hgen hfd hgal S hbS'
    s hsι Q hsQ m em hQm hde (fun c => ioT io (om.om c)) hfin
  have hs0Q : ∀ a : AlgebraicClosure kk, s0.σ (algebraMap _ _ a) = algebraMap _ _ a ^ Q :=
    fun a => Subtype.ext (hsQ a)
  have hs0b : s0.σ (ConstantCompositumEmbedding ι b) = ConstantCompositumEmbedding ι b := Subtype.ext (hsι b)
  have hterm : ∀ V ∈ hY.toFinset, (ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ em) ^ Q = ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ em := by
    intro V hV
    rw [Set.Finite.mem_toFinset] at hV
    have h1 := resV_iter hF0 s0 hs0Q (by omega) hs0b V m
    rw [hV.1] at h1
    set rv := ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b)
    by_cases hr0 : rv = 0
    · rw [hr0, zero_pow (by omega), zero_pow (by omega)]
    · apply hdQ
      have h2 : rv ^ (Q ^ m - 1) = 1 := by
        have h3 : rv ^ (Q ^ m - 1) * rv = 1 * rv := by
          rw [← pow_succ, Nat.sub_add_cancel hQm, one_mul]; exact h1.symm
        exact mul_right_cancel₀ hr0 h3
      rw [← pow_mul, mul_comm, hde]; exact h2
  have hexp : (Nat.card kk ^ (n * m) - 1) / (Nat.card kk ^ n - 1) = em := by
    rw [hem, hQdef, pow_mul]
  have hsm := hsm0 om m hm b hb hbS
  rw [hexp, ← hQdef] at hsm
  have hsm' : sm kk om S Q m b = ∑ V ∈ hY.toFinset, om.om (ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ em) := by
    rw [hsm]
    exact finsum_mem_eq_finite_toFinset_sum _ hY
  have hmem : sm kk om S Q m b ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) := by
    rw [hsm']
    exact Subring.sum_mem _ (fun V hV => om_mem_closure_RQ _ (hterm V hV))
  refine ⟨hmem, ?_⟩
  have hio : io ⟨sm kk om S Q m b, hmem⟩ =
      ∑ V ∈ hY.toFinset, ioT io (om.om (ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ em)) := by
    have := teichmuller_reduction_map_sum io hY.toFinset (fun V => om.om (ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ em))
      (fun V hV => om_mem_closure_RQ _ (hterm V hV)) (by rw [← hsm']; exact hmem)
    rw [← this]
    congr 1
    exact Subtype.ext hsm'
  have hchτ : ∀ σ, ioT io (om.om (chL y (τ σ))) = (chZ σ : ZMod l) * cs ^ m := by
    intro σ
    have h1 : chL y (τ σ) = chL y (GaloisToKAut ι σ) * chL y s ^ m := by
      rw [chL_comp ι y b hb (Q - 1) hd1 hy hF (GaloisToKAut ι σ) (KAutPower s m)
        (galoisToKAut_geo ι σ).1 (kAutPower_ι ι s hsι m) 1
        (fun a => by rw [pow_one]; exact (galoisToKAut_geo ι σ).2 a) (fun a _ => pow_one a),
        chL_pow ι y b hb (Q - 1) hd1 hy hF s hsι Q hsQ hdQ m]
    have hg1 := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) hd1 hy hF _ (galoisToKAut_geo ι σ).1).2
    have hsm1 : (chL y s ^ m) ^ Q = chL y s ^ m := by
      rw [← pow_mul, mul_comm, pow_mul, hdQ _ hs1]
    rw [h1, ioT_om_mul io _ _ (hdQ _ hg1) hsm1, ioT_om_pow io _ (hdQ _ hs1),
      galoisCharacterZMod_val]
  have hpushτ : ∀ σ W, HPlace.push (τ σ) W = HPlace.push (GaloisToKAut ι σ) (HPlace.push (KAutPower s m) W) :=
    fun σ W => ConstantDivisorClasses.place_push_comp _ _ _ (fun z => rfl) W
  have hFS : ∀ σ, (((htfσ σ).1.toFinset.filter fun W => ¬ (W.1.comap ι ∉ S)).card) =
      (Finset.univ.filter fun x : {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S} =>
        act σ ((π ^ m) x) = x).card := by
    intro σ
    symm
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨(htfσ σ).1.mem_toFinset.2 ?_, not_not.2 x.2⟩
      have h2 := congrArg Subtype.val hx.2
      rw [hact, galoisPermPlacesOver_apply, hπ, autPermPlacesOver_pow] at h2
      change HPlace.push (τ σ) x.1 = x.1
      rw [hpushτ]; exact h2
    · intro a _ b _ h; exact Subtype.ext h
    · intro W hW
      rw [Finset.mem_filter] at hW
      refine ⟨⟨W, not_not.1 hW.2⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
      rw [hact, galoisPermPlacesOver_apply, hπ, autPermPlacesOver_pow]
      change HPlace.push (GaloisToKAut ι σ) (HPlace.push (KAutPower s m) W) = W
      rw [← hpushτ]
      exact (htfσ σ).1.mem_toFinset.1 hW.1
  have hFoff : ∀ σ, ((htfσ σ).1.toFinset.filter fun W => W.1.comap ι ∉ S) = (hfin σ).toFinset := by
    intro σ
    ext W
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    rfl
  set A : Module.End (ZMod l) (Pic0Tors (AlgebraicClosure kk) L1 l) := ((Q ^ m : ℕ) : ZMod l) • Ls ^ m with hA
  have hcount2 : ∀ σ, (((hfin σ).toFinset.card : ℕ) : ZMod l) =
      1 + ((Q ^ m : ℕ) : ZMod l) - LinearMap.trace (ZMod l) _ (A * ρ σ⁻¹) -
        ((Finset.univ.filter fun x : {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S} =>
          act σ ((π ^ m) x) = x).card : ZMod l) := by
    intro σ
    have h1 := (htfσ σ).2
    rw [picTorsionGaloisRepresentation_tau_inv hd l ι s m σ] at h1
    rw [show Nat.card {V : HPlace (AlgebraicClosure kk) L1 // HPlace.push (τ σ) V = V} =
      (htfσ σ).1.toFinset.card from Nat.card_eq_card_finite_toFinset (htfσ σ).1] at h1
    have h2 := Finset.card_filter_add_card_filter_not (s := (htfσ σ).1.toFinset)
      (fun W => W.1.comap ι ∉ S)
    rw [hFoff, hFS] at h2
    rw [← h2, Nat.cast_add] at h1
    rw [hA, smul_mul_assoc]
    change _ = 1 + ((Q ^ m : ℕ) : ZMod l) - LinearMap.trace (ZMod l) _
      (((Q ^ m : ℕ) : ZMod l) • (Ls ^ m * PicTorsionGaloisAction hd l ι σ⁻¹)) - _
    rw [← h1]
    ring
  have hAcomm : ∀ σ, A * ρ σ = ρ σ * A := by
    intro σ
    rw [hA, smul_mul_assoc, mul_smul_comm, (Commute.pow_left (hcommL σ) m).eq]
  have hAU : ∀ x ∈ U, A x ∈ U := by
    intro x hx σ
    rw [← Module.End.mul_apply, ← hAcomm σ, Module.End.mul_apply, hx σ, map_smul]
  have hproj := hp (ZMod l) (Pic0Tors (AlgebraicClosure kk) L1 l) (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1)
    ρ chZ hGne A hAcomm U rfl hAU
  have hEq : torsionEndo ^ m = cs ^ m • A := by
    rw [hTorsionEndo, _root_.smul_pow, hA, smul_smul]
    congr 1
    push_cast
    ring
  have hr : (torsionEndo ^ m).restrict (hPU m) = cs ^ m • A.restrict hAU := by
    ext x
    simp only [LinearMap.restrict_coe_apply, LinearMap.smul_apply, Submodule.coe_smul, hEq]
  have htrTm : LinearMap.trace (ZMod l) M (T ^ m) = cs ^ m * LinearMap.trace (ZMod l) U (A.restrict hAU) := by
    rw [htrT m, hr, map_smul, smul_eq_mul]
  have hPs := hPstr m
  apply mul_left_cancel₀ hGne
  rw [hio, htrTm]
  have hc1 : ((Fintype.card (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) : ℕ) : ZMod l) *
      ∑ V ∈ hY.toFinset, ioT io (om.om (ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ em)) =
      ∑ σ, (((hfin σ).toFinset.card : ℕ) : ZMod l) * ((chZ σ : ZMod l) * cs ^ m) := by
    rw [← nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← hcount]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hchτ]
  rw [hc1]
  simp_rw [hcount2]
  exact sum_character_mul_eq_mul_neg_trace_add (fun σ => (chZ σ : ZMod l)) (fun σ => LinearMap.trace (ZMod l) _ (A * ρ σ⁻¹))
    (fun σ => ((Finset.univ.filter fun x : {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S} =>
      act σ ((π ^ m) x) = x).card : ZMod l)) (cs ^ m) _ _ _ _ hsum0 hproj hPs

end LFunctionModPrime
end G
end PadicSections
