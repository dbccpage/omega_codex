import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.DualPairs
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GelfandKazhdanLemma
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals Polynomial LocalHarmonicAnalysis.GelfandKazhdan
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory hiding HasLinkedExponents generic
variable {F : Type} [Field F] [NumberField F] {m : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (GL (Fin m) (Fv F v)) V} {π' : Representation ℂ (GL (Fin m) (Fv F v)) V'}
  {B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ}
def HasPairedJacquetExponents (π' : Representation ℂ (GL (Fin m) (Fv F v)) V') (π : Representation ℂ (GL (Fin m) (Fv F v)) V) : Prop :=
  ∃ (c : Fin m) (x x' : ℂ), 1 ≤ (c : ℕ) ∧ x * x' = (((qv v)⁻¹ ^ (c : ℕ)) ^ (m - (c + 1)) : ℝ) ∧ Ex π c x ∧ Ex π' c x' ∧
    ∃ B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ, B ≠ 0 ∧ (∀ u ∈ unipotentRadicalGL (om m c) (Fv F v), ∀ w y, B w (π u y) = B w y ∧ B (π' u w) y = B w y) ∧
      ∀ g, MM c g → ∀ y y', B (π' g y) (π g y') = (‖g.val.det‖ ^ (m - (c + 1)) : ℝ) * B y y'
theorem step (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs' : Smooth π') (hi' : Irred π') (hs : Smooth π) {c : Fin m}
    (c1 : 1 ≤ (c : ℕ)) (H : DualPairStructure ψ π' π (c + 1) B) : HasPairedJacquetExponents π' π ∨ ∃ B', DualPairStructure ψ π' π c B' := by
  have mq : ∀ g : GL (Fin m) (Fv F v), MM c g → IsIdentityOutsideCorner (c + 1) g := fun g h a b k => h a b (by omega)
  have S : InvariantBilinearPairData ψ π' π B (xc c) := ⟨hc, h1, hs', hs, continuous_columnUnipotent₃ c, fun u w => Units.ext (one_add_vecMulVec_extendByZero_mul c u w).symm, fun u y y' => by
    rw [H.inv _ (fun a b k => ?_), (uniT_xc c u).det]; · simp
    rw [columnUnipotent_val]; split_ifs with e
    · rw [xt_eq_zero_of_le (show (c : ℕ) ≤ a by subst e; omega), add_zero]
    · simp⟩
  let i : Fin c := ⟨c - 1, by omega⟩
  have hi : (i : ℕ) + 1 = c := by simp only [i]; omega
  have T : IsLocallyTransitiveAt π' π B (xc c) (Pi.single i 1) := fun s hs => by
    obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hs
    filter_upwards [normClosedBall_mem_nhds (pow_pos (inv_residueCard_pos₂ v) (M + 1))] with l hl
    obtain ⟨k, hk, e⟩ := Cong.exists_gl (v := v) (Nat.succ_pos M)
      (g := 1 + vecMulVec (Pi.single (Fin.castLE c.2.le i) 1) (xt c l)) fun a b => by
        rw [add_sub_cancel_left, vecMulVec_apply, norm_mul, xt, Pi.single_apply]
        have := (pow_pos (inv_residueCard_pos₂ v) (M + 1)).le
        split_ifs <;> simp only [norm_one, norm_zero, one_mul, zero_mul, mul_zero, this]
        exact (norm_le_pi_norm l _).trans hl
    have mk : MM c k := fun a b z => by
      rw [e, Matrix.add_apply, vecMulVec_apply]
      rcases z with z | z
      · rw [Pi.single_eq_of_ne (by rintro rfl; simp at z; omega)]; simp
      · rw [xt_eq_zero_of_le z]; simp
    obtain ⟨a, a1, a2, a3⟩ := mk.res
    have n1 := norm_det_K (principalCongruenceSubgroupGL_le₄ _ hk)
    have ea : a.val = 1 + vecMulVec l (Pi.single i 1) := Matrix.ext fun x y => by
      simp [a1, e, vecMulVec_apply, xt, one_apply, Pi.single_apply, eq_comm, mul_comm]
    exact ⟨k, hM k (principalCongruenceSubgroupGL_anti M.le_succ hk), a, ⟨a3, fun y y' => by simp [H.inv k (mq k mk), n1]⟩, a2 ▸ n1,
      by rw [ea, add_mulVec, vecMulVec_mulVec, one_mulVec]; simp, fun u => by simp [ea, vecMul_add, vecMul_vecMulVec]⟩
  obtain ⟨B', D⟩ := S.der T
  by_cases h0 : B' = 0
  · left
    have tr := S.der_zero D T h0 fun η hη => by
      obtain ⟨a, ha⟩ := exists_row i hη
      obtain ⟨g, mg, e⟩ := MM.ext c a
      obtain ⟨a', a1, -, a3⟩ := mg.res
      obtain rfl : a' = a := Units.ext (Matrix.ext fun x y => (a1 x y).trans (e x y).symm)
      exact ⟨g, a', _, pow_ne_zero _ (norm_ne_zero_iff.2 g.det_ne_zero), ⟨a3, H.inv g (mq g mg)⟩, ha⟩
    obtain ⟨p, p1, p3⟩ := poly hs' hi' (om m c)
    rw [show (Jac.glD v _).t (om m c) = tμ m v (om m c) from ((Jac.glD v _).φ_t (μ := om m c) trivial).trans (Units.ext rfl)] at p3
    have mt : MM c (tμ m v (om m c)) := fun a b z => by
      by_cases e : a = b
      · subst e; simp [tμ, diagonalGL_val, show om m c a = 0 from if_neg (by omega)]
      · simp [tμ, diagonalGL_val, e]
    have ku : ∀ u ∈ unipotentRadicalGL (om m c) (Fv F v), ∀ w y, B w (π u y) = B w y ∧ B (π' u w) y = B w y := fun u hu w y => by
      rw [mem_unipotentRadicalGL] at hu
      obtain ⟨z, h', a1, a2, a3⟩ := IsUnipotentTrivialOnFirstColumns.dec (c := c) (h := u) ⟨fun a b l => hu a b (by
        have : (b : ℕ) ≤ a := l
        simp only [om]; split_ifs <;> omega), fun a b l => hu a b (by simp only [om]; split_ifs <;> omega)⟩
      have : supA h'.val = 0 := by
        rw [superdiagonalSum_fin]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun e => ?_
        have ne : a ≠ b := by rintro rfl; omega
        rcases lt_or_ge (a : ℕ) c with l | l
        · rw [a1.2 a b (by omega), one_apply_ne ne]
        · rw [a3 a b l, hu a b (by simp only [om]; split_ifs <;> omega), one_apply_ne ne]
      simp [a2, tr, H.eq h' a1, H.eq' h' a1, this, S.adj]
    have s : ∑ a, om m c a = c := by
      simp only [om, Finset.sum_boole]
      rw [show Finset.univ.filter (fun a : Fin m => (a : ℕ) < c) = Finset.Iio c from by ext; simp, Fin.card_Iio]
    obtain ⟨x, x', e, ⟨w, w0, hw⟩, l, l0, l1, l2⟩ := eig H.ne _ _ (fun y => ⟨_, Jac.pi_inv' _ y⟩)
      (by exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 (tμ m v (om m c)).det_ne_zero)) (H.inv _ (mq _ mt)) _ p p1 rfl
      fun w => LB.coinvariantsKer_le₂ (S := LinearMap.ker B) (fun u hu w => LinearMap.ext fun y => by
        simp [(ku u hu w y).2]) (p3 w)
    rw [norm_det_tμ, s, _root_.zpow_neg, zpow_natCast, ← inv_pow] at e
    exact ⟨c, x, x', c1, e, ⟨_, w0, fun u hu y => (ku u hu w y).1, hw⟩, ⟨l, l0, fun u hu w => by
      rw [← sub_eq_zero, ← map_sub]; exact l1 _ (LinearMap.ext fun y => by simp [(ku u hu w y).2]), l2⟩, B, H.ne, ku,
      fun g h => H.inv g (mq g h)⟩
  refine .inr ⟨B', h0, fun g hg y y' => ?_, fun h hh w y => ?_, fun h hh w y => ?_⟩
  · have mg : MM c g := fun a b k => hg a b (by omega)
    obtain ⟨a, a1, a2, a3⟩ := mg.res
    rw [S.der_conj D ⟨a3, H.inv g (mq g mg)⟩ (funext fun j => by
      simp [a1, hg _ _ (.inl (show (c : ℕ) ≤ (Fin.castLE c.2.le i : Fin m) + 1 from hi.ge)), one_apply, Pi.single_apply,
        eq_comm]), a2, ← pow_succ, show m - (c + 1) + 1 = m - c by have := c.2; omega]
  · obtain ⟨u, h', a1, rfl, -⟩ := IsUnipotentTrivialOnFirstColumns.dec hh
    rw [map_mul, Module.End.mul_apply, S.der_tr D, S.der_eq D (H.eq h' a1), superdiagonalSum_mul (uniT_xc c u) a1.1, supA_xc_eq_dotProduct i hi,
      AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  · obtain ⟨u, h', a1, rfl, -⟩ := IsUnipotentTrivialOnFirstColumns.dec hh
    have := S.der_conj D (g := xc c u) (a := 1) (θ := 1) ⟨fun w => by simp [← S.xa, add_comm], by simp [S.inv]⟩ (one_mulVec _)
      (π' h' w) y
    rw [S.der_tr D, S.der_eq' D (H.eq' h' a1)] at this
    rw [map_mul, Module.End.mul_apply, superdiagonalSum_mul (uniT_xc c u) a1.1, supA_xc_eq_dotProduct i hi,
      AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv, mul_assoc, eq_inv_mul_iff_mul_eq₀ (Circle.coe_ne_zero _), this]
    simp
theorem generic (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs' : Smooth π') (hi' : Irred π') (hs : Smooth π) (h0 : B ≠ 0)
    (inv : ∀ g y y', B (π' g y) (π g y') = B y y') :
    HasPairedJacquetExponents π' π ∨ ∃ l ≠ 0, IsEquivariantFunctional π (UpperUnipotentGroup m v) (fun g => ψ (supA g.val)) l := by
  refine or_iff_not_imp_left.2 fun ng => ?_
  have : ∀ k, k ≤ m - 1 → ∃ B, DualPairStructure ψ π' π (m - k) B := fun k => by
    induction k with
    | zero => exact fun _ => ⟨B, h0, fun g _ y y' => by simp [inv], fun h hh w y => by
        rw [show h = 1 from Units.ext (Matrix.ext fun a b => hh.2 a b b.2)]; simp, fun h hh w y => by
        rw [show h = 1 from Units.ext (Matrix.ext fun a b => hh.2 a b b.2)]; simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, H⟩ := ih (by omega)
      exact (step hc h1 hs' hi' hs (c := ⟨m - (k + 1), by omega⟩) (by simp; omega)
        (by rwa [show m - k = m - (k + 1) + 1 by omega] at H)).resolve_left ng
  obtain ⟨B, H⟩ := this _ le_rfl
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 H.ne
  exact ⟨B w, hw, fun u hu y => H.eq u ⟨hu, fun a b l => hu a b (by show (b : ℕ) ≤ a; omega)⟩ w y⟩
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory hiding shift Smooth Irred
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB LocalHarmonicAnalysis.Ja PiTensorProduct
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.LinkedSegments (Cl cl ClassSubquotientOfProduct ClassEmbedsInProduct Dat Cu dm cl_eq)
variable {x : Pt} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {β : Blocks n} {σ σ' : ∀ i, Rp (GLv (β.B i) x.v)}
  {ρ ρ' : Rp (GLv (Fin n) x.v)} {ψ : AddChar x.K Circle}
theorem sc_of [LinearOrder ι] {τ : Rp (GLv ι x.v)} (h : (glD x.v _).Cusp τ.π) : SCusp τ := fun a ⟨b, hb⟩ y =>
  (h (fun i => if i ≤ a then 1 else 0) trivial fun e => by simpa [hb.not_ge] using e a b trivial).ge Submodule.mem_top
theorem exists_cuspidal_dual [LinearOrder ι] {τ : Rp (GLv ι x.v)} (ne : Nonempty ι) (g : τ.Good) (c : (glD x.v _).Cusp τ.π) :
    ∃ τ' : Rp (GLv ι x.v), (τ'.Good ∧ (glD x.v _).Cusp τ'.π) ∧ IsDual τ τ' := by
  obtain ⟨ψ, p1, p2⟩ := psi x
  have s : SC (reindexToFin τ) := ⟨Fintype.card_pos, good_reidx _ g, ZelevinskyClassification.supercuspidal_reidx _ (sc_of c)⟩
  have d := ZelevinskyClassification.isDual_reidx (Fintype.equivFin ι) (Ld.sc_unit s p1 p2).2
  rw [reindexToFin, WhittakerTypeLFactors.reindex_reindex_symm₂] at d
  exact ⟨_, ⟨good_reidx _ (ZelevinskyClassification.sc_th s).2.1, cusp_of (ZelevinskyClassification.supercuspidal_reidx _ (ZelevinskyClassification.sc_th s).2.2)⟩, d⟩
theorem ne_B (β : Blocks n) (i) : Nonempty (β.B i) := let ⟨a, h⟩ := β.surj i; ⟨⟨a, h⟩⟩
theorem supp_ne {φ : Cl x} (h : 0 < dm φ) : LinkedSegments.supp φ ≠ 0 := fun e => by simpa [e, h.ne'] using (LinkedSegments.ex_supp h).2
theorem supp_one {φ c : Cl x} (h : 0 < dm φ) (e : LinkedSegments.supp φ = {c}) : φ = c := by
  obtain ⟨M, a, b⟩ := LinkedSegments.cs h
  obtain rfl : M = [c] := by simpa using (b.sq.supp_eq_of_subquotient_supercuspidal a).symm.trans e
  exact (LinkedSegments.self_aux (a c (by simp)).pos).2 _ b.sq
theorem split {φ a b a' b' : Cl x} (h : ClassSubquotientOfProduct φ [a, b]) (ca : Cu a) (cb : Cu b) (h' : ClassSubquotientOfProduct φ [a', b']) :
    a' = a ∧ b' = b ∨ a' = b ∧ b' = a := by
  have e := (h.supp_eq_of_subquotient_supercuspidal (by simp [ca, cb])).symm.trans h'.supp
  have p1 := h'.dim.2 a' (by simp)
  have p2 := h'.dim.2 b' (by simp)
  have c := congrArg Multiset.card e
  have n1 := Multiset.card_pos.2 (supp_ne p1)
  have n2 := Multiset.card_pos.2 (supp_ne p2)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Multiset.card_add, Multiset.coe_card,
    List.length_cons, List.length_nil] at c e
  obtain ⟨u, hu⟩ := Multiset.card_eq_one.1 (show (LinkedSegments.supp a').card = 1 by omega)
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.1 (show (LinkedSegments.supp b').card = 1 by omega)
  obtain rfl := supp_one p1 hu
  obtain rfl := supp_one p2 hw
  rw [hu, hw] at e
  rcases List.perm_pair.1 (Multiset.coe_eq_coe.1 (show (([a', b'] : List (Cl x)) : Multiset (Cl x)) = (([a, b] : List (Cl x)) : Multiset (Cl x)) from e.symm)) with e | e <;>
    simp only [List.cons.injEq] at e <;> simp [e.1, e.2.1]
theorem productDatum_of_two_blocks (r2 : β.r = 2) (g : ∀ i, (σ i).Good) : Dat β σ [cl (σ ⟨0, by omega⟩), cl (σ ⟨1, by omega⟩)] := by
  obtain ⟨r, _, _, _⟩ := β
  obtain rfl : r = 2 := r2
  exact ⟨g, rfl⟩
theorem cuspidal_class_of_cusp_blocks (h : ∀ i, (σ i).Good ∧ (glD x.v _).Cusp (σ i).π) (i) : Cu (cl (σ i)) := LinkedSegments.isSupercuspidalClass_of_supercuspidal (ne_B β i) (h i).1 (sc_of (h i).2)
theorem generic_induced_of_cusp (G : GoodPsi x ψ) (h : ∀ i, (σ i).Good ∧ (glD x.v _).Cusp (σ i).π) : BernsteinZelevinskyTheory.IsGenericRepresentation ψ (BernsteinZelevinskyTheory.BlockInducedRepresentation σ) :=
  BernsteinZelevinskyTheory.exists_whittakerFunctional_blockInduced G.1 G.2 (fun i => (h i).1) fun i => (BernsteinZelevinskyTheory.w1_cusp G.1 G.2 (h i).1 (h i).2).2
theorem generic_subquotient_of_generic_induced (G : GoodPsi x ψ) (i : Irred (BernsteinZelevinskyTheory.BlockInducedRepresentation σ)) (n : BernsteinZelevinskyTheory.IsGenericRepresentation ψ (BernsteinZelevinskyTheory.BlockInducedRepresentation σ)) (g : ρ.Good) (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ) :
    BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π := by
  obtain ⟨T, hT⟩ := BernsteinZelevinskyTheory.sq_iso (a := parabolicProduct β σ) ⟨smooth_induced_rep, i⟩ g ((sq_iff _).1 s)
  exact BernsteinZelevinskyTheory.IsGenericRepresentation.generic_of_generic_subquotient G.1 g.1 (EqOn.subquotient_of_injective (T := T.toLinearMap) (fun a y _ => hT a y) T.injective) n
theorem CE_ex_cl {τ : Rp (GLv ι x.v)} (g : τ.Good) (ne : Nonempty ι) : HasCentralExponent τ (Fintype.card ι * (LinkedSegments.ex (cl τ) / Fintype.card ι)) := by
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]; exact ZelevinskyClassification.continuousLocalEmbedding_of (LinkedSegments.centralExponent_ex g)
theorem pair_two {c : Fin n} {c1 : 1 ≤ (c : ℕ)} {α α' : ∀ i, Rp (GLv ((BernsteinZelevinskyTheory.two c c1).B i) x.v)} {q : ρ.Y →ₗ[ℂ] ⨂[ℂ] i, (α i).Y}
    {q' : ρ'.Y →ₗ[ℂ] ⨂[ℂ] i, (α' i).Y} (s : Function.Surjective q) (s' : Function.Surjective q')
    (e : ∀ l p y, (BernsteinZelevinskyTheory.two c c1).HasLeviComponent l p → q (ρ.π p y) = act _ α 0 l (q y))
    (e' : ∀ l p y, (BernsteinZelevinskyTheory.two c c1).HasLeviComponent l p → q' (ρ'.π p y) = act _ α' 0 l (q' y)) {B : ρ'.Y →ₗ[ℂ] ρ.Y →ₗ[ℂ] ℂ} (B0 : B ≠ 0)
    (k : ∀ y, q y = 0 → ∀ w, B w y = 0) (k' : ∀ w, q' w = 0 → ∀ y, B w y = 0)
    (inv : ∀ g, GelfandKazhdan.MM c g → ∀ y y', B (ρ'.π g y) (ρ.π g y') = (‖g.val.det‖ ^ (n - (c + 1)) : ℝ) * B y y') :
    IsDual (α' (0 : Fin 2)) ((α (0 : Fin 2)).tw 1) := by
  obtain ⟨r, hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  obtain ⟨r', hr'⟩ := q'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s')
  have hr : ∀ y, q (r y) = y := LinearMap.congr_fun hr
  have hr' : ∀ y, q' (r' y) = y := LinearMap.congr_fun hr'
  let C := B.compl₁₂ r' r
  have hC : ∀ w y, C (q' w) (q y) = B w y := fun w y => by
    have a := k (r (q y) - y) (by simp [hr]) (r' (q' w))
    have b := k' (r' (q' w) - w) (by simp [hr']) y
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    exact a.trans b
  obtain ⟨u', u, hu⟩ : ∃ u' u, C (PiTensorProduct.tprod ℂ u') (PiTensorProduct.tprod ℂ u) ≠ 0 := by
    by_contra! z
    have : C = 0 := PiTensorProduct.ext (MultilinearMap.ext fun u' => PiTensorProduct.ext (MultilinearMap.ext fun u => z u' u))
    exact B0 (LinearMap.ext₂ fun w y => by rw [← hC, this]; rfl)
  have rh : (BernsteinZelevinskyTheory.two c c1).rho (0 : Fin 2) = ((n - c : ℕ) : ℂ) / 2 := by
    rw [Blocks.rho, show Finset.univ.filter (fun a => (0 : Fin 2) < (BernsteinZelevinskyTheory.two c c1).blk a) = Finset.Ici c from by
      ext a; by_cases k : (a : ℕ) < c <;> simp only [BernsteinZelevinskyTheory.two, k, Finset.mem_filter, Finset.mem_univ, Finset.mem_Ici, Fin.le_def] <;>
        simp <;> omega, Fin.card_Ici]
    simp
  refine ⟨C.compl₁₂ ((PiTensorProduct.tprod ℂ).toLinearMap u' (0 : Fin 2)) ((PiTensorProduct.tprod ℂ).toLinearMap u (0 : Fin 2)), fun z => hu (by
    rw [← emb_self α u (0 : Fin 2), ← emb_self α' u' (0 : Fin 2)]; exact LinearMap.congr_fun₂ z _ _), fun h a' a => ?_⟩
  obtain ⟨w, hw⟩ := s' ((PiTensorProduct.tprod ℂ).toLinearMap u' (0 : Fin 2) a')
  obtain ⟨y, hy⟩ := s ((PiTensorProduct.tprod ℂ).toLinearMap u (0 : Fin 2) a)
  have := inv ((BernsteinZelevinskyTheory.two c c1).levi (Pi.mulSingle (0 : Fin 2) h)) (fun a b l => by
    rw [lev_single, dif_neg fun z => by
      have z1 := z.1; have z2 := z.2
      simp only [BernsteinZelevinskyTheory.two] at z1 z2
      rcases l with l | l
      · simp [l.not_gt] at z1
      · simp [l.not_gt] at z2]) w y
  have hd : ((BernsteinZelevinskyTheory.two c c1).levi (Pi.mulSingle (0 : Fin 2) h)).val.det = h.val.det := (Blocks.hasLeviComponent_levi _).det.trans
    ((Finset.prod_eq_single (M := AdelicSymplecticBasics.Fv _ x.v) (0 : Fin 2) (fun j _ e => by rw [Pi.mulSingle_eq_of_ne e]; simp) (by simp)).trans
      (by rw [Pi.mulSingle_eq_same]))
  rw [← hC, ← hC, e _ _ _ (Blocks.hasLeviComponent_levi _), e' _ _ _ (Blocks.hasLeviComponent_levi _), BernsteinZelevinskyTheory.act_single, BernsteinZelevinskyTheory.act_single, hw, hy,
    ← emb_eq α u _ h a trivial, ← emb_eq α' u' _ h a' trivial, hd, rh] at this
  have n0 := norm_det_ne_zero h
  refine mul_left_cancel₀ (pow_ne_zero (n - (c + 1)) n0) (Eq.trans ?_ (this.trans (by push_cast; rfl)))
  show _ * C _ ((PiTensorProduct.tprod ℂ).toLinearMap u (0 : Fin 2) ((‖h.val.det‖ : ℂ) ^ (1 : ℂ) • (α (0 : Fin 2)).π h a)) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ n0, add_halves, Complex.cpow_natCast,
    Complex.cpow_one, ← pow_succ, show n - (c + 1) + 1 = n - c by have := c.2; omega]
theorem nGen2 : NongenericSubmoduleForcesTwist := fun x n β τ ρ ψ G r2 hτ g E ng => by
  obtain ⟨ρ', g', d⟩ := exists_dual g
  obtain ⟨B0, b0, i0⟩ := BernsteinZelevinskyTheory.dual_symm d
  obtain ⟨c, z, z', c1, zz, X, X', B, b1, b2, b3⟩ := (generic G.1 G.2 g'.1 g'.2 g.1 b0 i0).resolve_right
    fun ⟨l, a, b⟩ => ng ⟨l, a, fun u hu => b u hu⟩
  obtain ⟨α, gα, Eα, cα, nα⟩ := BernsteinZelevinskyTheory.ex_emb g c1 X
  obtain ⟨α', gα', Eα', -, nα'⟩ := BernsteinZelevinskyTheory.ex_emb g' c1 X'
  let γ := BernsteinZelevinskyTheory.two c c1
  have sq : ∀ {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) x.v)} {ρ} (r2 : β.r = 2), (∀ i, (σ i).Good) → Rp.Good ρ →
      AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ → ClassSubquotientOfProduct (cl ρ) [cl (σ ⟨0, by omega⟩), cl (σ ⟨1, by omega⟩)] := fun r2 a b c =>
    ⟨_, _, _, _, b, rfl, productDatum_of_two_blocks r2 a, c⟩
  have cu : ∀ {α : ∀ i, Rp (GLv (γ.B i) x.v)}, (∀ i, (α i).Good) → Cu (cl (α (0 : Fin 2))) → Cu (cl (α (1 : Fin 2))) →
      ∀ i, (α i).Good ∧ (glD x.v _).Cusp (α i).π := fun g a b i => ⟨g i, cusp_of (LinkedSegments.Cu.sc (by
        revert i; exact Fin.forall_fin_two.2 ⟨a, b⟩))⟩
  have S1 := split (sq r2 (fun i => (hτ i).1) g E.subquotient_of_embedding) (cuspidal_class_of_cusp_blocks hτ _) (cuspidal_class_of_cusp_blocks hτ _) (sq rfl gα g Eα.subquotient_of_embedding)
  have hα := cu gα (S1.elim (fun e => e.1 ▸ cuspidal_class_of_cusp_blocks hτ _) fun e => e.1 ▸ cuspidal_class_of_cusp_blocks hτ _) (S1.elim (fun e => e.2 ▸ cuspidal_class_of_cusp_blocks hτ _) fun e => e.2 ▸ cuspidal_class_of_cusp_blocks hτ _)
  choose δ hδ dδ using fun i => exists_cuspidal_dual (ne_B γ i) (gα i) (hα i).2
  obtain ⟨ρ2, g2, d2, Q2⟩ := BernsteinZelevinskyTheory.emb_dual gα (fun i => (hδ i).1) dδ g Eα
  have S2 := split (sq rfl (fun i => (hδ i).1) g' ⟨_, le_rfl, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _, quo_iso Q2 (ZelevinskyClassification.dual_uniq g g2 g' d2 d)⟩)
    (cuspidal_class_of_cusp_blocks hδ _) (cuspidal_class_of_cusp_blocks hδ _) (sq rfl gα' g' Eα'.subquotient_of_embedding)
  have hα' := cu gα' (S2.elim (fun e => e.1 ▸ cuspidal_class_of_cusp_blocks hδ _) fun e => e.1 ▸ cuspidal_class_of_cusp_blocks hδ _) (S2.elim (fun e => e.2 ▸ cuspidal_class_of_cusp_blocks hδ _) fun e => e.2 ▸ cuspidal_class_of_cusp_blocks hδ _)
  have c0 : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c1
  have rel : LinkedSegments.ex (cl (α (0 : Fin 2))) + LinkedSegments.ex (cl (α' (0 : Fin 2))) = -(c : ℕ) := by
    have := congrArg norm zz
    rw [norm_mul, nα _ (LinkedSegments.centralExponent_ex (gα _)), nα' _ (LinkedSegments.centralExponent_ex (gα' _)), ← Real.rpow_add (residueCard_pos₃ _), ← pow_mul, inv_pow,
      Complex.norm_of_nonneg (by have := residueCard_pos₃ x.v; positivity), ← Real.rpow_natCast, ← Real.rpow_neg (residueCard_pos₃ _).le,
      Real.rpow_right_inj (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne', Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt c.2)] at this
    push_cast at this; linarith
  have xd : ∀ i, LinkedSegments.ex (cl (δ i)) = -LinkedSegments.ex (cl (α i)) := fun i =>
    LinkedSegments.ex_eq (hδ i).1 ((LinkedSegments.centralExponent_ex (gα i)).dual (hδ i).1 (dδ i))
  obtain ⟨e0, e1⟩ : cl (α' (0 : Fin 2)) = cl (δ (1 : Fin 2)) ∧ cl (α' (1 : Fin 2)) = cl (δ (0 : Fin 2)) :=
    S2.resolve_left fun e => by rw [show cl (α' (0 : Fin 2)) = cl (δ (0 : Fin 2)) from e.1, xd] at rel; linarith
  obtain ⟨f, hf⟩ := cl_eq.1 e0.symm
  have un : Un γ c := Fin.forall_fin_two.2 ⟨cα, (Fintype.card_congr f).symm.trans cα⟩
  rw [e0, xd] at rel
  have sp : ∀ {α : ∀ i, Rp (GLv (γ.B i) x.v)}, (∀ i, (α i).Good ∧ (glD x.v _).Cusp (α i).π) →
      LinkedSegments.ex (cl (α (0 : Fin 2))) ≠ LinkedSegments.ex (cl (α (1 : Fin 2))) → Sp α fun i => LinkedSegments.ex (cl (α i)) / Fintype.card (γ.B i) :=
    fun {α} h ne => hasSimpleCuspidalExponent_of_two_blocks rfl h (fun i => CE_ex_cl (h i).1 (ne_B γ i)) fun i j e => by
      simp only [un _, div_left_inj' c0.ne'] at e
      revert i j
      exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun e => absurd e ne⟩,
        Fin.forall_fin_two.2 ⟨fun e => absurd e.symm ne, fun _ => rfl⟩⟩
  have D := sp hα fun e => by rw [e] at rel; linarith
  have D' := sp hα' fun e => by rw [e0, e1, xd, xd] at e; linarith
  have red : ¬ IrrFn (ParabolicInducedSpace γ α 0) := fun i => ng (generic_subquotient_of_generic_induced G (BernsteinZelevinskyTheory.irr_fn.1 i) (generic_induced_of_cusp G hα) g Eα.subquotient_of_embedding)
  have red' : ¬ IrrFn (ParabolicInducedSpace γ α' 0) := fun i => by
    choose δ' hδ' dδ' using fun i => exists_cuspidal_dual (ne_B γ i) (gα' i) (hα' i).2
    obtain ⟨ρ3, g3, d3, Q3⟩ := BernsteinZelevinskyTheory.emb_dual gα' (fun i => (hδ' i).1) dδ' g' Eα'
    exact ng (generic_subquotient_of_generic_induced G (BernsteinZelevinskyTheory.irr_dual gα' (fun i => (hδ' i).1) dδ' (BernsteinZelevinskyTheory.irr_fn.1 i)) (generic_induced_of_cusp G hδ') g
      ⟨_, le_rfl, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _, quo_iso Q3 (ZelevinskyClassification.dual_uniq g' g3 g d3 (BernsteinZelevinskyTheory.dual_symm d))⟩)
  obtain ⟨q, q1, q2, q3⟩ := D.exists_surjective_jacquet_to_inducing g Eα fun _ => D.two emb_cusp un c1 rfl red g Eα
  obtain ⟨q', q1', q2', q3'⟩ := D'.exists_surjective_jacquet_to_inducing g' Eα' fun _ => D'.two emb_cusp un c1 rfl red' g' Eα'
  have hb : ∀ a b, γ.blk a ≤ γ.blk b ↔ om n c b ≤ om n c a := fun a b => by
    simp only [γ, BernsteinZelevinskyTheory.two, om]; split_ifs <;> simp
  have ru : unipotentRadicalGL (mu γ) (AdelicSymplecticBasics.Fv _ x.v) = unipotentRadicalGL (om n c) _ := rad_blk hb
  have du := pair_two q1 q1' q2 q2' b1 (fun y h w => map_eq_zero_of_mem_coinvariantKernel (fun u hu y => (b2 u (ru ▸ hu) w y).1) (q3 y h))
    (fun w h y => map_eq_zero_of_mem_coinvariantKernel (q := B.flip y) (fun u hu w => (b2 u (ru ▸ hu) w y).2) (q3' w h)) b3
  have fin : cl ((α (0 : Fin 2)).tw 1) = cl (α (1 : Fin 2)) := (cl_eq.2 ⟨f, ZelevinskyClassification.dual_uniq (gα' _) (good_reidx f (gα _)) (good_tw (gα _) 1)
    (BernsteinZelevinskyTheory.dual_symm (Red.dual_iso (ZelevinskyClassification.isDual_reidx f (dδ _)) (ZelevinskyClassification.sy hf))) du⟩).symm
  rcases S1 with ⟨a0, a1⟩ | ⟨a0, a1⟩
  · obtain ⟨f0, k0⟩ := cl_eq.1 a0
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, cl_eq.1 (Eq.trans (cl_eq.2 ⟨f0, ?_⟩).symm (fin.trans a1))⟩
    exact ZelevinskyClassification.tr (ZelevinskyClassification.reidx_twist_iso _ _ _) (ZelevinskyClassification.iso_tw _ k0)
  · exfalso
    have u2 : Un β c := fun i => by
      obtain ⟨f0, -⟩ := cl_eq.1 a0; obtain ⟨f1, -⟩ := cl_eq.1 a1
      have p0 := (Fintype.card_congr f0).trans (un _); have p1 := (Fintype.card_congr f1).trans (un _)
      obtain rfl | rfl : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by have := i.2; simp only [Fin.ext_iff]; omega
      exacts [p1, p0]
    obtain rfl := un.eq u2 c1
    obtain ⟨w, a, b⟩ := jacquetEigenvalue_nn (fun i => CE_ex_cl (hτ i).1 (ne_B γ i)) g E
    have m : ∀ i, (∑ a : γ.B i, mu γ a : ℤ) = -(i * (c : ℕ)) := fun i => by
      rw [Finset.sum_congr rfl (g := fun _ => -(i : ℤ)) fun a _ => by simp [mu, a.2]]; simp [un i, mul_comm]
    have k : ∀ g : Fin γ.r → ℝ, ∑ a, mu γ a * g (γ.blk a) = -((c : ℕ) * g (1 : Fin 2)) := fun g => by
      rw [← sum_blk, Finset.sum_congr rfl fun i _ => by rw [m i]]
      refine (Fin.sum_univ_two _).trans ?_
      show ((-(((0 : ℕ) : ℤ) * (c : ℕ)) : ℤ) : ℝ) * _ + ((-(((1 : ℕ) : ℤ) * (c : ℕ)) : ℤ) : ℝ) * _ = _
      simp
    rw [D.two emb_cusp un c1 rfl red g Eα a, NN, NN, Real.rpow_right_inj (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne', neg_inj, add_left_inj] at b
    have b := (k fun i => LinkedSegments.ex (cl (α i)) / Fintype.card (γ.B i)).symm.trans
      (b.trans (k fun i => LinkedSegments.ex (cl (τ i)) / Fintype.card (γ.B i)))
    rw [← show cl (α (0 : Fin 2)) = cl (τ (1 : Fin 2)) from a0, un, neg_inj, mul_div_cancel₀ _ c0.ne', mul_div_cancel₀ _ c0.ne'] at b
    rw [b] at rel; linarith
theorem cuspIrr : CuspIrr := fun x n β τ r2 h no => by_contra fun red => by
  obtain ⟨ψ, G⟩ := psi x
  have g := fun i => (h i).1
  have key : ∀ ρ : Rp (GLv (Fin n) x.v), ρ.Good → AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β τ 0) ρ → BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π := fun ρ a s => by_contra fun ng => by
    obtain ⟨γ, υ, hυ, E⟩ := emb_cusp a
    obtain ⟨e, he⟩ := perm h hυ a s E
    obtain ⟨i, j, -, f, k⟩ := nGen2 x n γ υ ρ ψ G ((Fin.equiv_iff_eq.1 ⟨e⟩).symm.trans r2) hυ a E ng
    obtain ⟨f1, k1⟩ := he _ i (e.apply_symm_apply i)
    obtain ⟨f2, k2⟩ := he _ j (e.apply_symm_apply j)
    obtain ⟨f3, k3⟩ := cl_eq.1 ((cl_eq.2 ⟨f1, ZelevinskyClassification.tr (ZelevinskyClassification.reidx_twist_iso _ _ _) (ZelevinskyClassification.iso_tw 1 k1)⟩).trans
      ((cl_eq.2 ⟨f, k⟩).trans (cl_eq.2 ⟨f2, k2⟩).symm))
    exact no _ _ f3 k3
  obtain ⟨ρ, a, E⟩ := BernsteinZelevinskyTheory.exists_sub g
  obtain ⟨T, e, i⟩ := (BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 E
  have hI : Inv (BernsteinZelevinskyTheory.BlockInducedRepresentation τ) (LinearMap.range T) := by rintro g _ ⟨y, rfl⟩; exact ⟨_, e g y trivial⟩
  obtain ⟨ρ', a', T', e', s, k⟩ := BernsteinZelevinskyTheory.exists_quo g hI fun z => red (BernsteinZelevinskyTheory.irr_fn.2 ⟨Submodule.nontrivial_iff_ne_bot.2 (ind_ne g),
    fun I hI => (a.2.2 (I.comap T) fun g y hy => by rw [Submodule.mem_comap, e g y trivial]; exact hI g _ hy).imp
      (fun w => by rw [← Submodule.map_comap_eq_of_surjective (LinearMap.range_eq_top.1 z) I, w]; simp)
      fun w => by rw [← Submodule.map_comap_eq_of_surjective (LinearMap.range_eq_top.1 z) I, w, Submodule.map_top, z]⟩)
  exact LinkedSegments.comp_ne G (productDatum_of_two_blocks r2 g) (key _ a E.subquotient_of_embedding) (key _ a' ⟨_, le_rfl, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _, BernsteinZelevinskyTheory.quo_of _ e' s⟩) e i e' s
    (LinearMap.ext fun y => k _ ⟨y, rfl⟩)
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory hiding shift Smooth Irred
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB LocalHarmonicAnalysis.Ja PiTensorProduct
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
variable {x : Pt} {n d k : ℕ} {s t : ℝ} {σ : Rp (GLv (Fin d) x.v)} {ρ : Rp (GLv (Fin n) x.v)} {β γ : Blocks n}
theorem twist_of_descendingSubmodule_embeds_cuspidal (c : SC σ) (h : IsDescendingProductSub σ ρ s) (n0 : 0 < n) {τ : ∀ i, Rp (GLv (γ.B i) x.v)}
    (hτ : ∀ i, (τ i).Good ∧ (glD x.v _).Cusp (τ i).π) (E : Emb (ParabolicInducedSpace γ τ 0) ρ) (k) : Tw σ (τ k) (s + (γ.rho k).re / d) := by
  obtain ⟨t, ce⟩ := exists_centralExponent_of_supercuspidal c
  have H := harishChandraAdmissibility_of_descendingSubmodule c ce h n0
  obtain ⟨g, β, τ0, h0, E0⟩ := h
  refine desc_of c ce (.refl _) (fun k => ?_) g E0.subquotient_of_embedding hτ E (fun μ z q => H _ _ _ (fun _ _ => id) q) k
  have := h0 k
  rwa [Un.rho fun k => (h0 k).card, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 c.1.ne')] at this
theorem jacE : JacquetSegmentEmbeddingCriterion := fun x n m k σ Δ β α h g => by
  have c := h.1
  let o := fun i => monoEquivOfFin (β.B i) rfl
  have io : ∀ i, AutomorphicRepresentationsGL.IsIsomorphicRep (reidx (o i).toEquiv (α i)) (reindexToFin (α i)) := fun i => ZelevinskyClassification.reidx_iso_reidx _ _ _
  refine ⟨fun E i => ?_, fun H => ?_⟩
  · choose β' υ hυ E' using fun i => emb_cusp (good_reidx (o i).toEquiv (g i))
    obtain ⟨γ, u, f, hr, L⟩ := stage' g o β' υ E'
    have T := twist_of_descendingSubmodule_embeds_cuspidal c (descendingSubmodule_of_isSeg h) (seg_pos h) (fun k => ⟨good_reidx (f k) (hυ _ _).1,
      cusp_of (ZelevinskyClassification.supercuspidal_reidx _ (sc_of (hυ _ _).2))⟩) (emb_le E L)
    have T' : ∀ j, Tw σ (υ i j) ((β.rho i).re / m + ((β' i).rho j).re / m) := fun j => by
      obtain ⟨k, hk⟩ := u.surjective ⟨i, j⟩
      have := (T k).rx (f k).symm
      rw [show reidx (f k).symm (reidx (f k) _) = _ from WhittakerTypeLFactors.reindex_reindex_symm₂ (f k).symm _, hr, Complex.add_re, add_div, zero_add] at this
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (show (⟨(u k).1, (u k).2⟩ : Σ i, Fin (β' i).r) = ⟨i, j⟩ from hk)
      exact eq_of_heq e ▸ this
    have un : Un (β' i) m := fun j => (T' j).card
    have p : 0 < Fintype.card (β.B i) := @Fintype.card_pos _ _ (ne_B β i)
    obtain ⟨j, hj⟩ : ∃ j, (β' i).r = j + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by have := un.mul; rw [e] at this; omega
    exact ⟨j, ZelevinskyClassification.seg_iso (io i) ((segmentDescendingSubmodule_holds x _ _ j σ _ _ c).2 ⟨by rw [← hj, mul_comm, un.mul], good_reidx _ (g i), _, _, T', E' i⟩)⟩
  · choose j hj using H
    choose β' υ T E' using fun i => ((segmentDescendingSubmodule_holds x _ _ _ σ _ _ c).1 (ZelevinskyClassification.seg_iso (ZelevinskyClassification.sy (io i)) (hj i))).2.2
    obtain ⟨γ, u, f, hr, L⟩ := stage' g o β' υ E'
    obtain ⟨ρ, a, E⟩ := BernsteinZelevinskyTheory.exists_sub g
    obtain ⟨t, ce⟩ := exists_centralExponent_of_supercuspidal c
    refine emb_iso E (IsDescendingProductSub.iso c ce ⟨a, γ, _, fun k => ?_, emb_le E L⟩ (descendingSubmodule_of_isSeg h))
    rw [hr, Complex.add_re, add_div, zero_add]
    exact (T _ _).rx (f k)
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
section
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL WeilDeligneTheory AutomorphicComparison
theorem z91 : ZelevinskySegmentUniqueQuotient := DescendingProductExponents.z91
theorem quasiSquareIntegrable_of_isSeg (x : Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)) :
    (∃ Δ : Sg x.v, IsSeg Δ.σ Δ.k (reindexToFin ρ)) → ∃ e, InD ρ e := fun ⟨_, h⟩ => by
  obtain ⟨e, δ, i⟩ := DescendingProductExponents.essentiallySquareIntegrable_of_isSeg h
  obtain ⟨δ', j⟩ := SquareIntegrableExponents.sq_reidx (Fintype.equivFin ι) δ
  exact ⟨e, δ', ZelevinskyClassification.tr (ZelevinskyClassification.sy (ZelevinskyClassification.reidx_reidx_iso _ (Fintype.equivFin ι) _)) (ZelevinskyClassification.tr (ZelevinskyClassification.iso_reidx_of_iso _ i) (ZelevinskyClassification.tr (ZelevinskyClassification.reidx_twist_iso _ _ _) (ZelevinskyClassification.iso_tw _ j)))⟩
end LocalHarmonicAnalysis
end
