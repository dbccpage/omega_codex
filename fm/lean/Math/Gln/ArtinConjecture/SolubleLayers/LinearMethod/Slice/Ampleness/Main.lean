import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.GreenPairs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.IndeterminateSlopes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BoundaryTwist
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {P : AnticyclotomicAxisPoint M κ}
  {y : Gen X} {T : SliceModulus D}
open Charts

theorem isPairs_sum {T'} (h : IsPairs (D := D) T' w) (n : ∀ i, (w i).w ∉ T.S) (k : IsPairs T z) (new : ∀ i s, (w i).w.char ≠ (z s).w.char) :
    IsPairs T (Sum.elim w z) := by
  refine ⟨Sum.rec h.deep k.deep, Sum.rec h.good k.good, Sum.rec n k.notMem, fun i j m => (Equiv.sumSumSumComm _ _ _ _).injective ?_⟩
  have e (i : (ι ⊕ σ) ⊕ ι ⊕ σ) : pairs D (Sum.elim w z) i = Sum.elim (pairs D w) (pairs D z) (Equiv.sumSumSumComm _ _ _ _ i) := by
    rcases i with (i | i) | i | i <;> rfl
  exact ((norm_pairs h.distinct).sum (norm_pairs k.distinct) (by rintro (a | a) _ ⟨i | i, rfl⟩ <;> simpa using new i a)).distinct _ _
    (by simpa only [e] using m)

theorem exists_stage (hM : M.Laws) (h : IsPairs T w) (l : ∀ i, G.Line D.toR (w i).w) : ∃ y : Gen X, Stage T w y := by
  obtain ⟨y, le, an, ps, a, mv, ⟨u, hu, g, hI, hK, ne⟩, tr⟩ := hM.exists_family h l
  refine ⟨y, le, an, fun i => ps (.inl i), fun u hu => ?_, u, fun k => hu (.inl k), ⟨g, hK⟩, hI, fun n pos (e : y.V.red (y.x.tw.ch g) ^ n = 1) => ?_⟩
  · obtain ⟨g, hD, hK, ne⟩ := mv u hu
    obtain ⟨H, hH⟩ := Polynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := X.𝔓)) (X.V ⟨g, hK⟩).charpolyRev
    refine ⟨⟨g, hK⟩, H, hD, hH, fun b e => ?_⟩
    have := tr g hK ne (H.comp (.C (D.branch X.Λ b ⟨g, hK⟩).1 * .X)) (by
      rwa [Polynomial.hom_eval₂, Polynomial.eval₂_comp, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, D.map_branch]) 0
    rw [Polynomial.comp_C_mul_X_coeff, pow_zero, mul_one, ← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, hH,
      Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev] at this
    exact one_ne_zero this
  · simpa [pos.ne, ← y.axis] using tr g hK ne (1 - .X ^ n) (by simp [e]) 0

theorem sq_mem (l : G.Line D.toR v.w) (gd : D.Good v.w) (d : v.IsDeep D.K) : v.φ * v.φ ∈ D.K1 := by
  have hK := d.isFrob.mem
  rcases l.kind with ⟨q, g, hg, e⟩ | ⟨-, φ, hφ, a | a⟩
  · exact (q.not_good ((D.good_smul (D.K_le_F hg)).1 (e ▸ gd))).elim
  · have : v.φ ∈ D.K1 := by simpa using mul_mem a.1 (G.Base.frob_K1 hφ d.isFrob)
    exact mul_mem this this
  have := (D.mem_Kω.mp (D.K1_le_Kω (G.Base.frob_K1 hφ d.isFrob))).2
  rw [map_mul, map_inv, inv_mul_eq_one, a.1] at this
  exact D.mem_K1.mpr ⟨D.mem_Kω.mpr ⟨mul_mem hK hK, by simp⟩, by simp [D.rot_mul _ (D.K_le_F hK) _ (D.K_le_F hK), ← this]⟩

theorem exists_slope {a : Finset (σ ⊕ σ) → κ} (h : a .univ ≠ 0) : ∃ s : σ → κ, G.ev a (Sum.elim s (-s)) ≠ 0 := by
  by_contra! k
  have : ∑ J, Polynomial.monomial J.card (a J * ∏ i ∈ J, Sum.elim (1 : σ → κ) (-1 : σ → κ) i) = 0 := Polynomial.funext fun x => by
    rw [Polynomial.eval_zero, ← k fun _ => x, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Polynomial.eval_monomial, mul_assoc, Finset.prod_mul_pow_card]
    congr 2; ext (i | i) <;> simp
  have := congrArg (·.coeff (Fintype.card (σ ⊕ σ))) this
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.card_eq_iff_eq_univ] at this
  simp [h] at this

variable (p) in
theorem transfer [IsAlgClosed κ] {K : Type} [Field K] [CharP K p] {ν : Bool → Type} [∀ b, Fintype (ν b)] [∀ b, DecidableEq (ν b)] {c : ∀ b, ν b → ν b} {r}
    (g : MvPolynomial (Σ b, Bool × Finset (ν b)) ℤ) (H : ∀ b, G.Pair (ν b) K) (hH : ∀ b, SkewPair (c b) r (H b))
    (h : ∀ H : ∀ b, G.Pair (ν b) κ, (∀ b, SkewPair (c b) r (H b)) → g.aeval (fun x => pminor (H x.1 x.2.1) x.2.2) = 0) :
    g.aeval (fun x => pminor (H x.1 x.2.1) x.2.2) = 0 := by
  let := ZMod.algebra K p
  let := ZMod.algebra κ p
  let I := Σ b, Bool × ν b × ν b
  let f : MvPolynomial I (ZMod p) := g.aeval fun x => pminor (.of fun i j => .X ⟨x.1, x.2.1, i, j⟩) x.2.2
  have e {K : Type} [Field K] [Algebra (ZMod p) K] (a : I → K) : f.aeval a = g.aeval fun x => pminor (.of fun i j => a ⟨x.1, x.2.1, i, j⟩) x.2.2 := by
    refine (G.Base.map_aeval' (MvPolynomial.aeval (R := ZMod p) a).toRingHom _ g).trans ?_
    simp only [G.Base.map_pminor']; simp [Matrix.map]
  let a (x : I) := G.ents (H x.1) x.2
  have := RingHom.ker_isPrime (MvPolynomial.aeval (R := ZMod p) a)
  refine (e a).symm.trans <| (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := κ) (RingHom.ker (MvPolynomial.aeval (R := ZMod p) a))).le
    fun a' k => (e a').trans (h (fun b e => .of fun i j => a' ⟨b, e, i, j⟩) fun b => ?_)
  have sp : Spec a a' := fun q hq => (MvPolynomial.aeval_map_algebraMap (ZMod p) a' q).symm.trans
    (k _ ((MvPolynomial.aeval_map_algebraMap (ZMod p) a q).trans hq))
  obtain ⟨S, s⟩ := G.TwistRankBound.Sp.of_spec sp
  have m (e : Bool) : S.M (H b e) (.of fun i j => a' ⟨b, e, i, j⟩) := fun i j => s ⟨b, e, i, j⟩
  refine ⟨fun e i j => eq_neg_of_add_eq_zero_left ?_, ((m _).sub (m _)).rank_le.trans (hH b).rank⟩
  simpa using sp (.X ⟨b, e, c b j, c b i⟩ + .X ⟨b, e, i, j⟩) (by simp [a, G.ents, (hH b).skew e i j])

theorem passes_red (h : y.x.Passes v) : (red y).Passes v := passes_congr h y.V.red h.deep h.notMem (Polynomial.map_map y.x.tw.coef y.V.red _).symm rfl

theorem red_poly {t} (h : (M.sys t b .K).Through y.x.tw w) (u : IsUnit ((M.sys t b .K).val y.x.tw)) (J) :
    y.V.red ((M.sys t b .K).poly y.x.tw w J) = (M.sys t b .K).kurihara₂ (red y).tw w J / (M.sys t b .K).kurihara₂ (red y).tw w ∅ := by
  rw [show (M.sys t b .K).kurihara₂ (red y).tw w = _ from h.kuriharaNumber_map y.V.red, Function.comp_apply, Function.comp_apply, h.kuriharaNumber_empty,
    eq_div_iff (u.map _).ne_zero, ← map_mul, mul_comm, KuriharaNumbers.Sys.poly, Ring.mul_inverse_cancel_left _ _ u]

namespace Stage
variable (h : Stage T w y) (hM : M.Laws) {i₀ : ι} (pv : Pivot D (w i₀)) (hw : IsPairs T w)

abbrev pnt : AnticyclotomicAxisPoint M y.V.κ := ⟨red y, hM, anti_map h.anti _, y.axis, h.sound, _, pv, passes_red (h.passes i₀)⟩

include hw

theorem step (tz : (h.pnt hM pv).Tests F z) (mem : ∀ i, (w i).w ∈ F) : ∃ y' : Gen X, Stage T w y' ∧
    (∀ t b, (M.sys t b .K).val (red y).tw ≠ 0 → (M.sys t b .K).val (red y').tw ≠ 0) ∧
    ∀ s : σ → y.V.κ, ∃ S : G.TwistRankBound.Sp y'.V.κ y.V.κ, ∀ {t b} {ν : Type} [Fintype ν] [DecidableEq ν] {W : ν → Marked p},
      (M.sys t b .K).Through (red y).tw (Sum.elim W (pairs D z)) → (∀ i, (∃ q : D.Probe, W i = q.toMarked) ∨ ∃ a, W i = pairs D w a) →
      ∃ u, ∃ c ≠ 0, ∀ J, S.R (u * (M.sys t b .K).kurihara₂ (red y').tw W J) (c * slopeData ((M.sys t b .K).kurihara₂ (red y).tw (Sum.elim W (pairs D z))) s J) := by
  obtain ⟨y', st, k⟩ := h.absorb hM (isPairs_sum hw (fun i => (h.passes i).notMem) tz.isPairs fun i s => tz.new s _ (mem i))
  refine ⟨y', st, fun t b n => ?_, k⟩
  obtain ⟨S, k⟩ := k 0
  have th := AnticyclotomicAxisPoint.through (P := h.pnt hM pv) (b := b) (norm_lines (q := Empty.elim) nofun tz.isPairs).distinct (Sum.rec nofun (tz.thr b)) t
  obtain ⟨u, c, c0, k⟩ := k th nofun
  refine (AnticyclotomicAxisPoint.through (P := st.pnt hM pv) (ι := Empty) (fun i => i.elim) (fun i => i.elim) t).kuriharaNumber_empty.symm.trans_ne
    (right_ne_zero_of_mul ((k ∅).ne_zero (mul_ne_zero c0 ?_)))
  simpa [G.ev, zero_pow_eq] using th.kuriharaNumber_empty.trans_ne n

include h hM pv

theorem exists_reg (sg : M.Sign) (tr : M.IsTrue) : ∃ y : Gen X, Stage T w y ∧ ∀ t b, (M.sys t b .K).val (red y).tw ≠ 0 := by
  suffices ∀ I : Finset (Bool × Bool), ∃ y : Gen X, Stage T w y ∧ ∀ i ∈ I, (M.sys i.1 i.2 .K).val (red y).tw ≠ 0 from
    (this .univ).imp fun _ k => ⟨k.1, fun t b => k.2 (t, b) (Finset.mem_univ _)⟩
  refine Finset.induction ⟨y, h, nofun⟩ ?_
  rintro ⟨t, b⟩ I - ⟨y, h, ih⟩
  obtain ⟨C⟩ := (h.pnt hM pv).nonempty_cond tr b
  obtain ⟨m, hm, q, σ, _, _, z, tz, ne⟩ := C.exists_kurihara_ne_zero t (bdd_range fun i => (w i).w)
  obtain ⟨y', st, keep, k⟩ := h.step hM pv hw tz fun i => ⟨i, rfl⟩
  refine ⟨y', st, (Finset.forall_mem_insert _ _ _).2 ⟨?_, fun i m => keep _ _ (ih i m)⟩⟩
  obtain ⟨s, hs⟩ := exists_slope (a := fun J => (M.sys t b .K).kurihara₂ (red y).tw (Sum.elim (fun i => (q i).toMarked) (pairs D z)) (.disjSum .univ J)) ne
  obtain ⟨S, k⟩ := k s
  have d : Distinct D.K fun i => (q i).w := fun _ _ _ => by omega
  obtain ⟨u, c, c0, k⟩ := k (AnticyclotomicAxisPoint.through (P := h.pnt hM pv) (b := b) (norm_lines d tz.isPairs).distinct
    (Sum.rec (fun _ => AnticyclotomicAxisPoint.thr_toMarked _ _ b) (tz.thr b)) t) fun i => .inl ⟨_, rfl⟩
  replace k := right_ne_zero_of_mul ((k .univ).ne_zero (mul_ne_zero c0 hs))
  have th := AnticyclotomicAxisPoint.through d (fun i => (st.pnt hM pv).thr_toMarked (q i) b) t
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact th.kuriharaNumber_empty.symm.trans_ne k
  · exact (k ((th.kuriharaNumber_comp (.punit 0) .univ).symm.trans (hM.kur_toMarked_univ_eq_zero sg (st.pnt hM pv).anti (st.pnt hM pv).near (q 0) t b))).elim

theorem exists_full (fl : M.Flips) (tr : M.IsTrue) (reg : ∀ t b, (M.sys t b .K).val (red y).tw ≠ 0) {ν : Bool → Type} (_ : ∀ b, Fintype (ν b))
    (_ : ∀ b, DecidableEq (ν b)) (W : ∀ b, ν b → Marked p) (c : ∀ b, ν b → ν b) (n : ∀ b, Norm D (W b) (c b)) (t : ∀ b i, (h.pnt hM pv).PassesThroughLine₂ b (W b i))
    (hW : ∀ b i, (∃ q : D.Probe, W b i = q.toMarked) ∨ ∃ a, W b i = pairs D w a) : ∃ y : Gen X, Stage T w y ∧ M.Reg y.x ∧
      (∀ t b, (M.sys t b .K).Through y.x.tw (W b)) ∧ ∀ H : ∀ b, G.Pair (ν b) y.V.κ, (∀ b, SkewPair (c b) (rk D.toR D.K) (H b)) →
      Spec (fun x : Σ b, Bool × Finset (ν b) => y.V.red ((M.sys x.2.1 x.1 .K).poly y.x.tw (W x.1) x.2.2)) fun x => pminor (H x.1 x.2.1) x.2.2 := by
  have C (b : Bool) := (((h.pnt hM pv).nonempty_cond tr b).some.nonempty_green fl (reg · b)).some
  obtain ⟨m, z, tz, dom⟩ := AnticyclotomicAxisPoint.exists_dominant C n t (bdd_union (bdd_range fun i => (w i).w) (bdd_range fun i : Σ b, ν b => (W _ i.2).w))
    fun b i => .inr ⟨⟨b, i⟩, rfl⟩
  obtain ⟨y', st, keep, k⟩ := h.step hM pv hw tz fun i => .inl ⟨i, rfl⟩
  have reg' : M.Reg y'.x := fun t b => (y'.V.isUnit_iff _).2 (keep t b (reg t b))
  have th (e b : Bool) : (M.sys e b .K).Through y'.x.tw (W b) := hM.through_K (fun i => by
    obtain ⟨q, e⟩ | ⟨a, e⟩ := hW b i <;> rw [e]
    exacts [hM.passes_toMarked_of_ch_eq_one y'.near (st.anti.thru {q} q (by simp)), hM.passes_pairs st.anti st.passes a]) (n b).distinct (fun e i => (t b i).split e) e
  refine ⟨y', st, reg', th, fun H hH => ?_⟩
  refine fun g hg => transfer p g H hH (dom g fun s ne => ?_)
  obtain ⟨S, k⟩ := k s
  refine S.spec (fun ⟨b, e, J⟩ => ?_) g hg
  have d := ((n b).sum tz.norm fun a v ⟨i, e⟩ => tz.new' a v (.inr ⟨⟨b, i⟩, e⟩)).distinct
  have t' : ∀ i, (h.pnt hM pv).PassesThroughLine₂ b (Sum.elim (W b) (pairs D z) i) := Sum.rec (t b) (tz.thr b)
  obtain ⟨u, a, a0, k⟩ := k (AnticyclotomicAxisPoint.through d t' e) (hW b)
  have l (v : y.V.κ) (a : Finset (ν b ⊕ _) → y.V.κ) (J) : slopeData (fun J => v * a J) s J = v * slopeData a s J := by
    simp only [slopeData, G.ev, Finset.mul_sum, mul_assoc]
  rw [show (M.sys e b .K).kurihara₂ (red y).tw _ = _ from funext ((C b).kurihara_eq_val_mul_principalMinor t' d e)] at k
  simp only [l, ← mul_assoc] at k
  replace a0 := mul_ne_zero a0 (reg e b)
  have n0 := mul_ne_zero a0 (ne b e)
  have := (k J).div (k ∅) n0
  rwa [mul_div_mul_left _ _ a0, mul_div_mul_left _ _ (left_ne_zero_of_mul ((k ∅).ne_zero n0)), ← red_poly (th e b) (reg' e b)] at this

theorem exists_full₂ (fl : M.Flips) (tr : M.IsTrue) (reg : ∀ t b, (M.sys t b .K).val (red y).tw ≠ 0) {ν : Type} [Fintype ν] [DecidableEq ν]
    {q : ν → D.Probe} (d : Distinct D.K fun i => (q i).w) {c} (n : Norm D z c) (t : ∀ i, (h.pnt hM pv).PassesThroughLine₂ false (z i))
    (hz : ∀ i, (∃ q : D.Probe, z i = q.toMarked) ∨ ∃ a, z i = pairs D w a) : ∃ y : Gen X, Stage T w y ∧ M.Reg y.x ∧
      (∀ t, (M.sys t false .K).Through y.x.tw z) ∧ ∀ (H : G.Pair σ y.V.κ) (H' : G.Pair ν y.V.κ), SkewPair c (rk D.toR D.K) H → SkewPair id (rk D.toR D.K) H' →
      Spec (Sum.elim (fun x : Bool × _ => y.V.red ((M.sys x.1 false .K).poly y.x.tw z x.2))
        fun x : Bool × _ => y.V.red ((M.sys x.1 true .K).poly y.x.tw (fun i => (q i).toMarked) x.2)) (Sum.elim (G.polys H) (G.polys H')) := by
  let I : Bool → Type := Bool.rec σ ν
  obtain ⟨y, h, reg, th, full⟩ := h.exists_full hM pv hw fl tr reg (ν := I) (Bool.rec ‹Fintype σ› ‹Fintype ν›)
    (@Bool.rec (fun b => DecidableEq (I b)) ‹DecidableEq σ› ‹DecidableEq ν›) (@Bool.rec (I · → _) z fun i => (q i).toMarked)
    (@Bool.rec (fun b => I b → I b) c id) (by rintro (_ | _); exacts [n, norm_toMarked_of_distinct d])
    (by rintro (_ | _) i; exacts [t i, AnticyclotomicAxisPoint.thr_toMarked _ (q i) _]) (by rintro (_ | _) i; exacts [hz i, .inl ⟨q i, rfl⟩])
  refine ⟨y, h, reg, (th · false), fun H H' k k' => ?_⟩
  have := (full (@Bool.rec (fun b => G.Pair (I b) _) H H') (by rintro (_ | _); exacts [k, k'])).comp
    (Sum.elim (fun x : Bool × Finset σ => ⟨false, x⟩) fun x : Bool × Finset ν => ⟨true, x⟩)
  refine this.congr ?_ ?_ <;> rintro (x | x) <;> rfl

end Stage

theorem AK_eq_sys_poly (hM : M.Laws) (an : y.x.Anti) {Q} (sp : (⊤ : D.Layer).Splits Q) (b t : Bool) :
    M.BaseFieldPolynomials b y.x Q t = (M.sys t b .K).poly y.x.tw fun q : Q => q.1.toMarked := by
  have a : At b .K y.x 1 (lnK Q) := at_K (L := .K D.toR) ⟨sp.1, fun _ _ => inf_le_right⟩ (an.thru Q) b
  rw [Meas.BaseFieldPolynomials, hM.A_eq y.near a t fun _ => rfl, funext SliceInductiveStep.mark_K, SliceInductiveStep.to_K, KuriharaNumbers.BoundaryTwist.mul_one]

theorem _root_.ArtinSoluble.L.SliceTheory.Meas.Laws.ample (hM : M.Laws) (sg : M.Sign) (fl : M.Flips) (tr : M.IsTrue) : M.Ample := by
  intro T Q σ _ _ z sp hz l
  obtain ⟨v, pv, new⟩ := exists_pivot D (bdd_union T.lv.level.finite (bdd_range fun s => (z s).w))
  have hw : IsPairs T (Sum.elim z fun _ : Unit => v) := by
    refine isPairs_sum hz hz.notMem ⟨fun _ => pv.deep, fun _ => pv.good, fun _ h => new _ (.inl h) rfl, ?_⟩ fun i _ => new _ (.inr ⟨i, rfl⟩)
    rintro (_ | _) (_ | _) m
    exacts [rfl, (pv.good.c_notMem_prime m).elim, (pv.good.c_notMem_prime (G.PlaceDescent.mem_prime_symm m)).elim, rfl]
  obtain ⟨y, h⟩ := exists_stage hM hw (Sum.rec (fun i => (l i).1) fun _ =>
    ⟨pv.deep.deep, fun h => new _ (.inl (T.R_subset h)) rfl, .inr ⟨pv.good, _, pv.deep.isFrob, .inl ⟨pv.K1, pv.inj⟩⟩⟩)
  obtain ⟨y, h, reg⟩ := h.exists_reg hM (i₀ := .inr ()) pv hw sg tr
  have d : Distinct D.K fun q : Q => q.1.w := fun i j a => Subtype.ext (sp.1 _ i.2 _ j.2 a)
  have t (i : σ) : (h.pnt hM (i₀ := .inr ()) pv).PassesThroughLine₂ false (z i) := ⟨passes_red (h.passes (.inl i)), (l i).2, sq_mem (l i).1 (hz.good i) (hz.deep i), nofun⟩
  obtain ⟨y, h, reg, th, full⟩ := h.exists_full₂ hM (i₀ := .inr ()) pv hw fl tr reg d (z := lines Q z) (norm_lines d hz)
    (by rintro (q | i | i); exacts [AnticyclotomicAxisPoint.thr_toMarked _ q.1 _, t i, (t i).conj])
    (by rintro (q | i | i); exacts [.inl ⟨q, rfl⟩, .inr ⟨.inl (.inl i), rfl⟩, .inr ⟨.inr (.inl i), rfl⟩])
  refine ⟨y, h.le, h.anti, reg, hM.passes_pairs h.anti (z := z) fun i => h.passes (.inl i), fun H hH => ?_, fun H hH => ?_⟩
  swap; · simpa only [Sum.elim_inl] using (full H 0 hH ⟨fun _ _ _ => by simp, by simp [G.diff]⟩).comp Sum.inl
  obtain ⟨A, hA, eA⟩ := G.Sk.exists_extension (norm_lines d hz).invol Sum.inl_injective (fun _ => rfl) (hH false)
  refine ((full A _ hA (hH true)).comp fun x : Bool × Bool × Finset Q => cond x.1 (.inr x.2) (.inl (x.2.1, x.2.2.map .inl))).congr ?_ ?_ <;>
    rintro ⟨_ | _, t, J⟩ <;> simp only [cond_true, cond_false, Sum.elim_inl, Sum.elim_inr, AK_eq_sys_poly hM h.anti sp]
  · rw [KuriharaNumbers.Sys.poly, KuriharaNumbers.Sys.poly, ← (th t).kuriharaNumber_comp]; rfl
  · rw [← eA, Finset.map_eq_image]; exact congrFun (G.part_pminor_eq_pminor_submatrix Sum.inl_injective _) J

end ArtinSoluble.L.SliceTheory.SliceAmpleness
