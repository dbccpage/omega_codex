import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.DictionaryDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.BasicCase
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Tangent
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : Rep p n R} {Y : ParallelSolutionData M n R}
open RankInduction₂ LocalAtP

theorem Hyp.far (h : IsPBase 0 A 𝔭 X) : ∀ᶠ S in RankInduction₂.far A, ∀ (R : Type) [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] P (Z : Rep p n R),
    IsZForm S (parallelLocus 0 𝔭 {} S) P Z → Hyp S A X 𝔭 P Z :=
  ((Lo.eventually_far_un h).and far_isLevel).mono fun _ k _ _ _ _ _ _ z => ⟨z, h, k.2.1, ThinLocus.isLocus k.1⟩

private theorem prime_symm {v w : Place p} {H} (m : v ∈ w.prime H) : w ∈ v.prime H := Place.prime_eq_of_mem m ▸ w.mem_prime_self H
private theorem cls_of_prime {v w : Place p} (a : w ∈ A.set) (m : v ∈ w.prime D.F) : v ∈ A.set := let ⟨g, m, e⟩ := m; e ▸ A.stable g m w a

private theorem exists_tame {w} (m : w ∈ tames S) : ∃ v : TamePrime D.K, v.1.place ∈ w.prime D.F :=
  ⟨⟨D.K.prime w, by rw [Gal.Wild, ← D.K.mover_smul]; exact mt ((Gal.wildLev D.K).smul_mem_iff (D.K.mover_mem w)).1 m.2⟩, _, D.K_le_F (D.K.mover_mem w), D.K.mover_smul w⟩

variable (h : Hyp S A X 𝔭 P Z)
include h

theorem Hyp.ring : IsDomain R ∧ CharZero R ∧ PComplete p R ∧ Finite (ResidueField R) ∧ (∀ r : R, ∃ a : ℤ, r - a ∈ maximalIdeal R) ∧ ∀ j, P.t j ≠ 0 := GenericTangent.ring h

namespace DensityDictionary

theorem cls {w} (m : w ∈ tames S) : w ∈ A.set := (h.level.mem w m.1).resolve_left m.2

theorem chart (v : TamePrime D.K) : P.r (Gal.tau v.1) = 1 + orderPolyShift P.t (P.η v) (P.r (Gal.frob v.1)) := by
  simpa only [Pl.mul, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, orderPolyShift] using (GenericTangent.good h).pl.chart v

theorem isParallelRep_plainSolution : IsPr D.k S.set P.t P.r := have := h.ring.2.2.1; PlainSolution.isParallelRep_of_pComplete (GenericTangent.good h)

theorem has {w I} {v : TamePrime D.K} (a : w ∈ A.set) (m : v.1.place ∈ w.prime D.F) (k : ∀ i, P.η v i ∈ I) : ChartTransfer₂.Has P.t P.r I w :=
  (ChartTransfer₂.has (isParallelRep_plainSolution h) (cls_of_prime a m) (Gal.isTau_tau v.2).1 (Gal.frob_mem v.1) (chart h v) k).move (isParallelRep_plainSolution h) (cls_of_prime a m) (prime_symm m)

theorem unique {w φ a b} (m : w ∈ tames S) (hφ : w.IsFrob D.K.G φ) (e : orderPolyShift P.t a (P.r φ) = orderPolyShift P.t b (P.r φ)) : a = b := by
  have := h.ring.1
  obtain ⟨v, k⟩ := exists_tame m
  have c := cls_of_prime (cls h m) k
  refine (has h (cls h m) k fun i => h.small (.inl (.η v i))).inj (isParallelRep_plainSolution h) c (cls h m) (prime_symm k) (Gal.frob_mem v.1) ?_ hφ (by rw [ChartTransfer₂.orderPoly_eq_of_orderPolyShift, ChartTransfer₂.orderPoly_eq_of_orderPolyShift, e])
  have pr := h.locus.min.1.1
  have sep := (h.isBase.toIsBig.mono pr h.locus.le).sep v.1 c
  obtain ⟨f, inj, e⟩ := h.emb
  obtain ⟨κ, _, f, inj, sep⟩ : ∃ (κ : Type) (_ : Field κ) (f : R →+* κ), Function.Injective f ∧ ((P.map f).charpoly 0 (Gal.frob v.1)).Separable := by
    generalize parallelLocus 0 𝔭 {} S = 𝔓 at *
    let j := algebraMap (PlainUniversalRing O D Empty n ⧸ 𝔓) (FractionRing (PlainUniversalRing O D Empty n ⧸ 𝔓))
    have e : P.map (j.comp f) = atP 𝔓 := congrArg (Pl.map j) e
    exact ⟨_, inferInstance, j.comp f, (IsFractionRing.injective _ _).comp inj, by rwa [e]⟩
  refine ChartTransfer₂.orderPoly_injective_of_separable f inj ?_
  have sc (l : Empty → κ) (y : Mat n κ) : scale 0 l y = y := by ext; simp [scale]
  rw [Pl.charpoly, sc] at sep
  rwa [← Matrix.charpoly_map, Gal.map_toMat]

theorem span_le {w τ φ η η'} (m : w ∈ tames S) (hτ : τ ∈ w.I) (hφ : w.IsFrob D.K.G φ) (e : P.r τ = 1 + orderPolyShift P.t η (P.r φ)) (sm : ∀ i : Fin (n + 1), η' i ∈ maximalIdeal R)
    (k : ChartTransfer₂.Has P.t P.r (.span (.range η')) w) : Ideal.span (.range η) ≤ .span (.range η') := by
  obtain ⟨a, l, e'⟩ := k.chart (isParallelRep_plainSolution h) (cls h m) (span_range_le.2 sm) hφ hτ
  rwa [unique h m hφ (add_left_cancel (e.symm.trans e')), span_range_le]

omit h in
theorem exists_index {v : M.V → WildPrime D.K} {g : M.V → 𝔾 p} (m : ∀ i, g i ∈ D.k) (e : ∀ i, g i • (base D (v i)).1.place = M.w i) (u) : ∃ i, base D (v i) = base D u := by
  obtain ⟨i, a, ma, k⟩ := M.wild.surj _ u.2
  exact ⟨i, (Lo.base_base _).symm.trans (Smo.base_eq (D.F.mul_mem ma (m i).1) (by rwa [mul_smul, e]))⟩

theorem spans (k : IsMarkingDictionary P Y) : Y.Spans := fun 𝔞 mp t x j η r mr => by
  by_cases ne : 𝔞 = ⊤
  · simp [ne]
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := 𝔞))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := 𝔞))
  choose v g m e hj using k.j
  simp only [ThinLocus.near_iff, k.t, k.x, hj] at t x j
  have e := PlainSolution.ext ((GenericTangent.good h).map (Ideal.Quotient.mk 𝔞)) PlainSolution.good_zero (funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (t i)) (fun g m => (x g m).trans (add_zero _).symm)
    (fun u => by
      obtain ⟨i, e⟩ := exists_index m e u
      have := j i; rw [Gal.map_orderMul, x _ (m i), Gal.one_orderMul, e] at this
      exact this.trans (add_zero _).symm)
    fun u m => let ⟨i, m⟩ := M.tame.surj _ ⟨m, u.2⟩; funext fun a => Ideal.Quotient.eq_zero_iff_mem.2 (span_range_le.1 ((k.η i u m).le.trans (span_range_le.2 (η i))) a)
  obtain ⟨a, e⟩ := GenericTangent.const h (Ideal.Quotient.mk 𝔞) (fun c => by rw [← Pl.co_map, e, Pl.co_of]) r
  have m : a ∈ maximalIdeal _ := fun u => map_nonunit (Ideal.Quotient.mk 𝔞) r mr (e ▸ (u.map _).map _)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
  rw [← Ideal.Quotient.eq_zero_iff_mem, e, Ideal.Quotient.eq_zero_iff_mem]
  exact 𝔞.mem_of_dvd (map_dvd _ m) (by simpa)

end DensityDictionary

theorem Hyp.exists_isMarkingDictionary_frames_spans (M : Mark D S) : ∃ Y : ParallelSolutionData M n R, IsMarkingDictionary P Y ∧ Frames Y Z ∧ Y.Spans := by
  have G := GenericTangent.good h
  have pr := DensityDictionary.isParallelRep_plainSolution h
  have ex (i) : ∃ v, ∃ g ∈ D.k, g • (base D v).1.place = M.w i := by
    obtain ⟨v, g, m, e⟩ := ThinLocus.exists_wp D (M.wild.mem i)
    refine ⟨v, g * carry D v, D.k.mul_mem (D.K_le_k m) ⟨(Lo.carry_spec v).1, (Lo.carry_E v).2 ?_⟩, by rwa [mul_smul, (Lo.carry_spec v).2]⟩
    simpa [Gal.up] using (PlainSolution.smul_P (D.K.le m)).1 (e ▸ M.up i)
  choose v g m e using ex
  have ex (i) : ∃ c, PlainSolution.IsFlaggedFrame D P.t P.r c (M.w i) (triangularAlgebraMul P.t (P.r (g i)) (P.j (base D (v i))).y) := let ⟨_, k⟩ := PlainSolution.fl G _ (Lo.up_base (v i)); ⟨_, e i ▸ k.smul pr.1 (m i)⟩
  choose c fl using ex
  have a (i) := DensityDictionary.cls h (M.tame.mem i)
  choose η ηm ch using fun i => (DensityDictionary.has h (I := maximalIdeal R) (a i) (exists_tame (M.tame.mem i)).choose_spec fun a => h.small (.inl (.η _ a))).chart pr (a i) le_rfl (M.isFrob i) (M.isTau i).1.1
  have k : IsMarkingDictionary P (⟨P.t, P.r, fun i => triangularAlgebraMul P.t (P.r (g i)) (P.j (base D (v i))).y, c, η⟩ : ParallelSolutionData M n R) :=
    ⟨⟨pr, fun j => h.small (.inl (.loc (.t j))), fun i => (fl i).near, ηm, fun i => (fl i).loc, fun i => (fl i).frame, ch⟩, rfl, rfl, fun i => ⟨_, _, m i, e i, rfl⟩, fun i u mu => le_antisymm
      (DensityDictionary.span_le h ⟨let ⟨g, m, e⟩ := mu; e ▸ M.stable g m _ (M.tame.mem i).1, u.2⟩ (Gal.isTau_tau u.2).1.1.1 (Gal.isFrob_frob _) (DensityDictionary.chart h u) (ηm i)
        ((ChartTransfer₂.has pr (a i) (M.isTau i) (M.isFrob i).mem_D (ch i) (span_range_le.1 le_rfl)).move pr (a i) mu))
      (DensityDictionary.span_le h (M.tame.mem i) (M.isTau i).1.1 (M.isFrob i) (ch i) (fun a => h.small (.inl (.η u a))) (DensityDictionary.has h (a i) mu (span_range_le.1 le_rfl)))⟩
  refine ⟨_, k, ⟨h.t, h.x, fun i a ma => ?_, fun i a ma => ?_⟩, DensityDictionary.spans h k⟩
  all_goals dsimp only; have mm := D.k.mul_mem ma (m i); have mE : a * g i ∈ D.E.E := mm.2
  · obtain ⟨b, tr, k⟩ := PlainSolution.flags G h.isRep h.t h.x (fun v => (h.j v).1) (v i) mm.1
    exact ⟨b, by simpa [mE] using tr, by rwa [mul_smul, e, star_of_mem mE, pr.mul _ ma _ (m i), Gal.orderMul_assoc _ (P.r a)] at k⟩
  obtain ⟨b, tr, k⟩ := PlainSolution.flags G h.isRep h.t h.x (fun v => (h.j v).1) (v i) (D.F.mul_mem D.c_mem mm.1)
  rw [mul_smul, mul_smul, e, PlainSolution.r_mul G D.c_mem mm.1, G.pl.junk (complexConjugation p) (by simp), Gal.one_orderMul, ← isAssociativeExponents_zero.star_star (isAssociativeExponents_zero.unit_of_res (PlainSolution.j_near G _)), star_of_mem mE,
    ← PlainSolution.st_mul (PlainSolution.r_near G _) (PlainSolution.j_near G _)] at k
  rw [k, ← Gal.orderMul_assoc _ (P.r a), ← pr.mul _ ma _ (m i), Gal.orderMul_transpose, Gal.orderMul_assoc, PlainSolution.st_c (PlainSolution.near_mul (PlainSolution.r_near G _) (PlainSolution.j_near G _)), Gal.orderMul_one]
  exact fun i j o => tr j i (by simpa [Gal.Out, mul_mem_cancel_right mE, ChartTransfer₂.c_E] using o)

theorem Hyp.tangent (k : IsMarkingDictionary P Y) {B : Type} [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)] [Algebra ℤ_[p] B] (f : B →ₐ[ℤ_[p]] R) [IsLocalHom f]
    {Y' : ParallelSolutionData M n B} (sl : Y'.AtLim) (t : f ∘ Y'.t = Y.t) (x : ∀ g ∈ D.k, (Y'.x g).map f = Y.x g) (j : ∀ v, (Y'.j v).map f = Y.j v) :
    ∃ (e : ℕ) (y : Fin e → B), ↑(e + 1) ≤ ringKrullDim R ∧ ∀ d, Flag.Der f.toRingHom d → (∀ a, d (y a) = 0) →
      (∀ j, d (Y'.t j) = 0) ∧ (∀ g ∈ D.k, ∀ i k, d (Y'.x g i k) = 0) ∧ (∀ v i k, d (Y'.j v i k) = 0) ∧
      (∀ v, ∀ g ∈ (M.w v).D ⊓ D.k, ∀ i k, d (Y'.c v g i k) = 0) ∧ ∀ v i, d (Y'.η v i) = 0 := by
  have : IsLocalHom f.toRingHom := ⟨IsUnit.of_map f⟩
  have pr := sl.toIsPr
  choose v g m e hj using k.j
  obtain ⟨Q, G, qt, qx, qj⟩ := PlainSolution.build pr sl.t_mem (fun u J => ∀ i, base D (v i) = u → Y'.j i = triangularAlgebraMul Y'.t (Y'.x (g i)) J) (fun u b => by
      obtain ⟨i, hi⟩ := DensityDictionary.exists_index m e u
      obtain rfl := hi.trans b
      have fl := PlainSolution.IsFlaggedFrame.smul ⟨sl.j_near i, sl.loc i, sl.frame i⟩ pr.1 (inv_mem (m i))
      rw [← e, inv_smul_smul] at fl
      refine ⟨_, _, fl, fun i' k => ?_⟩
      obtain rfl := M.wild.inj i i' _ (mul_mem (m i') (inv_mem (m i))).1 (by rw [mul_smul, ← e, inv_smul_smul, ← k, e])
      rw [← Gal.orderMul_assoc, ← pr.mul _ (m i) _ (inv_mem (m i)), mul_inv_cancel, DensityLemmas.apply_one_of_isResiduallyTrivialRep pr.1, Gal.one_orderMul]) fun u mu => by
    obtain ⟨i, mu⟩ := M.tame.surj _ ⟨mu, u.2⟩
    have a := DensityDictionary.cls h (M.tame.mem i)
    exact ((ChartTransfer₂.has pr a (M.isTau i) (M.isFrob i).mem_D (sl.chart i) (sl.η_mem i)).move pr a mu).chart pr (cls_of_prime a mu) le_rfl (Gal.isFrob_frob _) (Gal.isTau_tau u.2).1.1.1
  replace qj (i) := qj _ i rfl
  replace t : f.toRingHom ∘ Y'.t = P.t := t.trans k.t
  replace x : ∀ g ∈ D.k, (Y'.x g).map f.toRingHom = P.r g := k.x ▸ x
  replace j : ∀ v, (Y'.j v).map f.toRingHom = Y.j v := j
  generalize f.toRingHom = f at *
  have ft : (Q.map f).t = P.t := (congrArg (f ∘ ·) qt).trans t
  have fx (g m) : (Q.map f).r g = P.r g := (congrArg (Matrix.map · f) (qx g m)).trans (x g m)
  obtain ⟨s, y, dim, H⟩ := GenericTangent.tangent h G f <| PlainSolution.ext (G.map f) (GenericTangent.good h) ft fx (fun u => by
      obtain ⟨i, e⟩ := DensityDictionary.exists_index m e u
      have := j i; rw [qj, hj, Gal.map_orderMul, t, x _ (m i), e] at this
      exact PlainSolution.cancel (PlainSolution.r_near (GenericTangent.good h) _) this) fun u m => by
    have := (G.map f).pl.chart u
    simp only [Pl.mul, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, ft, fun g : D.K.G => fx g (D.K_le_k g.2)] at this
    exact DensityDictionary.unique h ⟨m, u.2⟩ (Gal.isFrob_frob _) (add_left_cancel (this.symm.trans (DensityDictionary.chart h u)))
  refine ⟨s, y, dim, fun d der kill => ?_⟩
  replace H := H d der kill
  have dt : ∀ j, d (Y'.t j) = 0 := qt ▸ fun j => H (.inl (.loc (.t j)))
  have one : (1 : Mat n B).map d = 0 := by ext; simp [Matrix.one_apply, apply_ite d, der.one]
  have sub {y : Mat n B} (k : ∀ i k, d ((y - 1) i k) = 0) : y.map d = 0 := .trans (Matrix.ext fun i j => sub_eq_zero.1 ((d.map_sub ..).symm.trans (k i j))) one
  have dc (i m k) : d (Gal.cst Y'.t i m k) = 0 := Finset.prod_induction _ (d · = 0) (fun a b x y => by simp [der a b, x, y]) der.one fun j _ => by simp [apply_ite d, dt, der.one]
  have lb (a b) : d (a * b) = f a * d b + d a * f b := by rw [der a b]; ring
  have mul (a b) : (triangularAlgebraMul Y'.t a b).map d = triangularAlgebraMul (f ∘ Y'.t) (a.map f) (b.map d) + triangularAlgebraMul (f ∘ Y'.t) (a.map d) (b.map f) := by
    ext i k
    simp only [Matrix.map_apply, Matrix.add_apply, Gal.orderMul_apply, map_sum, ← Finset.sum_add_distrib, lb, dc, map_mul, Gal.map_cst]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have dx (g m) : (Y'.x g).map d = 0 := qx g m ▸ sub fun i k => H (.inr (.inr (g, i, k)))
  have dj (i) : (Y'.j i).map d = 0 := by simp [qj, mul, dx _ (m i), sub (y := (Q.j (base D (v i))).y) fun i k => H (.inl (.j _ (.y i k)))]
  refine ⟨dt, fun g m => congrFun₂ (dx g m), fun i => congrFun₂ (dj i), fun i g m => congrFun₂ (PlainSolution.cancel (t := f ∘ Y'.t) (y := (Y'.c i g).map d) (z := 0) (DensityLemmas.map_near f (sl.j_near i)) ?_),
    fun i => congrFun (DensityDictionary.unique h (a := fun a => d (Y'.η i a)) (b := 0) (M.tame.mem i) (M.isFrob i) ?_)⟩
  · simpa [mul, dj, dx g m.2] using congrArg (Matrix.map · d) (sl.frame i g m).symm
  have mφ := ((M.pair i).gen.le (.inr rfl)).2
  have pw (a) : (opow Y'.t (Y'.x (ofSeq p (M.φ i)) - 1) a).map d = 0 := by
    induction a with
    | zero => exact one
    | succ a ih => simp [Gal.opow_succ, mul, ih, Matrix.map_sub, dx _ mφ, one]
  have pf (a) : (opow Y'.t (Y'.x (ofSeq p (M.φ i)) - 1) a).map f = opow P.t (P.r (ofSeq p (M.φ i)) - 1) a := by simp [Gal.map_opow, t, Matrix.map_sub, x _ mφ]
  have := dx _ ((M.pair i).gen.le (.inl rfl)).2
  rw [sl.chart, Matrix.map_add _ d.map_add, one, zero_add] at this
  simp only [← Matrix.ext_iff, Matrix.map_apply] at pw pf this ⊢
  simpa [orderPolyShift, Matrix.sum_apply, lb, pw, pf] using this

end ArtinAllFields.EF.MC.ParallelDensity
