import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part04
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution WeightsPart03 WeightsPart04
section
variable {ka kb A : Type} [Field ka] [Finite ka] [Field kb] [Algebra ka kb] [CommRing A] [IsDomain A] [Algebra ka A] {l : ℕ} [Fact l.Prime]
theorem mem_periodicPts_of_injective_of_mapsTo {α : Type} {φ : α → α} (hφ : Function.Injective φ) (Z : Finset α) (h : ∀ t ∈ Z, φ t ∈ Z) : ∀ t ∈ Z, t ∈ Function.periodicPts φ := fun t ht => by
  have m : Set.MapsTo φ (Z : Set α) Z := h
  obtain ⟨n, hn, e⟩ := (m.restrict_inj.2 hφ.injOn).mem_periodicPts ⟨t, ht⟩
  exact ⟨n, hn, (m.coe_iterate_restrict ⟨t, ht⟩ n).symm.trans (congrArg Subtype.val e)⟩
theorem sum_of_norm_sq_eq_card_eq_powerSums (hU : U0) (hP : Pts) (hD : PlacesAndPointsDictionary) (h4 : F4) (hB : Base ka kb l) (sq : LadicAlgebraicClosure₂ l) (hsq : sq ^ 2 = Nat.card ka) (e : ka[X] ≃ₐ[ka] A) {a : A} (ha : Nice ka A a)
    {N : ℕ} (R : Fin N → LadicGaloisSystem l A) (c : Fin N → ℤ) (ga : Fin N → LadicAlgebraicClosure₂ l)
    (hR : ∀ i, (R i).IsNormalizedPureSystem ka kb a) (io : LadicAlgebraicClosure₂ l →+* ℂ) (F : ℕ → kb → LadicAlgebraicClosure₂ l) (hF : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, F n (z (e X)) = ∑ i, c i * ga i ^ n * (R i).tr n z)
    (C : ℝ) (W : Multiset (LadicAlgebraicClosure₂ l)) (h3 : ∀ n, 1 ≤ n → (∀ t, t ^ Nat.card ka ^ n = t → F n (t ^ Nat.card ka) = F n t) ∧
      ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), ‖io (F n t)‖ ^ 2 ≤ C * (Nat.card ka : ℝ) ^ (2 * n) ∧ ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), F n t = psm W n)
    (T : Finset kb) (h5 : ∀ (e : ℕ) (t : kb), 1 ≤ e → t ^ Nat.card ka ^ e = t → ∃ B B' : Multiset (LadicAlgebraicClosure₂ l), 0 ∉ B ∧ (∀ b ∈ B, ‖io b‖ < (Nat.card ka : ℝ) ^ e) ∧
      (∀ b ∈ B', ‖io b‖ = (Nat.card ka : ℝ) ^ e) ∧ (∀ j, 1 ≤ j → F (e * j) t = psm B' j - psm B j) ∧ (t ∉ T → B' = 0 ∧ B.map io = B.map fun b => ((Nat.card ka : ℝ) : ℂ) ^ e / star (io b))) :
    ∃ (S : Finset (P ka (RatFunc ka))) (Φ : (i : Fin N) → Gal (RatFunc ka) l (R i).d) (D : Fin N → Sat ka (RatFunc ka) (LadicAlgebraicClosure₂ l)) (Y Y' : Multiset (LadicAlgebraicClosure₂ l)),
      (∀ i, IsPureOffSet (Φ i) S (D i) io) ∧ (∀ b ∈ Y, ‖io b‖ < Nat.card ka) ∧ (∀ b ∈ Y', ‖io b‖ = Nat.card ka) ∧
      ∀ n, 1 ≤ n → ∑ i with ‖io (ga i)‖ ^ 2 = Nat.card ka, c i * ga i ^ n * (D i).sn (B2.sS S) n = psm Y n + psm W n - psm Y' n - F n 0 := by
  have := hB.2.1
  have : Algebra.IsAlgebraic ka kb := IsAlgClosure.isAlgebraic
  obtain ⟨p1, p2, -⟩ := hP ka kb l A hB ha.2.1
  obtain ⟨a', d', ha', -⟩ := p1 (a * e (∏ t ∈ insert 0 T, minpoly ka t)) (mul_ne_zero ha.1 (by
    simp only [ne_eq, EmbeddingLike.map_eq_zero_iff]; exact Finset.prod_ne_zero_iff.2 fun t _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral t)))
  obtain ⟨_, p2⟩ := p2 1 (by rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]; simp)
  have nz (z : A →ₐ[ka] kb) (h : z a' ≠ 0) : z a ≠ 0 := fun k => h (by obtain ⟨b, rfl⟩ := d'; simp [k])
  have rt : ∀ t ∈ insert 0 T, aeval t (e.symm a') = 0 := fun t ht => by
    obtain ⟨b, rfl⟩ := d'
    rw [map_mul, map_mul, map_mul, e.symm_apply_apply, map_mul, map_prod, Finset.prod_eq_zero ht (minpoly.aeval ka t)]; simp
  let : Algebra A (RatFunc ka) := ((algebraMap ka[X] (RatFunc ka)).comp e.symm.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower ka A (RatFunc ka) := .of_algebraMap_eq fun x => by
    show _ = algebraMap ka[X] (RatFunc ka) (e.symm _)
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsFractionRing A (RatFunc ka) := .of_ringEquiv_left e.symm.toRingEquiv fun _ => rfl
  obtain ⟨S, i, hS, -, -, dg⟩ := hD ka kb l A (RatFunc ka) a' hB ha' isFunField_ratFunc
  let Φ : (k : Fin N) → Gal (RatFunc ka) l (R k).d := fun k => ⟨(R k).ρ.comp i.symm.toMulEquiv.toMonoidHom,
    continuous_matrix fun x y => ((R k).cont x y).comp i.symm.continuous, (R k).fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
  replace dg := fun k => dg (R k) (Φ k) fun g => congrArg (R k).ρ (i.symm_apply_apply g)
  have ex (k) (V : P ka (RatFunc ka)) : ∃ M, V ∉ S → (Φ k).HasFrobeniusRootsAt V M := by
    by_cases h : V ∈ S
    · exact ⟨0, fun t => (t h).elim⟩
    · exact ((hU ka _ l sq _ isFunField_ratFunc hB.2.2 hsq (Φ k)).1 V ((dg k).1.1 (fun z h => (hR k).2.2.1 z (nz z h)) V h)).exists.imp fun _ h _ => h
  choose D hD using ex
  have p0 : e.symm a' ≠ 0 := by simpa using ha'.1
  set Z := ((e.symm a').aroots kb).toFinset.erase 0 with hZ
  have mZ (t) : t ∈ Z ↔ t ≠ 0 ∧ aeval t (e.symm a') = 0 := by simp [hZ, mem_aroots, p0]
  have st : ∀ t ∈ Z, t ^ Nat.card ka ∈ Z := fun t ht => by
    rw [mZ] at ht ⊢
    have := av (e.symm a') t 1
    rw [pow_one, ht.2, zero_pow Nat.card_pos.ne'] at this
    exact ⟨pow_ne_zero _ ht.1, this⟩
  obtain ⟨Y, Y', y1, y2, y3⟩ := orb io (Nat.card ka) (by positivity) (fun t : kb => t ^ Nat.card ka) inj F (by simpa only [pow_iterate] using fun n hn => (h3 n hn).1)
    (fun m t hm ht => by
      obtain ⟨B, B', -, b1, b2, b3, -⟩ := h5 m t hm (by simpa only [pow_iterate] using ht)
      exact ⟨B, B', b1, b2, b3⟩) Z fun t ht => ⟨st t ht, mem_periodicPts_of_injective_of_mapsTo inj Z st t ht⟩
  refine ⟨S, Φ, D, Y, Y', fun k => ⟨hS, fun V h => ⟨hD k V h, (((dg k).2 (D k) (hD k)).1 io).1 (fun n hn z h => (hR k).2.2.2 io n hn z (nz z h)) V h⟩⟩, y1, y2, fun n hn => ?_⟩
  have fi : (RationalPointsOfBasicOpen ka kb a' n).Finite := (p2 n hn).1.subset fun z h => ⟨by simp, h.2⟩
  have b : ∑ t ∈ (fin (ka := ka) (kb := kb) hn).toFinset with aeval t (e.symm a') = 0, F n t = F n 0 + (psm Y' n - psm Y n) := by
    rw [← y3 n hn, ← Finset.sum_filter, ← Finset.add_sum_erase _ _ (a := 0) (by simpa [Nat.card_pos.ne'] using rt 0 (by simp))]
    congr 2
    ext t; simp only [pow_iterate, Finset.mem_erase, Finset.mem_filter, mZ, Set.Finite.mem_toFinset, Set.mem_setOf_eq]; tauto
  have g : ∑ i with ‖io (ga i)‖ ^ 2 = Nat.card ka, c i * ga i ^ n * Sat.sn (D i) (B2.sS S) n = ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a' n, F n (z (e X)) := by
    simp only [fun k => ((dg k).2 (D k) (hD k)).2 n hn, finsum_mem_eq_finite_toFinset_sum _ fi, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨B, B', b0, -, -, b3, b4⟩ := h5 n _ hn (hz.2 (e X))
    obtain ⟨rfl, b5⟩ := b4 fun h => hz.1 ((zv e z a').trans (rt _ (by simp [h])))
    exact (good hP h4 hB e ha R (fun k => c k) ga hR io F hF C (fun n hn => (h3 n hn).2.1) hn ⟨nz z hz.1, hz.2⟩ B b0 (fun j hj => by simpa [psm] using b3 j hj) b5).symm
  rw [g, ← (h3 n hn).2.2, sm e a' hn, b]; ring
end
theorem weights_of_artinSchreierTwist : LC → U0 → Pts → PlacesAndPointsDictionary → NonemptyPlaceSetProperty → F2 → F3 → F4 → F5 → PureRootsAfterFieldExtension := by
  intro hL hU hP hD hK h2 h3 h4 h5 ka K _ _ _ _ l _ sq r hf hl hsq σ S A0 io pu ok
  have hB : Base ka (AlgebraicClosure ka) l := ⟨inferInstance, inferInstance, hl⟩
  obtain ⟨A, f, a1, a2, a3, ha, wf⟩ := hK ka K S hf pu.1
  obtain ⟨S', i, -, hS, -, dg⟩ := hD ka _ l A K 1 hB ha hf
  obtain rfl : S' = S := by
    ext V; rw [← not_iff_not, hS]
    refine ⟨fun h hV => ?_, fun h => ⟨fun x => (a1 x).1 x.2 V h, by simp⟩⟩
    obtain ⟨x, hx, k⟩ := a2 V hV
    exact k (h.1 ⟨x, hx⟩)
  let R : LadicGaloisSystem l A := ⟨r, σ.ρ.comp i.toMulEquiv.toMonoidHom, fun x y => (σ.cont.matrix_elem x y).comp i.continuous, σ.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
  obtain ⟨d1, d2⟩ := dg R σ fun _ => rfl
  obtain ⟨d2, d3⟩ := d2 A0 fun V h => (pu.2 V h).1
  have nm : R.IsNormalizedPureSystem ka (AlgebraicClosure ka) 1 := by
    refine ⟨⟨ok.1, eq_top_iff.2 (ok.2.2.1.ge.trans (Submodule.span_mono ?_))⟩, ?_, d1.2 fun V h => (pu.2 V h).1.1, fun io' => (d2 io').2 fun V h x hx => ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨i.symm g, congrArg (fun g => (σ.ρ g).val) (i.apply_symm_apply g)⟩
    · obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ok.2.2.2
      refine (nthRootsFinset n (1 : LadicAlgebraicClosure₂ l)).finite_toSet.subset ?_
      rintro _ ⟨g, rfl⟩
      exact (mem_nthRootsFinset hn _).2 (congrArg Units.val (DFunLike.congr_fun e (i g)))
    · obtain ⟨E, -, h'⟩ := ((hL ka K l sq r hf hl hsq).2.2.2.2 σ ok).2.1
      exact ((h' V _ (pu.2 V h).1).2 x hx).1 io'
  obtain ⟨ψ, hψ⟩ := psi l ka (AlgebraicClosure ka)
  obtain ⟨a, na, L, l1, l2⟩ := h2 ka _ l A R f ψ io hB ha wf nm hψ ⊥
  obtain ⟨C, W, w1, w2⟩ := h3 ka _ l A R f ψ io hB ha wf nm hψ
  obtain ⟨T, t1⟩ := h5 ka _ l A R f ψ io hB ha wf nm hψ
  choose c hc using fun k : Fin L.length => Subring.mem_bot.1 L[k].1.2
  let e := (MvPolynomial.uniqueAlgEquiv ka Unit).symm.trans (AlgEquiv.quotientBot ka (MvPolynomial Unit ka)).symm
  have eX : e X = Ideal.Quotient.mk ⊥ (MvPolynomial.X ()) := by simp [e]
  obtain ⟨S1, Φ, D, Y, Y', q1, q2, q3, q4⟩ := sum_of_norm_sq_eq_card_eq_powerSums hU hP hD h4 hB sq hsq e na (fun k => L[k].2.2) c (fun k => L[k].2.1) (fun k => (l1 _ (by simp)).2.2) io (TraceFourierTransform ka R f ψ)
    (fun n hn z hz => by rw [eX]; simp only [hc]; exact (l2 n hn z hz).trans (Fin.sum_univ_fun_getElem L _).symm) C W w2 T t1
  refine ⟨RatFunc ka, _, _, S1, _, _, Φ, D, fun k => if ‖io L[k].2.1‖ ^ 2 = Nat.card ka then c k else 0, fun k => if ‖io L[k].2.1‖ ^ 2 = Nat.card ka then L[k].2.1 else sq,
    Y, W, Y', isFunField_ratFunc, fun k => ⟨q1 k, ?_⟩, q2, fun b hb => (Multiset.mem_add.1 hb).elim (w1 b) (q3 b), fun n hn => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · rw [← norm_pow, ← map_pow, hsq]; simp
  · have : TraceFourierTransform ka R f ψ n 0 = A0.sn (B2.sS S') n := by rw [d3 n hn]; simp [TraceFourierTransform, Nat.card_pos.ne']
    rw [← this, ← q4 n hn, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by dsimp only; split_ifs <;> simp
end PadicSections.G.PurityGeneralLinear
