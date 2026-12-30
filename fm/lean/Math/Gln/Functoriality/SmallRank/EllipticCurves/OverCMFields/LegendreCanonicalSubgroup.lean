import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FunctionFieldStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFactorisation
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LegendreCurves
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.FormalGroup
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Degree
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.RationalEndomorphisms
import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.OrdinaryKernelOfReduction
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.InertiaAtSplitPlace
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.TateModuleSaturatedLine
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
variable {O : ValuationSubring Qb} {l : ℕ} {e : Fin 3 → Qb}

lemma disc (e : Fin 3 → Qb) : (lg e).Δ = 16 * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ^ 2 := by
  simp only [lg, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma disc_ne (h : DistinctRoots e) : (lg e).Δ ≠ 0 := by
  rw [disc]
  have h1 := sub_ne_zero.2 h.1
  have h2 := sub_ne_zero.2 h.2.1
  have h3 := sub_ne_zero.2 h.2.2
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero h1 h2) h3))

lemma dst_of_GO (h : GoodOrdinaryReductionAt l O e) : DistinctRoots e := by
  have key : ∀ i j : Fin 3, i ≠ j → e i ≠ e j := fun i j hij hh => by
    have := h.unit i j hij
    simp [hh] at this
  exact ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩

lemma legendre_integral_coefficients (h : GoodOrdinaryReductionAt l O e) : IsIntegralUnitDiscriminant O.valuation (lg e) := by
  obtain ⟨hl, h5, h1⟩ := h.five
  have hm : ∀ i, e i ∈ O := fun i => (O.valuation_le_one_iff _).1 (h.int i)
  have hv : ∀ x : Qb, x ∈ O → O.valuation x ≤ 1 := fun x hx => v_mem hx
  have h16 : O.valuation (16 : Qb) = 1 := by
    have : ¬ (l : ℤ) ∣ 16 := by
      intro hd
      have h2 : l ∣ 2 ^ 4 := by exact_mod_cast hd
      have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2)
      omega
    simpa using v_unit hl h1 this
  refine ⟨by simp [lg], hv _ ?_, by simp [lg], hv _ ?_, hv _ ?_, ?_⟩
  · exact neg_mem (add_mem (add_mem (hm 0) (hm 1)) (hm 2))
  · exact add_mem (add_mem (mul_mem (hm 0) (hm 1)) (mul_mem (hm 0) (hm 2))) (mul_mem (hm 1) (hm 2))
  · exact neg_mem (mul_mem (mul_mem (hm 0) (hm 1)) (hm 2))
  · rw [disc, map_mul, map_pow, map_mul, map_mul, h16, h.unit 0 1 (by decide), h.unit 0 2 (by decide),
      h.unit 1 2 (by decide)]
    simp

lemma can_add (h : GoodOrdinaryReductionAt l O e) {S T : Pt (lg e)} (hS : S ∈ can l O e) (hT : T ∈ can l O e) : S + T ∈ can l O e :=
  ⟨by rw [smul_add, hS.1, hT.1, add_zero], (EllipticTateModule.fg Qb _ O.valuation (lg e) S T (legendre_integral_coefficients h) hS.2 hT.2).1⟩

lemma can_sub (h : GoodOrdinaryReductionAt l O e) {S T : Pt (lg e)} (hS : S ∈ can l O e) (hT : T ∈ can l O e) : S - T ∈ can l O e := by
  rw [sub_eq_add_neg]
  exact can_add h hS ⟨by rw [smul_neg, hT.1, neg_zero], (EllipticTateModule.fg Qb _ O.valuation (lg e) T T (legendre_integral_coefficients h) hT.2 hT.2).2.1⟩

lemma can_fin (h : GoodOrdinaryReductionAt l O e) : ∃ D : Finset (Pt (lg e)), (↑D : Set _) = can l O e ∧ D.card = l ∧ Sub D := by
  obtain ⟨hl, h5, h1⟩ := h.five
  have hc : Nat.card (can l O e) = l := h.ord
  have hf : (can l O e).Finite := by
    have : Finite (can l O e) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hl.ne_zero)
    exact Set.toFinite _
  have hcard : hf.toFinset.card = l := by
    rw [← Set.ncard_eq_toFinset_card _ hf, ← Nat.card_coe_set_eq, hc]
  have hmem : ∀ T, T ∈ hf.toFinset ↔ T ∈ can l O e := fun T => hf.mem_toFinset
  refine ⟨hf.toFinset, hf.coe_toFinset, hcard, (hmem 0).2 ⟨smul_zero _, Or.inl rfl⟩,
    fun S hS T hT => (hmem _).2 (can_add h ((hmem _).1 hS) ((hmem _).1 hT)), ?_⟩
  rw [hcard]
  exact hl.odd_of_ne_two (by omega)

lemma tors (h : DistinctRoots e) {n : ℕ} (hn : n ≠ 0) : ∃ M : Finset (Pt (lg e)), (∀ P, P ∈ M ↔ n • P = 0) ∧ M.card = n ^ 2 := by
  obtain ⟨-, hf, hc⟩ := L.n1 Qb (lg e) n (disc_ne h) hn
  have hc' := hc (by exact_mod_cast hn)
  have hf' : {P : Pt (lg e) | n • P = 0}.Finite := by
    have : Finite ({P : Pt (lg e) | n • P = 0} : Set _) := hf
    exact Set.toFinite _
  refine ⟨hf'.toFinset, fun P => hf'.mem_toFinset, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hf', ← Nat.card_coe_set_eq]
  exact hc'

lemma some_congr {W : WeierstrassCurve Qb} {x y x' y' : Qb} (h : W.toAffine.Nonsingular x y) (e1 : x = x') (e2 : y = y') :
    ∃ h', (Affine.Point.some x y h : Pt W) = .some x' y' h' := by
  subst e1 e2; exact ⟨h, rfl⟩

lemma rat_comp {W W' W'' : WeierstrassCurve Qb} {φ : Pt W → Pt W'} {ψ : Pt W' → Pt W''} {f : Pt W → Pt W''} {a b c : Qb}
    (hf : ∀ P, f P = ψ (φ P))
    (hψ : ∀ x y h, ∃ h', ψ (.some x y h) = .some (a * x + b) (c * y) h')
    (hr : ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb, {P : Pt W | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧
      q₂.eval ![x, y] ≠ 0 ∧ ∃ h', φ P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite) :
    ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb, {P : Pt W | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧
      q₂.eval ![x, y] ≠ 0 ∧ ∃ h', f P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite := by
  obtain ⟨p₁, q₁, p₂, q₂, hfin⟩ := hr
  refine ⟨MvPolynomial.C a * p₁ + MvPolynomial.C b * q₁, q₁, MvPolynomial.C c * p₂, q₂, hfin.subset fun P hP hn => hP ?_⟩
  obtain ⟨x, y, h, hPe, h1, h2, h', hφ⟩ := hn
  obtain ⟨h'', hψ'⟩ := hψ _ _ h'
  obtain ⟨h3, h4⟩ := some_congr h'' (x' := ((MvPolynomial.C a * p₁ + MvPolynomial.C b * q₁).eval ![x, y]) / q₁.eval ![x, y])
    (y' := ((MvPolynomial.C c * p₂).eval ![x, y]) / q₂.eval ![x, y]) (by simp; field_simp) (by simp; field_simp)
  exact ⟨x, y, h, hPe, h1, h2, h3, by rw [hf, hφ, hψ', h4]⟩

lemma normal (hU : Comp) {f : Fin 3 → Qb} {C : Finset (Pt (lg e))} {φ} (hf : DistinctRoots f) (hq : Quo e f C φ) :
    ∃ f', DistinctRoots f' ∧ f' 0 = 0 ∧ ∃ φ', Quo e f' C φ' := by
  let g : Fin 3 → Qb := fun i => f i - f 0
  have hg : DistinctRoots g := by
    refine ⟨fun h => hf.1 ?_, fun h => hf.2.1 ?_, fun h => hf.2.2 ?_⟩ <;> simp only [g] at h <;> linear_combination h
  have hlam : lam g = lam f := by simp [lam, g]
  obtain ⟨ψ, hb, u, r, hu, hr, hs⟩ := hU.2.2.2 g f hg hf hlam
  have hu2 : u ^ 2 = 1 := by
    have h1 := hr 0
    have h2 := hr 1
    have h3 : (u ^ 2 - 1) * (f 1 - f 0) = 0 := by
      simp only [g] at h1 h2
      linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h).symm hf.1
  have g0 : g 0 = 0 := sub_self _
  have hk : ∀ P, P ∈ C ↔ (ψ.comp φ) P = 0 := by
    intro P
    rw [hq.ker, AddMonoidHom.comp_apply]
    exact ⟨fun h => by rw [h, map_zero], fun h => hb.1 (by rw [h, map_zero])⟩
  have ho : Function.Surjective (ψ.comp φ) := fun Q => by
    obtain ⟨R, hR⟩ := hb.2 Q
    obtain ⟨S, hS⟩ := hq.onto R
    exact ⟨S, by rw [AddMonoidHom.comp_apply, hS, hR]⟩
  have hrt := rat_comp (φ := φ) (ψ := ψ) (f := ψ.comp φ) (a := u ^ 2) (b := r) (c := u ^ 3) (fun _ => rfl) hs hq.rat
  refine ⟨g, hg, g0, ψ.comp φ, ⟨hk, ho, hrt, ?_⟩⟩
  · intro P hP i
    have hne : φ P ≠ 0 := fun h => hP ((hq.ker P).2 h)
    have hn := hq.nrm P hP i
    rw [← hn, AddMonoidHom.comp_apply]
    rcases hφ : φ P with _ | ⟨x, y, h⟩
    · exact absurd hφ hne
    · obtain ⟨h', hs'⟩ := hs x y h
      rw [hs']
      simp only [xc]
      rw [hr i, hu2]; ring
end ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
variable {O : ValuationSubring Qb} {l : ℕ} {e : Fin 3 → Qb}

lemma nsmul_mem_of_add_closed {W : WeierstrassCurve Qb} {C : Finset (Pt W)} (h0 : (0 : Pt W) ∈ C) (h : ∀ S ∈ C, ∀ T ∈ C, S + T ∈ C) {T : Pt W}
    (hT : T ∈ C) (n : ℕ) : n • T ∈ C := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [succ_nsmul]; exact h _ ih _ hT

theorem step (hQ : OddOrderSubgroupQuotient) (hU : Comp) {a b f : Fin 3 → Qb} {Cn Cn1 C1 : Finset (Pt (lg e))} {Db : Finset (Pt (lg b))}
    {φa : Pt (lg e) →+ Pt (lg a)} {φb : Pt (lg e) →+ Pt (lg b)} {ψ : Pt (lg b) →+ Pt (lg f)}
    (he : GoodOrdinaryReductionAt l O e) (ha : DistinctRoots a) (hb : DistinctRoots b) (qa : Quo e a Cn φa) (qb : Quo e b Cn1 φb) (qf : Quo b f Db ψ)
    (hDb : (↑Db : Set _) = can l O b) (hDc : Db.card = l) (hcan : ∀ T, T ∈ can l O e → φb T ∈ can l O b)
    (hch : ∀ T, T ∈ Cn ↔ ∃ S ∈ Cn1, T = l • S) (hs : Sub Cn1) (hk : ∀ T ∈ Cn1, E1 O.valuation T → T = 0)
    (h1 : C1 ⊆ Cn1) (h1c : C1.card = l) (h1t : ∀ T ∈ C1, l • T = 0) : lam f = lam a := by
  obtain ⟨hl, h5, hv⟩ := he.five
  have hdst := dst_of_GO he
  obtain ⟨De, hDe, hDec, -⟩ := can_fin he
  have mem : ∀ T, T ∈ De ↔ T ∈ can l O e := fun T => by rw [← hDe]; rfl
  have memb : ∀ T, T ∈ Db ↔ T ∈ can l O b := fun T => by rw [← hDb]; rfl
  obtain ⟨M, hM, hMc⟩ := tors hdst hl.ne_zero
  obtain ⟨Ma, hMa, hMac⟩ := tors ha hl.ne_zero
  have hneg : ∀ c ∈ C1, -c ∈ Cn1 := fun c hc => by
    have h2 : (l - 1) • c + c = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel hl.one_le]; exact h1t c hc
    rw [← eq_neg_of_add_eq_zero_left h2]
    exact nsmul_mem_of_add_closed hs.1 hs.2.1 (h1 hc) _
  have hinj : ((C1 ×ˢ De : Finset _) : Set (Pt (lg e) × Pt (lg e))).InjOn (fun x => x.1 + x.2) := by
    rintro ⟨c, t⟩ h ⟨c', t'⟩ h' heq
    have m1 := Finset.mem_product.1 (Finset.mem_coe.1 h)
    have m2 := Finset.mem_product.1 (Finset.mem_coe.1 h')
    simp only at m1 m2 heq
    have hd : c + -c' ∈ Cn1 := hs.2.1 _ (h1 m1.1) _ (hneg _ m2.1)
    have h3 : c + -c' = t' - t := by
      rw [← sub_eq_add_neg]; exact sub_eq_sub_iff_add_eq_add.2 (by rw [heq, add_comm])
    have h4 : t' - t ∈ can l O e := can_sub he ((mem _).1 m2.2) ((mem _).1 m1.2)
    have h5' := hk _ hd (by rw [h3]; exact h4.2)
    rw [h3] at h5'
    have e1 : t' = t := sub_eq_zero.1 h5'
    subst e1
    rw [add_left_inj] at heq
    rw [heq]
  have hT : Finset.image₂ (· + ·) C1 De = M := by
    apply Finset.eq_of_subset_of_card_le
    · intro P hP
      obtain ⟨c, hc, t, ht, rfl⟩ := Finset.mem_image₂.1 hP
      rw [hM, smul_add, h1t c hc, ((mem t).1 ht).1, add_zero]
    · rw [hMc, Finset.card_image₂_iff.2 (by simpa using hinj), h1c, hDec, sq]
  have hdec : ∀ P, l • P = 0 → ∃ c ∈ C1, ∃ t ∈ De, c + t = P := fun P hP => by
    have : P ∈ Finset.image₂ (· + ·) C1 De := hT ▸ (hM P).2 hP
    exact Finset.mem_image₂.1 this
  have hinjb : Set.InjOn φb (↑De) := by
    intro t ht t' ht' h
    have m1 := (mem _).1 (Finset.mem_coe.1 ht)
    have m2 := (mem _).1 (Finset.mem_coe.1 ht')
    have hz : t - t' ∈ Cn1 := (qb.ker _).2 (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.1 (hk _ hz (can_sub he m1 m2).2)
  have himg : De.image φb = Db := by
    apply Finset.eq_of_subset_of_card_le
    · intro Q hQ'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ'
      exact (memb _).2 (hcan _ ((mem _).1 ht))
    · rw [Finset.card_image_of_injOn hinjb, hDec, hDc]
  have hc1 : ∀ P, P ∈ Finset.image₂ (· + ·) Cn1 De ↔ φb P ∈ Db := fun P => by
    constructor
    · intro hP
      obtain ⟨c, hc, t, ht, rfl⟩ := Finset.mem_image₂.1 hP
      rw [map_add, (qb.ker c).1 hc, zero_add]
      exact (memb _).2 (hcan _ ((mem _).1 ht))
    · intro hP
      rw [← himg] at hP
      obtain ⟨t, ht, hte⟩ := Finset.mem_image.1 hP
      refine Finset.mem_image₂.2 ⟨P - t, (qb.ker _).2 (by rw [map_sub, hte, sub_self]), t, ht, sub_add_cancel _ _⟩
  have hc2 : ∀ P, P ∈ Finset.image₂ (· + ·) Cn1 De ↔ φa P ∈ Ma := fun P => by
    rw [hMa, ← map_nsmul, ← qa.ker, hch]
    constructor
    · intro hP
      obtain ⟨c, hc, t, ht, rfl⟩ := Finset.mem_image₂.1 hP
      exact ⟨c, hc, by rw [smul_add, ((mem t).1 ht).1, add_zero]⟩
    · rintro ⟨S, hS, hSe⟩
      obtain ⟨c, hc, t, ht, hct⟩ := hdec (P - S) (by rw [smul_sub, hSe, sub_self])
      refine Finset.mem_image₂.2 ⟨S + c, hs.2.1 _ hS _ (h1 hc), t, ht, ?_⟩
      rw [add_assoc, hct, add_sub_cancel]
  have hodd : Odd l := hl.odd_of_ne_two (by omega)
  have sMa : Sub Ma := ⟨(hMa 0).2 (smul_zero _), fun S hS T hT' => (hMa _).2 (by rw [smul_add, (hMa S).1 hS, (hMa T).1 hT', add_zero]),
    by rw [hMac]; exact hodd.pow⟩
  obtain ⟨h', -, μ, qh⟩ := hQ a Ma ha sMa
  have l1 := hU.2.1 a h' Ma μ l ha hodd hMa qh
  have c1 := hU.1 e b f Cn1 Db _ φb ψ hdst hb qb qf hc1
  have c2 := hU.1 e a h' Cn Ma _ φa μ hdst ha qa qh hc2
  have c3 := hU.2.2.1 e f _ _ hdst c1
  have c4 := hU.2.2.1 e h' _ _ hdst c2
  rw [c3, ← c4, l1]
end ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas
open LegendreValuationStep

lemma LegendreValuationStep.lam_v {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb} (h : GoodOrdinaryReductionAt l O e) : O.valuation (lam e) = 1 := by
  rw [lam, map_div₀, h.unit 1 0 (by decide), h.unit 2 0 (by decide)]; simp

theorem crit2Of : ModularityOverCMFields.CurveReductionLemmas.Crit2Of := by
  intro hQ hU hC hE hD hG K _ _ _ W _ hT
  obtain ⟨e, l, O, P, k, C, hDe, hCM, hGO, hPm, hlP, hCt, hek, hDk, hqk, hCn⟩ := hG K W hT
  obtain ⟨hl, h5, hv1⟩ := hGO.five
  have hq : ∀ n, ∃ a, DistinctRoots a ∧ a 0 = 0 ∧ ∃ φ, Quo e a (C n) φ := fun n => by
    obtain ⟨f, hf, φ, hφ⟩ := hQ e (C n) hDe (hCn n).2.1
    exact normal hU hf hφ
  choose a ha ha0 φ hφ using hq
  have htor : ∀ n, ∀ T ∈ C n, l ^ (C n).card • T = 0 := fun n T hT' => by
    have hle : n ≤ l ^ n := (Nat.lt_pow_self hl.one_lt).le
    have e1 : l ^ l ^ n = l ^ (l ^ n - n) * l ^ n := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [(hCn n).1, e1, mul_smul, (hCn n).2.2.1 T hT', smul_zero]
  have hEt := fun n => hE l O P k e (a n) (C n) (φ n) hGO (hφ n) (by rw [ha0]; simp) (htor n) (hCn n).2.2.2.1 hCt
  have hGa := fun n => (hEt n).1
  have hcf := fun n => can_fin (hGa n)
  choose D hD1 hD2 hD3 using hcf
  have hqf := fun n => hQ (a n) (D n) (ha n) (hD3 n)
  choose f hf ψ hψ using hqf
  have hsub : ∀ n, C n ⊆ C (n + 1) := fun n T hT' => by
    obtain ⟨S, hS, rfl⟩ := ((hCn n).2.2.2.2.1 T).1 hT'
    exact nsmul_mem_of_add_closed (hCn (n + 1)).2.1.1 (hCn (n + 1)).2.1.2.1 hS l
  have hin : ∀ n, C 1 ⊆ C (n + 1) := fun n => by
    induction n with
    | zero => exact subset_rfl
    | succ n ih => exact ih.trans (hsub _)
  have h1c : (C 1).card = l := by rw [(hCn 1).1, pow_one]
  have h1t : ∀ T ∈ C 1, l • T = 0 := fun T hT' => by simpa using (hCn 1).2.2.1 T hT'
  have hstep : ∀ n, lam (f (n + 1)) = lam (a n) := fun n =>
    step hQ hU hGO (ha n) (ha (n + 1)) (hφ n) (hφ (n + 1)) (hψ (n + 1)) (hD1 (n + 1)) (hD2 (n + 1)) (hEt (n + 1)).2.1
      (hCn n).2.2.2.2.1 (hCn (n + 1)).2.1 (hCn (n + 1)).2.2.2.1 (hin n) h1c h1t
  have hz1 : O.valuation (lam e) ≤ 1 := (lam_v hGO).le
  have hzk : lam e ∈ k := div_mem (sub_mem (hek 1) (hek 0)) (sub_mem (hek 2) (hek 0))
  have hfr := frob hl hv1 hPm hCt hqk hzk hz1
  have near : ∀ n, O.valuation (lam (a n) - lam e) < 1 := fun n => by
    have h1 := (hEt n).2.2.1
    rw [(hCn n).1] at h1
    have h2 := frob_iter hz1 hfr n
    have h3 : O.valuation (lam (a n) ^ l ^ n - lam e ^ l ^ n) < 1 := by
      have e1 : lam (a n) ^ l ^ n - lam e ^ l ^ n = (lam (a n) ^ l ^ n - lam e) - (lam e ^ l ^ n - lam e) := by ring
      rw [e1]; exact Valuation.map_sub_lt _ h1 h2
    exact pow_close hl hv1 (lam_v (hGa n)).le hz1 n h3
  have fix := fun n => (hEt n).2.2.2 hek hDk (hCn n).2.2.2.2.2
  have close : ∀ n m, O.valuation (lam (a n) - lam (a m)) ≤ O.valuation (l : Qb) := fun n m => by
    refine hD l O P k _ _ hl hPm hlP hCt hDk hqk (fix n) (fix m) ?_
    have e1 : lam (a n) - lam (a m) = (lam (a n) - lam e) - (lam (a m) - lam e) := by ring
    rw [e1]; exact Valuation.map_sub_lt _ (near n) (near m)
  have contr : ∀ n m, O.valuation (lam (a n) - lam (a m)) ≤
      O.valuation (l : Qb) * O.valuation (lam (a (n + 1)) - lam (a (m + 1))) := fun n m => by
    have := hC l O (a (n + 1)) (a (m + 1)) (f (n + 1)) (f (m + 1)) (D (n + 1)) (D (m + 1)) (ψ (n + 1)) (ψ (m + 1))
      (hGa _) (hGa _) (hD1 _) (hD1 _) (hψ _) (hψ _) (close _ _)
    rwa [hstep, hstep] at this
  have dec : ∀ j n, O.valuation (lam (a n) - lam (a (n + 1))) ≤ O.valuation (l : Qb) ^ j := fun j => by
    induction j with
    | zero => exact fun n => by rw [pow_zero]; exact (close _ _).trans hv1.le
    | succ j ih =>
      intro n
      rw [pow_succ']
      exact (contr _ _).trans (mul_le_mul_right (ih _) _)
  have heq : lam (a 0) = lam (a 1) :=
    sub_eq_zero.1 (arch hl hv1 ((close _ _).trans hv1.le) fun j => dec j 0)
  have h0 : lam (a 0) = lam e := by
    have c0 : C 0 = {0} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by rw [(hCn 0).1, pow_zero] : (C 0).card = 1)
      have := (hCn 0).2.1.1
      rw [hx, Finset.mem_singleton] at this
      rw [hx, this]
    have c3 := hU.2.2.1 e (a 0) (C 0) (φ 0) hDe (hφ 0)
    rw [c3, c0]
    simp [cc]
  obtain ⟨ψ1, hb, u, r, hu, hr, hs⟩ := hU.2.2.2 e (a 1) hDe (ha 1) (by rw [← heq, h0])
  refine hCM ⟨ψ1.comp (φ 1), rat_comp (φ := φ 1) (ψ := ψ1) (f := ψ1.comp (φ 1)) (a := u ^ 2) (b := r) (c := u ^ 3)
    (fun _ => rfl) hs (hφ 1).rat, ?_⟩
  intro n
  by_contra hall
  push Not at hall
  have hker : ∀ T, T ∈ C 1 ↔ n • T = 0 := fun T => by
    rw [← hall T, AddMonoidHom.comp_apply, (hφ 1).ker]
    exact ⟨fun h => by rw [h, map_zero], fun h => hb.1 (by rw [h, map_zero])⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨M, hM, hMc⟩ := tors hDe hl.ne_zero
    have hs' : M ⊆ C 1 := fun T _ => (hker T).2 (by simp)
    have := Finset.card_le_card hs'
    rw [hMc, h1c] at this
    nlinarith [hl.one_lt]
  · obtain ⟨M, hM, hMc⟩ := tors hDe (Int.natAbs_ne_zero.2 hn)
    have hMe : M = C 1 := by
      ext T
      rw [hM, hker]
      rcases Int.natAbs_eq n with h | h
      · rw [h]; simp
      · rw [h]; simp
    rw [hMe, h1c] at hMc
    have hpr := hl
    rw [hMc] at hpr
    exact Nat.Prime.not_prime_pow (le_refl 2) hpr
end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.ValuationPowers
open ModularityOverCMFields.CurveReductionLemmas
variable {O : ValuationSubring Qb}

lemma pow_v {x : Qb} (hx : O.valuation x ≤ 1) (n : ℕ) : O.valuation (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

lemma pow_sub_v {x y : Qb} (hx : O.valuation x ≤ 1) (hy : O.valuation y ≤ 1) (n : ℕ) :
    O.valuation (x ^ n - y ^ n) ≤ O.valuation (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by ring
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_of_le_one_left' (pow_v hx n)
    · rw [map_mul]; exact (mul_le_of_le_one_right' hy).trans ih

lemma arith {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : (l ^ 2 - 1) / 2 = l * ((l - 1) / 2) + (l - 1) / 2 := by
  obtain ⟨t, rfl⟩ := hl.odd_of_ne_two (by omega)
  have e1 : (2 * t + 1 - 1) / 2 = t := by omega
  have e2 : (2 * t + 1) ^ 2 - 1 = 2 * ((2 * t + 1) * t + t) := by
    have : (2 * t + 1) ^ 2 = 2 * ((2 * t + 1) * t + t) + 1 := by ring
    rw [this]; simp
  rw [e1, e2, Nat.mul_div_cancel_left _ (by norm_num)]

lemma valuation_reflectedDivisionPoly_coeff_le {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) {μ : Qb} (hμ : O.valuation μ ≤ 1) {k : ℕ}
    (hk : k < (l - 1) / 2) : O.valuation ((rv l μ).coeff k) ≤ O.valuation (l : Qb) := by
  let a : O := ⟨μ, (O.valuation_le_one_iff μ).1 hμ⟩
  obtain ⟨h, χ, he, hd⟩ := TotallyRealModularity.P.exp' (TotallyRealModularity.P.fac TotallyRealModularity.P.divisionPolynomialRootTorsion_proof) l O (-(a + 1)) a hl h5
  have hmap : TotallyRealModularity.P.cv (-(μ + 1)) μ = (TotallyRealModularity.P.cv (-(a + 1)) a).map O.subtype := by
    simp [TotallyRealModularity.P.cv, WeierstrassCurve.map, a]
  have hdd := arith hl h5
  have hle : k ≤ (l ^ 2 - 1) / 2 := by omega
  unfold rv
  rw [coeff_reflect, revAt_le hle, hmap, map_preΨ', coeff_map, he, coeff_add, coeff_C_mul,
    coeff_expand hl.pos]
  have hz : (if l ∣ (l ^ 2 - 1) / 2 - k then h.coeff (((l ^ 2 - 1) / 2 - k) / l) else 0) = 0 := by
    split_ifs with hc
    · obtain ⟨c, hc⟩ := hc
      rw [hc, Nat.mul_div_cancel_left _ hl.pos]
      refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd ?_)
      by_contra hcm
      have : l * c ≤ l * ((l - 1) / 2) := Nat.mul_le_mul_left l (not_lt.1 hcm)
      omega
    · rfl
  rw [hz, zero_add, map_mul]
  simp only [ValuationSubring.subtype_apply, map_natCast]
  rw [map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (SetLike.coe_mem _))

lemma reversedEval_eq_sum {m : ℕ} {g : Qb[X]} (hd : g.natDegree = m) (a : Qb) :
    gv m g a = ∑ i ∈ Finset.range (m + 1), g.coeff (m - i) * a ^ i := by
  subst hd
  unfold gv
  have e : reflect g.natDegree g = g.reverse := rfl
  rw [e, eval_eq_sum_range' (Nat.lt_succ_of_le (reverse_natDegree_le g))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_reverse, revAt_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

lemma valuation_gv_sub_one_le {m : ℕ} {g : Qb[X]} {w : O.ValueGroup} (hg : g.Monic) (hd : g.natDegree = m)
    (hlow : ∀ i < m, O.valuation (g.coeff i) ≤ w) {a : Qb} (ha : O.valuation a ≤ 1) :
    O.valuation (gv m g a - 1) ≤ w := by
  have h1 : g.coeff m = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [reversedEval_eq_sum hd, Finset.sum_range_succ', Nat.sub_zero, h1, pow_zero, mul_one, add_sub_cancel_right]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [map_mul]
  exact (mul_le_of_le_one_right' (pow_v ha _)).trans (hlow _ (by omega))

lemma valuation_gv_eq_one {m : ℕ} {g : Qb[X]} {w : O.ValueGroup} (hw : w < 1) (hg : g.Monic) (hd : g.natDegree = m)
    (hlow : ∀ i < m, O.valuation (g.coeff i) ≤ w) {a : Qb} (ha : O.valuation a ≤ 1) :
    O.valuation (gv m g a) = 1 := by
  have h := Valuation.map_one_add_of_lt O.valuation (lt_of_le_of_lt (valuation_gv_sub_one_le hg hd hlow ha) hw)
  simpa using h

lemma valuation_gv_sub_gv_le {m : ℕ} {g g' : Qb[X]} {w d : O.ValueGroup} (hd : g.natDegree = m) (hd' : g'.natDegree = m)
    (hlow : ∀ i < m, O.valuation (g.coeff i) ≤ w)
    (hdiff : ∀ i, O.valuation (g.coeff i - g'.coeff i) ≤ w * d) {a a' : Qb} (ha : O.valuation a ≤ 1)
    (ha' : O.valuation a' ≤ 1) (haa : O.valuation (a - a') ≤ d) :
    O.valuation (gv m g a - gv m g' a') ≤ w * d := by
  rw [reversedEval_eq_sum hd, reversedEval_eq_sum hd', ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  refine Valuation.map_add_le _ (Valuation.map_sum_le _ fun i hi => ?_) ?_
  · have hi' := Finset.mem_range.1 hi
    have e : g.coeff (m - (i + 1)) * a ^ (i + 1) - g'.coeff (m - (i + 1)) * a' ^ (i + 1) =
        g.coeff (m - (i + 1)) * (a ^ (i + 1) - a' ^ (i + 1)) +
          (g.coeff (m - (i + 1)) - g'.coeff (m - (i + 1))) * a' ^ (i + 1) := by ring
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul' (hlow _ (by omega)) ((pow_sub_v ha ha' _).trans haa)
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (pow_v ha' _)).trans (hdiff _)
  · simpa using hdiff m

lemma quot_v {A B A' B' : Qb} {t : O.ValueGroup} (uB : O.valuation B = 1) (uA' : O.valuation A' = 1)
    (uB' : O.valuation B' = 1) (h1 : O.valuation (A - A') ≤ t) (h2 : O.valuation (B - B') ≤ t) :
    O.valuation (A / B - A' / B') ≤ t := by
  have b0 : B ≠ 0 := by rintro rfl; simp at uB
  have b0' : B' ≠ 0 := by rintro rfl; simp at uB'
  have e : A / B - A' / B' = ((A - A') * B' + A' * (B' - B)) / (B * B') := by
    field_simp; ring
  rw [e, map_div₀, map_mul O.valuation B, uB, uB', mul_one, div_one]
  refine Valuation.map_add_le _ ?_ ?_
  · rwa [map_mul, uB', mul_one]
  · rwa [map_mul, uA', one_mul, Valuation.map_sub_swap]

lemma pow_prime_v {l : ℕ} (hl : l.Prime) {x y : Qb} (hx : O.valuation x ≤ 1) (hy : O.valuation y ≤ 1)
    (hxy : O.valuation (x - y) ≤ O.valuation (l : Qb)) :
    O.valuation (x ^ l - y ^ l) ≤ O.valuation (l : Qb) * O.valuation (x - y) := by
  have hd : O.valuation (x - y) ≤ 1 := Valuation.map_sub_le _ hx hy
  let a : O := ⟨y, (O.valuation_le_one_iff y).1 hy⟩
  let b : O := ⟨x - y, (O.valuation_le_one_iff _).1 hd⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl a b
  have hr' := congrArg (Subtype.val) hr
  simp only [a, b, MulMemClass.coe_mul, AddMemClass.coe_add, SubmonoidClass.coe_pow, add_sub_cancel,
    SubringClass.coe_natCast] at hr'
  have e : x ^ l - y ^ l = (x - y) ^ (l - 2) * (x - y) * (x - y) + l * y * (x - y) * r := by
    have p : (x - y) ^ (l - 2) * (x - y) * (x - y) = (x - y) ^ l := by
      rw [← pow_succ, ← pow_succ]; congr 1; have := hl.two_le; omega
    rw [p]
    have q : x ^ l = y ^ l + (x - y) ^ l + l * y * (x - y) * r := by
      simpa using hr'
    linear_combination q
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul, mul_comm]
    rw [mul_comm (O.valuation (l : Qb))]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (pow_v hd _)).trans hxy
  · have hr1 : O.valuation (r : Qb) ≤ 1 := (O.valuation_le_one_iff _).2 r.2
    rw [map_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans (mul_le_mul' (mul_le_of_le_one_right' hy) le_rfl)

end ModularityOverCMFields.ValuationPowers

namespace ModularityOverCMFields.CurveReductionLemmas
open ModularityOverCMFields.ValuationPowers

theorem lowCoeff : LowCoeff := by
  intro l O μ g u hl h5 h1 hμ hg hdeg hgi hui hu0 hgu i
  induction i using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hr := valuation_reflectedDivisionPoly_coeff_le hl h5 hμ hk
    rw [← hgu, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.sub_self] at hr
    have hs : O.valuation (∑ i ∈ Finset.range k, g.coeff i * u.coeff (k - i)) ≤ O.valuation (l : Qb) := by
      refine Valuation.map_sum_le _ fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [map_mul]
      exact (mul_le_of_le_one_right' (hui _)).trans (ih i hi' (by omega))
    have e : g.coeff k * u.coeff 0 = (∑ i ∈ Finset.range k, g.coeff i * u.coeff (k - i) +
        g.coeff k * u.coeff 0) - ∑ i ∈ Finset.range k, g.coeff i * u.coeff (k - i) := by ring
    have := Valuation.map_sub_le O.valuation hr hs
    rwa [← e, map_mul, hu0, mul_one] at this

theorem est : PowerValuationEstimate := by
  intro l O μ μ' f f' g g' hl h5 h1 hμ hμ' hδ hg hg' hd hd' hgi hgi' hlo hlo' hdiff hf hf'
  have o1 : O.valuation (1 : Qb) ≤ 1 := by simp
  have uB := valuation_gv_eq_one h1 hg hd hlo hμ
  have uA' := valuation_gv_eq_one h1 hg' hd' hlo' o1
  have uB' := valuation_gv_eq_one h1 hg' hd' hlo' hμ'
  have uA := valuation_gv_eq_one h1 hg hd hlo o1
  have dA := valuation_gv_sub_gv_le (d := O.valuation (μ - μ')) hd hd' hlo hdiff o1 o1 (by simp)
  have dB := valuation_gv_sub_gv_le hd hd' hlo hdiff hμ hμ' le_rfl
  have dQ := quot_v uB uA' uB' dA dB
  set Q := gv ((l - 1) / 2) g 1 / gv ((l - 1) / 2) g μ with hQ
  set Q' := gv ((l - 1) / 2) g' 1 / gv ((l - 1) / 2) g' μ' with hQ'
  have vQ : O.valuation Q = 1 := by rw [hQ, map_div₀, uA, uB, div_one]
  have vQ' : O.valuation Q' = 1 := by rw [hQ', map_div₀, uA', uB', div_one]
  have e : f - f' = (μ ^ l - μ' ^ l) * Q ^ 4 + μ' ^ l * (Q ^ 4 - Q' ^ 4) := by
    rw [hf, hf']; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul, map_pow O.valuation Q, vQ, one_pow, mul_one]
    exact pow_prime_v hl hμ hμ' hδ
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (pow_v hμ' _)).trans
      ((pow_sub_v vQ.le vQ'.le 4).trans dQ)

end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreCanonicalSubgroup
open ModularityOverCMFields.CurveReductionLemmas

theorem legendre_eq_curve (μ : Qb) : lg ![0, μ, 1] = TotallyRealModularity.P.cv (-(μ + 1)) μ := by
  ext <;> simp [lg, TotallyRealModularity.P.cv]

theorem lambda_zero_mu_one (μ : Qb) : lam ![0, μ, 1] = μ := by simp [lam]

theorem xCoord_neg₂ {W : WeierstrassCurve Qb} (P : Pt W) : xc (-P) = xc P := by
  cases P <;> rfl

variable {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb}

theorem valuation_legendre_parameter_eq_one (h : GoodOrdinaryReductionAt l O e) : O.valuation (lam e) = 1 ∧ O.valuation (lam e - 1) = 1 := by
  have h20 : e 2 - e 0 ≠ 0 := sub_ne_zero.2 (CurveReductionLemmas.LegendreValuationStep.dst_of_GO h).2.1.symm
  have q : lam e - 1 = (e 1 - e 2) / (e 2 - e 0) := by rw [lam]; field_simp; ring
  have a := h.unit 1 0 (by decide); have b := h.unit 2 0 (by decide); have c := h.unit 1 2 (by decide)
  rw [q, lam, map_div₀, map_div₀, a, b, c]; simp

theorem distinct_zero_lambda_one (h : GoodOrdinaryReductionAt l O e) : DistinctRoots ![0, lam e, 1] := by
  obtain ⟨a, b⟩ := valuation_legendre_parameter_eq_one h
  refine ⟨?_, by simp, ?_⟩
  · intro hh; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hh; rw [← hh] at a; simp at a
  · intro hh; simp only [Matrix.cons_val_one, Matrix.cons_val_two] at hh
    rw [show lam e - 1 = 0 by simpa [sub_eq_zero] using hh] at b; simp at b

theorem memD {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) (T : Pt (lg e)) :
    T ∈ D ↔ l • T = 0 ∧ E1 O.valuation T := by
  rw [← Finset.mem_coe, hD]; rfl

theorem nsmul_mem_canonical (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T : Pt (lg e)} (hT : T ∈ D) (n : ℕ) :
    n • T ∈ D := by
  rw [← Finset.mem_coe, hD] at hT ⊢
  induction n with
  | zero => rw [zero_nsmul]; exact ⟨smul_zero _, Or.inl rfl⟩
  | succ n ih => rw [succ_nsmul]; exact CurveReductionLemmas.LegendreValuationStep.can_add h ih hT

theorem card_canonicalSubgroup (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) : D.card = l := by
  have hc : Nat.card (can l O e) = l := h.ord
  rw [← hD, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hc
  exact hc

theorem genCan (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) :
    ∃ T₀ ∈ D, addOrderOf T₀ = l ∧ D = (Finset.range l).image (fun a => a • T₀) := by
  obtain ⟨hl, h5, -⟩ := h.five
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨T₀, hT, h0⟩ := Finset.exists_mem_ne (by rw [card_canonicalSubgroup h hD]; omega) (0 : Pt (lg e))
  have ho : addOrderOf T₀ = l := addOrderOf_eq_prime ((memD hD T₀).1 hT).1 h0
  refine ⟨T₀, hT, ho, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro S hS
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hS
    exact nsmul_mem_canonical h hD hT a
  · rw [card_canonicalSubgroup h hD, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ hab
    · simpa [ho] using ha
    · simpa [ho] using hb

theorem one_lt_valuation_x_canonical (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T : Pt (lg e)} (hT : T ∈ D)
    (h0 : T ≠ 0) : 1 < O.valuation (xc T) ∧ O.valuation (xc T - e 0) = O.valuation (xc T) := by
  have h1 : 1 < O.valuation (xc T) := ((memD hD T).1 hT).2.resolve_left h0
  exact ⟨h1, Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (h.int 0) h1)⟩

theorem valuation_wh_lt_one_canonical (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T : Pt (lg e)} (hT : T ∈ D)
    (h0 : T ≠ 0) : O.valuation (wh T) < 1 := by
  obtain ⟨h1, h2⟩ := one_lt_valuation_x_canonical h hD hT h0
  rw [wh, map_div₀, h2, h.unit 2 0 (by decide)]
  exact (div_lt_one₀ (lt_trans zero_lt_one h1)).2 h1

theorem eval_rv_wh_eq_zero (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T : Pt (lg e)} (hT : T ∈ D)
    (h0 : T ≠ 0) : (rv l (lam e)).eval (wh T) = 0 := by
  obtain ⟨hl, h5, -⟩ := h.five
  have hodd : Odd l := hl.odd_of_ne_two (by omega)
  obtain ⟨h1, -⟩ := one_lt_valuation_x_canonical h hD hT h0
  obtain ⟨ψ, hb, u, r, hu, hr, hψ⟩ := LegendreTranslateComposition.iso e ![0, lam e, 1] (CurveReductionLemmas.LegendreValuationStep.dst_of_GO h) (distinct_zero_lambda_one h) (lambda_zero_mu_one _).symm
  obtain ⟨T', rfl⟩ := hb.2 T
  have hl0 : l • T' = 0 := hb.1 (by rw [map_nsmul, ((memD hD _).1 hT).1, map_zero])
  cases T' with
  | zero => exact absurd (map_zero ψ) h0
  | some x y hxy =>
    obtain ⟨h', hh⟩ := hψ x y hxy
    have e0 : e 0 = r := by simpa using hr 0
    have e2 : e 2 = u ^ 2 + r := by simpa using hr 2
    have hP := (TotallyRealModularity.P.divisionPolynomialRootTorsion_proof Qb _ l x y hxy (LegendreTranslateComposition.legendre_discriminant_ne_zero (distinct_zero_lambda_one h)) hodd).1 hl0
    rw [legendre_eq_curve] at hP
    rw [hh] at h1 ⊢
    change 1 < O.valuation (u ^ 2 * x + r) at h1
    have hx : x ≠ 0 := by
      rintro rfl; rw [mul_zero, zero_add, ← e0] at h1; exact absurd (h.int 0) (not_le.2 h1)
    have hw : wh (Point.some _ _ h' : Pt (lg e)) = x⁻¹ := by
      change (e 2 - e 0) / (u ^ 2 * x + r - e 0) = x⁻¹
      rw [e0, e2]; field_simp; ring
    rw [hw, rv]
    have : Invertible x := invertibleOfNonzero hx
    have key := eval₂_reflect_mul_pow (RingHom.id Qb) x ((l ^ 2 - 1) / 2) ((TotallyRealModularity.P.cv (-(lam e + 1)) (lam e)).preΨ' l)
      (by have := (TotallyRealModularity.P.cv (-(lam e + 1)) (lam e)).natDegree_preΨ'_le l
          rwa [if_neg (Nat.not_even_iff_odd.2 hodd)] at this)
    rw [← eval, ← eval, hP, invOf_eq_inv] at key
    exact (mul_eq_zero.1 key).resolve_right (pow_ne_zero _ hx)

end ModularityOverCMFields.LegendreCanonicalSubgroup
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreCanonicalSubgroup
open ModularityOverCMFields.CurveReductionLemmas

variable {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb}

theorem eq_or_eq_neg_of_xc_eq {P Q : Pt (lg e)} (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : xc P = xc Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x', y', h'⟩
  · exact absurd rfl hQ
  change x = x' at hx; subst hx
  have h1 := (LegendreTranslateComposition.eqn e x y).1 h.1
  have h2 := (LegendreTranslateComposition.eqn e x y').1 h'.1
  have : (y - y') * (y + y') = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 this with h3 | h3
  · left; obtain rfl : y = y' := sub_eq_zero.1 h3; rfl
  · right
    have hy : y = (lg e).toAffine.negY x y' := by simp [negY, lg]; linear_combination h3
    rw [Point.neg_some, Point.some.injEq]; exact ⟨rfl, hy⟩

theorem pointFunction_neg (P : Pt (lg e)) : wh (-P) = wh P := by simp only [wh, xCoord_neg₂]

def gPoly (T₀ : Pt (lg e)) (m : ℕ) : Qb[X] := ∏ a ∈ Finset.Icc 1 m, (X - C (wh (a • T₀)))

section genCan
variable (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T₀ : Pt (lg e)} (hT : T₀ ∈ D)
  (ho : addOrderOf T₀ = l)
include h hD hT ho

omit h hD hT in
theorem nsmul_ne_zero_of_lt_prime {a : ℕ} (ha : 1 ≤ a) (hal : a < l) : a • T₀ ≠ 0 := by
  intro hz
  have := Nat.le_of_dvd (by omega) (ho ▸ addOrderOf_dvd_iff_nsmul_eq_zero.2 hz)
  omega

theorem wh_nsmul_injOn {a b : ℕ} (ha : a ∈ Finset.Icc 1 ((l - 1) / 2)) (hb : b ∈ Finset.Icc 1 ((l - 1) / 2))
    (hw : wh (a • T₀) = wh (b • T₀)) : a = b := by
  obtain ⟨hl, h5, -⟩ := h.five
  rw [Finset.mem_Icc] at ha hb
  have h20 : e 2 - e 0 ≠ 0 := sub_ne_zero.2 (CurveReductionLemmas.LegendreValuationStep.dst_of_GO h).2.1.symm
  have hn : ∀ c, 1 ≤ c → c < l → xc (c • T₀) - e 0 ≠ 0 := fun c h1 h2 hz => by
    have := (one_lt_valuation_x_canonical h hD (nsmul_mem_canonical h hD hT c) (nsmul_ne_zero_of_lt_prime ho h1 h2)).2
    rw [hz, map_zero] at this
    have := (one_lt_valuation_x_canonical h hD (nsmul_mem_canonical h hD hT c) (nsmul_ne_zero_of_lt_prime ho h1 h2)).1
    rw [← (one_lt_valuation_x_canonical h hD (nsmul_mem_canonical h hD hT c) (nsmul_ne_zero_of_lt_prime ho h1 h2)).2, hz, map_zero] at this
    exact absurd this (not_lt.2 zero_le_one)
  have hx : xc (a • T₀) = xc (b • T₀) := by
    have := hw; simp only [wh] at this
    rw [div_eq_div_iff (hn a (by omega) (by omega)) (hn b (by omega) (by omega))] at this
    have := mul_left_cancel₀ h20 this.symm
    linear_combination this
  rcases eq_or_eq_neg_of_xc_eq (nsmul_ne_zero_of_lt_prime ho (by omega) (by omega)) (nsmul_ne_zero_of_lt_prime ho (by omega) (by omega)) hx with hh | hh
  · exact nsmul_injOn_Iio_addOrderOf (by simp [ho]; omega) (by simp [ho]; omega) hh
  · have hz : (a + b) • T₀ = 0 := by rw [add_nsmul, hh, neg_add_cancel]
    exact absurd hz (nsmul_ne_zero_of_lt_prime ho (by omega) (by omega))

theorem erase_eq : D.erase 0 = (Finset.Icc 1 (l - 1)).image (fun a => a • T₀) := by
  obtain ⟨hl, h5, -⟩ := h.five
  ext T
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨h0, hT'⟩
    have hT2 : T ∈ D := hT'
    have hsub : (Finset.range l).image (fun a => a • T₀) ⊆ D := fun S hS => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hS; exact nsmul_mem_canonical h hD hT a
    have heq : (Finset.range l).image (fun a => a • T₀) = D := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_canonicalSubgroup h hD, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      exact nsmul_injOn_Iio_addOrderOf (by simpa [ho] using ha) (by simpa [ho] using hb) hab
    rw [← heq] at hT2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hT2
    rw [Finset.mem_range] at ha
    refine ⟨a, ⟨?_, by omega⟩, rfl⟩
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · exact absurd (zero_nsmul _) h0
    · omega
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨nsmul_ne_zero_of_lt_prime ho h1 (by omega), nsmul_mem_canonical h hD hT a⟩

end genCan

theorem kernelPolynomial_monic (T₀ : Pt (lg e)) (m : ℕ) : (gPoly T₀ m).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem kernelPolynomial_natDegree (T₀ : Pt (lg e)) (m : ℕ) : (gPoly T₀ m).natDegree = m := by
  rw [gPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

section gen2
variable (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T₀ : Pt (lg e)} (hT : T₀ ∈ D)
  (ho : addOrderOf T₀ = l)
include h hD hT ho

theorem prod_X_sub_wh_eq_gPoly_sq : ∏ T ∈ D.erase 0, (X - C (wh T)) = gPoly T₀ ((l - 1) / 2) ^ 2 := by
  obtain ⟨hl, h5, -⟩ := h.five
  obtain ⟨k, hk⟩ := hl.odd_of_ne_two (by omega)
  have hm : (l - 1) / 2 = k := by omega
  rw [erase_eq h hD hT ho, Finset.prod_image (fun a ha b hb hab =>
    nsmul_injOn_Iio_addOrderOf (by simp [ho]; simp at ha; omega) (by simp [ho]; simp at hb; omega) hab)]
  have split : Finset.Icc 1 (l - 1) = Finset.Icc 1 k ∪ (Finset.Icc 1 k).image (fun a => l - a) := by
    ext a; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases ha : a ≤ k
      · exact Or.inl ⟨h1, ha⟩
      · exact Or.inr ⟨l - a, by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩) <;> omega
  have disj : Disjoint (Finset.Icc 1 k) ((Finset.Icc 1 k).image (fun a => l - a)) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_Icc, Finset.mem_image] at ha hb
    obtain ⟨b, hb, rfl⟩ := hb; omega
  rw [split, Finset.prod_union disj, Finset.prod_image (fun a ha b hb hab => by
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb; omega)]
  have hneg : ∀ a ∈ Finset.Icc 1 k, X - C (wh ((l - a) • T₀)) = X - C (wh (a • T₀)) := by
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have : (l - a) • T₀ = -(a • T₀) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← add_nsmul, Nat.sub_add_cancel (by omega), ← ho, addOrderOf_nsmul_eq_zero]
    rw [this, pointFunction_neg]
  rw [Finset.prod_congr rfl hneg, hm, gPoly, sq]

theorem gPoly_dvd_rv : gPoly T₀ ((l - 1) / 2) ∣ rv l (lam e) := by
  obtain ⟨hl, h5, -⟩ := h.five
  refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) fun a ha => ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.2 fun hw => hab (wh_nsmul_injOn h hD hT ho ha hb hw)))
  · simp only [Finset.mem_Icc] at ha
    exact dvd_iff_isRoot.2 (eval_rv_wh_eq_zero h hD (nsmul_mem_canonical h hD hT a) (nsmul_ne_zero_of_lt_prime ho (a := a) (by omega) (by omega)))

theorem valuation_wh_nsmul_lt_one {a : ℕ} (ha : a ∈ Finset.Icc 1 ((l - 1) / 2)) : O.valuation (wh (a • T₀)) < 1 := by
  obtain ⟨hl, h5, -⟩ := h.five
  simp only [Finset.mem_Icc] at ha
  exact valuation_wh_lt_one_canonical h hD (nsmul_mem_canonical h hD hT a) (nsmul_ne_zero_of_lt_prime ho (by omega) (by omega))

end gen2

end ModularityOverCMFields.LegendreCanonicalSubgroup
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule Polynomial IsLocalRing
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreCanonicalSubgroup
open ModularityOverCMFields.CurveReductionLemmas

variable {O : ValuationSubring Qb}

theorem half_sq_sub_one_sub_half {l k : ℕ} (hk : l = 2 * k + 1) : (l ^ 2 - 1) / 2 - (l - 1) / 2 = l * ((l - 1) / 2) ∧
    (l - 1) / 2 ≤ (l ^ 2 - 1) / 2 := by
  have h1 : l ^ 2 = 4 * (k * k) + 4 * k + 1 := by subst hk; ring
  have h2 : l * k = 2 * (k * k) + k := by subst hk; ring
  have h3 : (l - 1) / 2 = k := by omega
  rw [h1, h3, h2]
  generalize k * k = K
  omega

theorem isUnit_cofactor_coeff_zero {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) (hv : O.valuation (l : Qb) < 1) (a₂ a₄ : O)
    (hΔ : (TotallyRealModularity.P.cv (residue O a₂) (residue O a₄)).Δ ≠ 0)
    (hroot : ∃ x, ((TotallyRealModularity.P.cv (residue O a₂) (residue O a₄)).preΨ' l).eval x = 0)
    (G U : O[X]) (hG : G.map (residue O) = X ^ ((l - 1) / 2))
    (hGU : G * U = reflect ((l ^ 2 - 1) / 2) ((TotallyRealModularity.P.cv a₂ a₄).preΨ' l)) : IsUnit (U.coeff 0) := by
  obtain ⟨k, hk⟩ := hl.odd_of_ne_two (by omega)
  obtain ⟨c, Z, hc, hp, hZ⟩ := TotallyRealModularity.P.fac TotallyRealModularity.P.divisionPolynomialRootTorsion_proof l O _ _ hl h5 hv hΔ
  have hmap : (TotallyRealModularity.P.cv a₂ a₄).map (residue O) = TotallyRealModularity.P.cv (residue O a₂) (residue O a₄) := by
    ext <;> simp [TotallyRealModularity.P.cv]
  have hZm : Z.card = (l - 1) / 2 := by
    rcases hZ with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0; subst h0
      obtain ⟨x, hx⟩ := hroot
      rw [hp] at hx; simp at hx; exact hc hx
    · exact h0
  have hQ : (∏ x ∈ Z, (X - C x) ^ l).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  have hQd : (∏ x ∈ Z, (X - C x) ^ l).natDegree = l * ((l - 1) / 2) := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
    simp [natDegree_pow, hZm, mul_comm]
  have hcoef : ((TotallyRealModularity.P.cv (residue O a₂) (residue O a₄)).preΨ' l).coeff (l * ((l - 1) / 2)) = c := by
    rw [hp, coeff_C_mul, ← hQd, hQ.coeff_natDegree, mul_one]
  have key := congrArg (fun p => (p.map (residue O)).coeff ((l - 1) / 2)) hGU
  simp only [Polynomial.map_mul, hG, ← reflect_map, ← map_preΨ', hmap] at key
  obtain ⟨d1, d2⟩ := half_sq_sub_one_sub_half hk
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_map, coeff_reflect, revAt_le d2, d1, hcoef] at key
  exact (residue_ne_zero_iff_isUnit _).1 (key ▸ hc)

end ModularityOverCMFields.LegendreCanonicalSubgroup
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreCanonicalSubgroup
open ModularityOverCMFields.CurveReductionLemmas

variable {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb}

theorem exists_divisionPoly_root_of_torsion (h : GoodOrdinaryReductionAt l O e) {T : Pt (lg e)} (h0 : T ≠ 0) (hlT : l • T = 0) :
    ∃ x, ((TotallyRealModularity.P.cv (-(lam e + 1)) (lam e)).preΨ' l).eval x = 0 ∧ xc T - e 0 = (e 2 - e 0) * x := by
  obtain ⟨hl, h5, -⟩ := h.five
  have hodd : Odd l := hl.odd_of_ne_two (by omega)
  obtain ⟨ψ, hb, u, r, hu, hr, hψ⟩ := LegendreTranslateComposition.iso e ![0, lam e, 1] (CurveReductionLemmas.LegendreValuationStep.dst_of_GO h) (distinct_zero_lambda_one h) (lambda_zero_mu_one _).symm
  obtain ⟨T', rfl⟩ := hb.2 T
  have hl0 : l • T' = 0 := hb.1 (by rw [map_nsmul, hlT, map_zero])
  cases T' with
  | zero => exact absurd (map_zero ψ) h0
  | some x y hxy =>
    obtain ⟨h', hh⟩ := hψ x y hxy
    have e0 : e 0 = r := by simpa using hr 0
    have e2 : e 2 = u ^ 2 + r := by simpa using hr 2
    have hP := (TotallyRealModularity.P.divisionPolynomialRootTorsion_proof Qb _ l x y hxy (LegendreTranslateComposition.legendre_discriminant_ne_zero (distinct_zero_lambda_one h)) hodd).1 hl0
    rw [legendre_eq_curve] at hP
    refine ⟨x, hP, ?_⟩
    rw [hh]; change u ^ 2 * x + r - e 0 = (e 2 - e 0) * x
    rw [e0, e2]; ring

theorem exists_integral_divisionPoly_root (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) :
    ∃ x : Qb, O.valuation x ≤ 1 ∧ ((TotallyRealModularity.P.cv (-(lam e + 1)) (lam e)).preΨ' l).eval x = 0 := by
  obtain ⟨hl, h5, -⟩ := h.five
  obtain ⟨M, hM, hMc⟩ := CurveReductionLemmas.LegendreValuationStep.tors (CurveReductionLemmas.LegendreValuationStep.dst_of_GO h) hl.ne_zero
  have hns : ¬ M ⊆ D := fun hs => by
    have := Finset.card_le_card hs
    rw [hMc, card_canonicalSubgroup h hD] at this
    nlinarith
  obtain ⟨T, hTM, hTD⟩ := Finset.not_subset.1 hns
  have hlT := (hM T).1 hTM
  have hE : ¬ E1 O.valuation T := fun hE => hTD ((memD hD T).2 ⟨hlT, hE⟩)
  have h0 : T ≠ 0 := fun h0 => hE (Or.inl h0)
  have h1 : O.valuation (xc T) ≤ 1 := not_lt.1 fun h1 => hE (Or.inr h1)
  obtain ⟨x, hx, hxe⟩ := exists_divisionPoly_root_of_torsion h h0 hlT
  refine ⟨x, ?_, hx⟩
  have hv := congrArg O.valuation hxe
  rw [map_mul, h.unit 2 0 (by decide), one_mul] at hv
  rw [← hv]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 (h.int 0))

theorem valuation_discriminant_eq_one (h : GoodOrdinaryReductionAt l O e) : O.valuation (TotallyRealModularity.P.cv (-(lam e + 1)) (lam e)).Δ = 1 := by
  have h20 : e 2 - e 0 ≠ 0 := sub_ne_zero.2 (CurveReductionLemmas.LegendreValuationStep.dst_of_GO h).2.1.symm
  have hq : (TotallyRealModularity.P.cv (-(lam e + 1)) (lam e)).Δ = (lg e).Δ / (e 2 - e 0) ^ 6 := by
    rw [← legendre_eq_curve, LegendreTranslateComposition.dlt, LegendreTranslateComposition.dlt]; simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp; ring
  rw [hq, map_div₀, map_pow, (CurveReductionLemmas.LegendreValuationStep.legendre_integral_coefficients h).Δ, h.unit 2 0 (by decide)]; simp

end ModularityOverCMFields.LegendreCanonicalSubgroup
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule Polynomial IsLocalRing
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas

theorem canPoly : CanPoly := by
  intro l O e D h hD
  obtain ⟨hl, h5, hv⟩ := h.five
  obtain ⟨T₀, hT, ho, -⟩ := LegendreCanonicalSubgroup.genCan h hD
  have hμO : lam e ∈ O := (O.valuation_le_one_iff _).1 (le_of_eq (LegendreCanonicalSubgroup.valuation_legendre_parameter_eq_one h).1)
  let a₂ : O := ⟨-(lam e + 1), neg_mem (add_mem hμO (one_mem _))⟩
  let a₄ : O := ⟨lam e, hμO⟩
  have hinj : Function.Injective (algebraMap O Qb) := fun a b hab => Subtype.ext hab
  have hW : (TotallyRealModularity.P.cv a₂ a₄).map (algebraMap O Qb) = TotallyRealModularity.P.cv (-(lam e + 1)) (lam e) := by
    ext <;> simp [TotallyRealModularity.P.cv, a₂, a₄]
  have hR : (reflect ((l ^ 2 - 1) / 2) ((TotallyRealModularity.P.cv a₂ a₄).preΨ' l)).map (algebraMap O Qb) = rv l (lam e) := by
    rw [← reflect_map, ← map_preΨ', hW]; rfl
  have hwO : ∀ a ∈ Finset.Icc 1 ((l - 1) / 2), wh (a • T₀) ∈ O := fun a ha =>
    (O.valuation_le_one_iff _).1 (LegendreCanonicalSubgroup.valuation_wh_nsmul_lt_one h hD hT ho ha).le
  let wO : ℕ → O := fun a => if hh : wh (a • T₀) ∈ O then ⟨_, hh⟩ else 0
  have hwι : ∀ a ∈ Finset.Icc 1 ((l - 1) / 2), algebraMap O Qb (wO a) = wh (a • T₀) := fun a ha => by
    simp [wO, dif_pos (hwO a ha)]
  let G : O[X] := ∏ a ∈ Finset.Icc 1 ((l - 1) / 2), (X - C (wO a))
  have hGm : G.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hGι : G.map (algebraMap O Qb) = LegendreCanonicalSubgroup.gPoly T₀ ((l - 1) / 2) := by
    simp only [G, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, LegendreCanonicalSubgroup.gPoly]
    exact Finset.prod_congr rfl fun a ha => by rw [hwι a ha]
  have hGπ : G.map (residue O) = X ^ ((l - 1) / 2) := by
    simp only [G, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    rw [Finset.prod_congr rfl (g := fun _ => X) fun a ha => ?_]
    · simp
    · have : residue O (wO a) = 0 := (residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 (by
        rw [show ((wO a : O) : Qb) = algebraMap O Qb (wO a) from rfl, hwι a ha]; exact LegendreCanonicalSubgroup.valuation_wh_nsmul_lt_one h hD hT ho ha))
      rw [this, map_zero, sub_zero]
  set U := reflect ((l ^ 2 - 1) / 2) ((TotallyRealModularity.P.cv a₂ a₄).preΨ' l) /ₘ G with hUdef
  have hUι : U.map (algebraMap O Qb) = rv l (lam e) /ₘ LegendreCanonicalSubgroup.gPoly T₀ ((l - 1) / 2) := by
    rw [hUdef, map_divByMonic _ hGm, hR, hGι]
  have hgu : LegendreCanonicalSubgroup.gPoly T₀ ((l - 1) / 2) * (rv l (lam e) /ₘ LegendreCanonicalSubgroup.gPoly T₀ ((l - 1) / 2)) = rv l (lam e) := by
    have h1 := modByMonic_add_div (rv l (lam e)) (LegendreCanonicalSubgroup.gPoly T₀ ((l - 1) / 2))
    rwa [(modByMonic_eq_zero_iff_dvd (LegendreCanonicalSubgroup.kernelPolynomial_monic T₀ _)).2 (LegendreCanonicalSubgroup.gPoly_dvd_rv h hD hT ho), zero_add] at h1
  have hGU : G * U = reflect ((l ^ 2 - 1) / 2) ((TotallyRealModularity.P.cv a₂ a₄).preΨ' l) := by
    apply map_injective _ hinj
    rw [Polynomial.map_mul, hGι, hUι, hgu, hR]
  have hΔ : (TotallyRealModularity.P.cv (residue O a₂) (residue O a₄)).Δ ≠ 0 := by
    have hm : (TotallyRealModularity.P.cv a₂ a₄).map (residue O) = TotallyRealModularity.P.cv (residue O a₂) (residue O a₄) := by
      ext <;> simp [TotallyRealModularity.P.cv]
    rw [← hm, map_Δ]
    refine (residue_ne_zero_iff_isUnit _).2 ((O.valuation_eq_one_iff _).2 ?_)
    rw [show (((TotallyRealModularity.P.cv a₂ a₄).Δ : O) : Qb) = algebraMap O Qb (TotallyRealModularity.P.cv a₂ a₄).Δ from rfl, ← map_Δ, hW]
    exact LegendreCanonicalSubgroup.valuation_discriminant_eq_one h
  have hroot : ∃ x, ((TotallyRealModularity.P.cv (residue O a₂) (residue O a₄)).preΨ' l).eval x = 0 := by
    obtain ⟨x, hx1, hx⟩ := LegendreCanonicalSubgroup.exists_integral_divisionPoly_root h hD
    have hxO : x ∈ O := (O.valuation_le_one_iff _).1 hx1
    refine ⟨residue O ⟨x, hxO⟩, ?_⟩
    have hm : (TotallyRealModularity.P.cv a₂ a₄).map (residue O) = TotallyRealModularity.P.cv (residue O a₂) (residue O a₄) := by
      ext <;> simp [TotallyRealModularity.P.cv]
    have h0 : ((TotallyRealModularity.P.cv a₂ a₄).preΨ' l).eval ⟨x, hxO⟩ = 0 := by
      apply hinj
      rw [← eval₂_at_apply, ← eval_map, ← map_preΨ', hW, map_zero]
      exact hx
    rw [← hm, map_preΨ', eval_map, eval₂_at_apply, h0, map_zero]
  have hu0 := LegendreCanonicalSubgroup.isUnit_cofactor_coeff_zero hl h5 hv a₂ a₄ hΔ hroot G U hGπ hGU
  refine ⟨LegendreCanonicalSubgroup.gPoly T₀ ((l - 1) / 2), rv l (lam e) /ₘ LegendreCanonicalSubgroup.gPoly T₀ ((l - 1) / 2), LegendreCanonicalSubgroup.kernelPolynomial_monic _ _,
    LegendreCanonicalSubgroup.kernelPolynomial_natDegree _ _, LegendreCanonicalSubgroup.prod_X_sub_wh_eq_gPoly_sq h hD hT ho, hgu, fun i => ?_, fun i => ?_, ?_⟩
  · rw [← hGι, coeff_map]; exact (O.valuation_le_one_iff _).2 (G.coeff i).2
  · rw [← hUι, coeff_map]; exact (O.valuation_le_one_iff _).2 (U.coeff i).2
  · rw [← hUι, coeff_map]; exact (O.valuation_eq_one_iff _).1 hu0

end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas
open ModularityOverCMFields.LegendreQuotientExistence

theorem quotLOf : QuotLOf := by
  intro hX hV hY hA hE hO hR e C hd hS
  obtain ⟨φ₀, hq⟩ := exists_quotientIsogenyMap hX hV hY hd hS
  have := infPt hd
  have hadd := hE _ _ φ₀ (hA e C φ₀ hd hS hX hV hY hq)
  let φ : Pt (lg e) →+ Pt (lg (ep C)) := AddMonoidHom.mk' φ₀ hadd
  have hq' : IsQuotientIsogenyMap C φ := hq
  refine ⟨ep C, quotient_roots_distinct hX hV hd hS, φ, ?_⟩
  refine ⟨fun P => ⟨hq.1 P, fun h => by_contra fun hn => (hq.2 P hn).1 h⟩,
    hO e C φ hd hS hX hV hY hq', hR e C φ hd hS hq', fun P hP i => ?_⟩
  rw [(hq'.2 P hP).2.1]
  exact ModularityOverCMFields.LegendreQuotientExistence.normX_sub_quotient_root hX hV hd hS hP i

theorem contrOf : ContrOf := by
  intro hP hL hH hE hC l O e e' f f' D D' φ φ' hg hg' hD hD' hq hq' hv
  obtain ⟨g, u, gm, gd, gp, gu, gi, ui, u0⟩ := hP l O e D hg hD
  obtain ⟨g', u', gm', gd', gp', gu', gi', ui', u0'⟩ := hP l O e' D' hg' hD'
  obtain ⟨h1, h2, h3⟩ := hg.five
  have m := lamInt hg
  have m' := lamInt hg'
  have lo := hL l O (lam e) g u h1 h2 h3 m gm gd gi ui u0 gu
  have lo' := hL l O (lam e') g' u' h1 h2 h3 m' gm' gd' gi' ui' u0' gu'
  have hen := hH l O (lam e) (lam e') g u g' u' h1 h2 h3 m m' hv gm gm' gd gd' gi ui u0 gi' ui' u0'
    lo lo' gu gu'
  exact hE l O (lam e) (lam e') (lam f) (lam f') g g' h1 h2 h3 m m' hv gm gm' gd gd' gi gi' lo lo'
    hen (lamForm hC hg hD hq gd gp) (lamForm hC hg' hD' hq' gd' gp')

theorem galCOf' (hC : CanPoly) (hL : LowCoeff) : GalCOf := by
  intro hLeg hProjectiveLineFourPlaces hEt K _ _ _ W _ hT
  obtain ⟨σ, e, V, hd, hV, hcm⟩ := hLeg K W
  obtain ⟨k, l, O, P, L, -, hk, hgo, hP, hl, hct, hdec, hq, hn⟩ := hProjectiveLineFourPlaces K W σ e V hT hd hV
  refine ⟨e, l, O, P, k, L, hd, hcm, hgo, hP, hl, hct, hk, hdec, hq, fun n => ?_⟩
  obtain ⟨a, b, c, d, f, i⟩ := hn n
  exact ⟨a, b, c, fun T hT' hE => hEt l O P k e (L n) n hgo hP hl hct hdec hq hk b c i hC hL T hT' hE,
    d, fun g hg T hT' => f g (hdec hg) T hT'⟩

theorem galCOf : GalCOf := galCOf' canPoly lowCoeff

end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule CharactersWithLocalConditions Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreTranslateComposition
open ModularityOverCMFields.CurveReductionLemmas
variable {e : Fin 3 → Qb}

def sh (e : Fin 3 → Qb) (i : Fin 3) : Fin 3 → Qb := fun t => e t - e i

theorem dst_sh (he : DistinctRoots e) (i : Fin 3) : DistinctRoots (sh e i) :=
  ⟨sub_left_injective.ne he.1, sub_left_injective.ne he.2.1, sub_left_injective.ne he.2.2⟩

theorem legendre_shift_eq_curve (e : Fin 3 → Qb) (i : Fin 3) :
    lg (sh e i) = TotallyRealModularity.P.cv (lg (sh e i)).a₂ (lg (sh e i)).a₄ := by
  have : sh e i 0 * sh e i 1 * sh e i 2 = 0 := by fin_cases i <;> simp [sh]
  ext <;> simp [lg, TotallyRealModularity.P.cv, this]

theorem sh_iso (e : Fin 3 → Qb) (i : Fin 3) : ∃ ψ : Pt (lg (sh e i)) →+ Pt (lg e), Function.Bijective ψ ∧
    ∀ P, P ≠ 0 → xc (ψ P) - e i = xc P := by
  obtain ⟨ψ, hb, hψ⟩ := iso_pt _ _ (vc0 1 (e i)) (vc0_smul_lg_eq e (sh e i) 1 (e i) fun t => by simp [sh])
  refine ⟨ψ, hb, fun P hP => ?_⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  obtain ⟨h', q⟩ := hψ x y h
  rw [q]
  show variableChangeX _ x - e i = x
  simp [variableChangeX, vc0]

theorem e4 {n m : ℕ} (hn : n = 2 * m + 1) : n ^ 2 = 4 * (m * m + m) + 1 := by subst hn; ring

theorem ccD (he : DistinctRoots e) {n m : ℕ} (hn : n = 2 * m + 1) {D : Finset (Pt (lg e))}
    (hD : ∀ P, P ∈ D ↔ n • P = 0) (i : Fin 3) :
    (n : Qb) ^ 2 * cc D (e i) = (lg (sh e i)).a₄ ^ (2 * (m * m + m)) := by
  have ho : Odd n := ⟨m, hn⟩
  have n0 : (n : Qb) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hΔ := legendre_discriminant_ne_zero (dst_sh he i)
  obtain ⟨T, hT, hc⟩ := TotallyRealModularity.P.F.tors_ex (lg (sh e i)) (by omega : n ≠ 0) hΔ n0
  have hp := congrArg (Polynomial.eval 0) (TotallyRealModularity.P.F.psi_sq TotallyRealModularity.P.divisionPolynomialRootTorsion_proof (lg (sh e i)) ho hΔ n0 T hT hc)
  obtain ⟨k, hk⟩ := TotallyRealModularity.P.two.1 Qb (lg (sh e i)).a₂ (lg (sh e i)).a₄ n ho
  rw [← legendre_shift_eq_curve] at hk
  have h4 : (n ^ 2 - 1) / 4 = m * m + m := by
    rw [e4 hn, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
  have hcT : T.card = 4 * (m * m + m) := by rw [e4 hn] at hc; omega
  rw [eval_pow, hk, h4, eval_mul, eval_C, eval_prod] at hp
  simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, hcT] at hp
  obtain ⟨ψ, hb, hx⟩ := sh_iso e i
  have hcc : ∏ P ∈ T, xc P = cc D (e i) := by
    show ∏ P ∈ T, xc P = ∏ S ∈ D.erase 0, (xc S - e i)
    refine Finset.prod_bij (fun P _ => ψ P) (fun P hP => ?_) (fun P _ Q _ h => hb.1 h) (fun S hS => ?_)
      (fun P hP => (hx P ((hT P).1 hP).1).symm)
    · obtain ⟨h0, h1⟩ := (hT P).1 hP
      exact Finset.mem_erase.2 ⟨fun h => h0 (hb.1 (h.trans (map_zero ψ).symm)),
        (hD _).2 (by rw [← map_nsmul, h1, map_zero])⟩
    · obtain ⟨P, rfl⟩ := hb.2 S
      obtain ⟨h0, h1⟩ := Finset.mem_erase.1 hS
      exact ⟨P, (hT P).2 ⟨fun h => h0 (by rw [h, map_zero]),
        hb.1 (by rw [map_nsmul, (hD _).1 h1, map_zero])⟩, rfl⟩
  rw [hcc] at hp
  have m1 : ((-1 : Qb) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have m2 : (-1 : Qb) ^ (4 * (m * m + m)) = 1 := by rw [pow_mul]; norm_num
  rw [mul_pow, m1, one_mul, ← pow_mul, m2, one_mul] at hp
  rw [← hp, mul_comm]

theorem pw (L A B N : Qb) (hN : N ≠ 0) (q : ℕ) :
    L ^ (4 * q + 1) * ((A ^ (2 * q) / N) / (B ^ (2 * q) / N)) ^ 2 = L * (L * A / B) ^ (4 * q) := by
  rw [div_div_div_cancel_right₀ hN, ← div_pow, ← pow_mul, mul_div_assoc, mul_pow, pow_succ,
    show 2 * q * 2 = 4 * q by ring]
  ring

theorem lambda_quotient_torsion_eq : ∀ (e e' : Fin 3 → Qb) (D : Finset (Pt (lg e))) φ (n : ℕ), DistinctRoots e → Odd n →
    (∀ P, P ∈ D ↔ n • P = 0) → Quo e e' D φ → lam e' = lam e := by
  intro e e' D φ n he ⟨m, hn⟩ hD hQ
  rw [lambda_quotient_eq e e' D φ he hQ]
  have n0 : (n : Qb) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨T, hT, hc⟩ := TotallyRealModularity.P.F.tors_ex (lg e) (by omega : n ≠ 0) (legendre_discriminant_ne_zero he) n0
  have hE : D.erase 0 = T := by
    ext P; rw [Finset.mem_erase, hT, hD]
  have hcard : D.card = 4 * (m * m + m) + 1 := by
    rw [← Finset.card_erase_add_one (zero_mem hQ), hE, hc, e4 hn]
  have c1 := ccD he hn hD 1
  have c2 := ccD he hn hD 2
  set q := m * m + m
  have h1 : (lg (sh e 1)).a₄ = (e 0 - e 1) * (e 2 - e 1) := by simp only [lg, sh]; ring
  have h2 : (lg (sh e 2)).a₄ = (e 0 - e 2) * (e 1 - e 2) := by simp only [lg, sh]; ring
  rw [h1] at c1; rw [h2] at c2
  have a1 : (e 0 - e 1) * (e 2 - e 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 he.1) (sub_ne_zero.2 he.2.2.symm)
  have b0 : e 2 - e 0 ≠ 0 := sub_ne_zero.2 he.2.1.symm
  have a0 : e 0 - e 1 ≠ 0 := sub_ne_zero.2 he.1
  have a2 : e 2 - e 1 ≠ 0 := sub_ne_zero.2 he.2.2.symm
  have r : lam e * ((e 0 - e 2) * (e 1 - e 2)) / ((e 0 - e 1) * (e 2 - e 1)) = -1 := by
    simp only [lam]; field_simp; ring
  have k1 : cc D (e 1) = ((e 0 - e 1) * (e 2 - e 1)) ^ (2 * q) / (n : Qb) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ n0), ← c1]; ring
  have k2 : cc D (e 2) = ((e 0 - e 2) * (e 1 - e 2)) ^ (2 * q) / (n : Qb) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ n0), ← c2]; ring
  have key := pw (lam e) ((e 0 - e 2) * (e 1 - e 2)) ((e 0 - e 1) * (e 2 - e 1)) _ (pow_ne_zero 2 n0) q
  rw [hcard, k1, k2, key, r, pow_mul]; norm_num

end ModularityOverCMFields.LegendreTranslateComposition
end
end
section
open WeierstrassCurve CharactersWithLocalConditions EllipticTateModule
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas

theorem comp : ModularityOverCMFields.CurveReductionLemmas.Comp := ⟨LegendreTranslateComposition.comp, LegendreTranslateComposition.lambda_quotient_torsion_eq, LegendreTranslateComposition.lambda_quotient_eq, LegendreTranslateComposition.iso⟩

end ModularityOverCMFields.CurveReductionLemmas

end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas

theorem quotientXDifferenceConstant_holds : QuotientXDifferenceConstant := by
  intro e C hd hS i j
  have hW := ModularityOverCMFields.LegendreQuotientReduction.discriminant_ne_zero_of_distinct hd
  have hG := EllipticTateModule.fg
  have hP := EllipticTateModule.pointMap_additivity_holds
  have hL := EllipticTateModule.loc
  have hR := EllipticTateModule.t_red hG
  have hD := EllipticTateModule.deg hP hL hR
  obtain ⟨D⟩ := EllipticTateModule.kernelBound_places_statement_holds Qb (lg e) hW
  obtain ⟨-, -, -, -, -, -, -, bj, -, -, cn⟩ := hD _ _ D hW
  have vF : ∀ k, D.v k (LegendreQuotientReduction.GenericQuotientX D hP C i - LegendreQuotientReduction.GenericQuotientX D hP C j) ≤ 1 := fun k => by
    by_cases hk : ∃ T0 ∈ C, D.ev k D.g + T0 = 0
    · obtain ⟨T0, hT0, h0⟩ := hk
      have a := LegendreQuotientReduction.bad D hP hG hR hD hW C hS k T0 hT0 h0 i
      have b := LegendreQuotientReduction.bad D hP hG hR hD hW C hS k T0 hT0 h0 j
      rw [← sub_sub_sub_cancel_right _ _ (xc (D.g + EllipticTateModule.OrdinaryReductionKernel.cs D hP T0))]
      exact (D.v k).map_sub_le a b
    · push Not at hk
      exact (D.v k).map_sub_le (LegendreQuotientReduction.good D hP hR hD hW C hS k hk i).1 (LegendreQuotientReduction.good D hP hR hD hW C hS k hk j).1
  obtain ⟨κ, hκ⟩ := cn _ vF
  refine ⟨κ, fun P hPC => ?_⟩
  obtain ⟨k, hk⟩ := bj.2 P
  simp only at hk
  have hk' : ∀ S ∈ C, D.ev k D.g + S ≠ 0 := fun S hS' h' =>
    hPC (by rw [← hk, eq_neg_of_add_eq_zero_left h']; exact LegendreQuotientReduction.negm hS hS')
  have a := LegendreQuotientReduction.good D hP hR hD hW C hS k hk' i
  have b := LegendreQuotientReduction.good D hP hR hD hW C hS k hk' j
  have r := EllipticTateModule.OrdinaryReductionKernel.reduction_sub₃ (D.rd k) a.1 b.1
  rw [a.2, b.2, hk, hκ, (D.cst k κ).2] at r
  exact r.2.symm

end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
namespace ModularityOverCMFields.CurveReductionLemmas

theorem qAdd : QuotientGenericAdditive :=
  ModularityOverCMFields.LegendreSubgroupProducts.qAdd' EllipticTateModule.pointMap_additivity_holds (EllipticTateModule.t_red EllipticTateModule.fg) (EllipticTateModule.deg EllipticTateModule.pointMap_additivity_holds EllipticTateModule.loc (EllipticTateModule.t_red EllipticTateModule.fg)) EllipticTateModule.kernelBound_places_statement_holds

end ModularityOverCMFields.CurveReductionLemmas
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GenericPointPole

section
variable {K : Type} [Field K] {W : WeierstrassCurve K} {D : CurveFunctionField W}

theorem genNe (H : ParallelogramDegreeForm.Hy D) (hg : ∀ R, D.g ≠ D.c R) (S : Pt W) : D.g + D.c S ≠ 0 := fun h => by
  apply hg (-S)
  have h1 : D.c (-S) + D.c S = 0 := by rw [← H.constAdd, neg_add_cancel, H.c0]
  rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left h1]

theorem genPole (H : ParallelogramDegreeForm.Hy D) (hg : ∀ R, D.g ≠ D.c R) (i : D.ι) (S : Pt W) (h : D.ev i D.g + S = 0) :
    1 < D.v i (xc (D.g + D.c S)) := by
  have e : D.ev i (D.g + D.c S) = 0 := by rw [H.eadd, H.evalConst₂, h]
  rcases (H.ee1 i _).1 e with c | c
  · exact absurd c (genNe H hg S)
  · exact c

theorem finiteAt (H : ParallelogramDegreeForm.Hy D) (i : D.ι) (R : Pt (W.map D.j)) (hR : ¬ E1 (D.v i) R) :
    D.v i (xc R) ≤ 1 ∧ D.π i (xc R) = xc (D.ev i R) := by
  cases R with
  | zero => exact absurd (Or.inl rfl) hR
  | some x y h =>
    have hv : D.v i x ≤ 1 := not_lt.1 fun c => hR (Or.inr c)
    obtain ⟨-, h', e⟩ := H.r4 i x y h hv
    refine ⟨hv, ?_⟩
    rw [e]; rfl

theorem genFin (H : ParallelogramDegreeForm.Hy D) (i : D.ι) (S : Pt W) (h : D.ev i D.g + S ≠ 0) :
    D.v i (xc (D.g + D.c S)) ≤ 1 ∧ D.π i (xc (D.g + D.c S)) = xc (D.ev i D.g + S) := by
  have e : D.ev i (D.g + D.c S) = D.ev i D.g + S := by rw [H.eadd, H.evalConst₂]
  rw [← e]
  exact finiteAt H i _ fun c => h (by rw [← e]; exact (H.ee1 i _).2 c)

theorem termAt (i : D.ι) {x : D.L} (hx : D.v i x ≤ 1) (a : K) :
    D.v i (x - D.j a) ≤ 1 ∧ D.π i (x - D.j a) = D.π i x - a := by
  have h := D.cst i (-a)
  have e : x - D.j a = x + D.j (-a) := by rw [map_neg, sub_eq_add_neg]
  rw [e]
  exact ⟨(D.v i).map_add_le hx h.1, by rw [(D.rd i).add _ _ hx h.1, h.2, sub_eq_add_neg]⟩

theorem prodAt (i : D.ι) {ι : Type*} (s : Finset ι) (f : ι → D.L) (h : ∀ t ∈ s, D.v i (f t) ≤ 1) :
    D.v i (∏ t ∈ s, f t) ≤ 1 ∧ D.π i (∏ t ∈ s, f t) = ∏ t ∈ s, D.π i (f t) := by
  induction s using Finset.induction_on with
  | empty => simp [(D.rd i).one]
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
    have h0 := h a (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert ha]
    refine ⟨by rw [map_mul]; exact mul_le_one' h0 i1, ?_⟩
    rw [(D.rd i).mul _ _ h0 i1, i2]

def translateXProd (D : CurveFunctionField W) (C : Finset (Pt W)) (a : K) : D.L := ∏ S ∈ C, (xc (D.g + D.c S) - D.j a)

theorem translateXProd_integral (H : ParallelogramDegreeForm.Hy D) (i : D.ι) (C : Finset (Pt W)) (a : K) (h : ∀ S ∈ C, D.ev i D.g + S ≠ 0) :
    D.v i (translateXProd D C a) ≤ 1 ∧ D.π i (translateXProd D C a) = ∏ S ∈ C, (xc (D.ev i D.g + S) - a) := by
  have t : ∀ S ∈ C, D.v i (xc (D.g + D.c S) - D.j a) ≤ 1 ∧
      D.π i (xc (D.g + D.c S) - D.j a) = xc (D.ev i D.g + S) - a := fun S hS => by
    obtain ⟨h1, h2⟩ := genFin H i S (h S hS)
    rw [← h2]; exact termAt i h1 a
  obtain ⟨p1, p2⟩ := prodAt i C _ fun S hS => (t S hS).1
  exact ⟨p1, p2.trans (Finset.prod_congr rfl fun S hS => (t S hS).2)⟩

theorem one_lt_valuation_translateXProd (H : ParallelogramDegreeForm.Hy D) (hg : ∀ R, D.g ≠ D.c R) (i : D.ι) (C : Finset (Pt W)) (a : K) (S₀ : Pt W)
    (hS : S₀ ∈ C) (h0 : D.ev i D.g + S₀ = 0)
    (h : ∀ S ∈ C, S ≠ S₀ → D.ev i D.g + S ≠ 0 ∧ xc (D.ev i D.g + S) ≠ a) : 1 < D.v i (translateXProd D C a) := by
  have t : ∏ S ∈ C.erase S₀, D.v i (xc (D.g + D.c S) - D.j a) = 1 := Finset.prod_eq_one fun S hS' => by
    obtain ⟨n1, n2⟩ := h S (Finset.mem_of_mem_erase hS') (Finset.ne_of_mem_erase hS')
    obtain ⟨h1, h2⟩ := genFin H i S n1
    obtain ⟨t1, t2⟩ := termAt i h1 a
    refine le_antisymm t1 (not_lt.1 fun c => ?_)
    have := ((D.rd i).ker _ t1).2 c
    rw [t2, h2] at this
    exact n2 (sub_eq_zero.1 this)
  rw [translateXProd, ← Finset.mul_prod_erase C _ hS, map_mul, map_prod, t, mul_one]
  have p := genPole H hg i S₀ h0
  by_contra c
  have c' := not_lt.1 c
  have e : xc (D.g + D.c S₀) = (xc (D.g + D.c S₀) - D.j a) + D.j a := by ring
  rw [e] at p
  exact absurd p (not_lt.2 ((D.v i).map_add_le c' (D.cst i a).1))

theorem exists_good_place_value_eq (D : CurveFunctionField W) (hc : ∀ f : D.L, (∀ i, D.v i f ≤ 1) → ∃ a, f = D.j a) (F : D.L) (good : D.ι → Prop)
    (hA : ∀ i, ¬ good i → 1 < D.v i F) (hB : ∀ i, good i → D.v i F ≤ 1) (i₀ : D.ι) (h₀ : ¬ good i₀) (b : K) :
    ∃ i, good i ∧ D.π i F = b := by
  have nc : ∀ c, F ≠ D.j c := fun c h => by
    have := hA i₀ h₀
    rw [h] at this
    exact absurd this (not_lt.2 (D.cst i₀ c).1)
  have G0 : F - D.j b ≠ 0 := sub_ne_zero.2 (nc b)
  have ex : ∃ i, 1 < D.v i (F - D.j b)⁻¹ := by
    by_contra h
    push_neg at h
    obtain ⟨a, ha⟩ := hc _ h
    have a0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact G0 (inv_eq_zero.1 ha)
    apply nc (b + a⁻¹)
    have e : F - D.j b = D.j a⁻¹ := by rw [map_inv₀, ← ha, inv_inv]
    rw [map_add, ← e]; ring
  obtain ⟨i, hi⟩ := ex
  have hG : D.v i (F - D.j b) < 1 := by
    rw [map_inv₀] at hi
    exact (one_lt_inv₀ (zero_lt_iff.2 ((D.v i).ne_zero_iff.2 G0))).1 hi
  have hb := D.cst i b
  by_cases hgd : good i
  · refine ⟨i, hgd, ?_⟩
    obtain ⟨-, t2⟩ := termAt i (hB i hgd) b
    have := ((D.rd i).ker _ hG.le).2 hG
    rw [t2] at this
    exact sub_eq_zero.1 this
  · exfalso
    have p := hA i hgd
    have e : F = (F - D.j b) + D.j b := by ring
    rw [e] at p
    exact absurd p (not_lt.2 ((D.v i).map_add_le hG.le hb.1))

theorem eqOrNeg {R P : Pt W} (hR : R ≠ 0) (hP : P ≠ 0) (hx : xc R = xc P) : R = P ∨ -R = P := by
  cases R with
  | zero => exact absurd rfl hR
  | some x y h =>
    cases P with
    | zero => exact absurd rfl hP
    | some x' y' h' =>
      change x = x' at hx
      subst hx
      rcases Affine.Y_eq_of_X_eq h'.1 h.1 rfl with c | c
      · subst c; exact Or.inl rfl
      · subst c; right; simp [Affine.Point.neg_some]
end
end ModularityOverCMFields.GenericPointPole
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas
open ModularityOverCMFields.GenericPointPole

theorem qOnto : QuotientMapSurjective := by
  intro e C φ hd hs _ _ _ hq P'
  have hW := ModularityOverCMFields.LegendreTranslateComposition.legendre_discriminant_ne_zero hd
  obtain ⟨D⟩ := EllipticTateModule.kernelBound_places_statement_holds Qb (lg e) hW
  obtain ⟨-, -, -, -, -, -, -, bij, hg, -, hc⟩ := EllipticTateModule.L.deg Qb (lg e) D hW
  have H := ParallelogramDegreeForm.hy EllipticTateModule.L.pm EllipticTateModule.L.red EllipticTateModule.L.deg D hW
  by_cases h0 : P' = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  have nx : ∀ R ∈ C, R ≠ 0 → xc R ≠ e 0 := fun R hR n c =>
    n (ModularityOverCMFields.LegendreTwoTorsion.noOrdTwo hs hR (ModularityOverCMFields.LegendreTwoTorsion.ordTwo n c))
  have c0 : cc C (e 0) ≠ 0 := Finset.prod_ne_zero_iff.2 fun R hR =>
    sub_ne_zero.2 (nx R (Finset.mem_of_mem_erase hR) (Finset.ne_of_mem_erase hR))
  have hB : ∀ i, D.ev i D.g ∉ C → ∀ S ∈ C, D.ev i D.g + S ≠ 0 := fun i hi S hS c => hi (by
    rw [eq_neg_of_add_eq_zero_left c]; exact ModularityOverCMFields.LegendreTwoTorsion.neg_mem hs hS)
  obtain ⟨i₀, hi₀⟩ := bij.2 0
  obtain ⟨i, hi, hπ⟩ := exists_good_place_value_eq D hc (translateXProd D C (e 0)) (fun i => D.ev i D.g ∉ C)
    (fun i hi => by
      have hP : D.ev i D.g ∈ C := not_not.1 hi
      refine one_lt_valuation_translateXProd H hg i C (e 0) (-D.ev i D.g) (ModularityOverCMFields.LegendreTwoTorsion.neg_mem hs hP) (add_neg_cancel _) fun S hS n => ?_
      have n1 : D.ev i D.g + S ≠ 0 := fun c => n (eq_neg_of_add_eq_zero_right c)
      exact ⟨n1, nx _ (hs.2.1 _ hP _ hS) n1⟩)
    (fun i hi => (translateXProd_integral H i C (e 0) (hB i hi)).1) i₀
    (fun c => c (by
      have : D.ev i₀ D.g = 0 := hi₀
      rw [this]; exact hs.1)) (cc C (e 0) * xc P')
  have hP : nX C 0 (D.ev i D.g) = xc P' := by
    rw [nX, ← (translateXProd_integral H i C (e 0) (hB i hi)).2, hπ]
    field_simp
  obtain ⟨f0, fx, -⟩ := hq.2 _ hi
  rcases eqOrNeg f0 h0 (fx.trans hP) with c | c
  · exact ⟨_, c⟩
  · exact ⟨-D.ev i D.g, by rw [map_neg, c]⟩

theorem qRat : QuotientMapRational := by
  intro e C φ hd hs hq
  let D : MvPolynomial (Fin 2) Qb := ∏ S ∈ C, (MvPolynomial.X 0 - MvPolynomial.C (xc S))
  have g : ∀ S ∈ C, TotallyRealModularity.X.L.IsPolynomialOverPowerOf D (TotallyRealModularity.X.L.gx (lg e) S) ∧ TotallyRealModularity.X.L.IsPolynomialOverPowerOf D (TotallyRealModularity.X.L.gy (lg e) S) := fun S hS =>
    TotallyRealModularity.X.L.rtT D S ⟨_, Finset.mul_prod_erase C
      (fun S => (MvPolynomial.X 0 - MvPolynomial.C (xc S) : MvPolynomial (Fin 2) Qb)) hS⟩
  have RX : TotallyRealModularity.X.L.IsPolynomialOverPowerOf D fun x y => (∏ S ∈ C, (TotallyRealModularity.X.L.gx (lg e) S x y - e 0)) * (cc C (e 0))⁻¹ :=
    (TotallyRealModularity.X.L.IsPolynomialOverPowerOf.prod C _ fun S hS => (g S hS).1.sub (TotallyRealModularity.X.L.IsPolynomialOverPowerOf.cst D _)).mul (TotallyRealModularity.X.L.IsPolynomialOverPowerOf.cst D _)
  have RY : TotallyRealModularity.X.L.IsPolynomialOverPowerOf D fun x y => (2 : Qb)⁻¹ * ((∏ S ∈ C, TotallyRealModularity.X.L.gy (lg e) S x y) *
      (∏ S ∈ C.erase 0, TotallyRealModularity.X.ps S)⁻¹) :=
    (TotallyRealModularity.X.L.IsPolynomialOverPowerOf.cst D _).mul ((TotallyRealModularity.X.L.IsPolynomialOverPowerOf.prod C _ fun S hS => (g S hS).2).mul (TotallyRealModularity.X.L.IsPolynomialOverPowerOf.cst D _))
  obtain ⟨p₁, n₁, h₁⟩ := RX
  obtain ⟨p₂, n₂, h₂⟩ := RY
  refine ⟨p₁, D ^ n₁, p₂, D ^ n₂, ?_⟩
  refine (((Set.finite_singleton (0 : Pt (lg e))).union C.finite_toSet).union
    (C.finite_toSet.biUnion fun S _ => TotallyRealModularity.X.L.finite_points_xCoord_eq (xc S))).subset fun P hP => ?_
  by_contra hn
  apply hP
  simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq,
    not_or, not_exists] at hn
  obtain ⟨⟨h0, hPC⟩, hx⟩ := hn
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
  have hD0 : D.eval ![x, y] ≠ 0 := by
    simp only [D, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun S hS => ?_
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact sub_ne_zero.2 fun c => hx S hS c
  have hT : ∀ S ∈ C, x ≠ xc S := fun S hS c => hx S hS c
  obtain ⟨f0, ex, ey⟩ := hq.2 _ hPC
  have nx' : nX C 0 (.some x y h) = (∏ S ∈ C, (TotallyRealModularity.X.L.gx (lg e) S x y - e 0)) * (cc C (e 0))⁻¹ := by
    rw [nX, div_eq_mul_inv]
    congr 1
    exact Finset.prod_congr rfl fun S hS => by rw [(TotallyRealModularity.X.L.ev S h (hT S hS)).1]
  have ny' : nY C (.some x y h) = (∏ S ∈ C, TotallyRealModularity.X.L.gy (lg e) S x y) * (∏ S ∈ C.erase 0, TotallyRealModularity.X.ps S)⁻¹ := by
    rw [nY, div_eq_mul_inv]
    congr 1
    exact Finset.prod_congr rfl fun S hS => (TotallyRealModularity.X.L.ev S h (hT S hS)).2
  have e1 := h₁ x y hD0
  have e2 := h₂ x y hD0
  simp only at e1 e2
  have d1 : (D ^ n₁).eval ![x, y] ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hD0
  have d2 : (D ^ n₂).eval ![x, y] ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hD0
  refine ⟨x, y, h, rfl, d1, d2, ?_⟩
  revert f0 ex ey
  generalize φ (.some x y h) = R
  intro f0 ex ey
  cases R with
  | zero => exact absurd rfl f0
  | some X' Y' h' =>
  change X' = _ at ex
  have ey' : 2 * Y' + 0 * X' + 0 = nY C (.some x y h) := ey
  obtain ⟨h'', e''⟩ := TotallyRealModularity.X.L.some_eq h' (x' := p₁.eval ![x, y] / (D ^ n₁).eval ![x, y])
    (y' := p₂.eval ![x, y] / (D ^ n₂).eval ![x, y])
    (by rw [ex, nx', e1, map_pow])
    (by
      rw [map_pow, ← e2, ← ny', ← ey']
      field_simp
      ring)
  exact ⟨h'', e''⟩

end ModularityOverCMFields.CurveReductionLemmas

end
end
section
open Polynomial Finset
noncomputable section
namespace ModularityOverCMFields.DivisionPolynomialCoefficients

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

lemma mul_bound (p q : K[X]) (a b : Γ) (hp : ∀ i, v (p.coeff i) ≤ a) (hq : ∀ i, v (q.coeff i) ≤ b) (n : ℕ) :
    v ((p * q).coeff n) ≤ a * b := by
  rw [coeff_mul]
  apply Valuation.map_sum_le
  intro x _
  rw [map_mul]
  exact mul_le_mul' (hp _) (hq _)

lemma monic_bound (g B : K[X]) (m : ℕ) (c : Γ) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (hg : ∀ i, v (g.coeff i) ≤ 1) (hgB : ∀ n, v ((g * B).coeff n) ≤ c) (j : ℕ) : v (B.coeff j) ≤ c := by
  have key : ∀ t j, B.natDegree < j + t → v (B.coeff j) ≤ c := by
    intro t
    induction t with
    | zero => intro j hj; rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    | succ t ih =>
      intro j hj
      have hc := hgB (j + m)
      have mem : (m, j) ∈ antidiagonal (j + m) := by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      rw [coeff_mul, ← add_sum_erase _ _ mem] at hc
      have h1 : g.coeff m = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
      have hs : v (∑ x ∈ (antidiagonal (j + m)).erase (m, j), g.coeff x.1 * B.coeff x.2) ≤ c := by
        apply Valuation.map_sum_le
        intro x hx
        obtain ⟨hne, hx⟩ := mem_erase.1 hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rcases lt_trichotomy x.1 m with h | h | h
        · rw [map_mul]
          calc v (g.coeff x.1) * v (B.coeff x.2) ≤ 1 * c := mul_le_mul' (hg _) (ih _ (by omega))
            _ = c := one_mul c
        · exact absurd (Prod.ext h (by simp; omega)) hne
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have e : B.coeff j = (g.coeff (m, j).1 * B.coeff (m, j).2 +
          ∑ x ∈ (antidiagonal (j + m)).erase (m, j), g.coeff x.1 * B.coeff x.2) -
          ∑ x ∈ (antidiagonal (j + m)).erase (m, j), g.coeff x.1 * B.coeff x.2 := by
        simp [h1]
      rw [e]
      exact Valuation.map_sub_le v hc hs
  exact key (B.natDegree + 1) j (by omega)

lemma low_bound (A u : K[X]) (m : ℕ) (c : Γ) (hu : ∀ i, v (u.coeff i) ≤ 1) (hu0 : v (u.coeff 0) = 1)
    (hAu : ∀ i < m, v ((A * u).coeff i) ≤ c) : ∀ i < m, v (A.coeff i) ≤ c := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hc := hAu i hi
    have mem : (i, 0) ∈ antidiagonal i := by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    rw [coeff_mul, ← add_sum_erase _ _ mem] at hc
    have hs : v (∑ x ∈ (antidiagonal i).erase (i, 0), A.coeff x.1 * u.coeff x.2) ≤ c := by
      apply Valuation.map_sum_le
      intro x hx
      obtain ⟨hne, hx⟩ := mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have : x.1 < i := by
        by_contra hh
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
      rw [map_mul]
      calc v (A.coeff x.1) * v (u.coeff x.2) ≤ c * 1 := mul_le_mul' (ih _ this (by omega)) (hu _)
        _ = c := mul_one c
    have e : A.coeff i * u.coeff 0 = (A.coeff (i, 0).1 * u.coeff (i, 0).2 +
        ∑ x ∈ (antidiagonal i).erase (i, 0), A.coeff x.1 * u.coeff x.2) -
        ∑ x ∈ (antidiagonal i).erase (i, 0), A.coeff x.1 * u.coeff x.2 := by simp
    have := Valuation.map_sub_le v hc hs
    rw [← e, map_mul, hu0, mul_one] at this
    exact this

theorem core (m : ℕ) (L D : Γ) (hL : L < 1) (g u A B E : K[X]) (hmon : g.Monic) (hdeg : g.natDegree = m)
    (hg : ∀ i, v (g.coeff i) ≤ 1) (hgl : ∀ i < m, v (g.coeff i) ≤ L) (hu : ∀ i, v (u.coeff i) ≤ 1)
    (hu0 : v (u.coeff 0) = 1) (hA : ∀ i, m ≤ i → A.coeff i = 0) (hE : g * B + A * u = E)
    (hE1 : ∀ i, v (E.coeff i) ≤ D) (hE2 : ∀ i < m, v (E.coeff i) ≤ L * D) : ∀ i, v (A.coeff i) ≤ L * D := by
  obtain ⟨i₀, -, hmax⟩ := exists_max_image (range (m + 1)) (fun i => v (A.coeff i)) ⟨0, by simp⟩
  set M := v (A.coeff i₀)
  have hM : ∀ i, v (A.coeff i) ≤ M := by
    intro i
    by_cases hi : i < m + 1
    · exact hmax i (mem_range.2 hi)
    · rw [hA i (by omega)]; simp
  set c := max D M
  have hAu : ∀ n, v ((A * u).coeff n) ≤ M := fun n => by
    simpa using mul_bound v A u M 1 hM hu n
  have hgB : ∀ n, v ((g * B).coeff n) ≤ c := by
    intro n
    have e : (g * B).coeff n = E.coeff n - (A * u).coeff n := by rw [← hE, coeff_add]; ring
    rw [e]
    exact Valuation.map_sub_le v ((hE1 n).trans (le_max_left _ _)) ((hAu n).trans (le_max_right _ _))
  have hB := monic_bound v g B m c hmon hdeg hg hgB
  have hlow : ∀ i < m, v ((A * u).coeff i) ≤ L * c := by
    intro i hi
    have e : (A * u).coeff i = E.coeff i - (g * B).coeff i := by rw [← hE, coeff_add]; ring
    rw [e]
    apply Valuation.map_sub_le v ((hE2 i hi).trans (mul_le_mul' le_rfl (le_max_left _ _)))
    rw [coeff_mul]
    apply Valuation.map_sum_le
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    exact mul_le_mul' (hgl _ (by omega)) (hB _)
  have hAl := low_bound v A u m (L * c) hu hu0 hlow
  have hAll : ∀ i, v (A.coeff i) ≤ L * c := by
    intro i
    by_cases hi : i < m
    · exact hAl i hi
    · rw [hA i (by omega)]; simp
  rcases le_total M D with h | h
  · simpa [c, max_eq_left h] using hAll
  · have hc : c = M := max_eq_right h
    have hMM : M ≤ L * M := by have := hAll i₀; rwa [hc] at this
    have hM0 : M = 0 := by
      by_contra hne
      exact absurd hMM (not_le.2 (mul_lt_of_lt_one_left (zero_lt_iff.2 hne) hL))
    intro i
    exact (hM i).trans (hM0 ▸ zero_le)

end ModularityOverCMFields.DivisionPolynomialCoefficients
end
end
section
open CharactersWithLocalConditions Polynomial
noncomputable section
namespace ModularityOverCMFields.DivisionPolynomialCoefficients
open ModularityOverCMFields.CurveReductionLemmas

variable (O : ValuationSubring Qb)

lemma curve_map (μ : Qb) :
    (TotallyRealModularity.P.cv (-(X + 1) : ℤ[X]) X).map (aeval μ : ℤ[X] →ₐ[ℤ] Qb).toRingHom = TotallyRealModularity.P.cv (-(μ + 1)) μ := by
  simp [TotallyRealModularity.P.cv, WeierstrassCurve.map]

lemma reflectedDivisionPoly_eq (l : ℕ) (μ : Qb) : rv l μ =
    reflect ((l ^ 2 - 1) / 2) (((TotallyRealModularity.P.cv (-(X + 1) : ℤ[X]) X).preΨ' l).map (aeval μ : ℤ[X] →ₐ[ℤ] Qb).toRingHom) := by
  rw [rv, ← WeierstrassCurve.map_preΨ', curve_map]

lemma difBound {μ μ' : Qb} (h : μ ∈ O) (h' : μ' ∈ O) (p : ℤ[X]) :
    O.valuation (aeval μ' p - aeval μ p) ≤ O.valuation (μ' - μ) := by
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub (⟨μ', h'⟩ : O) ⟨μ, h⟩ (p.map (algebraMap ℤ O))
  have e : ∀ x : O, aeval (x : Qb) p = ((p.map (algebraMap ℤ O)).eval x : O) := by
    intro x
    rw [show (x : Qb) = algebraMap O Qb x from rfl, aeval_algebraMap_apply, aeval_def, eval_map]
    rfl
  have k : aeval μ' p - aeval μ p = (μ' - μ) * (c : Qb) := by
    have h1 := e ⟨μ', h'⟩
    have h2 := e ⟨μ, h⟩
    simp only at h1 h2
    rw [h1, h2]
    have := congrArg (fun z : O => (z : Qb)) hc
    simpa using this
  rw [k, map_mul]
  exact mul_le_of_le_one_right' (O.valuation_le_one c)

lemma deg_id {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : (l ^ 2 - 1) / 2 = l * ((l - 1) / 2) + (l - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hl.odd_of_ne_two (by omega)
  have e1 : (2 * k + 1 - 1) / 2 = k := by omega
  have e2 : (2 * k + 1) ^ 2 - 1 = 2 * ((2 * k + 1) * k + k) :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [e1, e2, Nat.mul_div_cancel_left _ (by norm_num)]

lemma exists_intPolynomial_coeff_rv (l : ℕ) (hl : l.Prime) (h5 : 5 ≤ l) : ∃ P Q : ℕ → ℤ[X], ∀ μ : Qb, ∀ i,
    (rv l μ).coeff i = aeval μ (P i) ∧ (i < (l - 1) / 2 → (rv l μ).coeff i = (l : Qb) * aeval μ (Q i)) := by
  obtain ⟨h, χ, he, hd⟩ := TotallyRealModularity.P.exp' (TotallyRealModularity.P.fac TotallyRealModularity.P.divisionPolynomialRootTorsion_proof) l ℤ[X] (-(X + 1)) X hl h5
  refine ⟨fun i => ((TotallyRealModularity.P.cv (-(X + 1) : ℤ[X]) X).preΨ' l).coeff (revAt ((l ^ 2 - 1) / 2) i),
    fun i => χ.coeff (revAt ((l ^ 2 - 1) / 2) i), fun μ i => ⟨?_, fun hi => ?_⟩⟩
  · rw [reflectedDivisionPoly_eq, coeff_reflect, coeff_map]; rfl
  · have hdi := deg_id hl h5
    rw [reflectedDivisionPoly_eq, coeff_reflect, coeff_map, he, coeff_add, coeff_C_mul, coeff_expand hl.pos,
      revAt_le (by omega)]
    have z : (if l ∣ (l ^ 2 - 1) / 2 - i then h.coeff (((l ^ 2 - 1) / 2 - i) / l) else 0) = 0 := by
      split_ifs with hdv
      · obtain ⟨k, hk⟩ := hdv
        rw [hk, Nat.mul_div_cancel_left _ hl.pos]
        apply coeff_eq_zero_of_natDegree_lt
        have : l * ((l - 1) / 2) < l * k := by omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      · rfl
    rw [z, zero_add, map_mul]
    simp only [map_natCast]
    rw [revAt_le (by omega)]
    rfl

end ModularityOverCMFields.DivisionPolynomialCoefficients
end
end
section
open CharactersWithLocalConditions Polynomial
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas

theorem hensel : Hensel := by
  intro l O μ μ' g u g' u' hl h5 hv hμ hμ' _ hmon hmon' hdeg hdeg' hg _ _ _ hu' hu0' hgl _ hgu hgu'
  obtain ⟨P, Q, hPQ⟩ := ModularityOverCMFields.DivisionPolynomialCoefficients.exists_intPolynomial_coeff_rv l hl h5
  have m1 : μ ∈ O := (O.valuation_le_one_iff μ).1 hμ
  have m2 : μ' ∈ O := (O.valuation_le_one_iff μ').1 hμ'
  have hA : ∀ i, (l - 1) / 2 ≤ i → (g' - g).coeff i = 0 := by
    intro i hi
    rw [coeff_sub]
    rcases hi.lt_or_eq with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    · have e1 : g.coeff i = 1 := by rw [← h, ← hdeg]; exact hmon.coeff_natDegree
      have e2 : g'.coeff i = 1 := by rw [← h, ← hdeg']; exact hmon'.coeff_natDegree
      rw [e1, e2, sub_self]
  have hE : g * (u' - u) + (g' - g) * u' = rv l μ' - rv l μ := by rw [← hgu, ← hgu']; ring
  have key := ModularityOverCMFields.DivisionPolynomialCoefficients.core O.valuation ((l - 1) / 2) (O.valuation (l : Qb)) (O.valuation (μ - μ')) hv g u'
    (g' - g) (u' - u) _ hmon hdeg hg hgl hu' hu0' hA hE
    (fun i => by
      rw [coeff_sub, (hPQ μ' i).1, (hPQ μ i).1, Valuation.map_sub_swap O.valuation μ μ']
      exact ModularityOverCMFields.DivisionPolynomialCoefficients.difBound O m1 m2 _)
    (fun i hi => by
      rw [coeff_sub, (hPQ μ' i).2 hi, (hPQ μ i).2 hi, ← mul_sub, map_mul,
        Valuation.map_sub_swap O.valuation μ μ']
      exact mul_le_mul' le_rfl (ModularityOverCMFields.DivisionPolynomialCoefficients.difBound O m1 m2 _))
  intro i
  rw [Valuation.map_sub_swap, ← coeff_sub]
  exact key i

end ModularityOverCMFields.CurveReductionLemmas

end
end
section
namespace ModularityOverCMFields
theorem crit2 (hD : RamanujanSelberg.Dn) : TwoCharactersForceCM :=
  have hQ : CurveReductionLemmas.OddOrderSubgroupQuotient := CurveReductionLemmas.quotLOf CurveReductionLemmas.quotientXDifferenceConstant_holds CurveReductionLemmas.qVal CurveReductionLemmas.qY CurveReductionLemmas.qAdd CurveReductionLemmas.qExt CurveReductionLemmas.qOnto CurveReductionLemmas.qRat
  CurveReductionLemmas.crit2Of hQ CurveReductionLemmas.comp (CurveReductionLemmas.contrOf CurveReductionLemmas.canPoly CurveReductionLemmas.lowCoeff CurveReductionLemmas.hensel CurveReductionLemmas.est CurveReductionLemmas.comp) (CurveReductionLemmas.etale_of_comp_of_oddOrderSubgroupQuotient CurveReductionLemmas.comp hQ) CurveReductionLemmas.decL
    (CurveReductionLemmas.galCOf CurveReductionLemmas.galLeg (CurveReductionLemmas.galLineOf (CurveReductionLemmas.gChar hD) CurveReductionLemmas.gLine CurveReductionLemmas.gLev CurveReductionLemmas.gPlace) CurveReductionLemmas.galEt)
end ModularityOverCMFields
end
