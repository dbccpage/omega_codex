import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantWildPart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

private theorem sep {p : ℕ} [Fact p.Prime] {A : Type} [CommGroup A] [TopologicalSpace A] [IsFiniteZpModule p A] (a : A)
    (h : ∀ η : A →* Multiplicative (ZMod p), (∀ x, IsOfFinOrder x → η x = 1) → η a = 1) :
    ∃ k t : A, IsOfFinOrder t ∧ a = k ^ p * t := by
  obtain ⟨n, q, s, hs, tor⟩ := IsFiniteZpModule.exists_torus (p := p) A
  have dv : ∀ i, ∃ y : ℤ_[p], (q a).toAdd i = p * y := fun i => by
    let η : A →* Multiplicative (ZMod p) :=
      (PadicInt.toZMod.toAddMonoidHom.toMultiplicative.comp (IsFiniteZpModule.coord i).toMonoidHom).comp q.toMonoidHom
    have e : PadicInt.toZMod ((q a).toAdd i) = 0 := Multiplicative.ofAdd.injective (h η fun x o => by simp [η, (tor x).1 o])
    exact Ideal.mem_span_singleton'.1 (by rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact e)
      |>.imp fun y hy => by rw [← hy, mul_comm]
  choose y hy using dv
  refine ⟨s (.ofAdd y), a / s (.ofAdd y) ^ p, (tor _).2 ?_, by rw [mul_div_cancel]⟩
  rw [map_div, map_pow, hs, div_eq_one]
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  simp [hy i]

private theorem ext_abs {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V] {A : V → Type} [∀ v, CommGroup (A v)]
    [∀ v, TopologicalSpace (A v)] [∀ v, IsFiniteZpModule p (A v)] {C : Type} [CommGroup C] [TopologicalSpace C] [IsFiniteZpModule p C]
    (f : ∀ v, A v →ₜ* C)
    (hT : ∀ c : C, IsOfFinOrder c → c ∈ Subgroup.closure {x | ∃ v h, IsOfFinOrder h ∧ x = f v h})
    (hM : ∀ η : ∀ v, A v →* Multiplicative (ZMod p), (∀ v h, IsOfFinOrder h → η v h = 1) →
      ∃ ξ : C →* Multiplicative (ZMod p), ∀ v h, ξ (f v h) = η v h)
    {L : Type} [CommRing L] [CA.IsCNL L] (hp : (p : L) ∈ maximalIdeal L)
    (ψ : ∀ v, A v →* L) (mem : ∀ v h, ψ v h - 1 ∈ maximalIdeal L) (tors : ∀ v h, IsOfFinOrder h → ψ v h = 1) :
    ∃ χ : C →* L, (∀ c, χ c - 1 ∈ maximalIdeal L) ∧ ∀ v h, χ (f v h) = ψ v h := by
  let φ : (∀ v, A v) →* C := MonoidHom.mk' (fun w => ∏ v, f v (w v)) fun a b => by simp [Finset.prod_mul_distrib]
  let Ψ : (∀ v, A v) →* L :=
    ⟨⟨fun w => ∏ v, ψ v (w v), by simp⟩, fun a b => by simp [Finset.prod_mul_distrib]⟩
  have φs : ∀ v h, φ (Pi.mulSingle v h) = f v h := fun v h => by
    show ∏ u, f u (Pi.mulSingle v h u) = _
    rw [Finset.prod_eq_single v (fun u _ ne => by simp [Pi.mulSingle_eq_of_ne ne]) (fun ne => (ne (Finset.mem_univ v)).elim), Pi.mulSingle_eq_same]
  have Ψs : ∀ v h, Ψ (Pi.mulSingle v h) = ψ v h := fun v h => by
    show ∏ u, ψ u (Pi.mulSingle v h u) = _
    rw [Finset.prod_eq_single v (fun u _ ne => by simp [Pi.mulSingle_eq_of_ne ne]) (fun ne => (ne (Finset.mem_univ v)).elim), Pi.mulSingle_eq_same]
  have Ψm : ∀ w, Ψ w - 1 ∈ maximalIdeal L := fun w =>
    Finset.prod_induction (fun v => ψ v (w v)) (fun a => a - 1 ∈ maximalIdeal L)
      (fun a b ha hb => by rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]; exact add_mem (Ideal.mul_mem_left _ _ hb) ha)
      (by simp) fun v _ => mem v _
  have Ψt : ∀ w, IsOfFinOrder w → Ψ w = 1 := fun w o => Finset.prod_eq_one fun v _ => tors v _ ((Pi.evalMonoidHom A v).isOfFinOrder o)
  have tor : ∀ c, IsOfFinOrder c → ∃ t, IsOfFinOrder t ∧ φ t = c := fun c o => by
    have le : Subgroup.closure {x | ∃ v h, IsOfFinOrder h ∧ x = f v h} ≤ (CommGroup.torsion (∀ v, A v)).map φ :=
      (Subgroup.closure_le _).2 fun x ⟨v, h, o, e⟩ => ⟨_, (MonoidHom.mulSingle A v).isOfFinOrder o, (φs v h).trans e.symm⟩
    obtain ⟨t, o', e⟩ := le (hT c o)
    exact ⟨t, o', e⟩
  have root : ∀ w c, φ w = c ^ p → ∃ k t, IsOfFinOrder t ∧ w = k ^ p * t := fun w c e => by
    have h₁ : ∀ v, ∃ k t : A v, IsOfFinOrder t ∧ w v = k ^ p * t := fun v => sep (p := p) _ fun η hη => by
      obtain ⟨ξ, hξ⟩ := hM (Pi.mulSingle v η) fun u x o => by
        rcases eq_or_ne u v with rfl | ne
        · simpa using hη x o
        · simp [Pi.mulSingle_eq_of_ne ne]
      have h2 : ξ (φ w) = η (w v) := by
        show ξ (∏ u, f u (w u)) = _
        rw [map_prod, Finset.prod_eq_single v (fun u _ ne => by rw [hξ, Pi.mulSingle_eq_of_ne ne, MonoidHom.one_apply])
          (fun ne => (ne (Finset.mem_univ v)).elim), hξ, Pi.mulSingle_eq_same]
      rw [← h2, e, map_pow]
      exact Multiplicative.toAdd.injective (by simp)
    choose k t ot et using h₁
    refine ⟨k, t, ?_, funext et⟩
    rw [← Finset.univ_prod_mulSingle t]
    exact prod_mem (S := CommGroup.torsion (∀ v, A v)) fun v _ => (MonoidHom.mulSingle A v).isOfFinOrder (ot v)
  have step : ∀ w, φ w = 1 → ∃ k, φ k = 1 ∧ Ψ w = Ψ k ^ p := fun w e => by
    obtain ⟨k, t, ot, rfl⟩ := root w 1 (by rw [e, one_pow])
    rw [map_mul, map_pow] at e
    have ok : IsOfFinOrder (φ k) := IsOfFinOrder.of_pow (n := p)
      (by rw [eq_inv_of_mul_eq_one_left e]; exact (φ.isOfFinOrder ot).inv) (Fact.out : p.Prime).ne_zero
    obtain ⟨t', ot', e'⟩ := tor _ ok
    refine ⟨k / t', by rw [map_div, e', div_self'], ?_⟩
    conv_lhs => rw [← div_mul_cancel k t', mul_pow, mul_assoc]
    rw [map_mul, map_pow, map_mul, map_pow, Ψt t' ot', Ψt t ot]
    simp
  have iter : ∀ j w, φ w = 1 → ∃ k, φ k = 1 ∧ Ψ w = Ψ k ^ p ^ j := fun j => by
    induction j with
    | zero => exact fun w e => ⟨w, e, by simp⟩
    | succ j ih =>
      intro w e
      obtain ⟨k, ek, hk⟩ := ih w e
      obtain ⟨k', ek', hk'⟩ := step k ek
      exact ⟨k', ek', by rw [hk, hk', ← pow_mul, pow_succ']⟩
  have ker : ∀ w, φ w = 1 → Ψ w = 1 := fun w e => sub_eq_zero.1 (CA.eq_zero_of_mem_pow (maximalIdeal L) fun j => by
    obtain ⟨k, -, hk⟩ := iter j w e
    rw [hk]
    exact MC.FlagPathCongruence.pow_near hp (Ψm k) j)
  let N : Subgroup C := φ.range
  have : IsClosed (N : Set C) := (isCompact_range (show Continuous φ from
    continuous_finsetProd _ fun v _ => (map_continuous (f v)).comp (continuous_apply v))).isClosed
  let π : C →ₜ* C ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have nop : ∀ x : C ⧸ N, x ^ p = 1 → x = 1 := fun x => QuotientGroup.induction_on x fun c e => by
    obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff (c ^ p)).1 e
    obtain ⟨k, t, ot, rfl⟩ := root w c hw
    rw [map_mul, map_pow] at hw
    have o : IsOfFinOrder (c / φ k) := IsOfFinOrder.of_pow (n := p)
      (by rw [div_pow, ← hw, mul_div_cancel_left]; exact φ.isOfFinOrder ot) (Fact.out : p.Prime).ne_zero
    obtain ⟨t', -, e'⟩ := tor _ o
    exact (QuotientGroup.eq_one_iff c).2 ⟨t' * k, by rw [map_mul, e', div_mul_cancel]⟩
  have nopp : ∀ (j : ℕ) (x : C ⧸ N), x ^ p ^ j = 1 → x = 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun x e => ih x (nop _ (by rw [← pow_mul, ← pow_succ, e]))
  have free : ∀ x : C ⧸ N, IsOfFinOrder x → x = 1 := fun x o => by
    obtain ⟨j, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.orderOf_pos.ne' p (Fact.out : p.Prime).ne_one
    have em : x ^ m = 1 := nopp j _ (by rw [← pow_mul, mul_comm, ← e, pow_orderOf_eq_one])
    refine IsFiniteZpModule.eq_one (p := p) fun U => ?_
    obtain ⟨i, hi⟩ := IsFiniteZpModule.pow_mem U x
    have co : Nat.gcd (p ^ i) m = 1 := ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hm).pow_left i
    have := (pow_gcd_eq_one (a := (x : (C ⧸ N) ⧸ U.toSubgroup)) (m := p ^ i) (n := m)).2
      ⟨(QuotientGroup.eq_one_iff _).2 hi, (QuotientGroup.eq_one_iff _).2 (show x ^ m ∈ U.toSubgroup by rw [em]; exact one_mem _)⟩
    rw [co, pow_one] at this
    exact (QuotientGroup.eq_one_iff x).1 this
  obtain ⟨n, q, s₀, hs₀, tq⟩ := IsFiniteZpModule.exists_torus (p := p) (C ⧸ N)
  choose g hg using fun i : Fin n => QuotientGroup.mk'_surjective N (s₀ (.ofAdd (Pi.single i 1)))
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_lift (p := p) g
  have qs : ∀ z, q (π (s z)) = z := DFunLike.congr_fun
    (IsFiniteZpModule.pi_ext (f := q.comp (π.comp s)) (f' := .id _) fun i => by
      show q (π (s _)) = _
      rw [hs, show π (g i) = _ from hg i, hs₀]; rfl)
  have mN : ∀ c, c / s (q (π c)) ∈ N := fun c => (QuotientGroup.eq_one_iff _).1 (free _ ((tq _).2 (by
    show q (π (c / s (q (π c)))) = 1
    rw [map_div, map_div, qs, div_self'])))
  choose w hw using mN
  have well : ∀ a b, φ a = φ b → Ψ a = Ψ b := fun a b e => by
    rw [← div_mul_cancel a b, map_mul, ker (a / b) (by rw [map_div, e, div_self']), one_mul]
  let χ : C →* L := ⟨⟨fun c => Ψ (w c), (well _ 1 (by simp [hw])).trans Ψ.map_one⟩, fun a b =>
    (well _ (w a * w b) (by simp only [map_mul, hw, div_mul_div_comm])).trans (Ψ.map_mul _ _)⟩
  refine ⟨χ, fun c => Ψm _, fun v h => (well _ (Pi.mulSingle v h) ?_).trans (Ψs v h)⟩
  have : π (f v h) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨_, φs v h⟩
  rw [hw, φs, this, map_one, map_one, div_one]

theorem ext_alg {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev}
    (hT : ∀ c : S.LevelClassGroup, IsOfFinOrder c → c ∈ Subgroup.closure {x | ∃ (v : WildPrime D.K) (h : v.1.H), IsOfFinOrder h ∧ x = S.art (S.incl v.1 h)})
    (hM : ∀ η : (v : WildPrime D.K) → v.1.H →* Multiplicative (ZMod p), (∀ v h, IsOfFinOrder h → η v h = 1) →
      ∃ ξ : S.LevelClassGroup →* Multiplicative (ZMod p), ∀ (v : WildPrime D.K) (h : v.1.H), ξ (S.art (S.incl v.1 h)) = η v h)
    {E : PField p} (L : Dom E) (ψ : (v : WildPrime D.K) → v.1.H →* L) (mem : ∀ v h, ψ v h - 1 ∈ maximalIdeal L)
    (tors : ∀ v h, IsOfFinOrder h → ψ v h = 1) :
    ∃ χ : S.LevelClassGroup →* L, (∀ c, χ c - 1 ∈ maximalIdeal L) ∧ ∀ (v : WildPrime D.K) (h : v.1.H), χ (S.art (S.incl v.1 h)) = ψ v h := by
  classical
  have : Finite (WildPrime D.K) := Finite.of_injective (fun v : WildPrime D.K => (⟨v.1, Wild.mem v.2 S⟩ : S.primes)) fun a b e =>
    Subtype.ext (congrArg (fun x : S.primes => x.1) e)
  have := Fintype.ofFinite (WildPrime D.K)
  exact ext_abs (p := p) (A := fun v : WildPrime D.K => v.1.H) (fun v => S.art.comp (S.incl v.1)) hT hM
    ((mem_maximalIdeal _).2 L.p_nonunit) ψ mem tors

end ArtinAllFieldsProofs.DeterminantWildPart
