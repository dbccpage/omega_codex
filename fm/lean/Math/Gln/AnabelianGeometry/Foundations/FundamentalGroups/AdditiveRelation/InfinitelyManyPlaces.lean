import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfinitelyManyPlacesStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.PlaceAtConstant
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants

noncomputable section

namespace PadicSections
namespace G
namespace InfinitelyManyHitPlaces

open InertialPairKummerValue InfinitelyManyPlacesLemmas

theorem comap_lt {A B : Type} [Field A] [Field B] (f : A →+* B) (U : ValuationSubring B) (y : A) :
    (U.comap f).valuation y < 1 ↔ U.valuation (f y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff f f.injective]

theorem act_lt {K : Type} [Field K] (g : HE.GK K) (U : ValuationSubring (HE.Cl K)) (y : HE.Cl K) :
    (HE.act g U).valuation y < 1 ↔ U.valuation (g.symm y) < 1 :=
  comap_lt _ U y

theorem transcendental_primeField_zz (p : ℕ) [Fact p.Prime] : Transcendental (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p)) := by
  unfold HE.ratFuncVariableInClosure
  rw [transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective]
  exact RatFunc.transcendental_X

theorem zz_sub_ne_of_mem_kSet (p : ℕ) [Fact p.Prime] {e : HE.Cl (RatFunc (ZMod p))}
    (he : e ∈ HE.kSet (K := RatFunc (ZMod p)) p) : (HE.ratFuncVariableInClosure (F := ZMod p)) - e ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  obtain ⟨n, hn, hen⟩ := he
  apply transcendental_primeField_zz p
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, by simp [h, hen]⟩
  apply Polynomial.Monic.ne_zero
  apply Polynomial.monic_X_pow_sub
  refine Polynomial.degree_X_le.trans_lt ?_
  exact_mod_cast Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt

theorem map_pow_pow_eq_self {K : Type} [Field K] {p : ℕ} (g : HE.GK K) {e : HE.Cl K} {N : ℕ}
    (he : e ^ (p ^ N) = e) : (g e) ^ (p ^ N) = g e := by
  rw [← map_pow, he]

theorem orb (h1b : InertialPairUniqueUpToInertia) (h1c : InertialPairEquivariant) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (hpl : p ≠ l) (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K']
    (hK : B.IsFunField F K') (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger)
    (hin : IsGaloisHomToRatFuncDatum p l K' th a) (v : ValuationSubring K') :
    {e | e ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ ∃ s W, HE.below s = v ∧ IsInertialPair p th l s W ∧
      W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) < 1}.Finite := by
  have hch : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective p
  have hz : ∀ σ : HE.GK (RatFunc (ZMod p)), σ (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure (F := ZMod p) :=
    fun σ => σ.commutes _
  rcases Set.eq_empty_or_nonempty {e | e ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ ∃ s W,
      HE.below s = v ∧ IsInertialPair p th l s W ∧ W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) < 1} with h | h
  · rw [h]; exact Set.finite_empty
  obtain ⟨e0, he0, s0, W0, hs0, hh0, hv0⟩ := h
  obtain ⟨N, hN, hN'⟩ := he0
  refine (fix_fin (L := HE.Cl (RatFunc (ZMod p))) (two_le_pow (Fact.out : p.Prime) hN)).subset ?_
  rintro e ⟨he, s, W, hs, hh, hv⟩
  obtain ⟨g, hg⟩ := conj s0 s (hs0.trans hs.symm)
  have hh1 := h1c p K' th l s0 W0 hh0 g
  rw [hg] at hh1
  obtain ⟨k, -, hW⟩ := h1b p l hl hpl F K' hK th a hin l l s _ W hl hl (Ne.symm hpl) (Ne.symm hpl) hh1 hh
  rw [hW, act_lt, act_lt, map_sub, map_sub, hz, hz] at hv
  set e' := (th g).symm ((th k).symm e) with he'def
  have he' : e' ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    obtain ⟨n, hn, hen⟩ := he
    exact ⟨n, hn, map_pow_pow_eq_self _ (map_pow_pow_eq_self _ hen)⟩
  have heq : e' = e0 := by
    apply const_eq W0 he' ⟨N, hN, hN'⟩
    have : e' - e0 = ((HE.ratFuncVariableInClosure (F := ZMod p)) - e0) - ((HE.ratFuncVariableInClosure (F := ZMod p)) - e') := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hv0 hv)
  have hee : e = th k (th g e') := by
    rw [he'def, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  show e ^ (p ^ N) = e
  rw [hee, heq]
  exact map_pow_pow_eq_self _ (map_pow_pow_eq_self _ hN')

theorem unit1 (p : ℕ) [Fact p.Prime] [CharP (HE.Cl (RatFunc (ZMod p))) p]
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) {e c : HE.Cl (RatFunc (ZMod p))}
    (he : e ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (hne : e ≠ c) (hv : W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) < 1) :
    W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) = 1 := by
  have hy : W.valuation (e - c) = 1 := const_val (Fact.out : p.Prime) W (sub_mem he hc) (sub_ne_zero.2 hne)
  have : (HE.ratFuncVariableInClosure (F := ZMod p)) - c = ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) + (e - c) := by ring
  rw [this]
  exact (Valuation.map_add_eq_of_lt_right W.valuation (by rw [hy]; exact hv)).trans hy

end InfinitelyManyHitPlaces

open InertialPairKummerValue InfinitelyManyPlacesLemmas InfinitelyManyHitPlaces in
theorem infinitelyManyPlacesOfFrobenius_holds : InfinitelyManyPlacesOfFrobenius := by
  intro hL2 _ h1a h1b h1c hVH hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha j b hAt
    c hc c' hc'
  have hch : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective p
  have hp : p.Prime := Fact.out
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hE := hfin.biUnion (fun v _ => orb h1b h1c p l hl hpl F K' hK th a hin v)
  have hpt : ∀ e ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) < 1 := fun e he => PlaceAtConstant.pt p he
  choose! Wf hWf using hpt
  have hzk : (HE.ratFuncVariableInClosure (F := ZMod p)) ∈ HE.kz (F := ZMod p) p := (HE.kz (F := ZMod p) p).algebraMap_mem _
  have hek : ∀ e ∈ HE.kSet (K := RatFunc (ZMod p)) p, e ∈ HE.kz (F := ZMod p) p :=
    fun e he => IntermediateField.subset_adjoin _ _ he
  have hVf : ∀ e (he : e ∈ HE.kSet (K := RatFunc (ZMod p)) p),
      ((Wf e).comap (HE.kz (F := ZMod p) p).val.toRingHom).valuation
        ⟨(HE.ratFuncVariableInClosure (F := ZMod p)) - e, sub_mem hzk (hek e he)⟩ < 1 :=
    fun e he => (comap_lt _ (Wf e) _).2 (hWf e he)
  have hVlt : ∀ e (he : e ∈ HE.kSet (K := RatFunc (ZMod p)) p) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = (Wf e).comap (HE.kz (F := ZMod p) p).val.toRingHom →
      W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) < 1 := by
    intro e he W hW
    have := hVf e he
    rw [← hW] at this
    exact (comap_lt _ W _).1 this
  have hinjV : ∀ e1 ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ e2 ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      (Wf e1).comap (HE.kz (F := ZMod p) p).val.toRingHom =
        (Wf e2).comap (HE.kz (F := ZMod p) p).val.toRingHom → e1 = e2 := by
    intro e1 he1 e2 he2 heq
    have h2 := hVlt e2 he2 (Wf e1) heq
    apply const_eq (Wf e1) he1 he2
    have : e1 - e2 = ((HE.ratFuncVariableInClosure (F := ZMod p)) - e2) - ((HE.ratFuncVariableInClosure (F := ZMod p)) - e1) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 (hWf e1 he1))
  have hmiss := hL2 p l hl hpl F K' hK th a hin
  have hT : {e | e ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      (Wf e).comap (HE.kz (F := ZMod p) p).val.toRingHom ∈ {V : ValuationSubring (HE.kz (F := ZMod p) p) |
        V ≠ ⊤ ∧ ¬ ∃ (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
          IsInertialPair p th l s W ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = V}}.Subsingleton := by
    rintro e1 ⟨he1, hm1⟩ e2 ⟨he2, hm2⟩
    exact hinjV e1 he1 e2 he2 (hmiss hm1 hm2)
  apply kSet_infinite p
  refine ((hE.union (Set.toFinite {c, c'})).union hT.finite).subset ?_
  intro e he
  by_cases hec : e = c
  · exact Or.inl (Or.inr (by simp [hec]))
  by_cases hec' : e = c'
  · exact Or.inl (Or.inr (by simp [hec']))
  by_cases hm : (Wf e).comap (HE.kz (F := ZMod p) p).val.toRingHom ∈ {V : ValuationSubring (HE.kz (F := ZMod p) p) |
        V ≠ ⊤ ∧ ¬ ∃ (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
          IsInertialPair p th l s W ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = V}
  · exact Or.inr ⟨he, hm⟩
  left; left
  have hne : (Wf e).comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ ⊤ := by
    intro htop
    have := hVf e he
    rw [htop] at this
    have h0' := top_val this
    exact zz_sub_ne_of_mem_kSet p he (congrArg Subtype.val h0')
  have hex : ∃ (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
      IsInertialPair p th l s W ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom =
        (Wf e).comap (HE.kz (F := ZMod p) p).val.toRingHom := by
    by_contra hx
    exact hm ⟨hne, hx⟩
  obtain ⟨s, W, hhit, hW⟩ := hex
  have hv := hVlt e he W hW
  have hs : s ≠ ⊤ := by
    intro hs
    obtain ⟨_, ph, n, _, _, _, _, _, hFr, _⟩ := hhit
    rw [hs] at hFr
    exact fr_ne_top p F K' hK hFr
  have hWt : W ≠ ⊤ := by
    intro hWt
    rw [hWt] at hv
    exact zz_sub_ne_of_mem_kSet p he (top_val hv)
  have hzW : (HE.ratFuncVariableInClosure (F := ZMod p)) ∈ W := by
    have : (HE.ratFuncVariableInClosure (F := ZMod p)) = ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) + e := by ring
    rw [this]
    exact W.add_mem _ _ ((W.valuation_le_one_iff _).1 hv.le) (const_mem hp W he)
  simp only [Set.mem_iUnion]
  refine ⟨HE.below s, ⟨s, hs, rfl, W, hWt, hhit, hzW, unit1 p W he hc hec hv, unit1 p W he hc' hec' hv⟩,
    he, s, W, rfl, hhit, hv⟩

end G
end PadicSections
