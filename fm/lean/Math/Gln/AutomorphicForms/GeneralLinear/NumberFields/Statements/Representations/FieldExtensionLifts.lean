import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground (Sys res ch)
open GeneralLinearForms.Local (Has LocalRootRules Family)
open GeneralLinearForms.Twisted (IsTensor IsAsai)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Extension
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem of_eq (a : IsobaricSumProperties K) {P : Isobaric K} {γ : Sys K} (h : P.roots =ᶠ[cofinite] γ) : ofRoots γ = P :=
  a.foundations.unique _ _ ((Classical.epsilon_spec (p := fun P : Isobaric K => P.roots =ᶠ[cofinite] γ) ⟨P, h⟩).trans h.symm)

theorem ae (a : IsobaricSumProperties K) (P : Isobaric K) : ∀ᶠ v in cofinite, Satake P v (P.roots v) := (a.has P).1.2.mono fun v h => (a.sat P v _).1 h

theorem rank (a : IsobaricSumProperties K) (P : Isobaric K) : P.toIsobaricSumUnshifted.rank = P.rank := (a.max P _ _ (a.has P).1 .rfl).2.1

theorem sum (a : IsobaricSumProperties K) (l : LocalRootRules K) {Y : RealIsobaricSum K} {γ} (h : Has Y γ) : ∃ Q : Isobaric K, Y.rank = Q.rank ∧ Local.lr γ = Q.roots ∧ ∀ v b, Y.HasIsobaricSatakeParameters v b → Satake Q v b :=
  ⟨_, (a.max _ Y γ h (a.ex γ (l.sat Y γ h).1)).2⟩

theorem single (π : CuspidalRep K) : Isobaric.roots {π} = π.roots := funext fun _ => Multiset.singleton_bind _ _

theorem add {P Q : Isobaric K} {v a b} (h : Satake P v a) (k : Satake Q v b) : Satake (P + Q) v (a + b) :=
  ⟨(congrArg _ (Multiset.map_add _ _ _)).trans ((Multiset.sum_add _ _).trans (congrArg₂ (· + ·) h.1 k.1)), (Multiset.add_bind _ _ _).trans (congrArg₂ (· + ·) h.2 k.2)⟩

theorem cons {π : CuspidalRep K} {P : Isobaric K} {v} (h : Isobaric.conductor (π ::ₘ P) v = 0) : π.conductor v = 0 ∧ P.conductor v = 0 := by
  rwa [Isobaric.conductor, Multiset.map_cons, Multiset.sum_cons, Nat.add_eq_zero_iff] at h

theorem fibre (v : Pl K) : {w : Pl E | w.under (𝓞 K) = v}.Finite :=
  have ⟨T, h, _⟩ := Main.Top.s_GodementJacquet_St_fib K E v
  T.finite_toSet.subset fun w k => (h w).2 k

theorem down {p : Pl K → Prop} (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ w : Pl E in cofinite, p (w.under (𝓞 K)) :=
  (eventually_cofinite.1 h).preimage' (f := fun w : Pl E => w.under (𝓞 K)) fun v _ => fibre v

theorem up {p : Pl E → Prop} (h : ∀ᶠ w in cofinite, p w) : ∀ᶠ v : Pl K in cofinite, ∀ w : Pl E, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ p w :=
  ((eventually_cofinite.1 ((Proofs₂.SelbergMembership_all.unr (k := K) Main.Top.places_over_level_properties).and h)).image
    fun w => w.under (𝓞 K)).eventually_cofinite_notMem.mono fun _ k w e => not_not.1 fun n => k ⟨w, n, e⟩

theorem base (a : IsobaricSumProperties K) (a' : IsobaricSumProperties E) (l : CuspidalRepLevelProperties K) (r : LocalRootRules E) (c : BaseChangeExists K E) (P : Isobaric K) (w : Pl E) :
    P.conductor (w.under (𝓞 K)) = 0 → Satake (baseChange E P) w (res E P.roots w) := by
  suffices h : ∃ Q : Isobaric E, ∀ w : Pl E, P.conductor (w.under (𝓞 K)) = 0 → Satake Q w (res E P.roots w) by
    obtain ⟨Q, h⟩ := h
    have e : baseChange E P = Q := of_eq a' ((down (ae a P)).mono fun w k => (h w k.1).2)
    exact e ▸ h w
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons π P ih =>
    obtain ⟨Q, h⟩ := ih
    obtain ⟨Y, -, u, s, -⟩ := c π.form
    have s' := fun (w : Pl E) k => s w _ ((l.sat π _ _).2 ⟨k, rfl⟩)
    obtain ⟨Q', -, -, h'⟩ := sum a' r ⟨u, (down (l.invariants π).unramified).mono fun w k => s' w k.1⟩
    refine ⟨Q' + Q, fun w k => ?_⟩
    convert add (h' w _ (s' w (cons k).1)) (h w (cons k).2) using 1
    simp only [res, Isobaric.roots, Multiset.cons_bind, Multiset.map_add]

theorem ind (a : IsobaricSumProperties K) (a' : IsobaricSumProperties E) (l : CuspidalRepLevelProperties E) (r : LocalRootRules K) (c : C1 K E) (P : Isobaric E) (v : Pl K) :
    UnramifiedOver P v → Satake (induce K P) v (inducedRoots K P v) := by
  suffices h : ∃ Q : Isobaric K, ∀ v, UnramifiedOver P v → Satake Q v (inducedRoots K P v) by
    obtain ⟨Q, h⟩ := h
    have e : induce K P = Q := of_eq a ((up ((ae a' P).mono fun _ k => k.1)).mono fun v k => (h v k).2)
    exact e ▸ h v
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, fun _ _ => ⟨rfl, by simp [inducedRoots, Isobaric.roots]⟩⟩
  | cons π P ih =>
    obtain ⟨Q, h⟩ := ih
    obtain ⟨Y, -, u, s, -⟩ := c π.form
    have s' := fun v (k : ∀ w : Pl E, w.under (𝓞 K) = v → _ ∧ π.conductor w = 0) => s v π.roots fun w e => ⟨(k w e).1, (l.sat π _ _).2 ⟨(k w e).2, rfl⟩⟩
    obtain ⟨Q', -, -, h'⟩ := sum a r ⟨u, (up ((l.invariants π).unramified.mono fun _ k => k.1)).mono s'⟩
    refine ⟨Q' + Q, fun v k => ?_⟩
    convert add (h' v _ (s' v fun w e => (k w e).imp_right fun k => (cons k).1)) (h v fun w e => (k w e).imp_right fun k => (cons k).2) using 1
    simp only [inducedRoots, Isobaric.roots, Multiset.cons_bind, Multiset.add_bind]
    exact finsum_mem_add_distrib (fibre v)

theorem core (a : IsobaricSumProperties K) (a' : IsobaricSumProperties E) (l : CuspidalRepLevelProperties K) (l' : CuspidalRepLevelProperties E) (r : LocalRootRules K) (r' : LocalRootRules E) (i : Lifts K) (i' : Lifts E) (c : C1 K E ∧ BaseChangeExists K E) {R : Family}
    (te : ∀ (f : RealIsobaricSum E) δ, Has f δ → ∃ (Y : RealIsobaricSum K) (γ : Sys K), IsTensor R f δ Y γ)
    (as : ∀ c : Gal(E/K), Module.finrank K E = 2 → c ≠ 1 → ∀ (f : RealIsobaricSum E) δ (s : ℂ), Has f δ → s = 1 ∨ s = -1 → ∃ (Y : RealIsobaricSum K) (γ : Sys K), IsAsai R c s f δ Y γ)
    (cu : Cuspidal.AnyBase K E) : Extension K E where
  of_baseChange P w _ h := h.2 ▸ base a a' l r' c.2 P w h.1
  of_induce := ind a a' l' r c.1
  tensorInduction P := by
    obtain ⟨Y, γ, h, n, s, -⟩ := te _ _ (a'.has P).1
    obtain ⟨Q, m, -, k⟩ := sum a r h
    refine ⟨Q, by rw [← m, n, rank a'], fun v u => ?_⟩
    obtain ⟨b, hb, e⟩ := s v P.roots fun w x => ⟨(u w x).1, (a'.sat P w _).2 ⟨(u w x).2, rfl⟩⟩
    exact ⟨(k v b hb).1, (k v b hb).2 ▸ e⟩
  asai P s two hs := by
    have : Algebra.IsQuadraticExtension K E := { finrank_eq_two' := two }
    have : Nontrivial Gal(E/K) := Finite.one_lt_card_iff_nontrivial.1 (by rw [IsGalois.card_aut_eq_finrank, two]; exact one_lt_two)
    obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(E/K))
    obtain ⟨Y, γ, h, n, t, -⟩ := as σ two hσ _ _ s (a'.has P).1 hs
    obtain ⟨Q, m, e, k⟩ := sum a r h
    refine ⟨Q, by rw [← m, n, rank a'], fun w b u => ?_⟩
    obtain ⟨t1, t2, t3⟩ := t w b ((a'.sat P w b).2 u)
    exact ⟨fun w' b' x y z => k _ _ (t1 w' b' x y ((a'.sat P w' b').2 z)), fun x => k _ _ (t2 x), e ▸ t3⟩
  cuspidal π := by
    have o : (one E).roots = ch 1 := funext fun w => (i'.of_one w).2
    have e1 := (a.cu (induce K (one E)) (Cuspidal.automorphicInduction K E (one E).roots) ((up ((ae a' _).mono fun _ k => k.1)).mono fun v k => (ind a a' l' r c.1 _ v k).2)).2
    have e2 := (a.cu (tensorDual₂ π) (Cuspidal.tensorDualSystem (Isobaric.roots {π})) ((ae a {π}).mono fun v k => (i.of_tensor _ _ v _ _ k (i.of_dual _ v _ k)).2)).2
    rw [← (a'.cu _ _ ((down (ae a {π})).mono fun w k => (base a a' l r' c.2 _ w k.1).2)).1, cu _ (a.has _).2.1, ← o, and_iff_right ((a.cu _ _ .rfl).1.2 rfl)]
    refine ⟨fun h α x y => (of_eq a (single α ▸ h _ ((e1 _).2 ⟨α, x, .rfl⟩) ((e2 _).2 ⟨α, y, .rfl⟩))).symm, fun h α x y => ?_⟩
    obtain ⟨β, x, x'⟩ := (e1 α).1 x
    obtain ⟨β', y, y'⟩ := (e2 α).1 y
    obtain rfl : β = β' := Multiset.singleton_inj.1 (a.foundations.unique _ _ (by rw [single, single]; exact x'.trans y'.symm))
    refine x'.symm.trans (.of_forall fun v => ?_)
    rw [← single, h β x y]
    exact (i.of_one v).2
end Extension

theorem s_extension : St_extension := fun S i K _ _ E _ _ _ =>
  have A := MainTheorems₃.analytic S.t
  Extension.core (S.sum K) (S.sum E) (S.level K) (S.level E) (A.systems K) (A.systems E) (i K) (i E) (A.transfers K E)
    (fun f δ h => have ⟨Y, γ, k, _⟩ := S.par.asai.1 K E f δ h; ⟨Y, γ, k⟩)
    (fun c n o f δ s h u => have ⟨Y, γ, k, _⟩ := S.par.asai.2.1 K E c n o f δ s h u; ⟨Y, γ, k⟩) ((Cuspidal.joinCusp S.t K).2.2 E).1

end GeneralLinearForms.MainStatements₂
