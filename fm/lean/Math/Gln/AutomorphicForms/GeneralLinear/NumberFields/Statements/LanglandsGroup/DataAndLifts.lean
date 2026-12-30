import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Correspondence

open NumberField Filter RamanujanSelberg Matrix Complex
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic FunctorialLifts₂.sat FunctorialLifts₂.ps)
open GeneralLinearForms.Local (Has lr LocalRootRules CompletionLanglandsSubgroup LG)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open Automorphic (IsChar isChar_iff)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
open GeneralLinearForms.Twisted (IsContinuousOnDual cycleEntryTrace wreathRulesAndCycleRepresentatives_holds s_cyc tensorPower_ten_holds)
open scoped GeneralLinearForms.Twisted.AsaiTensorInduction
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N]

open GeneralLinearForms.GoodFieldModel GeneralLinearForms.GoodFieldModel.Par GeneralLinearForms.GoodFieldModel.LLifts in
theorem global (M : Model) (R : M.Rules) (D : Twisted.Datum K N) (gK : GoodField K) (ok : ∀ i, IsGoodFieldOrRankOne (D.δ i)) :
    ∃ G : Par.Global M D, (Continuous fun u => (G.P u).left) ∧ Continuous fun u => (G.P u).right := by
  obtain ⟨s, hs⟩ := exists_gal (K := K) (N := N) M
  set y₀ := y M ((M.ε N).comp (algebraMap K N))
  choose ψ tψ using fun i => (M.aut (D.E i) _).1 ⟨((R (D.E i)).1.sat _ _ (D.has i)).1, ok i⟩
  choose ρ cρ eρ using fun i => Automorphic.isChar_iff.1 ((R (D.E i)).2.2.1.dim _ _ _ (tψ i) (D.has i)).1
  let Y : ∀ i, D.X i → M.Z := fun i x => y M ((M.ε N).comp (D.em i x))
  let k : ∀ i, D.X i → M.H K → M.H (D.E i) := fun i x u => ⟨(Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i ((s u)⁻¹ • x), (LLifts.mem M ..).2 fun a => by
    rw [RingHom.comp_apply, ← hs, ← D.embeddingEquivariant, smul_inv_smul]; rfl⟩
  have k_mul : ∀ i x u v, k i x (u * v) = k i x u * k i ((s u)⁻¹ • x) v := fun i x u v => Subtype.ext <| by
    simp only [k, map_mul, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, _root_.mul_inv_rev, mul_smul]
  let P : M.H K →* D.L := .mk' (fun u => ⟨fun i x => ρ i (k i x u), s u⟩) fun u v =>
    SemidirectProduct.ext (funext₂ fun i x => (congrArg (ρ i) (k_mul i x u v)).trans (map_mul ..)) (map_mul ..)
  have lc : IsLocallyConstant s := IsLocallyConstant.iff_isOpen_fiber.2 fun τ => by
    convert (isOpen M ((M.ε N).comp (τ : N →+* N)) (M.ε N)).preimage (f := fun u : M.H K => y₀ * u * y₀⁻¹) (by fun_prop) using 1
    exact Set.ext fun u => AlgEquiv.ext_iff.trans (forall_congr' fun a => by rw [← hs]; exact (M.ε N).injective.eq_iff.symm)
  have cl' : Continuous fun u => (P u).left := continuous_pi fun i => continuous_pi fun x => (cρ i).comp <|
    Continuous.subtype_mk (Continuous.mul (by fun_prop) (lc.comp fun τ => Y i (τ⁻¹ • x)).continuous) _
  refine ⟨⟨P, y₀, Y, ψ, gal_y M _, fun i x => gal_y M _, tψ, hs, fun u i x h => ?_, fun m r cr => ?_⟩, cl', lc.continuous⟩
  · have e : (k i x u).1 = (Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i x := by
      simp only [k]; rw [inv_smul_eq_iff.2 (show x = s u • x from h.symm)]
    rw [← e]
    exact (eρ ..).trans (by simp only [extend, (k i x u).2, dite_true])
  · have cP : Continuous (r.comp P) := by
      convert (cr.comp cl').mul (lc.comp fun τ => r (.inr τ)).continuous using 1
      exact funext fun u => (congrArg r (SemidirectProduct.inl_left_mul_inr_right (P u)).symm).trans (map_mul ..)
    let φ : C(M.H K, ℂ) := ⟨fun u => (r (P u)).val.trace, (continuous_subtype_val.comp cP).matrix_trace⟩
    obtain ⟨γ, tφ⟩ := M.sys K φ m (Automorphic.isChar_iff.2 ⟨r.comp P, cP, fun _ => rfl⟩) (.inl gK)
    exact ⟨φ, γ, tφ, fun _ => rfl⟩

variable (W : CommonWitness) (g : Good K)

section
variable (D : Twisted.Datum K N) (P : ∀ i, Isobaric (D.E i)) (ε : N →+* Qbar)
def Val (z : W.L.Z) (G : D.L) : Prop := (∀ a, ε (G.right a) = W.L.gal z (ε a)) ∧
  ∀ i (x : D.X i) (k : ℕ), G.right ^ k • x = x → cycleEntryTrace G i x k = W.L.χ (ε.comp (D.em i x)) (P i) (z ^ k)

include g
theorem datum (hP : ∀ i, (P i).roots = D.δ i) (ok : ∀ i, GoodFieldModel.IsGoodFieldOrRankOne (D.δ i)) : ∃ l : W.L.sub (ε.comp (algebraMap K N)) →* D.L,
    (Continuous fun z => (l z).left) ∧ (Continuous fun z => (l z).right) ∧ (∀ z, Val W D P ε z.val (l z)) ∧
    ∀ (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m), IsContinuousOnDual r → ∃ Q : Isobaric K, D.SatLift r Q.toIsobaricSumUnshifted ∧ (∀ Y γ (Q' : Isobaric K), Has Y γ → D.SatLift r Y → Q'.roots =ᶠ[cofinite] γ → Q' = Q) ∧
      ∀ z G, Val W D P ε z G → W.L.χ (ε.comp (algebraMap K N)) Q z = (r G).val.trace := by
  obtain ⟨G, c1, c2⟩ := global W.M W.liftingCondition.rules D g ok
  obtain ⟨y, hy⟩ := GoodField₂.Group.ex W.toScene ε
  have c₀ : W.Carries (y * G.y₀) (ε.comp (algebraMap K N)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy₀, hy]; rfl
  have c (i x) : W.Carries (y * G.y i x) (ε.comp (D.em i x)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy, hy]; rfl
  let J := GoodField₂.Group.iso c₀
  have v (z) : Val W D P ε z.val (G.P (J z)) := by
    refine ⟨fun a => ?_, fun i x k h => ?_⟩
    · show _ = W.M.gal z.1 _
      rw [← hy, ← hy, ← AlgEquiv.mul_apply (W.M.gal z.1), ← map_mul]
      exact G.gal y z.1 (J z).2 a
    · rw [chi_eq (c i x) (hP i ▸ G.tr i)]
      exact G.cy y z.1 (J z).2 i x k h
  refine ⟨G.P.comp J.toMulEquiv.toMonoidHom, c1.comp J.continuous, c2.comp J.continuous, v, fun m r cr => ?_⟩
  obtain ⟨φ, γ, tφ, eφ⟩ := G.sys m r cr
  have A := (W.allGoodFieldProperties K g).sum
  have tQ := GoodField₂.Transfers.tr_of (S := W.toScene) g tφ
  have s := GoodField₂.Transfers.satLift W.liftingCondition g D ok r (A.has _).1 (G.exact wreathRulesAndCycleRepresentatives_holds W.liftingCondition.well r tQ eφ) fun Y hY v a h => (A.sat ..).2 ((A.max _ Y _ hY .rfl).2.2.2 v a h)
  refine ⟨ofRoots γ, s, fun Y δ Q' h s' e => A.foundations.unique _ _ (e.trans (Link.LFunctionPoles₂.Gal.lift_eq ((W.loc K g).functoriality.1 N D ok).1 h s' (A.has _).1 s)), fun z H hH => ?_⟩
  have m : z ∈ W.L.sub (ε.comp (algebraMap K N)) := Subgroup.mem_iInf.2 fun a => (hH.1 _).symm.trans (congrArg ε (H.right.commutes a))
  have e : (G.P (J ⟨z, m⟩)).right = H.right := AlgEquiv.ext fun b => ε.injective (((v ⟨z, m⟩).1 b).trans (hH.1 b).symm)
  rw [← Twisted.Par.trace_conj r ((wreathRulesAndCycleRepresentatives_holds.1 ..).conj _ _ e fun i x k h => ((v ⟨z, m⟩).2 i x k h).trans (hH.2 i x k (e ▸ h)).symm), ← eφ, chi_eq c₀ tQ]
  exact dite_eq_left (J ⟨z, m⟩).2
end

abbrev tw (D : Datum K N) : Twisted.Datum K N :=
  { ι := D.ι, E := D.E, X := D.X, em := D.em, embeddingEquivariant := D.equivariant, f := fun i => (D.P i).toIsobaricSumUnshifted, δ := fun i => (D.P i).roots, has := fun _ => has _ }
abbrev nf (D : Datum K N) : Datum K N := { D with n := fun i => (D.P i).toIsobaricSumUnshifted.rank, rank := fun _ => (rank _).symm }
omit [IsGalois K N] in
theorem nf_eq (D : Datum K N) : ∃ D', nf D' = D := by
  obtain @⟨ι, _, E, _, _, X, _, _, em, eq, P, n, h⟩ := D
  obtain rfl : n = fun i => (P i).toIsobaricSumUnshifted.rank := funext fun i => (h i).symm.trans (rank _).symm
  exact ⟨⟨ι, E, X, em, eq, P, _, h⟩, rfl⟩

omit [IsGalois K N] in
theorem unr_iff (D : Datum K N) (Q a) : (nf D).Unramified Q a ↔ (tw D).Good Q a := forall₂_congr fun _ _ => (sat ..).symm
omit [IsGalois K N] in
theorem lift_iff (D : Datum K N) {m} (r : (nf D).L →* ComplexUnitaryGroup₂ m) (Y : Isobaric K) : (nf D).IsLift r Y ↔ (tw D).SatLift r Y.toIsobaricSumUnshifted :=
  forall₃_congr fun Q a _ => imp_congr (unr_iff D Q a) (imp_congr .rfl (forall_congr' fun _ => iff_congr (sat ..).symm .rfl))

include W g
theorem classes (D : Datum K N) (o : ∀ i, Allowed Good (D.P i)) : D.Classes := by
  obtain ⟨D, rfl⟩ := nf_eq D
  have c := ((W.loc K g).functoriality.1 N (tw D) fun i => ok (o i)).1
  exact ⟨fun Q a j σ h => c.ex Q a j σ ((unr_iff ..).1 h), fun Q a j G G' h => c.conj Q a j G G' ((unr_iff ..).1 h), c.pow,
    c.ae.mono fun v h Q e => ⟨(unr_iff ..).2 (h Q e).1, (h Q e).2⟩⟩

theorem hasExponents_of_roots_eventuallyEq {Q : Isobaric K} {γ} (e : Q.roots =ᶠ[cofinite] γ) : HasIsobaricInfinitesimalCharacter₂ γ Q.exponents := have ⟨Y, a, b⟩ := hl Q; ⟨Y, (a.and e).mono fun _ h => h.2 ▸ h.1, b⟩

theorem lift (D : Datum K N) (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m) (o : ∀ i, Allowed Good (D.P i)) (cr : IsContinuous r) : (∃! Y, D.IsLift r Y) ∧ ∀ Y, D.IsLift r Y → D.Lifted r Y := by
  obtain ⟨D, rfl⟩ := nf_eq D
  obtain ⟨-, -, -, -, h⟩ := datum W g (tw D) D.P (W.M.ε N) (fun _ => rfl) fun i => ok (o i)
  obtain ⟨Q, s, u, -⟩ := h m r cr
  refine ⟨⟨Q, (lift_iff ..).2 s, fun Y k => u _ _ _ (has Y) ((lift_iff ..).1 k) .rfl⟩, fun Y k => ?_⟩
  obtain ⟨cl, li⟩ := (W.loc K g).functoriality.1 N (tw D) fun i => ok (o i)
  obtain ⟨Y₀, γ, h₀, rk, s₀, fa, inf, -⟩ := li m r cr
  have e := Link.LFunctionPoles₂.Gal.lift_eq cl (has Y) ((lift_iff ..).1 k) h₀ s₀
  obtain ⟨-, rk', lr', -⟩ := (W.allGoodFieldProperties K g).sum.max Y _ _ h₀ e
  refine ⟨rk'.symm.trans rk, fun Q a j A G h => lr' ▸ fa Q a j A G ((unr_iff ..).1 h), fun τ ζ => ?_⟩
  obtain ⟨U, a, b⟩ := inf _ _ (fun i => hl (D.P i)) (hasExponents_of_roots_eventuallyEq W g e) τ ζ
  exact ⟨U, fun i x => (a i x).trans (Multiset.map_congr rfl fun z _ => torus_eq ζ z), b.trans (Multiset.map_congr rfl fun z _ => torus_eq ζ z)⟩

theorem character_lift_eq_trace (D : Datum K N) (ε : N →+* Qbar) (o : ∀ i, Allowed Good (D.P i)) :
    (∃ l : W.L.sub (ε.comp (algebraMap K N)) →* D.L, (Continuous fun z => (l z).left) ∧ (Continuous fun z => (l z).right) ∧ ∀ z, D.IsValue W.L ε z.val (l z)) ∧
    ∀ (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m) Y z G, IsContinuous r → D.IsLift r Y → D.IsValue W.L ε z G → W.L.χ (ε.comp (algebraMap K N)) Y z = (r G).val.trace := by
  obtain ⟨D, rfl⟩ := nf_eq D
  obtain ⟨l, a, b, c, h⟩ := datum W g (tw D) D.P ε (fun _ => rfl) fun i => ok (o i)
  refine ⟨⟨l, a, b, c⟩, fun m r Y z G cr k v => ?_⟩
  obtain ⟨Q, -, u, t⟩ := h m r cr
  exact u _ _ _ (has Y) ((lift_iff ..).1 k) .rfl ▸ t z G v

variable (F : Type) [Field F] [NumberField F] [Algebra K F]

theorem tensorInduction (P : Isobaric F) (o : Allowed Good P) : ∃ Q : Isobaric K, IsTensorInduction P Q ∧
    ∀ (ε : K →+* Qbar), ∀ z ∈ W.L.sub ε, ∀ T : Finset (F →+* Qbar), Representatives (move W.L z) {ε' | ε'.comp (algebraMap K F) = ε} T →
      W.L.χ ε Q z = ∏ ε' ∈ T, W.L.χ ε' P (z ^ Function.minimalPeriod (move W.L z) ε') := by
  obtain ⟨N, _, _, _, _, m, r, Y, γ, ex, cr, hr, s, h, n, sa, inf, -⟩ := GoodFieldModel.GoodFieldTensorInduction.pack wreathRulesAndCycleRepresentatives_holds (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) s_cyc _ K F (W.loc K g).functoriality.1 (has P) (ok o)
  have A := (W.allGoodFieldProperties K g).sum
  have e := A.ex γ ((api K).sat _ _ h).1
  obtain ⟨-, rk, -, k⟩ := A.max _ _ _ h e
  refine ⟨ofRoots γ, ⟨by rw [← rk, n, rank], fun v u => ?_, fun τ ζ => ?_⟩, fun ε z hz T hT => ?_⟩
  · obtain ⟨b, hb, e⟩ := sa v P.roots fun w x => ⟨(u w x).1, (sat P w _).2 ⟨(u w x).2, rfl⟩⟩
    exact ⟨(k v b hb).1, (k v b hb).2 ▸ e⟩
  · simpa only [LanglandsGroupStatements.tx, torus_eq] using inf _ _ (hl P) (hasExponents_of_roots_eventuallyEq W g e) τ ζ
  · obtain ⟨u, rfl, hu⟩ := ex _ ε
    obtain ⟨l, -, -, v, li⟩ := datum W g (Twisted.AsaiTensorInduction.dat K N (has P)) (fun _ => P) u (fun _ => rfl) fun _ => ok o
    obtain ⟨Q, -, uq, t⟩ := li m r cr
    have v := v ⟨z, hz⟩
    rw [uq _ _ _ h s e]
    exact (t z _ v).trans <| hr.carry _ (move W.L z) _ (Twisted.AsaiTensorInduction.comp_inj u) _ hu (fun x => RingHom.ext fun y => v.1 (x y)) T hT (fun t' k => W.L.χ t' P (z ^ k)) (v.2 ())

theorem asai (c : Gal(F/K)) (P : Isobaric F) (s : ℂ) (two : Module.finrank K F = 2) (hc : c ≠ 1) (o : Allowed Good P) (hs : s = 1 ∨ s = -1) :
    ∃ Q : Isobaric K, IsAsai c s P Q ∧ ∀ (ε : F →+* Qbar), ∀ z ∈ W.L.sub (ε.comp (algebraMap K F)), W.L.χ (ε.comp (algebraMap K F)) Q z =
      if z ∈ W.L.sub ε then W.L.χ ε P z * W.L.χ (ε.comp (c : F →+* F)) P z else s * W.L.χ ε P (z ^ 2) := by
  obtain ⟨m, r, Y, γ, cr, tw, sl, h, n, t, inf, -⟩ := GoodFieldModel.GoodFieldAsaiLifts.pack (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) _ K F (W.loc K g).functoriality.1 c two hc (has P) (ok o) hs
  obtain ⟨_, -, all⟩ := Twisted.AsaiLift.two two hc
  have A := (W.allGoodFieldProperties K g).sum
  have e := A.ex γ ((api K).sat _ _ h).1
  obtain ⟨-, rk, lr', k⟩ := A.max _ _ _ h e
  refine ⟨ofRoots γ, ⟨by rw [← rk, n, rank], fun w b u => ?_, inf _ _ (hl P) (hasExponents_of_roots_eventuallyEq W g e)⟩, fun u z hz => ?_⟩
  · obtain ⟨t1, t2, t3⟩ := t w b ((sat P w b).2 u)
    exact ⟨fun w' b' x y z => k _ _ (t1 w' b' x y ((sat P w' b').2 z)), fun x => k _ _ (t2 x), lr' ▸ t3⟩
  · obtain ⟨l, -, -, v, li⟩ := datum W g (Twisted.AsaiLift.dat K (has P)) (fun _ => P) u (fun _ => rfl) fun _ => ok o
    obtain ⟨Q, -, uq, t⟩ := li m r cr
    have v := v ⟨z, hz⟩
    rw [uq _ _ _ h sl e]
    refine (t z _ v).trans ((Twisted.AsaiLift.val hc all tw _ (P := z ∈ W.L.sub u) ?_ (fun x k => W.L.χ (u.comp (x : F →+* F)) P (z ^ k)) (v.2 ())).trans (by simp only [pow_one]; rfl))
    rw [MainStatements₂.Transfers.mem, AlgEquiv.ext_iff]
    exact forall_congr' fun y => (Eq.congr_left (v.1 y).symm).trans u.injective.eq_iff

theorem inductionL (ε : K →+* Qbar) (P : Isobaric F) (o : Allowed Good P) :
    W.L.χ ε (induce K P) = ∑ ε' : F →+* Qbar with ε'.comp (algebraMap K F) = ε, W.L.χ ε' P := by
  funext z
  rw [Finset.sum_apply]
  by_cases hz : z ∈ W.L.sub ε
  swap
  · refine (off W ε (.inl g) z hz).trans (Finset.sum_eq_zero fun ε' h => off W ε' (ok o) z fun k => hz ?_).symm
    exact (Finset.mem_filter.1 h).2 ▸ (MainStatements₂.Transfers.mem _ _ _).2 fun a => (MainStatements₂.Transfers.mem _ _ _).1 k _
  obtain ⟨N, _, _, _, _, -, ex, cyc⟩ := s_cyc K F
  obtain ⟨u, rfl, hu⟩ := ex _ ε
  obtain ⟨l, -, -, v, l3⟩ := datum W g (Twisted.AsaiTensorInduction.dat K N (has P)) (fun _ => P) u (fun _ => rfl) fun _ => ok o
  obtain ⟨Q, s, -, t⟩ := l3 _ (MainTheorems₃.Ind.r (n := P.toIsobaricSumUnshifted.rank)) MainTheorems₃.Ind.cont
  have e : induce K P = Q := MainStatements₂.Transfers.of_eq (W.allGoodFieldProperties K g).sum ((MainTheorems₃.Ind.sat (has P) cyc ((W.loc K g).functoriality.1 N (Twisted.AsaiTensorInduction.dat K N (has P)) fun _ => ok o).1 s).mono
    fun v h => ((sat Q v _).1 h).2)
  have v := v ⟨z, hz⟩
  rw [e, ← MainTheorems₃.Ind.sum_emb hu]
  refine (t z _ v).trans (MainTheorems₃.Ind.tr _ _ (fun x c => (v.2 () x 1 c).trans (by rw [pow_one])) fun x c => off W _ (ok o) z fun k => c ?_)
  exact AlgHom.ext fun a => u.injective ((v.1 _).trans ((MainStatements₂.Transfers.mem _ _ _).1 k a))

theorem induction (P : Isobaric F) (o : P.rank = 1) : (induce K P).roots = inducedRoots K P := by
  have w := ((W.loc K g).induction F _ (wa P) (ok (.inr o))).1
  obtain ⟨η, rfl, -⟩ := single o
  have := GoodFieldModel.s_lrInd K F η.form (eventually_cofinite.1 (ae₁ η)).toFinset (Isobaric.roots {η}) (fun v h => by rw [Sum.roots_single]; simpa using h) w
  rw [lr_eq] at this
  exact (lr_eq _).symm.trans (((api K).congr _ _ ((W.allGoodFieldProperties K g).sum.ex _ w)).trans this)

end GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
