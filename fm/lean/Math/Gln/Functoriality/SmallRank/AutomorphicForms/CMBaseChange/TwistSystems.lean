import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Niceness
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.BoundedExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SimpleSupercuspidalClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.WeakTensorSupports
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k K L : Fld} [NumberField k] [NumberField K] [NumberField L]

theorem ok_of_galOver_of_unramified [IsCMField k] [IsCMField L] (f0 : F0) (f1 : F1) (hB : Base k) (g : GalOver k L) (hU : Unr k L) : Ok g.1 := by
  refine ⟨((f0 k hB L g.1).1).1, fun v => Or.inr ?_⟩
  obtain ⟨-, a, -, -, -, c, -⟩ := f1 k L g
  obtain ⟨P, hP, rfl⟩ := c v
  exact (a P hP).2 (hU P hP)

theorem bag_fd (f1 : F1) (g : GalOver k L) (h : k ≤ K) (hKL : K ≤ L) (w : AutomorphicTensorProduct.Pl K) (hs : SplitIn g.1 (und h w)) : fd h w = 1 := by
  obtain ⟨c1, -, -, c4, -, -, -⟩ := f1 k L g
  have g' : GalOver K L := ⟨hKL, fun x hx y hy => g.2 x (Gal_anti h hx) y hy⟩
  obtain ⟨-, -, -, -, -, c6, -⟩ := f1 K L g'
  obtain ⟨P, hP, rfl⟩ := c6 w
  have e := c4 k K h P hP
  rw [e.1] at hs
  exact e.2.1 (((c1 P hP).1 hs).trans (Gal_anti hKL))

theorem exists_types_extending [IsCMField k] {m : ℕ} (T : Types k (2 * m + 1)) (R U : Finset (AutomorphicTensorProduct.Pl k))
    (hd : Disjoint T.S (R ∪ U ∪ U.image cv)) (hR : ∀ v ∈ R, Split v ∧ cv v ∈ R) (hUR : Disjoint U R) :
    ∃ T' : Types k (2 * m + 1), (∀ l τ, Tw T' l τ → Tw T l τ) ∧ R ⊆ T'.S ∧ Disjoint U T'.S ∧
      ∀ v ∈ T'.S, v ∈ T.S ∨ v ∈ R := by
  obtain ⟨Y, hYR, hY1, hY2⟩ := Ai.pick_pairs (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) AutomorphicTensorProduct.conjPlace_conjPlace₂ R fun v hv e => (hR v hv).1 e
  have ha : ∀ w : AutomorphicTensorProduct.Pl k, ∃ a : Cl (ptV k w), Cu a ∧ dm a = 2 * m + 1 ∧ NoUnramifiedSelfTwist a := fun w => AutomorphicTensorProduct.types k w _ (Nat.succ_pos _)
  choose a ha using ha
  have h2 : ∀ w ∈ Y, w ∉ T.S := fun w hw hT =>
    Finset.disjoint_left.1 hd hT (Finset.mem_union_left _ (Finset.mem_union_left _ (hYR hw)))
  refine ⟨T.add Y a hY1 h2 fun w _ => ⟨(ha w).1, (ha w).2.1⟩, fun l τ t => Types.add_tw t, fun v hv => ?_, ?_, fun v hv => ?_⟩
  · refine Types.mem_S.2 ?_
    rcases hY2 v hv with e | e
    · exact Or.inl (Finset.mem_union_right _ e)
    · exact Or.inr (Finset.mem_union_right _ e)
  · refine Finset.disjoint_left.2 fun v hv hS => ?_
    rcases Types.mem_S.1 hS with e | e
    · rcases Finset.mem_union.1 e with e | e
      · exact Finset.disjoint_left.1 hd (Types.mem_S.2 (Or.inl e))
          (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
      · exact Finset.disjoint_left.1 hUR hv (hYR e)
    · rcases Finset.mem_union.1 e with e | e
      · exact Finset.disjoint_left.1 hd (Types.mem_S.2 (Or.inl e)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
      · have := (hR _ (hYR e)).2
        rw [AutomorphicTensorProduct.conjPlace_conjPlace₂] at this
        exact Finset.disjoint_left.1 hUR hv this
  · rcases Types.mem_S.1 hv with e | e
    · rcases Finset.mem_union.1 e with e | e
      · exact Or.inl (Types.mem_S.2 (Or.inl e))
      · exact Or.inr (hYR e)
    · rcases Finset.mem_union.1 e with e | e
      · exact Or.inl (Types.mem_S.2 (Or.inr e))
      · have := (hR _ (hYR e)).2
        rw [AutomorphicTensorProduct.conjPlace_conjPlace₂] at this
        exact Or.inr this

theorem bag_u1 (k : Fld) [NumberField k] : Unit (oneI k) := fun π h => by
  rw [Multiset.mem_singleton.1 h]; exact (Hecke.unitary_iff _).2 fun _ => norm_one

theorem unitary_dual_isobaric {A : Isob k} (u : Unit A) : Unit (dualI A) := fun π h => by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
  exact AutomorphicRepresentationsGL.Cusp.Unitary.dual (u p hp)

theorem unitary_singleton_cusp {n : ℕ} {τ : Cusp k (Fin n)} (u : τ.Unitary) (hn : 0 < n) : Unit {cf τ hn} := fun π h => by
  rw [Multiset.mem_singleton.1 h]; exact u

theorem twistSystem_one (I : In) (k L : Fld) [NumberField k] : Sys L (oneI k) :=
  ⟨bag_u1 k, fun E _ h _ => ⟨oneI E, bag_u1 E, PolarisedDeformation.kd2.weakBaseChange_one₂ I.glob h⟩⟩

theorem twistSystem_dual (I : In) {A : Isob k} (s : Sys L A) : Sys L (dualI A) :=
  ⟨unitary_dual_isobaric s.1, fun E _ h hE => by
    obtain ⟨A', u, w⟩ := s.2 E h hE
    exact ⟨dualI A', unitary_dual_isobaric u, ((I.wops k E h A A A' A').2 w).2.2.1⟩⟩

end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k K L : Fld} [NumberField k] [NumberField K] [NumberField L] [IsCMField k] [IsCMField K] [IsCMField L]

theorem bag_nice (I : In) (f0 : F0) (nb : SystemGammaFactors) (nbc : NBc) (locG : InductionLocalFactorsOutside) (monoG : InductionGammaFactors) (hB : Base k) (g : GalOver k L)
    (hU : Unr k L) (h : k ≤ K) (hKL : K ≤ L) (hUK : Unr k K) (b : CF K) (hb : b.f.Unitary) {m n : ℕ} (hrk : b.rk < 2 * m + 1)
    (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k) (φ : CD T.S n) (hφ : ∀ v, φ.D v = UnramifiedInductionDatum h b v)
    (hfd : ∀ w, und h w ∈ T.S → fd h w = 1) (hsph : ∀ w, und h w ∉ T.S → (b.f.loc w).Sph)
    (hl : ∀ τ, Tw T l τ → ∀ (E : Fld) [NumberField E] [IsCMField E] (h₁ : k ≤ E), E ≤ L →
      ∃ τK : Cusp E (Fin (2 * m + 1)), IsCuspidalWeakBaseChange h₁ (cfT τ) τK ∧ ∀ φ, τK.inf φ = τ.inf (φ.comp (incl h₁))) : IsNiceConverseDatum T l φ 2 := by
  by_cases hex : ∃ τ z, TwZ T l τ z
  swap
  · exact Ai.nice_automorphicInduction_datum h T l φ 2 (fun _ => 1) (fun _ => 1) (differentiable_const _)
      (fun h => one_ne_zero (congrFun h 0)) AutomorphicTensorProduct.conjPlace_conjPlace₂ AutomorphicTensorProduct.qv_conjPlace_eq (fun _ => 0) (fun _ => 0) (fun _ _ => 1) 1
      fun τ z hz => absurd ⟨τ, z, hz⟩ hex
  obtain ⟨τ₀, z₀', h₀⟩ := hex
  have t₀ : Tw T l τ₀ := ⟨_, h₀⟩
  have hN0 : 0 < 2 * m + 1 := Nat.succ_pos _
  have hLf : ∀ τ, ∃ Tk : Cusp K (Fin (2 * m + 1)), Tw T l τ →
      IsCuspidalWeakBaseChange h (cfT τ) Tk ∧ ∀ φ, Tk.inf φ = τ.inf (φ.comp (incl h)) := fun τ => by
    by_cases t : Tw T l τ
    · obtain ⟨Tk, a⟩ := hl τ t K h hKL
      exact ⟨Tk, fun _ => a⟩
    · obtain ⟨Tk, -⟩ := hl τ₀ t₀ K h hKL
      exact ⟨Tk, fun e => absurd e t⟩
  choose Lf hLf using hLf
  have uL : ∀ τ, Tw T l τ → (Lf τ).Unitary := fun τ t => (hLf τ t).1.1
  have sysT : ∀ τ, Tw T l τ → Sys L {cfT τ} := fun τ t => ⟨unitary_singleton_cusp t.unit hN0, fun E _ h₁ hE => by
    haveI : IsCMField E := ((f0 k hB L g.1).2.1) E h₁ hE
    obtain ⟨τK, c, -⟩ := hl τ t E h₁ hE
    exact ⟨{cf τK hN0}, unitary_singleton_cusp c.1 hN0, c.2⟩⟩
  have sys1 := twistSystem_one I k L
  have uk1 := bag_u1 k
  have uK1 := bag_u1 K
  have w1 : WBC h (oneI k) (oneI K) := PolarisedDeformation.kd2.weakBaseChange_one₂ I.glob h
  have nb' := nb k hB L g hU K h
  have hlam : ∀ w, ∃ c, NRc h (oneI k) (oneI k) (oneI K) (oneI K) w c := fun w =>
    nb' _ _ _ _ w hKL sys1 sys1 uK1 uK1 w1 w1
  choose lam hlam using hlam
  obtain ⟨lae, lrk⟩ := nbc k K h hUK lam hlam
  have nrc : ∀ τ, Tw T l τ → ∀ w, NRc h {cfT τ} (oneI k) {cfT (Lf τ)} (oneI K) w (lam w ^ (2 * m + 1)) := fun τ t w => by
    obtain ⟨c, hc⟩ := nb' {cfT τ} (oneI k) {cfT (Lf τ)} (oneI K) w hKL (sysT τ t) sys1 (unitary_singleton_cusp (uL τ t) hN0) uK1 (hLf τ t).1.2 w1
    have e := lrk _ _ w c (sysT τ t).1 (unitary_singleton_cusp (uL τ t) hN0) (hLf τ t).1.2 hc
    have r : rank ({cfT τ} : Isob k) = 2 * m + 1 := by simp [rank]
    rw [r] at e
    rwa [← e]
  obtain ⟨f, z₀, γ₀, hmono⟩ := monoG k K h b m T l Lf hb hrk hfd fun τ t => ⟨uL τ t, fun τ' t' w _ =>
    nb' _ _ _ _ w hKL (sysT τ t) (twistSystem_dual I (sysT τ' t')) (unitary_singleton_cusp (uL τ t) hN0) (unitary_dual_isobaric (unitary_singleton_cusp (uL τ' t') hN0)) (hLf τ t).1.2
      ((I.wops k K h {cfT τ'} {cfT τ'} {cfT (Lf τ')} {cfT (Lf τ')}).2 (hLf τ' t').1.2).2.2.1⟩
  have hsame : ∀ τ, Tw T l τ → RankinSelbergTheory.SameInf (Lf τ₀) (Lf τ) := fun τ t => by
    obtain ⟨z, hz⟩ := t
    have t : Tw T l τ := ⟨z, hz⟩
    have h1 := (I.twC k m T l τ₀ z₀' τ z h₀ hz).1
    have e1 := I.arch.1 k _ τ₀ τ hN0 h₀.1 hz.1
    have e2 := e1.1.2 h1
    have e3 : ∀ φ, τ₀.inf φ = τ.inf φ := fun φ => by
      rw [e1.2.2 φ, e2 φ, (I.arch.1 k _ τ τ₀ hN0 hz.1 h₀.1).2.2 φ]
    exact (I.arch.1 K _ (Lf τ₀) (Lf τ) hN0 (uL _ t₀) (uL _ t)).2.1 fun φ => by
      rw [(hLf τ₀ t₀).2, (hLf τ t).2, e3]
  obtain ⟨aa, bb, hab⟩ := I.fe K (2 * m + 1) b.rk (Lf τ₀) b.f hN0 b.2 (uL _ t₀) hb
  have hbb : RankinSelbergTheory.SameInf b.f b.f := ((I.arch.1 K b.rk b.f b.f b.2 hb hb).1).1 fun _ => rfl
  have hG : ∀ τ, Tw T l τ → RankinSelbergTheory.Gam (Lf τ) b.f aa bb := fun τ t => hab _ _ (uL τ t) hb (hsame τ t) hbb
  obtain ⟨-, hbd, -, hb0, -⟩ := hG τ₀ t₀
  let c : AutomorphicTensorProduct.Pl k → ℂ := fun v => (∏ w ∈ ov h v, (lam w ^ (2 * m + 1)) ^ b.rk)⁻¹
  have c0 : ∀ v, ∏ w ∈ ov h v, (lam w ^ (2 * m + 1)) ^ b.rk ≠ 0 := fun v =>
    Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (pow_ne_zero _ (hlam w).1)
  have cfin : {v | c v ≠ 1}.Finite := by
    refine Filter.eventually_cofinite.1 (((eventually_iff_forall_placesOver (h := h)).1 lae).mono fun v hv => ?_)
    show (∏ w ∈ ov h v, (lam w ^ (2 * m + 1)) ^ b.rk)⁻¹ = 1
    rw [Finset.prod_eq_one fun w hw => by rw [hv w hw]; simp, inv_one]
  refine Ai.nice_automorphicInduction_datum h T l φ 2 aa bb hbd hb0 AutomorphicTensorProduct.conjPlace_conjPlace₂ AutomorphicTensorProduct.qv_conjPlace_eq f z₀ γ₀ (∏ᶠ v : {v // v ∉ T.S}, c v) fun τ z hz => ?_
  have t : Tw T l τ := ⟨z, hz⟩
  have hne : 2 * m + 1 ≠ b.rk := hrk.ne'
  obtain ⟨PK, PdK, εK, J⟩ := Ai.localFactors_ex' I.glob (Lf τ) b.f hN0 b.2
  obtain ⟨fK, fd', F, a1, a2, a3, a4, a5, a6, a7⟩ :=
    Ai.rankinSelberg_pair_functional_equation I.glob RankinSelbergTheory.Main.sha I.part I.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds hN0 b.2 hne (uL τ t) hb (hG τ t) J
  obtain ⟨Δ, d1, d2, d3⟩ := hmono τ z hz PK PdK εK J
  refine ⟨fK, fd', PK, PdK, εK, F, c, Δ, a1, a2, a3,
    fun s hs => ⟨(a4 s hs).1, (a4 s hs).2.1, (a4 s hs).2.2.1, fun w _ => (a4 s hs).2.2.2 w⟩, a5, a6, a7,
    fun v => inv_ne_zero (c0 v), cfin, ?_, rfl, d1, d2, d3⟩
  intro P Pd ε hle v hv s
  have e := locG k K h b (cfT τ) (Lf τ) v (fun w => lam w ^ (2 * m + 1)) hb hz.1 (uL τ t)
    (fun w hw => ⟨hsph w (by rwa [BaseChangeAndInduction.mem_placesOver₆.1 hw]), nrc τ t w⟩) PK PdK εK J (P v) (Pd v) (ε v)
    (fun a ha => hle v hv a (by rw [hφ]; exact ha)) s
  rw [hφ v]
  refine ⟨e.1, e.2.1, ?_⟩
  rw [← e.2.2]
  exact (inv_mul_cancel_left₀ (c0 v) _).symm

end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem bag_m (n : ℕ) : ∃ m, 1 ≤ m ∧ n ≤ m ∧ (2 * m + 1).Prime := by
  obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (2 * n + 3)
  obtain ⟨m, rfl⟩ := pr.odd_of_ne_two (by omega)
  exact ⟨m, by omega, by omega, pr⟩

theorem aIg (I : In) (BT : BaseChangeForTwistsUniform) (f0 : F0) (f1 : F1) (nb : SystemGammaFactors) (nbc : NBc) (cdx : CDx) (locG : InductionLocalFactorsOutside) (monoG : InductionGammaFactors)
    (uniG : WeakInductionUnitaryUnique) : AIg := by
  intro k _ _ hB L _ _ g hU K _ _ h R U b hKL hR hUR hb hsph
  have hUK : Unr k K := fun P hP => (hU P hP).trans (Gal_anti hKL)
  obtain ⟨m, hm1, hmn, hpr⟩ := bag_m (k.relfinrank K * b.rk)
  obtain ⟨T₀, hd, hs, hκ⟩ := BT k hB L g.1 m (R ∪ U ∪ U.image cv) (ok_of_galOver_of_unramified f0 f1 hB g hU) hm1 hpr
  obtain ⟨T, htw, hRT, hUT, hTS⟩ := exists_types_extending T₀ R U hd (fun v hv => ⟨(hR v hv).1, (hR v hv).2.1⟩) hUR
  have hs' : ∀ v ∈ T.S, SplitIn g.1 v := fun v hv => (hTS v hv).elim (hs v) fun e => (hR v e).2.2
  have hsp : ∀ w, und h w ∉ T.S → (b.f.loc w).Sph := fun w hw => hsph w fun e => hw (hRT e)
  obtain ⟨⟨φ, hφ⟩, hpos, hlast⟩ := cdx k K h hUK b T.S hb hsp
  have hrk1 : b.rk ≤ k.relfinrank K * b.rk := Nat.le_mul_of_pos_left _ hpos
  have hn1 : 1 ≤ k.relfinrank K * b.rk := Nat.mul_pos hpos b.2
  obtain ⟨b₀, hb₀⟩ := BaseChangeAndInduction.bdEx k T.S _ φ
  obtain ⟨κ0, hκ0⟩ := I.convC k m _ T b₀ 2 hB.1 hn1 hmn hpr
  obtain ⟨l, hl1, hl2⟩ := hκ κ0
  have nice : IsNiceConverseDatum T l φ 2 := bag_nice I f0 nb nbc locG monoG hB g hU h hKL hUK b hb (by omega) T l φ hφ
    (fun w hw => bag_fd f1 g h hKL w (hs' _ hw)) hsp fun τ t => hl2 τ (htw l τ t)
  obtain ⟨A, -, hA⟩ := hκ0 l (fun f => (hl1 f).2) φ hb₀ nice
  have out : ∀ v ∉ T.S, SphI A v ∧ eulerPolynomial₂ (satI A v) = inducedEulerFactor h {b} v := fun v hv =>
    hlast A v hv (by rw [← hφ]; exact (hA v hv).1) (by rw [← hφ]; exact (hA v hv).2.1)
  have hw : IsWeakAutomorphicInduction h {b} A := (T.S.finite_toSet.eventually_cofinite_notMem).mono fun v hv => by
    rw [(out v hv).2, inducedEulerFactor, Ai.finprod_places_over_eq_prod]
  exact ⟨A, uniG k K h {b} A (unitary_singleton_cusp hb b.2) hw, hw, fun v hv => out v (Finset.disjoint_left.1 hUT hv)⟩

end CMBaseChange
end
end
