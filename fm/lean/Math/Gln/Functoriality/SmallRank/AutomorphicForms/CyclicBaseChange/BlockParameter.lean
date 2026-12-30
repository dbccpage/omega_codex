import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ArchimedeanMixedSignature
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.Statement
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.BlockInducedParameter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction TotallyRealFunctoriality.InductionCentralCharacter
open UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
open UnitaryWhittaker.ArchimedeanExponentAgreement (eB kB realPlaceHalfIndexParameter hf ev od eB_even_index_eq_natAbs_add_one eB_odd_index_eq_zero hf_ev halfIndex_oddIndex kv kv_even_index kv_odd_index_eq_zero even_index_of_kv_pos sum_pairs)
theorem map_sum' {ι X : Type} (s : Finset ι) (g : ι → X) : s.val.map g = ∑ i ∈ s, ({g i} : Multiset X) := by
  rw [Finset.sum_eq_multiset_sum]
  simpa [Multiset.map_map, Function.comp_def] using (Multiset.sum_map_singleton (s.val.map g)).symm
theorem ord_prod {ι : Type} (t : Finset ι) {f g : ι → ℂ → ℂ} {s : ℂ} (df : ∀ i, Differentiable ℂ (f i)) (dg : ∀ i, Differentiable ℂ (g i))
    (h : ∀ i ∈ t, analyticOrderAt (f i) s = analyticOrderAt (g i) s) :
    analyticOrderAt (fun z => ∏ i ∈ t, f i z) s = analyticOrderAt (fun z => ∏ i ∈ t, g i z) s := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    have e : ∀ F : ι → ℂ → ℂ, (fun z => ∏ i ∈ insert a t, F i z) = F a * fun z => ∏ i ∈ t, F i z := fun F => by
      funext z; simp [Finset.prod_insert ha]
    have dP : ∀ F : ι → ℂ → ℂ, (∀ i, Differentiable ℂ (F i)) → AnalyticAt ℂ (fun z => ∏ i ∈ t, F i z) s := fun F hF =>
      (Differentiable.fun_finsetProd fun i _ => hF i).analyticAt s
    rw [e, e, analyticOrderAt_mul ((df a).analyticAt s) (dP f df), analyticOrderAt_mul ((dg a).analyticAt s) (dP g dg),
      h a (Finset.mem_insert_self _ _), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
theorem ord_mul {f f' g : ℂ → ℂ} {s : ℂ} (df : Differentiable ℂ f) (df' : Differentiable ℂ f') (dg : Differentiable ℂ g)
    (h : analyticOrderAt f s = analyticOrderAt f' s) :
    analyticOrderAt (fun z => f z * g z) s = analyticOrderAt (fun z => f' z * g z) s :=
  (analyticOrderAt_mul (df.analyticAt s) (dg.analyticAt s)).trans
    ((congrArg (· + analyticOrderAt g s) h).trans (analyticOrderAt_mul (df'.analyticAt s) (dg.analyticAt s)).symm)
section blk
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} (hm : n + 1 = 2 * m)
include hm
theorem sc_ev (a : Fin m → ℕ) (h : Fin m) : ¬ UnitaryWhittaker.GammaStripBound.sc (kv hm a) (UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h) := by
  rintro ⟨j, e, p⟩
  have := even_index_of_kv_pos hm p
  have e1 : (UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h).val = 2 * h.val := rfl
  omega
theorem sc_od_iff_pos (a : Fin m → ℕ) (h : Fin m) : UnitaryWhittaker.GammaStripBound.sc (kv hm a) (od hm h) ↔ 0 < a h := by
  constructor
  · rintro ⟨j, e, p⟩
    have jv : j = UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h := Fin.ext (by
      have e1 : (UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h).val = 2 * h.val := rfl
      have e2 : (od hm h).val = 2 * h.val + 1 := rfl
      omega)
    rw [jv, kv_even_index] at p
    exact p
  · intro p
    exact ⟨UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h, rfl, by rw [kv_even_index]; exact p⟩
theorem blk_eq (lR : RP K → Fin m → ℤ) (zR : RP K → Fin m → ℂ) (w : RP K) (A : Fin m → ℤ × ℂ)
    (hl : ∀ h, (A h).1 = lR w h) (hz : ∀ h, (A h).2 = zR w h) :
    blockRealParameter (eB hm lR w) (kB hm lR w) ((realPlaceHalfIndexParameter hm zR).1 w) = weilInductionComplexReal (Finset.univ.val.map A) := by
  have e1 : weilInductionComplexReal (Finset.univ.val.map A) =
      ∑ h, ((SymmetricPowerDeduction.RI.D (A h).1.natAbs (A h).2.im).map fun c => (c, (A h).2.re)) := by
    rw [Finset.sum_eq_multiset_sum]
    simp [weilInductionComplexReal, Multiset.bind, Multiset.join, Function.comp_def]
  rw [e1, blockRealParameter, map_sum', Finset.sum_filter, sum_pairs hm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have k1 : kB hm lR w (UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h) = (lR w h).natAbs := kv_even_index hm _ h
  have k2 : kB hm lR w (od hm h) = 0 := kv_odd_index_eq_zero hm _ h
  have c1 : (realPlaceHalfIndexParameter hm zR).1 w (UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h) = zR w h := by
    show zR w (hf hm (UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h)) = _
    rw [hf_ev]
  have c2 : (realPlaceHalfIndexParameter hm zR).1 w (od hm h) = zR w h := by
    show zR w (hf hm (od hm h)) = _
    rw [halfIndex_oddIndex]
  have s1 : ¬ UnitaryWhittaker.GammaStripBound.sc (kB hm lR w) (UnitaryWhittaker.ArchimedeanExponentAgreement.ev hm h) := sc_ev hm _ h
  have s2 : UnitaryWhittaker.GammaStripBound.sc (kB hm lR w) (od hm h) ↔ 0 < (lR w h).natAbs := sc_od_iff_pos hm (fun h => (lR w h).natAbs) h
  rw [if_pos s1, hl, hz, c1, c2, eB_even_index_eq_natAbs_add_one, eB_odd_index_eq_zero]
  by_cases c : 0 < (lR w h).natAbs
  · rw [if_neg (not_not.2 (s2.2 c)), add_zero, dif_pos (k1 ▸ c)]
    simp [SymmetricPowerDeduction.RI.D, c, k1]
  · have z : (lR w h).natAbs = 0 := by omega
    rw [if_pos (fun q => c (s2.1 q)), dif_neg (by rw [k1]; exact c), dif_neg (by rw [k2]; omega)]
    simp [SymmetricPowerDeduction.RI.D, z]
    exact Multiset.pair_comm _ _
end blk
theorem qz_resRC_eq_pz₂ (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : antiholomorphicExponents (restrictRealParameterToComplex φ) = pz (restrictRealParameterToComplex φ) := by
  simp only [antiholomorphicExponents, pz, restrictRealParameterToComplex, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp
  · simp [sub_eq_add_neg, neg_div]
    exact Multiset.pair_comm _ _
theorem small_res {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : ∀ a ∈ φ, |a.2| < 1 / 2) (x) (hx : x ∈ restrictRealParameterToComplex φ) : |x.2.re| < 1 / 2 := by
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
  have := h a ha
  rcases a with ⟨c | c, y⟩
  · obtain rfl := Multiset.mem_singleton.1 hx
    simpa using this
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa using this
section rel
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k'] {n : ℕ}
theorem t_real (hP : SmallParametersDetermined) (hn : 0 < n) {h : k ≤ k'} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} (uρ : ρ.Unitary) (uT : T.Unitary)
    (hi : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl h))) (v : RP k) (τ : k' →+* ℂ) (hτ : τ.comp (incl h) = v.1.embedding)
    (AT : Fin n → ℤ × ℂ) (hT : T.parC (pl τ) = Finset.univ.val.map AT) : T.parC (pl τ) = restrictRealParameterToComplex (ρ.parR v) := by
  have r := rel_r hi v τ hτ AT hT
  have e0 : ρ.inf v.1.embedding = pz (restrictRealParameterToComplex (ρ.parR v)) := by
    rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, embeddingParameter_eq_restrict_realParameter₂ ρ _ v (InfinitePlace.mk_embedding v.1)]
  refine hP.1 _ _ (fun x hx => ?_) ?_ ?_
  · rcases Multiset.mem_add.1 hx with q | q
    · exact (RankinSelbergTheory.Main.ms _ n T hn uT).2 _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq T _ _).2 rfl) x q
    · exact small_res ((RankinSelbergTheory.Main.ms _ n ρ hn uρ).1 v _ ((LocalHarmonicAnalysis.parR_iff ρ v _).2 rfl)) x q
  · rw [hT, pz_map_eq_pE, r.1, e0]
  · rw [hT, qz_map_eq_qE, r.2, e0, qz_resRC_eq_pz₂]
theorem complexParameter_eq_map_sign (hP : SmallParametersDetermined) (hn : 0 < n) {h : k ≤ k'} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} (uρ : ρ.Unitary) (uT : T.Unitary)
    (hi : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl h))) (u : CP k) (τ : k' →+* ℂ) (hτ : τ.comp (incl h) = u.1.embedding)
    (AT Aρ : Fin n → ℤ × ℂ) (hT : T.parC (pl τ) = Finset.univ.val.map AT) (hρ : ρ.parC u = Finset.univ.val.map Aρ) :
    T.parC (pl τ) = (ρ.parC u).map fun x => (TotallyRealFunctoriality.InductionCentralCharacter.sg τ (pl τ) * x.1, x.2) := by
  have r := rel_c' hi u τ hτ AT Aρ hT hρ
  have e0 : (ρ.parC u).map (fun x => (TotallyRealFunctoriality.InductionCentralCharacter.sg τ (pl τ) * x.1, x.2)) =
      Finset.univ.val.map fun i => (TotallyRealFunctoriality.InductionCentralCharacter.sg τ (pl τ) * (Aρ i).1, (Aρ i).2) := by
    rw [hρ, Multiset.map_map]; rfl
  refine hP.1 _ _ (fun x hx => ?_) ?_ ?_
  · rcases Multiset.mem_add.1 hx with q | q
    · exact (RankinSelbergTheory.Main.ms _ n T hn uT).2 _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq T _ _).2 rfl) x q
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 q
      exact (RankinSelbergTheory.Main.ms _ n ρ hn uρ).2 u _ ((LocalHarmonicAnalysis.parC_jC_iff_eq ρ u _).2 rfl) y hy
  · rw [hT, e0, pz_map_eq_pE, pz_map_eq_pE]; exact r.1
  · rw [hT, e0, qz_map_eq_qE, qz_map_eq_qE]; exact r.2
end rel
theorem invLComplex_map_sign (hP : SmallParametersDetermined) {e : ℤ} (he : e = 1 ∨ e = -1) (φ Y X : Multiset (ℤ × ℂ)) (hX : X = Y.map fun x => (e * x.1, x.2)) :
    iLC (φ.map fun x => (e * x.1, x.2)) Y = iLC X φ := by
  rcases he with rfl | rfl
  · simp only [one_mul, Prod.mk.eta, Multiset.map_id'] at hX ⊢
    rw [hX]
    exact (hP.2.1 φ Y).2.2.1
  · have e1 : ∀ Z : Multiset (ℤ × ℂ), (Z.map fun x => ((-1 : ℤ) * x.1, x.2)) = Z.map fun x => (-x.1, x.2) := fun Z => by simp
    have e2 : Y = X.map fun x => (-x.1, x.2) := by
      rw [hX, e1, Multiset.map_map]
      simp [Function.comp_def]
    rw [e1, e2, (hP.2.1 _ _).2.2.2.1]
    exact (hP.2.1 φ X).2.2.1
theorem invLComplex_split_eq_prod (hP : SmallParametersDetermined) {r N : ℕ} (e₁ : Fin N ≃ Fin 2 × Fin r) (g : Fin 2 → ℤ) (hg : ∀ q, g q = 1 ∨ g q = -1)
    (B : Fin 2 → Fin r → ℤ × ℂ) (Y : Multiset (ℤ × ℂ)) (X : Fin 2 → Multiset (ℤ × ℂ))
    (hX : ∀ q, X q = Y.map fun x => (g q * x.1, x.2)) (s : ℂ) :
    iLC (prC (fun x => g (e₁ x).1 * (B (e₁ x).1 (e₁ x).2).1) fun x => (B (e₁ x).1 (e₁ x).2).2) Y s =
      ∏ q, iLC (X q) (Finset.univ.val.map (B q)) s := by
  have e : prC (fun x => g (e₁ x).1 * (B (e₁ x).1 (e₁ x).2).1) (fun x => (B (e₁ x).1 (e₁ x).2).2) =
      ∑ q, (Finset.univ.val.map (B q)).map fun x => (g q * x.1, x.2) := by
    rw [prC, map_sum', ← Equiv.sum_comp e₁.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Multiset.map_map, map_sum']
    simp [Function.comp_def]
  rw [e, Fin.sum_univ_two, (hP.2.1 _ _).2.2.2.2, Fin.prod_univ_two, invLComplex_map_sign hP (hg 0) _ _ _ (hX 0), invLComplex_map_sign hP (hg 1) _ _ _ (hX 1)]
section ord
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k'] {n m : ℕ}
theorem analyticOrderAt_invArchLFactorOfParameters (hP : SmallParametersDetermined) {a : RP k → (k' →+* ℂ)} {t : CP k → Fin 2 → (k' →+* ℂ)}
    (bij : Function.Bijective (Sum.elim (fun u => pl (a u)) fun p : CP k × Fin 2 => pl (t p.1 p.2)))
    (B ψ : RP k → Multiset (SymmetricPowerDeduction.RI × ℝ)) (P ψ' : CP k → Multiset (ℤ × ℂ)) (T : Cusp k' (Fin n)) (b : Cusp k' (Fin m))
    (hr : ∀ v s, analyticOrderAt (iLR (B v) (ψ v)) s = analyticOrderAt (iLC (T.parC (pl (a v))) (b.parC (pl (a v)))) s)
    (hc : ∀ u s, iLC (P u) (ψ' u) s = ∏ q, iLC (T.parC (pl (t u q))) (b.parC (pl (t u q))) s) (s : ℂ) :
    analyticOrderAt (invArchLFactorOfParameters B ψ P ψ') s = analyticOrderAt (invArchRankinSelbergL T b) s := by
  have : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have e1 : invArchLFactorOfParameters B ψ P ψ' = fun s => (∏ v, iLR (B v) (ψ v) s) * ∏ u, ∏ q, iLC (T.parC (pl (t u q))) (b.parC (pl (t u q))) s :=
    funext fun s => by simp only [invArchLFactorOfParameters, hc]
  have e2 : invArchRankinSelbergL T b = fun s => (∏ v, iLC (T.parC (pl (a v))) (b.parC (pl (a v))) s) *
      ∏ u, ∏ q, iLC (T.parC (pl (t u q))) (b.parC (pl (t u q))) s := funext fun s => by
    simp only [invArchRankinSelbergL, invArchLFactorOfParameters, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact split_prod bij fun w => iLC (T.parC w) (b.parC w) s
  have dC := fun φ ψ => (hP.2.1 φ ψ).1
  have dR := fun φ ψ => (hP.2.2.1 φ ψ).1
  rw [e1, e2]
  exact ord_mul (Differentiable.fun_finsetProd fun v _ => dR _ _) (Differentiable.fun_finsetProd fun v _ => dC _ _)
    (Differentiable.fun_finsetProd fun u _ => Differentiable.fun_finsetProd fun q _ => dC _ _)
    (ord_prod _ (fun v => dR _ _) (fun v => dC _ _) fun v _ => hr v s)
end ord
end CyclicBaseChange.C.BlockInducedParameter
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.BlockInducedParameter
open BaseChangeAndInduction
theorem eq_fin {x y a a' G : ℂ → ℂ} {Q : ℂ} (e : MeromorphicEq (a / a') fun s => Q * G s) (exy : MeromorphicEq (x / y) G)
    (n1 : ∀ᶠ s in codiscrete ℂ, a' s ≠ 0) (n2 : ∀ᶠ s in codiscrete ℂ, y s ≠ 0) :
    MeromorphicEq (fun s => Q * x s * a' s) fun s => 1 * a s * y s := by
  have e1 : ∀ᶠ s in codiscrete ℂ, (a / a') s = Q * G s := e
  have e2 : ∀ᶠ s in codiscrete ℂ, (x / y) s = G s := exy
  filter_upwards [e1, e2, n1, n2] with s p q r1 r2
  have p' : a s = Q * G s * a' s := by rw [← p, Pi.div_apply, div_mul_cancel₀ _ r1]
  have q' : x s = G s * y s := by rw [← q, Pi.div_apply, div_mul_cancel₀ _ r2]
  rw [p', q']
  ring
end CyclicBaseChange.C.BlockInducedParameter
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction TotallyRealFunctoriality.InductionCentralCharacter
open UnitaryConverseTheorem.SolubleBaseChangeInduction UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction BlockInducedParameter
open UnitaryWhittaker.ArchimedeanExponentAgreement (eB kB realPlaceHalfIndexParameter blockData_blockWeight parity_blockWeight cen_of sum_blockSign sum_blockParameter blockCenter_eq_apply_halfIndex)
theorem archOmX (hx : TotallyRealFunctoriality.MbX) (hB : ArchimedeanBoundAllTwists) (hP : SmallParametersDetermined) (hi : UnitaryWhittaker.InfinitesimalCharacterBaseChange) : ArchInductionComplexQuadratic := by
  intro k k' _ _ d s σ η C hp hd hc
  subst hd
  have := hc
  intro b n hn ub hrk
  have : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨AB, iB, pB⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 b.f
  let lB : CP k' → Fin b.rk → ℤ := fun w i => (AB w i).1
  let zB : CP k' → Fin b.rk → ℂ := fun w i => (AB w i).2
  have msB := abs_re_complexParameter_lt_half RankinSelbergTheory.Main.ms b.2 b.f ub AB pB
  have ccg := fun v hv => cc_good BaseChangeAndInduction.Main.glob AutomorphicTensorProduct.places C b v hv
  obtain ⟨a, t, ha, hne, ht, ma, mt, bij⟩ := mix_ix' C
  let lR : RP k → Fin b.rk → ℤ := fun v i => lB (pl (a v)) i
  let zR : RP k → Fin b.rk → ℂ := fun v i => zB (pl (a v)) i
  let e₁ : Fin (n + 1) ≃ Fin 2 × Fin b.rk := (finCongr hrk).trans finProdFinEquiv.symm
  let W : CP k → Fin 2 → CP k' := fun u i => pl (t u i)
  let l₀ : CP k → Fin (n + 1) → ℤ := fun u x => TotallyRealFunctoriality.InductionCentralCharacter.sg (t u (e₁ x).1) (W u (e₁ x).1) * lB (W u (e₁ x).1) (e₁ x).2
  let z₀ : CP k → Fin (n + 1) → ℂ := fun u x => zB (W u (e₁ x).1) (e₁ x).2
  let c₀ : ArchimedeanWhittakerTheory.Par k (n + 1) := ((realPlaceHalfIndexParameter hrk zR).1, z₀)
  have cnb : ∀ w i, (ArchimedeanWhittakerTheory.R.cn (kB hrk lR) c₀).1 w i = zR w (UnitaryWhittaker.ArchimedeanExponentAgreement.hf hrk i) := fun w i => blockCenter_eq_apply_halfIndex hrk lR zR w i
  have sbp : ∀ w, ∑ i, (ArchimedeanWhittakerTheory.R.bp (kB hrk lR) c₀).1 w i = 2 * ∑ h, zR w h := fun w => sum_blockParameter hrk lR zR w
  obtain ⟨𝒲, fam, H⟩ := hB k n (eB hrk lR) l₀ (kB hrk lR) c₀ (datumCentralCharacter₂ C.le η b) hn (datumCentralCharacter_unitary C b ub) (blockData_blockWeight hrk lR) (parity_blockWeight hrk lR)
    (fun i => ⟨fun w => by rw [cnb]; exact msB _ _, fun w => msB _ _⟩)
    (cen_of _ _ _ _ (fun w x => by
      rw [sum_blockSign hrk lR w, sbp w]
      exact datumCentralCharacter_realComponent_of_parC C b AB pB w (a w) (ha w) x) fun w x => datumCentralCharacter_complexComponent_of_parC C b AB pB w (t w) (hne w) (ht w) e₁ x)
  refine ⟨datumCentralCharacter₂ C.le η b, 𝒲, 1, datumCentralCharacter_unitary C b ub, fam, one_ne_zero, ccg, fun ρ T cc x y hGB hxy => ?_⟩
  have uρ := hGB.1
  have uT := hGB.2.1
  have hW := hGB.2.2.1
  obtain ⟨e₂, u₂, l₂, z₂, a₁, a₂, iρ, hg, fe, hI, ho⟩ := H ρ uρ
  have hinf : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl C.le)) := fun φ => by
    have uA : AutomorphicTensorProduct.Unit {cf ρ hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uρ
    have uB : AutomorphicTensorProduct.Unit {cf T hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uT
    simpa [isobaricInfinitesimalCharacter] using hi k k' 2 s σ η C hp rfl hc _ _ uA uB hW φ
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  obtain ⟨R, Cx, -⟩ := t_all hinf ma mt bij pT (abs_re_complexParameter_lt_half RankinSelbergTheory.Main.ms hn T uT AT pT) iρ
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  have exy : MeromorphicEq (x / y) fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s :=
    (hx k' n b.rk T b.f _ _ _ _ _ _ _ _ x y hn b.2 uT ub iT iB hxy).trans (MeromorphicEq.of_eq fun s => gP_eq_prod_gC _ _ _ _ _ _ _ _ s)
  have hr : ∀ v s, analyticOrderAt (iLR (blockRealParameter (eB hrk lR v) (kB hrk lR v) (c₀.1 v)) (ρ.parR v)) s =
      analyticOrderAt (iLC (T.parC (pl (a v))) (b.f.parC (pl (a v)))) s := fun v s => by
    have e1 : blockRealParameter (eB hrk lR v) (kB hrk lR v) (c₀.1 v) = weilInductionComplexReal (Finset.univ.val.map (AB (pl (a v)))) :=
      blk_eq hrk lR zR v (AB (pl (a v))) (fun _ => rfl) fun _ => rfl
    rw [e1, ← pB, hP.2.2.2, t_real hP hn uρ uT hinf v (a v) (ma v) _ (pT _), (hP.2.1 _ _).2.2.1]
  have hcx : ∀ u s, iLC (prC (l₀ u) (c₀.2 u)) (ρ.parC u) s = ∏ q, iLC (T.parC (pl (t u q))) (b.f.parC (pl (t u q))) s := fun u s => by
    obtain ⟨A, pA, -, -⟩ := exists_complexParameter_enumeration ρ u iρ
    refine (invLComplex_split_eq_prod hP e₁ (fun q => TotallyRealFunctoriality.InductionCentralCharacter.sg (t u q) (W u q)) (fun q => embeddingSign_eq_one_or_neg_one _ _) (fun q => AB (W u q)) (ρ.parC u)
      (fun q => T.parC (W u q)) (fun q => complexParameter_eq_map_sign hP hn uρ uT hinf u (t u q) (mt u q) _ A (pT _) pA) s).trans ?_
    exact Finset.prod_congr rfl fun q _ => by rw [pB]
  have hg2 : MeromorphicEq (a₁ / a₂) fun s => (∏ _w : RP k, ∏ _h : Fin b.rk, ∏ _j : Fin n, I) *
      ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s := by
    refine hg.trans ((gammaFactor_blockDatum_mixed_signature hrk lR zR l₀ z₀ e₂ u₂ l₂ z₂).trans ?_)
    have s1 : ∀ s u, ∏ i, ∏ j, gC (l₀ u i + l₂ u j) (z₀ u i + z₂ u j) s =
        ∏ q : Fin 2, ∏ i, ∏ j, gC (TotallyRealFunctoriality.InductionCentralCharacter.sg (t u q) (W u q) * lB (W u q) i + l₂ u j) (zB (W u q) i + z₂ u j) s := fun s u => by
      refine (Equiv.prod_comp e₁ fun p : Fin 2 × Fin b.rk =>
        ∏ j, gC (TotallyRealFunctoriality.InductionCentralCharacter.sg (t u p.1) (W u p.1) * lB (W u p.1) p.2 + l₂ u j) (zB (W u p.1) p.2 + z₂ u j) s).trans ?_
      exact Fintype.prod_prod_type _
    have A : MeromorphicEq (fun s => ∏ w, ∏ h, ∏ j, gC (lR w h) (zR w h + u₂ w j) s)
        fun s => ∏ v, ∏ j, ∏ i, gC (lT (pl (a v)) j + lB (pl (a v)) i) (zT (pl (a v)) j + zB (pl (a v)) i) s :=
      MeromorphicEq.prod _ fun v _ => term_r _ _ _ _ _ (R v).1 (R v).2
    have B : MeromorphicEq (fun s => ∏ w, ∏ i, ∏ j, gC (l₀ w i + l₂ w j) (z₀ w i + z₂ w j) s)
        fun s => ∏ u, ∏ q, ∏ j, ∏ i, gC (lT (W u q) j + lB (W u q) i) (zT (W u q) j + zB (W u q) i) s := by
      refine (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun u _ => s1 s u).trans ?_
      exact MeromorphicEq.prod _ fun u _ => MeromorphicEq.prod _ fun q _ =>
        term_c (embeddingSign_eq_one_or_neg_one (t u q) (W u q)) _ _ _ _ _ _ (Cx u q).1.symm (Cx u q).2.symm
    refine ((MeromorphicEq.mul MeromorphicEq.rfl A).mul B).trans (MeromorphicEq.of_eq fun s => ?_)
    rw [split_prod bij fun w => ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s, mul_assoc]
  have hQ : (∏ᶠ v, cc v) ^ b.rk = ∏ _w : RP k, ∏ _h : Fin b.rk, ∏ _j : Fin n, I := by
    rw [prodc hx C hGB hinf iρ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    ring
  refine ⟨a₁, a₂, fe, hI, fun s _ _ => le_of_eq ((ho s).trans (analyticOrderAt_invArchLFactorOfParameters hP bij _ _ _ _ T b.f hr hcx s)), ?_⟩
  rw [hQ]
  exact eq_fin hg2 exy (TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hI.2.1 fun h => hI.2.2.2 0 (by simp) (congrFun h 0)) (TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hxy.2.1 hxy.2.2.2.1)
end CyclicBaseChange.C
end
end
