import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.FunctionalEquation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.RankOfTwist
import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.LocalFactorsIndependent
open NumberField Filter Complex
namespace ArtinSoluble.X.A12
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs
namespace RankinSelbergFinitePart
variable {F : Type} [Field F] [NumberField F] {ε : LocalCorrespondence.EpsilonFactorFunction} {f g : RamanujanSelberg.Form F} {η : Fam F} {χ : AutomorphicRepresentation.Fam F η.n}

theorem archLocalLFactorInv_ne {Γ : Subgroup (Quaternion ℝ)ˣ} {V : Type} [AddCommGroup V] [Module ℂ V] {a : Representation ℂ Γ V} {P} {s : ℂ}
    (h : ∀ l u, CompletedLFunctionResults.wt a l u ≠ ⊥ → 0 < s.re + u.re) : CompletedLFunctionResults.ArchLocalLFactorInv a P s ≠ 0 := by
  have gc {z : ℂ} (h : 0 < z.re) : Gammaℂ z ≠ 0 :=
    Gammaℝ_mul_Gammaℝ_add_one z ▸ mul_ne_zero (Gammaℝ_ne_zero_of_re_pos h) (Gammaℝ_ne_zero_of_re_pos (add_pos h one_pos))
  have key {W : Submodule ℂ V} {l u} {z : ℂ} (le : W ≤ CompletedLFunctionResults.wt a l u) (k : 0 < s.re + u.re → z ≠ 0) : z⁻¹ ^ Module.finrank ℂ W ≠ 0 := by
    obtain rfl | e := eq_or_ne W ⊥
    exacts [by simp, pow_ne_zero _ (inv_ne_zero (k (h l u (ne_bot_of_le_ne_bot e le))))]
  unfold CompletedLFunctionResults.ArchLocalLFactorInv CompletedLFunctionResults.overIrr
  split_ifs
  refine mul_ne_zero ?_ ?_
  all_goals repeat refine finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun _ => ?_
  · exact key inf_le_left fun h => Gammaℝ_ne_zero_of_re_pos (add_pos_of_pos_of_nonneg h (by simp))
  all_goals exact key le_rfl fun h => gc (add_pos_of_pos_of_nonneg h (by rw [div_ofNat_re, intCast_re]; positivity))

theorem contra_iff (hF : AutomorphicRepresentation.FormLink) {π π'} (hf : RepOf f π) (hg : RepOf g π') (t : ℝ) :
    CompletedLFunctionResults.Contra π π' t ↔ EqAtAlmostAllPlaces (cuspFormDatum g) fun v m => star (cuspFormDatum f v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I * m) := by
  refine ⟨RankinSelbergFunctionalEquation₃.contra_ae hF hf hg, fun h => ⟨sat f.φ, hf.2.2.mono fun v ⟨a, s, k⟩ => by rwa [WeakTransferDataEquality.sat_eq f s], ?_⟩⟩
  filter_upwards [hf.2.2, hg.2.2, h] with v ⟨a, ha, _⟩ ⟨b, hb, k⟩ h
  simp only [cuspFormDatum, WeakTransferDataEquality.sat_eq f ha, WeakTransferDataEquality.sat_eq g hb, CompletedLFunctionResults.contra, ← RankinSelbergFunctionalEquation₃.ps_inv f ha] at h ⊢
  convert k using 1
  refine WeakTransferDataEquality.eq_of_ps (by simpa [(WeakTransferDataEquality.q_pos v).ne'] using WeakTransferDataEquality.sat_zero f.cusp.ne ha) (WeakTransferDataEquality.sat_zero g.cusp.ne hb) fun m hm => ?_
  rw [h m hm]
  simp [ps, div_eq_inv_mul, mul_pow, Multiset.sum_map_mul_right, cpow_mul_nat]

theorem fin (nv : CompletedLFunctionResults.CompletedLDataExist) (x : IsSameParameterFamily η χ) (sm : ∀ τ l u, CompletedLFunctionResults.wt (χ.inf τ) l u ≠ ⊥ → -1 < u.re) {T} (h : CompletedLFunctionResults.Weak ε χ T) :
    ∃ E, IsFin η (fun s => CompletedLFunctionResults.pol (T.map fun t : ℝ => 1 + t * I) s) E ∧ FinOrd E ∧ ∀ s : ℂ, 1 ≤ s.re → E s ≠ 0 := by
  obtain ⟨A, hA⟩ : ∃ A : CompletedLFunctionResults.Aux F, ∀ w, A.t w = w.embedding :=
    ((nv F).1 1).elim fun A _ => ⟨{ A with t := (·.embedding), pl := InfinitePlace.mk_embedding }, fun _ => rfl⟩
  obtain ⟨χ', d⟩ := (nv F).2.1 _ χ
  obtain ⟨⟨r, -, E, _, dE, -, -, -, hE, -, -, ne⟩, f, N, df, gr, hf⟩ := h A χ' d
  refine ⟨f, ⟨df, fun Φ hΦ => ?_⟩, fun a b => (gr a b).imp fun _ h => ⟨_, h⟩, fun s hs e => ?_⟩
  · simpa only [CompletedLFunctionResults.InverseLocalLFactor₂, fun v => CriticalFormFunctionalEquation₂.inverse_LFactor_eq_of_iso_of_deg (x.1 v) (hΦ v) (A.frob v)] using hf
  have l0 {s : ℂ} (hs : 1 ≤ s.re) : CompletedLFunctionResults.InfiniteLFactorInv A χ s ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => archLocalLFactorInv_ne fun l u h => by linarith [sm _ l u h]
  have c : Continuous (CompletedLFunctionResults.InfiniteLFactorInv A χ) := (LEpsilonFactorComparison₂.diff_invLFactorInfinite η).continuous.congr fun s => Finset.prod_congr rfl fun w _ => by
    have a := x.2.1 w.embedding
    have b := x.2.2 w.embedding
    rw [InfinitePlace.mk_embedding] at a b
    rw [CompletedLFunctionResults.InverseLocalLFactor₂, hA]
    by_cases k : w.IsReal
    · simp [k, (LEpsilonFactorComparison₂.realFac (a k) s).1]
    · simp [k, (LEpsilonFactorComparison₂.complex_linv_eps_eq (b (InfinitePlace.not_isReal_iff_isComplex.1 k)) s).1]
  have : Set.EqOn (E * CompletedLFunctionResults.InfiniteLFactorInv A χ) (CompletedLFunctionResults.pol (T.map (fun t : ℝ => t * I) + r) * f) {s | 1 < s.re} := fun s hs => by
    obtain ⟨a, _, ha, -, ea, -⟩ := hE s hs
    obtain ⟨b, hb, eb⟩ := hf s hs
    have : a * CompletedLFunctionResults.InfiniteLFactorInv A χ s = b := (eq_mul_inv_iff_mul_eq₀ (l0 (le_of_lt hs))).1 (by
      simpa [CompletedLFunctionResults.InfiniteLFactorInv] using HasProd.unique ha (HasProd.sum (f := fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ A χ v s)⁻¹) hb (hasProd_fintype _)))
    rw [Pi.mul_apply, Pi.mul_apply, ea, eb, mul_assoc, this]
    simp [CompletedLFunctionResults.pol, CompletedLFunctionResults.edge, Multiset.bind_singleton]; ring
  exact mul_ne_zero (ne s (.inr hs)) (l0 hs) ((this.closure (dE.continuous.mul c) ((LEpsilonFactorComparison₂.diff_pol _).mul df).continuous
    (x := s) (by simpa)).trans (by simp [e]))
end RankinSelbergFinitePart

theorem rankinSelbergFiniteOfTwist_holds : ArtinGalois.BaseChangeLemmaOfInputs.RankinSelbergFiniteOfTwist := by
  rintro lent br - - sm o tw a ε r L F _ _ f g₀ η hf hg ⟨φ, ψ₀, ψ, hφ, hψ, d, t⟩
  obtain ⟨g, hg, -, e⟩ := (o F g₀ hg).1
  replace hψ := (tw a ε r L F g₀ g ψ₀ ψ hψ hg).1 d e
  have one {f φ} (h : OfForm (F := F) r f φ) : OfSum r ⟨1, fun _ => f, fun _ => 0⟩ φ :=
    ⟨fun _ => φ, fun _ => h, fun v => ⟨by simp, fun _ => 1, by simp, by simp [LocalCorrespondence.LF.nrm]⟩, by simp, by simp⟩
  have s := sm a ε r L F _ φ (BaseChangeGaloisConductor.isSum_single hf) (one hφ)
  have s' := sm a ε r L F _ ψ (BaseChangeGaloisConductor.isSum_single hg) (one hψ)
  have lt {χ} (x : IsSameParameterFamily η χ) (τ l u) (h : CompletedLFunctionResults.wt (χ.inf τ) l u ≠ ⊥) : -1 < u.re := by
    obtain w | w := (InfinitePlace.mk τ).isReal_or_isComplex
    · obtain ⟨c, m, e⟩ := RankinSelbergFunctionalEquation₃.exists_real_exponent_of_weight_ne_bot (x.2.1 τ w) h
      obtain ⟨a, ha, b, hb, e'⟩ := BaseChangeGaloisConductor.exists_snd_eq_add_of_mem_tenR (t.2.1 _ w ▸ m)
      linarith [abs_lt.1 ((s.2.1 _ w).1 a ha), abs_lt.1 ((s'.2.1 _ w).1 b hb)]
    obtain ⟨c, m, e⟩ := RankinSelbergFunctionalEquation₃.exists_complex_exponent_of_weight_ne_bot (x.2.2 τ w) h
    have : ∀ c ∈ η.co _ w, -1 < c.2.re := by
      simp only [t.2.2, tensorComplex, Multiset.mem_bind, Multiset.mem_map]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      linarith [abs_lt.1 ((s.2.2 _ w).1 a ha), abs_lt.1 ((s'.2.2 _ w).1 b hb), add_re a.2 b.2]
    rw [← e]; split_ifs at m
    · exact this c m
    · obtain ⟨c, k, rfl⟩ := Multiset.mem_map.1 m; exact this c k
  obtain ⟨h1, π, P, hπ, hP, x⟩ := hφ
  obtain ⟨h2, π', P', hπ', hP', x'⟩ := hψ
  obtain ⟨h3, χ, hχ, y⟩ := (br.1 F).2.2.2 _ _ η _ _ x x' t
  have key := fun T => RankinSelbergFinitePart.fin (ε := ε) (T := T) lent.xh.2.2.1 y (lt y)
  have co (t : ℝ) : CompletedLFunctionResults.Contra π π' t ↔ Tw f g₀ t := (RankinSelbergFinitePart.contra_iff lent.ck.1.2.1 hπ hπ' t).trans <|
    eventually_congr (Eventually.mono e fun v e => forall₂_congr fun m hm => by
      have q := WeakTransferDataEquality.q_pos v
      rw [e m hm, ← star_inj]
      simp [cpow_def_of_ne_zero (ofReal_ne_zero.2 q.ne'), ← exp_conj, ← ofReal_log q.le])
  cases φ; cases ψ; cases η
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  obtain ⟨n0, nT, -⟩ := (lent.xh.1 a ε r L F).1 _ _ π π' P P' χ hπ.1 hπ'.1 hπ.2.1 hπ'.2.1 hP hP' hχ
  simp only [← co]
  exact ⟨fun h => key _ (n0 h).1, fun t h => by simpa [CompletedLFunctionResults.pol, sub_sub] using key _ (nT t h).1⟩
end ArtinSoluble.X.A12
