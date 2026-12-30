import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RepeatedDiscreteSeries
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.RegularCase
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.UniqueMaximalSubmodule
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Statement
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.QuotientComposition
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.ComplexMaximalSubmodule
import Gln.Functoriality.Statements.RealGroups.StandardModules.HermitianDual
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.ModelComparison
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.Isotypic
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.RepeatedDiscreteSeries
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LeadingTermNonvanishing
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ}
  {P : Submodule ℂ (G 𝕜 n → ℂ)} {S : Subgroup (G 𝕜 n)}
theorem trK {k0 : G 𝕜 n} (hk : k0 ∈ MaximalCompactGL 𝕜 n) (a f : G 𝕜 n → ℂ) :
    LocalHarmonicAnalysis.Lr.pr (rt k0 a) f = fun g => LocalHarmonicAnalysis.Lr.pr a f (k0⁻¹ * g) := funext fun g => by
  have := integral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k => conj (a k) * f (k * (k0⁻¹ * g))) ⟨k0, hk⟩
  simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] at this
  exact this
theorem noZ (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : GK 𝕜) (hP : Psi 𝕜) (hI : LocalHarmonicAnalysis.Lr.Inv 𝕜) (hB : Big 𝕜) (A : Adm χ ν P S) {f₀}
    (h0 : f₀ ∈ P) (h1 : f₀ ≠ 0) (b : Brk ν j) : ∃ k0 ∈ MaximalCompactGL 𝕜 n, ∃ f ∈ P, ¬ Tendsto (fun t : ℝ =>
      t ^ (dk 𝕜 * (sj j ν - sj j fun a : Fin n => (rhoB n a).re)) * ‖LocalHarmonicAnalysis.Lr.pr (rt k0 f₀) f (at' 𝕜 n j t)⁻¹‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, f₀ k ≠ 0 := by
    by_contra! z
    refine h1 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A h0 b k hb, z k hk, mul_zero]; rfl
  have g0 := (A.gk _ h0).2.2.1 k0 hk
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := hB n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A g0
  obtain ⟨f, hf, nz⟩ := exists_intertwining_integral_ne_zero hE hM hG hP μ A b g0 x (by simpa [rt] using h2)
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b g0 x hf
  have L := LocalHarmonicAnalysis.Lr.L.lim hE hM hG μ A.anti b (fc A hf) x.c db
  have F := fun t (ht : 0 < t) => LocalHarmonicAnalysis.Lr.L.form hc (fc A hf) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hf) x.e) ht fun y => x.e _ y (at_tri ht)
  refine ⟨k0, hk, f, hf, fun T => ?_⟩
  refine (mul_pos c0 (norm_pos_iff.2 nz)).ne' (tendsto_nhds_unique_of_eventuallyEq ((L 1).2.norm.const_mul c) T ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have e := F t ht 1
  rw [mul_one (at' 𝕜 n j t)] at e
  rw [coefficient_inv_eq_integral_compact hI A x hf, e, norm_mul, norm_mul, nrm A b ht, Complex.norm_real, Real.norm_of_nonneg c0.le]
  have : t ^ (dk 𝕜 * (sj j ν - sj j fun a : Fin n => (rhoB n a).re)) *
      t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν)) = 1 := by
    rw [← Real.rpow_add ht, ← mul_add]; simp
  linear_combination (-(c * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖)) * this
theorem two_eq {f g : Fin n → ℝ} (af : Antitone f) (ag : Antitone g) {x y : ℝ} (hf : ∀ a, f a = x ∨ f a = y)
    (hg : ∀ a, g a = x ∨ g a = y) (hs : ∑ a, f a = ∑ a, g a) : f = g := by
  have : (∀ a, f a ≤ g a) ∨ ∀ a, g a ≤ f a := by
    by_contra! h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h
    rcases le_total a b with l | l
    · have h1 : f b ≤ f a := af l
      have h2 : g b ≤ g a := ag l
      rcases hf a with e1 | e1 <;> rcases hf b with e2 | e2 <;> rcases hg a with e3 | e3 <;> rcases hg b with e4 | e4 <;> linarith
    · have h1 : f a ≤ f b := af l
      have h2 : g a ≤ g b := ag l
      rcases hf a with e1 | e1 <;> rcases hf b with e2 | e2 <;> rcases hg a with e3 | e3 <;> rcases hg b with e4 | e4 <;> linarith
  rcases this with h | h
  · exact funext fun a => (Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 hs a (mem_univ a)
  · exact funext fun a => ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 hs.symm a (mem_univ a)).symm
end InducedModule.LeadingTermNonvanishing
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LeadingTermNonvanishing
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D InducedModule.IsRegularModulo
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.Flat (AA kap three isInr EU_pair_eq_add_sub_half standardModule_eq_discreteSubmodule good)
variable {n : ℕ}
theorem step' (ms : PrincipalSeriesMultipliers) {e : Fin (n + 1) → ℕ} {u : Fin (n + 1) → ℂ} {D : Set (Adj (n + 1))} {κ}
    (g : Good e u D κ) (k0 : ∀ q ∈ D, 0 < κ q) (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q)
    (r : IsCasimirProductImage e u D κ (PD (eDn e) (lowerLastExponent u) D (kUp κ))) (U : IsSumIrreducibleGK (PD (eDn e) (lowerLastExponent u) D (kUp κ))) :
    IsSumIrreducibleGK (PD e u D κ) := by
  intro N₁ h₁ N₂ h₂ G₁ G₂ hs
  obtain ⟨-, m2, m3, m4⟩ := ms n e u D κ g k0 dj
  have le : PD e u D κ ≤ PrincipalSeriesSubmodule₂ (ch e u) := fun f h => h.1
  obtain ⟨M₁, l₁, Q₁, i₁⟩ := m4 N₁ (h₁.trans le) G₁
  obtain ⟨M₂, l₂, Q₂, i₂⟩ := m4 N₂ (h₂.trans le) G₂
  have s₁ : M₁ ≤ PD (eDn e) (lowerLastExponent u) D (kUp κ) := fun g hg =>
    (m2 g (l₁ hg)).2 fun j => h₁ ((i₁ g (l₁ hg)).1 hg j)
  have s₂ : M₂ ≤ PD (eDn e) (lowerLastExponent u) D (kUp κ) := fun g hg =>
    (m2 g (l₂ hg)).2 fun j => h₂ ((i₂ g (l₂ hg)).1 hg j)
  have S : M₁ ⊔ M₂ = PD (eDn e) (lowerLastExponent u) D (kUp κ) := by
    refine le_antisymm (sup_le s₁ s₂) fun g hg => ?_
    obtain ⟨g₁, p₁, g₂, p₂, rfl, q⟩ := r.2.2.1 N₁ h₁ N₂ h₂ G₁ G₂ hs g hg
    exact Submodule.add_mem_sup ((i₁ _ p₁).2 fun j => (q j).1) ((i₂ _ p₂).2 fun j => (q j).2)
  rcases U M₁ s₁ M₂ s₂ Q₁ Q₂ S with E | E
  · left
    refine le_antisymm h₁ fun f hf => ?_
    obtain ⟨g, hg, rfl⟩ := m3 f hf
    exact Submodule.sum_mem _ fun j _ => (i₁ (g j) (hg j).1).1 (E ▸ hg j) j
  · right
    refine le_antisymm h₂ fun f hf => ?_
    obtain ⟨g, hg, rfl⟩ := m3 f hf
    exact Submodule.sum_mem _ fun j _ => (i₂ (g j) (hg j).1).1 (E ▸ hg j) j
theorem map_update_eq_of_apply_eq {X : Type} {r : ℕ} (a : Fin r → X) {t l : Fin r} (h : a t = a l) (d : X) :
    Finset.univ.val.map (Function.update a t d) = Finset.univ.val.map (Function.update a l d) := by
  have : Function.update a t d = Function.update a l d ∘ Equiv.swap t l := funext fun x => by
    by_cases e : x = t
    · subst e; simp
    · by_cases e' : x = l
      · subst e'; simp [Function.update_of_ne e, Function.update_of_ne (Ne.symm e), h]
      · simp [Equiv.swap_apply_of_ne_of_ne e e', Function.update_of_ne e, Function.update_of_ne e']
  rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]
variable {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin β.r → ℕ}
theorem card_blocks_update (h : Card β a) (t) : Card β (Function.update a t (dn (a t))) := fun i => by
  by_cases e : i = t
  · subst e; rw [Function.update_self, dn_dim]; exact h _
  · rw [Function.update_of_ne e]; exact h _
theorem mem_pair (h : Card β a) {q : Adj n} (x : q ∈ AA β) {y : Fin n} (e : β.blk y = β.blk q.a) : y = q.a ∨ y = q.b := by
  have x' : β.blk q.a = β.blk q.b := x
  have hq := q.h
  by_contra! c
  have c1 : y.val ≠ q.a.val := fun z => c.1 (Fin.ext z)
  have c2 : y.val ≠ q.b.val := fun z => c.2 (Fin.ext z)
  rcases lt_or_gt_of_ne c1 with l | l
  · exact three h (x := y) (y := q.a) (z := q.b) e (e.trans x') l (by omega)
  · exact three h (x := q.a) (y := q.b) (z := y) x' e.symm (by omega) (by omega)
open scoped Classical in
theorem S1_eq (h : Card β a) {q : Adj n} (x : q ∈ AA β) :
    realStandardModule β (Function.update a (β.blk q.a) (dn (a (β.blk q.a)))) (Function.update ε (β.blk q.a) (ε (β.blk q.a) + 1)) =
    PD (Function.update (fun i => (InducingCharacterData β a ε i).1) q.b ((InducingCharacterData β a ε q.b).1 + 1))
      (Function.update (fun i => (InducingCharacterData β a ε i).2) q.b ((InducingCharacterData β a ε q.b).2 - 1)) (AA β)
      (Function.update (kap β a) q (kap β a q + 1)) := by
  have h1 := card_blocks_update h (β.blk q.a)
  rw [standardModule_eq_discreteSubmodule h1]
  obtain ⟨c, w, ha, k, e1, e2⟩ := EU_pair_eq_add_sub_half h ε x
  obtain ⟨c', w', ha', k', e1', e2'⟩ := EU_pair_eq_add_sub_half h1 (Function.update ε (β.blk q.a) (ε (β.blk q.a) + 1)) x
  rw [Function.update_self, ha] at ha'
  simp only [dn, Prod.mk.injEq, Sum.inr.injEq] at ha'
  obtain ⟨rfl, rfl⟩ := ha'
  rw [Function.update_self] at e1' e2'
  have ne : ∀ y, β.blk y ≠ β.blk q.a → InducingCharacterData β (Function.update a (β.blk q.a) (dn (a (β.blk q.a))))
      (Function.update ε (β.blk q.a) (ε (β.blk q.a) + 1)) y = InducingCharacterData β a ε y ∧ y ≠ q.b := fun y hy =>
    ⟨by simp only [InducingCharacterData, Function.update_of_ne hy], fun z => hy (by rw [z]; exact Eq.symm x)⟩
  refine PD_congr_of_mod_two_eq_of_eqOn (fun y => ?_) (fun y => ?_) (fun p hp => ?_)
  · by_cases e : β.blk y = β.blk q.a
    · rcases mem_pair h x e with rfl | rfl
      · rw [Function.update_of_ne q.ne, e1, e1']; simp only [PNat.add_coe, PNat.one_coe]; omega
      · rw [Function.update_self, e2, e2']
    · rw [Function.update_of_ne (ne y e).2, (ne y e).1]
  · by_cases e : β.blk y = β.blk q.a
    · rcases mem_pair h x e with rfl | rfl
      · rw [Function.update_of_ne q.ne, e1, e1']; simp only [PNat.add_coe, PNat.one_coe]; push_cast; ring
      · rw [Function.update_self, e2, e2']; simp only [PNat.add_coe, PNat.one_coe]; push_cast; ring
    · rw [Function.update_of_ne (ne y e).2, (ne y e).1]
  · by_cases e : p = q
    · subst e; rw [Function.update_self, k, k']; simp
    · have d := InducedModule.Flat.dj h p hp q x e
      have : β.blk p.a ≠ β.blk q.a := fun z => (mem_pair h x z).elim d.1 d.2.1
      rw [Function.update_of_ne e]
      simp only [kap, Function.update_of_ne this]
theorem ex_pair (h : Card β a) {y : Fin n} {c w} (ha : a (β.blk y) = (.inr c, w)) (hb : ¬ ∃ z, y < z ∧ β.blk z = β.blk y) :
    ∃ q ∈ AA β, q.b = y := by
  classical
  have cd : Fintype.card (β.B (β.blk y)) = 2 := by rw [h, ha]; rfl
  obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (α := β.B (β.blk y)) (by omega) ⟨y, rfl⟩
  have z2 : β.blk z.1 = β.blk y := z.2
  have l : z.1 < y := by
    rcases lt_trichotomy z.1 y with l | l | l
    · exact l
    · exact absurd (Subtype.ext l) hz
    · exact absurd ⟨z.1, l, z2⟩ hb
  rw [Fin.lt_def] at l
  have := y.isLt
  refine ⟨⟨⟨y.val - 1, by omega⟩, y, by simp; omega⟩, ?_, rfl⟩
  show β.blk ⟨y.val - 1, _⟩ = β.blk y
  refine le_antisymm (β.mono (by rw [Fin.le_def]; simp)) (z2 ▸ β.mono (by rw [Fin.le_def]; simp; omega))
end InducedModule.LeadingTermNonvanishing
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LeadingTermNonvanishing
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D InducedModule.IsRegularModulo
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.Flat (AA kap three isInr EU_pair_eq_add_sub_half standardModule_eq_discreteSubmodule good)
open Filter Topology
open LocalHarmonicAnalysis.Lr.L (sj at')
open LocalHarmonicAnalysis.Lr (Brk pr)
variable {n : ℕ}
theorem isGK_bot₃ : IsGK (⊥ : Submodule ℂ (GLFunction n ℝ)) := by first | exact InducedModule.StableSubspacesSchur.isGK_bot | exact XL.isGK_bot
theorem std_le {β : SymplecticTransfer.Blocks n} {a ε} (h : Card β a) :
    realStandardModule β a ε ≤ PrincipalSeriesSubmodule₂ (ch (fun i => (InducingCharacterData β a ε i).1) fun i => (InducingCharacterData β a ε i).2) := by
  rw [standardModule_eq_discreteSubmodule h]; exact fun f h => h.1
theorem keyI {β : SymplecticTransfer.Blocks n} {a ε a₁ ε₁} (c0 : Card β a) (x : ℝ) (v0 : ∀ t, (a t).2 = x ∨ (a t).2 = x - 1 / 2)
    (an : Antitone fun i => (a i).2) {j : ℕ} (b : Brk (fun y => (a (β.blk y)).2) j)
    (lz : ∀ N < realStandardModule β a ε, IsGK N → ∀ f ∈ N, ∀ f₀ ∈ realStandardModule β a ε,
      Tendsto (fun t : ℝ => t ^ (sj j (fun y => (a (β.blk y)).2) - sj j fun y : Fin n => (rhoB n y).re) *
        ‖pr f₀ f (at' ℝ n j t)⁻¹‖) (𝓝[>] 0) (𝓝 0))
    (c1 : Card β a₁) (mu : Finset.univ.val.map a₁ = Finset.univ.val.map a) {I : Submodule ℂ (GLFunction n ℝ)}
    (le : I ≤ realStandardModule β a ε) (gI : IsGK I) (r : HasNonzeroMapToQuotient ⊥ I (realStandardModule β a₁ ε₁)) : I = realStandardModule β a ε := by
  by_contra ne
  have mem : ∀ {r : ℕ} (a' : Fin r → SymmetricPowerDeduction.RI × ℝ), Finset.univ.val.map a' = Finset.univ.val.map a → ∀ t,
      (a' t).2 = x ∨ (a' t).2 = x - 1 / 2 := fun a' e t => by
    have : a' t ∈ Finset.univ.val.map a := e ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ t)
    obtain ⟨s, -, hs⟩ := Multiset.mem_map.1 this
    rw [← hs]; exact v0 s
  have I0 : ⊥ < I := by
    obtain ⟨T, ⟨f, hf, h1⟩, h2⟩ := r
    exact bot_lt_iff_ne_bot.2 fun e => h1 (e ▸ (h2 f hf).1)
  obtain ⟨N, hN, gN, hr⟩ := quotientMapComposition_holds ℝ n _ (.id _) ⊥ I _ InducedModule.LanglandsDataUniqueness.gkR
    (fun φ hφ => ⟨(isGK_bot₃ φ hφ).2.2.1, (isGK_bot₃ φ hφ).2.2.2⟩) r
  obtain ⟨β', a', ε', c', an', mu', r'⟩ := t4R n β a₁ ε₁ (x - 1 / 4) c1 (fun i => by
    rcases mem a₁ mu i with e | e <;> rw [e, abs_lt] <;> constructor <;> linarith) N hN gN
  have mu2 : Finset.univ.val.map a' = Finset.univ.val.map a := mu'.symm.trans mu
  have eν : (fun y => (a' (β'.blk y)).2) = fun y => (a (β.blk y)).2 :=
    two_eq (an'.comp_monotone β'.mono) (an.comp_monotone β.mono) (fun y => mem a' mu2 _) (fun y => v0 _)
      (by rw [InducedModule.StripReordering.sum_blk c', InducedModule.StripReordering.sum_blk c0, mu2])
  obtain ⟨f₀, h0, f₀', h0', n0, l⟩ := matrixCoefficientLinkage_holds ℝ n _ _ (fun y => ⟨LocalHarmonicAnalysis.Lr.P.qcR _ _, LocalHarmonicAnalysis.Lr.P.qcR _ _⟩) I (le.trans (std_le c0)) _
    (std_le (ε := ε') c') gI InducedModule.LanglandsDataUniqueness.gkR ⊥ I0 isGK_bot₃ (hr _ r')
  obtain ⟨S', A⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n β' a' ε' c' an'
  obtain ⟨k0, hk, f', hf', nz⟩ := noZ (j := j) LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.mon LocalHarmonicAnalysis.Lr.gk LocalHarmonicAnalysis.Lr.psi LocalHarmonicAnalysis.Lr.inv LocalHarmonicAnalysis.Lr.big A h0' n0 (eν ▸ b)
  obtain ⟨f, hf, e⟩ := l f' hf'
  apply nz
  have d : (LocalHarmonicAnalysis.Lr.dk ℝ : ℝ) = 1 := by simp [LocalHarmonicAnalysis.Lr.dk]
  rw [trK hk, e, ← trK hk, eν, d]
  simp only [one_mul]
  exact lz I (lt_of_le_of_ne le ne) gI f hf _ (le ((gI _ h0).2.2.1 k0 hk))
theorem lz' (hZ : SubmoduleCoefficientsNoLeadingTerm) {n j l : ℕ} (e : n = j + l) (γ₁ : SymplecticTransfer.Blocks j) (a₁ ε₁) (γ₂ : SymplecticTransfer.Blocks l) (a₂ ε₂)
    (β : SymplecticTransfer.Blocks n) (a ε) (c1 : Card γ₁ a₁) (c2 : Card γ₂ a₂) (c : Card β a) (an : Antitone fun i => (a i).2)
    (ls : (List.ofFn fun t => (a t, ε t)) = (List.ofFn fun t => (a₁ t, ε₁ t)) ++ (List.ofFn fun t => (a₂ t, ε₂ t)))
    (lt : ∀ s t, (a₂ t).2 < (a₁ s).2) (j0 : 0 < j) (l0 : 0 < l) (U : Simp (realStandardModule γ₁ a₁ ε₁))
    (S : Simp (realStandardModule γ₂ a₂ ε₂)) : ∀ N < realStandardModule β a ε, IsGK N → ∀ f ∈ N, ∀ f₀ ∈ realStandardModule β a ε,
      Tendsto (fun t : ℝ => t ^ (sj j (fun y => (a (β.blk y)).2) - sj j fun y : Fin n => (rhoB n y).re) *
        ‖pr f₀ f (at' ℝ n j t)⁻¹‖) (𝓝[>] 0) (𝓝 0) := by
  subst e
  exact hZ j l γ₁ a₁ ε₁ γ₂ a₂ ε₂ β a ε c1 c2 c an ls lt j0 l0 U S
variable {m r : ℕ} {f : Fin (m + 1) → Fin (r + 1)} {hf : Monotone f} {sf : Function.Surjective f}
  {j : ℕ} {a : Fin (r + 1) → SymmetricPowerDeduction.RI × ℝ} {ε : Fin (r + 1) → ℕ}
theorem eq_standardModule_induction_step (hZ : SubmoduleCoefficientsNoLeadingTerm) (dI : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → β.r = 1 → Simp (realStandardModule β a ε))
    (hj : j ≤ m) (H : ∀ x : Fin (m + 1), x.val < j ↔ f x ≠ Fin.last r) (h : Card (BB f hf sf) a)
    {x : ℝ} (hx : ∀ t, (a t).2 = x) {c} (hc : (a (Fin.last r)).1 = .inr c) (r0 : 0 < r)
    (U : Simp (realStandardModule (tau f hf sf hj H) (fun t => a t.castSucc) (fun t => ε t.castSucc)))
    {a₁ ε₁} (c1 : Card (BB f hf sf) a₁) (mu : Finset.univ.val.map a₁ = Finset.univ.val.map (a0 (BB f hf sf) a))
    {I : Submodule ℂ (GLFunction (m + 1) ℝ)} (le : I ≤ realStandardModule (BB f hf sf) (a0 (BB f hf sf) a) (e0 (BB f hf sf) ε)) (gI : IsGK I)
    (rq : HasNonzeroMapToQuotient ⊥ I (realStandardModule (BB f hf sf) a₁ ε₁)) :
    I = realStandardModule (BB f hf sf) (a0 (BB f hf sf) a) (e0 (BB f hf sf) ε) := by
  have hl : lb (BB f hf sf) = Fin.last r := f_last f hf sf
  have l0 : 0 < m + 1 - j := by omega
  have j0 : 0 < j := by
    obtain ⟨x, hx⟩ := sf (⟨0, by omega⟩ : Fin (r + 1))
    have := (H x).2 (by
      rw [hx]; intro e
      have := congrArg Fin.val e
      simp at this; omega)
    omega
  have c0 := card_a0 h
  have ea : ∀ {t : Fin (r + 1)}, t ≠ Fin.last r → a0 (BB f hf sf) a t = a t := fun ht =>
    a0_ne (BB f hf sf) a (hl ▸ ht)
  have ee : ∀ {t : Fin (r + 1)}, t ≠ Fin.last r → e0 (BB f hf sf) ε t = ε t := fun ht =>
    e0_ne (BB f hf sf) ε (hl ▸ ht)
  have al : a0 (BB f hf sf) a (Fin.last r) = dn (a (Fin.last r)) := by
    have := a0_lb (BB f hf sf) a
    rw [hl] at this
    exact this
  have al2 : (a0 (BB f hf sf) a (Fin.last r)).2 = x - 1 / 2 := by
    have : a (Fin.last r) = (.inr c, x) := Prod.ext hc (hx _)
    rw [al, this]; rfl
  have ea2 : ∀ {t : Fin (r + 1)}, t ≠ Fin.last r → (a0 (BB f hf sf) a t).2 = x := fun ht => by rw [ea ht, hx]
  have cs : ∀ t : Fin r, t.castSucc ≠ Fin.last r := fun t => (Fin.castSucc_lt_last t).ne
  have c2 : Card (gL _ l0) fun _ => a0 (BB f hf sf) a (Fin.last r) := fun i => by
    refine (gL_card _ l0 i).trans ?_
    show _ = (a0 (BB f hf sf) a (Fin.last r)).1.dim
    rw [al, dn_dim, ← h (Fin.last r), card_last hj H]
  have an0 : Antitone fun i => (a0 (BB f hf sf) a i).2 := by
    intro i i' l
    show (a0 (BB f hf sf) a _).2 ≤ (a0 (BB f hf sf) a _).2
    by_cases hi' : i' = Fin.last r
    · subst hi'
      by_cases hi : i = Fin.last r
      · subst hi; exact le_rfl
      · rw [ea2 hi, al2]; linarith
    · have hi : i ≠ Fin.last r := fun e => hi' (le_antisymm (Fin.le_last _) (e ▸ l))
      rw [ea2 hi, ea2 hi']
  have E : (fun t : Fin r => (a0 (BB f hf sf) a t.castSucc, e0 (BB f hf sf) ε t.castSucc)) =
      fun t => (a t.castSucc, ε t.castSucc) := funext fun t => by rw [ea (cs t), ee (cs t)]
  refine keyI (j := j) c0 x (fun t => ?_) an0 ⟨by omega, fun y z h1 h2 => ?_⟩ ?_ c1 mu le gI rq
  · by_cases ht : t = Fin.last r
    · right; rw [ht]; exact al2
    · left; exact ea2 ht
  · have e : f z = Fin.last r := by
      by_contra e
      have := (H z).2 e
      omega
    show (a0 (BB f hf sf) a (f z)).2 < (a0 (BB f hf sf) a (f y)).2
    rw [e, al2, ea2 ((H y).1 h1)]; linarith
  refine lz' hZ (show m + 1 = j + (m + 1 - j) by omega) (tau f hf sf hj H) (fun t => a t.castSucc)
    (fun t => ε t.castSucc) (gL _ l0) (fun _ => a0 (BB f hf sf) a (Fin.last r))
    (fun _ => e0 (BB f hf sf) ε (Fin.last r)) _ _ _ (card_tau h) c2 c0 an0
    ((ofFn_eq_castSucc_append_last _).trans (by rw [E])) (fun s t => ?_) j0 l0 U (dI _ _ _ _ c2 rfl)
  show (a0 (BB f hf sf) a (Fin.last r)).2 < (a s.castSucc).2
  rw [al2, hx]; linarith
end InducedModule.LeadingTermNonvanishing
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LeadingTermNonvanishing
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D InducedModule.IsRegularModulo
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.Flat (AA kap three isInr EU_pair_eq_add_sub_half standardModule_eq_discreteSubmodule good)
variable {m : ℕ} {β : SymplecticTransfer.Blocks (m + 1)} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin β.r → ℕ}
theorem low (h : Card β a) {x : ℝ} (hx : ∀ t, (a t).2 = x) {c} (hc : (a (lb β)).1 = .inr c) {y : Fin (m + 1)}
    (e : (InducingCharacterData β a ε y).2 = (InducingCharacterData β a ε (Fin.last m)).2) :
    a (β.blk y) = a (lb β) ∧ ∃ q ∈ AA β, q.b = y := by
  have hl : a (β.blk (Fin.last m)) = (.inr c, x) := Prod.ext hc (hx _)
  have cp : (0 : ℝ) < (c.1 : ℕ) := by exact_mod_cast c.1.pos
  rw [EU_eq_of_inr_of_not_exists_lt hl no_after] at e
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  have hy := hx (β.blk y)
  rcases ha : a (β.blk y) with ⟨d | d, w⟩
  · rw [ha] at hy
    rw [EU_eq_of_inl ha] at er
    simp at er hy
    linarith
  · rw [ha] at hy
    have dp : (0 : ℝ) < (d.1 : ℕ) := by exact_mod_cast d.1.pos
    by_cases hb : ∃ z, y < z ∧ β.blk z = β.blk y
    · rw [EU_eq_of_inr_of_exists_lt ha hb] at er
      simp at er hy
      linarith
    · refine ⟨?_, ex_pair h ha hb⟩
      rw [EU_eq_of_inr_of_not_exists_lt ha hb] at er ei
      simp at er ei hy
      have e1 : ((d.1 : ℕ) : ℝ) = (c.1 : ℕ) := by first | linarith | exact_mod_cast er | (subst hy; simpa using er)
      have e2 : d = c := Prod.ext (PNat.eq (by exact_mod_cast e1)) ei
      show _ = a (β.blk (Fin.last m))
      rw [hl, e2, hy]
theorem tmp (rc : RepeatedDiscreteSeriesImage) (ms : PrincipalSeriesMultipliers) (um : UmO) (dI : OneBlockAndEqualRealPartSimple) (hL : LanglandsLemmaTwoBlocks) (hZ : SubmoduleCoefficientsNoLeadingTerm) (sd : SimpleOfHermitianDualSimple) (r : ℕ) :
    ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n), β.r = r → ∀ a ε, Card β a → (∀ s t, (a s).2 = (a t).2) →
      (∀ s t, s ≤ t → (a s).1.isRight → (a t).1.isRight) → HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  induction r with
  | zero =>
    intro n β e a ε h an P
    exact chars um dI.2 h 0 fun t => by have := t.isLt; omega
  | succ r ih =>
    rintro n ⟨r', f, hf, sf⟩ e a ε h an P
    have e' : r' = r + 1 := e
    subst e'
    cases n with
    | zero => obtain ⟨x, -⟩ := sf 0; exact x.elim0
    | succ m =>
      rcases hc : (a (Fin.last r)).1 with c | c
      · refine chars um dI.2 h (a (Fin.last r)).2 fun t => ⟨?_, an _ _⟩
        have := P t (Fin.last r) (Fin.le_last t)
        rw [hc] at this
        rcases ht : (a t).1 with d | d
        · rfl
        · rw [ht] at this; simp at this
      · by_cases r0 : r = 0
        · subst r0
          exact (um' um h).1 (dI.1 _ _ _ _ h rfl)
        · obtain ⟨j, hj, H⟩ := ex_cut f hf sf
          have U := ih j (tau f hf sf hj H) rfl (fun t => a t.castSucc) (fun t => ε t.castSucc) (card_tau h)
            (fun _ _ => an _ _) (fun s t l => P _ _ (Fin.castSucc_le_castSucc_iff.2 l))
          have S := (sd _ _ _ _ (card_tau (hj := hj) (H := H) h)).2 (fun _ _ => an _ _) U
          have U0 := lq_step hL dI.1 hj H h (fun _ _ _ => (an _ _).le) (Nat.pos_of_ne_zero r0) U
          have ne0 : realStandardModule (BB f hf sf) (a0 (BB f hf sf) a) (e0 (BB f hf sf) ε) ≠ ⊥ := fun e => by
            obtain ⟨R, hR, -⟩ := U0
            rw [e] at hR
            exact not_lt_bot hR
          have hl : lb (BB f hf sf) = Fin.last r := f_last f hf sf
          have hx : ∀ t, (a t).2 = (a (Fin.last r)).2 := fun t => an _ _
          have hc' : (a (lb (BB f hf sf))).1 = .inr c := by rw [hl]; exact hc
          obtain ⟨I, rI⟩ := rc m _ _ _ _ (good (β := BB f hf sf) h ε) (k0 h) (InducedModule.Flat.dj h)
            fun y e => (low (β := BB f hf sf) h hx hc' e).2
          have eI : I = realStandardModule (BB f hf sf) (a0 (BB f hf sf) a) (e0 (BB f hf sf) ε) := by
            obtain ⟨le, gI, -, q, hq, eq, rq⟩ := rI
            rw [← S0_eq h] at le
            rw [← S1_eq h hq] at rq
            have e1 : a (f q.a) = a (lb (BB f hf sf)) := by
              have hq' : f q.a = f q.b := hq
              rw [hq']; exact (low (β := BB f hf sf) h hx hc' eq).1
            refine eq_standardModule_induction_step hZ dI.1 hj H h hx hc (Nat.pos_of_ne_zero r0) S (card_blocks_update h _) ?_ le gI rq
            show Finset.univ.val.map (Function.update a (f q.a) (dn (a (f q.a)))) = _
            rw [map_update_eq_of_apply_eq a e1, e1]; rfl
          refine (um' um h).2.2 (InducedModule.LanglandsDataUniqueness.isFinitelyGeneratedGK_stdR InducedModule.flat InducedModule.principalSeriesFinitelyGenerated_holds h) (up_ne ms h ne0) ?_
          have UP := (um' um (card_a0 h)).2.1 U0
          rw [eI, S0_eq h] at rI
          rw [S0_eq h] at UP
          rw [standardModule_eq_discreteSubmodule h]
          exact step' ms (good h ε) (k0 h) (InducedModule.Flat.dj h) rI UP
end InducedModule.LeadingTermNonvanishing
theorem InducedModule.repeatedDiscreteSeriesImplication_holds : InducedModule.RepeatedDiscreteSeriesImplication := fun rc ms um dI hL hZ sd n β a ε h an P _ =>
  InducedModule.LeadingTermNonvanishing.tmp rc ms um dI hL hZ sd _ n β rfl a ε h an P
end
end
section
namespace InducedModule
def BrS : Prop := LanglandsQuotient.StdComplex ∧ (StandardModulePermutationOnto → (UniqueIrreducibleQuotients NoRep → LanglandsQuotient.StdReal LanglandsQuotient.MultFree) ∧
  (UniqueIrreducibleQuotients (fun _ => True) → LanglandsQuotient.StdReal fun _ => True))
end InducedModule
end
section
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleComparison
open AutomorphicRepresentationsGL
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem mem_maximalCompact_iff₄ {k : GL (Fin n) 𝕜} : k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜 ↔ k ∈ UnitaryMaximalCompact 𝕜 (Fin n) :=
  (Matrix.mem_unitaryGroup_iff').trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm
theorem isGK_of_isGKSubmodule {P N : Submodule ℂ (GLFunction n 𝕜)} (hP : IsGK P) (hN : N ≤ P) (h : LanglandsQuotient.IsGKSubmodule N) : IsGK N :=
  fun f hf => ⟨(hP f (hN hf)).1, (hP f (hN hf)).2.1, fun k hk => (h f hf).1 k (mem_maximalCompact_iff₄.2 hk), fun X => (h f hf).2 X⟩
theorem stable_of {N : Submodule ℂ (GLFunction n 𝕜)} (h : IsGK N) : LanglandsQuotient.IsGKSubmodule N :=
  fun f hf => ⟨fun k hk => (h f hf).2.2.1 k (mem_maximalCompact_iff₄.1 hk), fun X => (h f hf).2.2.2 X⟩
theorem oneQuot_of_uniqueMaximal {P : Submodule ℂ (GLFunction n 𝕜)} (hP : IsGK P) (h : HasUniqueMaximalSubmodule P) : LanglandsQuotient.OneQuot (P : Set (GLFunction n 𝕜)) := by
  obtain ⟨R, hR, gR, m⟩ := h
  refine ⟨R, SetLike.coe_ssubset_coe.2 hR, stable_of gR, fun N hN sN => m N (SetLike.coe_ssubset_coe.1 hN) (isGK_of_isGKSubmodule hP ?_ sN)⟩
  exact SetLike.coe_subset_coe.1 hN.1
theorem isQ {P' P : Submodule ℂ (GLFunction n 𝕜)} (h : Onto P' P) : LanglandsQuotient.IsQuot (P' : Set (GLFunction n 𝕜)) P := by
  obtain ⟨A, a, s⟩ := h
  refine ⟨A, ?_, fun f hf => ⟨fun k hk => (a f hf).2.1 k (mem_maximalCompact_iff₄.1 hk), fun X => ?_⟩⟩
  · ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (a g hg).1
    · intro hf
      obtain ⟨g, hg, e⟩ := s f hf
      exact ⟨g, hg, e⟩
  · funext g
    exact ((a f hf).2.2 X g).deriv.symm
end InducedModule.StandardModuleComparison
end
end
section
open Matrix Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleComparison
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E QuotientMapComposite LocalUniqueMaximal
open RankinSelbergTheory.UnitaryExponents (ComplexPrincipalSeries)
variable {n : ℕ}
theorem surjects_principalSeries_swap {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (a : Fin n → ℤ × ℂ) (i j : Fin n) (ij : i.val + 1 = j.val)
    (e : (a i).2.re = (a j).2.re) (h : IsLieCompactModuleImage (ComplexPrincipalSeries a) M) : IsLieCompactModuleImage (ComplexPrincipalSeries (a ∘ Equiv.swap i j)) M :=
  IsLieCompactModuleImage.trans (gkP a) (sw1 (k := fun x => (a x).1) (u := fun x => (a x).2) ij e.le (by linarith)) h
theorem move (a : Fin n → ℤ × ℂ) (i : ℕ) : ∀ (d : ℕ) (c : Fin n → ℤ × ℂ) (hd : i + d < n), Antitone (fun l => (c l).2.re) →
    (∀ l : Fin n, i ≤ l.val → l.val ≤ i + d → (c l).2.re = (c ⟨i + d, hd⟩).2.re) →
    ∃ c' : Fin n → ℤ × ℂ, Antitone (fun l => (c' l).2.re) ∧ univ.val.map c' = univ.val.map c ∧
      (∀ l : Fin n, l.val < i → c' l = c l) ∧ c' ⟨i, by omega⟩ = c ⟨i + d, hd⟩ ∧
      ∀ M : Submodule ℂ (GL (Fin n) ℂ → ℂ), IsLieCompactModuleImage (ComplexPrincipalSeries c) M → IsLieCompactModuleImage (ComplexPrincipalSeries c') M
  | 0, c, hd, an, _ => ⟨c, an, rfl, fun _ _ => rfl, rfl, fun _ h => h⟩
  | d + 1, c, hd, an, eq => by
    let p : Fin n := ⟨i + d, by omega⟩
    let q : Fin n := ⟨i + d + 1, hd⟩
    let c1 := c ∘ Equiv.swap p q
    have epq : (c p).2.re = (c q).2.re := eq p (by simp [p]) (by simp [p])
    have c1p : c1 p = c q := by simp [c1]
    have c1q : c1 q = c p := by simp [c1]
    have c1o : ∀ l, l ≠ p → l ≠ q → c1 l = c l := fun l h1 h2 => by simp [c1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have an1 : Antitone fun l => (c1 l).2.re := by
      intro x y hxy
      have re1 : ∀ l, (c1 l).2.re = (c l).2.re := fun l => by
        by_cases h1 : l = p
        · subst h1; rw [c1p, epq]
        by_cases h2 : l = q
        · subst h2; rw [c1q, epq]
        rw [c1o l h1 h2]
      simp only [re1]; exact an hxy
    have eq1 : ∀ l : Fin n, i ≤ l.val → l.val ≤ i + d → (c1 l).2.re = (c1 p).2.re := fun l h1 h2 => by
      rw [c1p]
      have re1 : (c1 l).2.re = (c l).2.re := by
        by_cases h1 : l = p
        · subst h1; rw [c1p, epq]
        rw [c1o l h1 (by intro e; subst e; simp [q] at h2)]
      rw [re1]; exact eq l h1 (by omega)
    obtain ⟨c', a1, a2, a3, a4, a5⟩ := move a i d c1 (by omega) an1 eq1
    refine ⟨c', a1, ?_, fun l hl => ?_, ?_, fun M h => a5 M (surjects_principalSeries_swap c p q rfl epq h)⟩
    · rw [a2]
      show Multiset.map (c ∘ ⇑(Equiv.swap p q)) univ.val = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    · rw [a3 l hl]; exact c1o l (by intro e; subst e; simp [p] at hl) (by intro e; subst e; simp [q] at hl; omega)
    · rw [a4]; exact c1p

theorem reorder (a b : Fin n → ℤ × ℂ) (ha : Antitone fun l => (a l).2.re) (hb : Antitone fun l => (b l).2.re)
    (e : univ.val.map a = univ.val.map b) {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    (h : IsLieCompactModuleImage (ComplexPrincipalSeries b) M) : IsLieCompactModuleImage (ComplexPrincipalSeries a) M := by
  classical
  have key : ∀ k ≤ n, ∃ c : Fin n → ℤ × ℂ, Antitone (fun l => (c l).2.re) ∧ univ.val.map c = univ.val.map a ∧
      (∀ l : Fin n, l.val < k → c l = a l) ∧ IsLieCompactModuleImage (ComplexPrincipalSeries c) M := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨b, hb, e.symm, fun _ h => absurd h (Nat.not_lt_zero _), h⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, an, ec, pc, mc⟩ := ih (by omega)
      let p : Fin n → Prop := fun l => l.val < k
      have split : ∀ f : Fin n → ℤ × ℂ, univ.val.map f = (univ.val.filter p).map f + (univ.val.filter fun l => ¬ p l).map f :=
        fun f => by rw [← Multiset.map_add, Multiset.filter_add_not]
      have pre : (univ.val.filter p).map c = (univ.val.filter p).map a :=
        Multiset.map_congr rfl fun l hl => pc l (Multiset.mem_filter.1 hl).2
      have suf : (univ.val.filter fun l => ¬ p l).map c = (univ.val.filter fun l => ¬ p l).map a := by
        have := ec
        rw [split c, split a, pre] at this
        exact add_left_cancel this
      let kk : Fin n := ⟨k, by omega⟩
      have mem : a kk ∈ (univ.val.filter fun l => ¬ p l).map c := by
        rw [suf]; exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨by simp, by simp [p, kk]⟩)
      obtain ⟨m, hm, cm⟩ := Multiset.mem_map.1 mem
      have km : k ≤ m.val := by simpa [p] using (Multiset.mem_filter.1 hm).2
      have memk : c kk ∈ (univ.val.filter fun l => ¬ p l).map a := by
        rw [← suf]; exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨by simp, by simp [p, kk]⟩)
      obtain ⟨j, hj, cj⟩ := Multiset.mem_map.1 memk
      have kj : k ≤ j.val := by simpa [p] using (Multiset.mem_filter.1 hj).2
      have r1 : (c kk).2.re ≤ (c m).2.re := by
        rw [← cj, cm]; exact ha (Fin.le_def.2 kj)
      have hd : k + (m.val - k) < n := by omega
      have mm : (⟨k + (m.val - k), hd⟩ : Fin n) = m := Fin.ext (by simp; omega)
      obtain ⟨c', a1, a2, a3, a4, a5⟩ := move a k (m.val - k) c hd an (fun l h1 h2 => by
        rw [mm]
        have h2' : l.val ≤ m.val := by omega
        exact le_antisymm ((an (show kk ≤ l from Fin.le_def.2 h1)).trans r1) (an (Fin.le_def.2 h2')))
      refine ⟨c', a1, a2.trans ec, fun l hl => ?_, a5 M mc⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · rw [a3 l h, pc l h]
      · have : l = ⟨k, by omega⟩ := Fin.ext h
        rw [this, a4, mm, cm]
  obtain ⟨c, -, -, pc, mc⟩ := key n le_rfl
  rwa [show c = a from funext fun l => pc l l.2] at mc
end InducedModule.StandardModuleComparison
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleComparison
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E QuotientMapComposite LocalUniqueMaximal ArchimedeanWeilGroup.WeilGroupStructure
open RankinSelbergTheory.UnitaryExponents (ComplexPrincipalSeries)
open ArchimedeanWeilGroup (Cls trR trC IsRealEmbedding)
theorem cls_eq {Γ : Subgroup (Quaternion ℝ)ˣ} {V : Type} [AddCommMonoid V] [Module ℂ V] {ρ : Representation ℂ Γ V} {c c' : (Quaternion ℝ)ˣ → ℂ}
    (h : Cls ρ c) (h' : Cls ρ c') (x : (Quaternion ℝ)ˣ) (hx : x ∈ Γ) : c x = c' x :=
  (h.2 ⟨x, hx⟩).symm.trans (h'.2 ⟨x, hx⟩)
theorem stdComplex_holds : LanglandsQuotient.StdComplex := by
  intro F _ _ τ n a M hτ hr
  have h := ArchimedeanWeilGroup.wAll
  obtain ⟨φ, ⟨b, ab, eb, hM⟩, c⟩ := ((h.w3 F τ _ a n).2 hτ _).1 hr
  subst hM
  have ant : ∀ i j, i < j → (b j).2.re < (b i).2.re + 1 := fun i j ij => by
    have := ab ij.le
    linarith
  rw [span_principalSeriesKFinite]
  refine ⟨oneQuot_of_uniqueMaximal (gkP b) (complex_principalSeries_unique_maximal n b ant), fun M' hr' => ?_⟩
  obtain ⟨φ', ⟨b', ab', eb', hM'⟩, c'⟩ := ((h.w3 F τ _ a n).2 hτ _).1 hr'
  subst hM'
  have e : φ = φ' := h.w5.2.2.1 _ _ fun x hx => cls_eq c c' x (mem_weilGroup_of_inC τ hx)
  rw [span_principalSeriesKFinite]
  exact isQ (reorder b' b ab' ab (eb'.symm.trans (e.symm.trans eb)) (IsLieCompactModuleImage.refl (gkP b)))
theorem stdRe (hO : StandardModulePermutationOnto) {H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop} {C : LanglandsQuotient.Cond} (hU : UniqueIrreducibleQuotients H)
    (hC : ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (n : ℕ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (φ : ArchimedeanWeilGroup.RealParameter₃),
      C a → Cls a (trR φ) → H φ) : LanglandsQuotient.StdReal C := by
  intro F _ _ τ n a M hτ hc hr
  have h := ArchimedeanWeilGroup.wAll
  obtain ⟨φ, ⟨β, b, ε, cd, ab, eb, hM⟩, c⟩ := ((h.w3 F τ _ a n).1 hτ _).1 hr
  subst hM
  refine ⟨oneQuot_of_uniqueMaximal (InducedModule.SimpleHermitianDual.gkS β b ε) (hU n β b ε cd (eb ▸ hC F τ n a φ hc c) (Or.inl ab)), fun M' hr' => ?_⟩
  obtain ⟨φ', ⟨β', b', ε', cd', ab', eb', hM'⟩, c'⟩ := ((h.w3 F τ _ a n).1 hτ _).1 hr'
  subst hM'
  have e : φ = φ' := h.w5.2.2.2.1 _ _ fun x hx => cls_eq c c' x (hx.elim (mem_weilGroup_of_inC τ) (mem_weilGroup_of_inJ τ hτ))
  exact isQ (hO n β β' b ε b' ε' cd cd' (eb.symm.trans (e.trans eb')) (Or.inr ⟨ab, ab'⟩))
theorem mf (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (n : ℕ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (φ : ArchimedeanWeilGroup.RealParameter₃)
    (hm : LanglandsQuotient.MultFree a) (c : Cls a (trR φ)) : NoRep φ := by
  obtain ⟨b, l, s, w, hi⟩ := hm
  exact InducedModule.ModelComparison₃.noRep ((ArchimedeanWeilGroup.wAll.w3e.2.2.2 F τ _ a n b l s w).1 φ c) fun i j h1 h2 =>
    hi i j h1 (congrArg Prod.fst h2) (congrArg Prod.snd h2)
end InducedModule.StandardModuleComparison
namespace InducedModule
theorem brS : InducedModule.BrS :=
  ⟨StandardModuleComparison.stdComplex_holds, fun hO => ⟨fun hU => StandardModuleComparison.stdRe hO hU fun F _ _ τ n a φ hc c => StandardModuleComparison.mf F τ n a φ hc c,
    fun hU => StandardModuleComparison.stdRe hO hU fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
end InducedModule
end
end
section
namespace InducedModule
theorem uniqueMaximal_all : UniqueIrreducibleQuotients fun _ => True := uAll_of _ (fun _ _ _ h => h) (repeatedDiscreteSeriesImplication_holds repeatedDiscreteSeriesImage_holds principalSeriesMultipliers_holds umO dIrr langlandsLemmaTwoBlocks_holds limZ simD)
theorem irrAllOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LanglandsQuotient.IrrAll := (bridgeOf hG).2.2.2 uniqueMaximal_all
theorem stdAll : LanglandsQuotient.StdAll := ⟨brS.1, (brS.2 ontoA).2 uniqueMaximal_all⟩
end InducedModule
end
