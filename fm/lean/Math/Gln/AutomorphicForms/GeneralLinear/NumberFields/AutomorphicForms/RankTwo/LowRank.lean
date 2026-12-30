import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.CharacterPairs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Poles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.LocalFactors
import Gln.GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.RanksOneAndTwo

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.B (LFunctionData Analytic)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

variable {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] {Λ : Labels N K}
open NoTransfers (IsCuspidalSystemOfRank AutomorphyOverRat)

variable (K) in
def Steps : Prop := ∀ (L : Lin) [World L] [Large L] (Θ : Theta L) (Z : GaussianFoundations.Flow) (N : Cover Θ Z), Equipped L → IsAbsolute N →
  ∀ (Λ : Labels N K) [Fintype (Z ⧸ Λ.group)] X A, Analytic (frob N) X A → St_factors Λ X ∧ St_cond Λ A ∧ St_growth Λ X A
variable (Λ) in
def Fr (χ : Λ.group → ℂ) (γ : Sys K) : Prop := ∀ᶠ v in cofinite, 0 ∉ γ v ∧ ∀ u, Λ.IsFrob v u → ∀ j : ℕ+, χ (u ^ (j : ℕ)) = ps j (γ v)

theorem irr (aut : AutomorphyOverRat) (st : Steps K) (hE : Equipped L) (hA : IsAbsolute N) {n : ℕ} (cov : ∀ S (τ : Sys K), ∀ m ≤ n, IsCuspidalSystemOfRank S m τ → LanglandsGroupTheory.Represents Θ τ)
    (ρ : Param Λ.group n) (s : Schur ρ) : ∃ δ, IsWeaklyAutomorphic δ ∧ Fr Λ (fun u => (ρ u).val.trace) δ := by
  have := Automorphic.Curve.finite_cosets Λ.isOpen
  let := Fintype.ofFinite (Z ⧸ Λ.group)
  obtain ⟨X, A, an⟩ := B.one L Z Θ N hE hA
  obtain ⟨fa, co, gr⟩ := st L Θ Z N hE hA Λ X A an
  have te := s_terms (Λ := Λ) hE an aut NoTransfers.local_factors_product_induction
  obtain ⟨γ, hγ⟩ := FiniteCoverTheory.Join.exists_eigenvalues (Λ := Λ) ρ
  obtain ⟨a, bd, un, g⟩ := gr te (fa te) co n _ γ s.1 (pair_param ρ hγ)
  by_contra no
  have n0 : (0 : ℝ) < n := by exact_mod_cast s.1
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, v1, v2⟩ := ((RamanujanBound.Change.eventually_selfDual (E := K) one_ne_zero).and un).exists
  refine Arcs.converse K a n (1 + 1 / (2 * n)) bd s.1 (by simp) (by field_simp; linarith) ⟨v, v1, fun i hi z => by simpa [z] using v2 i hi⟩
    ((g (1 + 1 / (2 * n)) (by simpa using n0)).mono fun k ⟨C, hC⟩ => ⟨C, fun f β fn ef hr => ?_⟩)
  obtain ⟨-, rfl⟩ := B.hasRoots (s_lr K (Descent.unr K)) f β ef hr
  have pa : Par f (eventually_cofinite.1 ef).toFinset (FunctorialLifts₂.sat f) := fun v hv => FunctorialLifts₂.HasSatakeParameterAt.sat (by simpa [FunctorialLifts₂.HasSatakeParameterAt] using hv)
  have rk : IsCuspidalSystemOfRank _ f.n _ := ⟨f, rfl, pa⟩
  obtain ⟨ψ, pψ⟩ := exists_pair Λ hA (cov _ _ _ fn rk) ((Finset.eventually_cofinite_notMem _).mono fun v hv => (rk.card v hv).1)
  refine hC _ ψ _ _ fn pψ rk.cuspCondition₂ (by_contra fun h => no ?_)
  obtain ⟨τ, hτ⟩ := s_pole _ _ ρ _ ψ s (fun _ => rfl) fn pψ.isChar h
  obtain ⟨f', h'⟩ := twists_and_conjugates_conjugation K f
  obtain ⟨f'', -, h'', -⟩ := s_NormTwist_St_twInf K f' _ (cj (FunctorialLifts₂.sat f)) (-τ) fun v hv => h' v _ (pa v hv)
  have rk' : IsCuspidalSystemOfRank _ f''.n _ := ⟨f'', rfl, h''⟩
  refine ⟨_, rk'.cuspCondition₂.wa, ?_⟩
  filter_upwards [pψ.pow, Finset.eventually_cofinite_notMem _] with v hp hv
  refine ⟨fun z => by simpa using (rk'.card v hv).2 0 z, fun u hu j => (hτ _).trans ?_⟩
  have pw : ∀ k : ℕ, Z.pos (u ^ k : Λ.group) = k * Real.log (q v) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Subgroup.coe_mul, Z.pos_mul, ih, hu.pos]; push_cast; exact (add_one_mul ..).symm
  have q0 : 0 < q v := by linarith [(numberFieldPlaces_residueCard_holds K).1 v]
  rw [hp u hu, pw, ← FunctorialLifts₂.ps_conj]
  simp only [tw, cj, FunctorialLifts₂.ps, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right]
  congr 1
  rw [qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 q0.ne'), ← exp_nat_mul, ← ofReal_log q0.le]
  congr 1; push_cast; ring

theorem low_of (aut : AutomorphyOverRat) (st : Steps K) : St_low K := by
  intro L _ _ Θ hE n cov γ h le
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨⟨Λ⟩, h⟩ := h.absolute hA
  obtain ⟨d, ρ, h⟩ := h Λ
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨δ, wa, fr⟩ : ∃ δ, IsWeaklyAutomorphic δ ∧ Fr Λ (fun u => (ρ u).val.trace) δ := by
    refine Automorphic.Curve.char_induction (P := fun d χ => d ≤ n → ∃ δ, IsWeaklyAutomorphic δ ∧ Fr Λ χ δ) (pair_param ρ h).isChar
      (fun _ => ⟨0, ⟨∅, 0, by simp, by simp⟩, .of_forall (by simp [FunctorialLifts₂.ps])⟩) (fun _ _ a b l => ?_) (fun σ c u s l => ?_)
      (let ⟨_, a, b⟩ := ((pair_param ρ h).unit.and le).exists; a.1 ▸ b)
    · obtain ⟨a, a1, a2⟩ := a (by omega)
      obtain ⟨b, b1, b2⟩ := b (by omega)
      exact ⟨a + b, a1.add b1, (a2.and b2).mono fun v h => ⟨by simp [h.1.1, h.2.1], fun u hu j => by
        rw [Pi.add_apply, Pi.add_apply, FunctorialLifts₂.ps_add, h.1.2 u hu, h.2.2 u hu]⟩⟩
    · exact irr aut st hE hA (fun S τ m hm => cov S τ m (hm.trans l))
        ⟨σ.codRestrict _ fun g => Matrix.mem_unitaryGroup_iff.2 (by rw [← u, ← map_mul, mul_inv_cancel, map_one]), c.subtype_mk _⟩ ⟨Nat.succ_pos _, s⟩
  refine wa.congr ?_
  filter_upwards [Λ.eventually_exists, h, fr] with v ⟨u, hu⟩ h1 h2
  exact (B.roots_eq _ h2.1 fun j => by rw [← map_pow]; exact h2.2 u hu j).symm.trans (h1 u hu)

theorem cover (hE : Equipped L) (S) (τ : Sys K) : ∀ m ≤ 2, IsCuspidalSystemOfRank S m τ → LanglandsGroupTheory.Represents Θ τ := by
  rintro _ l ⟨f, rfl, hf⟩
  obtain ⟨E, h⟩ := (s_eig K).1 f S τ hf
  exact (FormsAsCovers.Close.represents_low hE Θ l (Link.toReleaseK E)).congr (S.eventually_cofinite_notMem.mono h)

theorem two_of (aut : AutomorphyOverRat) (low : St_low K) (cu : St_curve K) (ar : St_artin K) : St_two K := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  have w := low L Θ hE 2 (cover hE)
  have P := Descent.s_pre L Θ hE
  refine ⟨fun L _ _ Θ hE γ c => ⟨fun h => ?_, fun h => low L Θ hE 2 (cover hE) γ h (c.mono fun _ => Eq.le)⟩,
    fun E _ => ⟨w _ ((cu E).1 L Θ hE) (.of_forall fun _ => le_rfl), (cu E).2⟩,
    fun r f => (ar L Θ hE 2 r f).imp fun α h => ⟨w α h.1 (h.2.mono fun _ h => h.1.le), h.2.mono fun _ h => h.2⟩,
    fun S γ h => w _ (P.restrict K γ (cover hE S γ 2 le_rfl h)) (((Descent.degs K).up _ S.eventually_cofinite_notMem).mono fun v hv => ?_),
    fun S γ h => aut L Θ hE _ (P.induce K γ (cover hE S γ 2 le_rfl h))⟩
  · obtain ⟨S, r, x, d, f⟩ := NoTransfers.fam_of h
    have := (numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, a, b⟩ := (c.and S.eventually_cofinite_notMem).exists
    exact ((Descent.s_pre L Θ hE).sum K r x fun i => cover hE S _ _ ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      ((f.card v b).1.symm.trans a).le) (f.1 i)).congr (S.eventually_cofinite_notMem.mono fun v hv => (Finset.sum_apply ..).trans (f.2 v hv).symm)
  · simpa [res] using (h.card _ hv).1.le

end GeneralLinearForms.RankTwo
