import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.AsaiRepresentation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Kronecker
open QuaternionForms (WeilGroup)

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (kv)
namespace Locality
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ}

abbrev bar (f : Form K) : Form K := ⟨f.n, f.pos, fun g => conj (f.φ g), Proofs₂.ConjugateCuspForms.cusp_conj _ f.cusp⟩
theorem bar_eigen {f : Form K} (h : Eigen f) : Eigen (bar f) := h.mono fun v ⟨a, h⟩ => ⟨_, Proofs₂.ConjugateCuspForms.sat_conj v _ a h⟩
theorem bar_cl {f : Form K} (h : Eigen f) {φ} (c : InCuspidalClass f φ) : InCuspidalClass (bar f) fun g => conj (φ g) :=
  s_IwahoriForms_St_clB K _ _ _ _ _ _ φ (h.mono fun v ⟨a, h⟩ => ⟨a, h, Proofs₂.ConjugateCuspForms.sat_conj v _ a h⟩) c

def kron (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (n * m)) (Fin (n * m)) ℂ := (A ⊗ₖ B.map conj).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
theorem kron_mul (A A' : Matrix (Fin n) (Fin n) ℂ) (B B' : Matrix (Fin m) (Fin m) ℂ) : kron (A * A') (B * B') = kron A B * kron A' B' := by
  rw [kron, kron, kron, submatrix_mul_equiv, Matrix.map_mul, mul_kronecker_mul]
theorem kron_trace (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : (kron A B).trace = A.trace * conj B.trace := by
  have : (kron A B).trace = (A ⊗ₖ B.map conj).trace := Equiv.sum_comp finProdFinEquiv.symm fun x => (A ⊗ₖ B.map conj) x x
  rw [this, trace_kronecker]; simp [trace]
def kronParam {s : ℕ} (d : Fin s → ℕ) (a b : Fin s) : Param (UnitaryGroupProduct d) (d a * d b) where
  toFun U := ⟨kron (U a).val (U b).val, by
    rw [mem_unitaryGroup_iff', show star (kron (U a).val (U b).val) = kron (star (U a).val) (star (U b).val) by ext; simp [kron], ← kron_mul, (U a).2.1, (U b).2.1]; simp [kron]⟩
  map_one' := Subtype.ext (by simp [kron])
  map_mul' U U' := Subtype.ext (by simp [kron_mul])
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun _ _ => ((continuous_subtype_val.comp (continuous_apply a)).matrix_elem _ _).mul
    (continuous_conj.comp ((continuous_subtype_val.comp (continuous_apply b)).matrix_elem _ _))) _

theorem pair' (ur : Main.Unramified K) {R : Family} (i : IsRec R) (l : LiftsRec K R) {s : ℕ} (f : Fin s → Form K) (hf : ∀ a, Eigen (f a)) (a b : Fin s) {p : Nat.Primes} {t : K →+* PadicAlgCl p}
    (pl : PlaceOf t v) : ∃ F, HasArtinLFactor t v F (lr (product (f a) (bar (f b))) v) ∧ ∀ g ∈ CompletionLanglandsSubgroup t, F g = R t (FunctorialLifts₂.sat (f a)) g * conj (R t (FunctorialLifts₂.sat (f b)) g) := by
  obtain ⟨Y, γ, hY, lf, H⟩ := l s f hf _ (kronParam (fun a => (f a).n) a b)
  obtain ⟨l, H⟩ := H p t
  have has : Has Y (product (f a) (bar (f b))) := ⟨hY.1, (eventually_all.2 hf).mono fun u m => by
    have S := fun c => FunctorialLifts₂.HasSatakeParameterAt.sat (m c)
    choose U hU using fun c => uni_ex _ (S c).1 (ur _ u _ (S c))
    have S' := Proofs₂.ConjugateCuspForms.sat_conj u _ _ (S b)
    rw [product, satake_uniqueness K (bar (f b)) u _ _ (FunctorialLifts₂.HasSatakeParameterAt.sat ⟨_, S'⟩) S', Twisted.AsaiLift.roots_eq (kronParam (fun a => (f a).n) a b U) (b := ten _ _) (fun z => ?_) fun j _ => ?_]
    · exact lf u U fun c => (hU c).symm ▸ S c
    · obtain ⟨x, hx, y, hy, e⟩ := Proofs₂.PairGroupingShift.mem_multisetTensor_iff.1 z
      simpa [ur _ u _ (S a) x hx, ur (bar (f b)) u _ S' y hy] using congrArg norm e
    · rw [← map_pow, ten, FunctorialLifts₂.powerSum_tensor₅, FunctorialLifts₂.ps_conj, ← hU, ← hU, FunctorialLifts₂.ps, FunctorialLifts₂.ps, uni_pow, uni_pow]
      exact kron_trace _ _⟩
  refine ⟨R t γ, ?_, fun g hg => ?_⟩
  · rw [(free K).2.sum _ _ v has, ← (free K).2.sum _ _ v hY]
    exact i.factor K p t v γ ((s_lr K ur).sat Y γ hY).1 pl
  · exact (H ⟨g, hg⟩).2.trans ((kron_trace _ _).trans (congrArg₂ (· * conj ·) ((H ⟨g, hg⟩).1 a) ((H ⟨g, hg⟩).1 b)).symm)
theorem pair (ur : Main.Unramified K) {R : Family} (i : IsRec R) (l : LiftsRec K R) {f f' : Form K} (hf : Eigen f) (hf' : Eigen f') {p : Nat.Primes} {t : K →+* PadicAlgCl p}
    (pl : PlaceOf t v) : ∃ F, HasArtinLFactor t v F (lr (product f (bar f')) v) ∧ ∀ g ∈ CompletionLanglandsSubgroup t, F g = R t (FunctorialLifts₂.sat f) g * conj (R t (FunctorialLifts₂.sat f') g) :=
  pair' ur i l ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) 0 1 pl

theorem one_mem : (1 : ℂ → ℂ) ∈ laurent v := Submodule.subset_span ⟨0, funext fun _ => zpow_zero _⟩
variable [AdeleTopologyProperties K]
theorem roots_le {μ ψ ϖ} {le : m ≤ n} {𝒟 : Set (Datum v n m)} {β β' ε ε'} (h : HasFactors μ ψ ϖ le 𝒟 β ε) (h' : HasFactors μ ψ ϖ le 𝒟 β' ε') (h0 : 0 ∉ β) : β ≤ β' := by
  have La := s_laurent K v
  have : ∀ F ∈ laurent v, ∃ F' ∈ laurent v, ∀ s, eulerFactorPolynomial β' (qs v s) * F s = F' s * eulerFactorPolynomial β (qs v s) := fun F hF => by
    rw [← h.left] at hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨d, hd, r⟩ := hF
      obtain ⟨F', -, r', -⟩ := h'.equation d hd
      exact ⟨F', r'.1, congrFun (La.same 0 _ (La.mul _ (La.euler β').1 _ r.1) _ (La.mul _ r'.1 _ (La.euler β).1) fun s hs => by
        simp only [Pi.mul_apply, r.2.2 s hs, r'.2.2 s hs]; ring)⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add F G _ _ a b =>
      obtain ⟨F', a, a'⟩ := a
      obtain ⟨G', b, b'⟩ := b
      exact ⟨_, add_mem a b, fun s => by simp [mul_add, add_mul, a', b']⟩
    | smul c F _ a =>
      obtain ⟨F', a, a'⟩ := a
      exact ⟨_, Submodule.smul_mem _ c a, fun s => by simp [mul_left_comm, mul_assoc, a']⟩
  obtain ⟨F, m, e⟩ := this 1 one_mem
  exact La.dvd β β' h0 F m (by simpa using e)

theorem factors (H : Factors K) (L : Place v) (hL : IsStandard L.μ L.ψ) {f f' : Form K} (le : f'.n ≤ f.n) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ (GLv v f.n) V} {π' : Representation ℂ (GLv v f'.n) V'} {i i'} (c : IsComponent f π i) (c' : IsComponent f' π' i') :
    ∃ ε, HasFactors L.μ L.ψ L.ϖ le (rankinSelbergData (whittakerModel π L.ψ) (whittakerModel π' L.ψ⁻¹)) (lr (product f f') v) ε := by
  obtain ⟨⟨Y, hY⟩, H⟩ := H f f' le (s_model K _ v _ _ _ c).1 (s_model K _ v _ _ _ c').1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨e, -, H⟩ := H Y D v _ _ _ V V' π π' i i' hY hD hL L.unif c c'
  exact ⟨_, H⟩

omit [AdeleTopologyProperties K] in
theorem eq_of_means {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {S : Set X} (hS : IsClopen S) {F F' : X → ℂ} (c : ContinuousOn F S) (c' : ContinuousOn F' S) (h : ⨍ x in S, F x * conj (F x) ∂μ = ⨍ x in S, F' x * conj (F x) ∂μ)
    (h' : ⨍ x in S, F x * conj (F' x) ∂μ = ⨍ x in S, F' x * conj (F' x) ∂μ) {x} (hx : x ∈ S) : F x = F' x := by
  have i : ∀ {A B : X → ℂ}, ContinuousOn A S → ContinuousOn B S → IntegrableOn (fun x => A x * conj (B x)) S μ := fun a b =>
    (a.mul (continuous_conj.comp_continuousOn b)).integrableOn_compact hS.1.isCompact
  have p : (μ.real S)⁻¹ ≠ 0 := inv_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hS.2.measure_ne_zero μ ⟨x, hx⟩, measure_ne_top _ _⟩)
  rw [setAverage_eq, setAverage_eq, smul_right_inj p] at h h'
  have cn : ContinuousOn (fun x => normSq (F x - F' x)) S := continuous_normSq.comp_continuousOn (c.sub c')
  have z : ∫ x in S, normSq (F x - F' x) ∂μ = 0 := by
    rw [← ofReal_eq_zero, ← integral_complex_ofReal]
    simp only [← mul_conj, map_sub, mul_sub, sub_mul]
    refine (integral_sub ((i c c).sub (i c' c)) ((i c c').sub (i c' c'))).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (i c c) (i c' c), integral_sub (i c c') (i c' c'), h, h']; simp
  rw [integral_eq_zero_iff_of_nonneg (fun x => normSq_nonneg _) (cn.integrableOn_compact hS.1.isCompact)] at z
  simpa [sub_eq_zero] using Measure.eqOn_open_of_ae_eq z hS.2 cn continuousOn_const hx
end Locality
open Locality Local.Uniq

theorem s_locality (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h21 : St_factors K) : St_locality K := fun P dg R i l n hn φ φ' hφ hφ' v V _ _ π j j' c c' p t pl g hg => by
  have ur := P.2.2.2.1.1.1
  have e := (s_model K _ v _ _ _ c).1
  have e' := (s_model K _ v _ _ _ c').1
  obtain ⟨dv, g₀, h₀, d₀⟩ := dg p t v pl
  obtain ⟨L, hL⟩ := exists_standard' K
  refine congrFun (s_pos p (CompletionLanglandsSubgroup t) _ _ _ _ (i.char K p t _ _ (EpsilonFactors₂.Loc.has e)) (i.char K p t _ _ (EpsilonFactors₂.Loc.has e')) ⟨g₀, h₀, d₀ ▸ Nat.cast_pos.2 (degree_pos v)⟩ fun ⟨g, hg⟩ k => ?_) ⟨g, hg⟩
  have ι : Continuous fun τ : WeilGroup.inertia p => ((τ.1, 1) : LG p) := continuous_subtype_val.prodMk continuous_const
  have cont : ∀ {f : Form K}, Eigen f → ContinuousOn (fun τ : WeilGroup.inertia p => R t (FunctorialLifts₂.sat f) (g * (τ.1, 1))) {τ | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := fun {f} e => by
    obtain ⟨ρ, c, -, h'⟩ := i.char K p t _ _ (EpsilonFactors₂.Loc.has e)
    have : ContinuousOn (R t (FunctorialLifts₂.sat f)) (CompletionLanglandsSubgroup t) := continuousOn_iff_continuous_domRestrict.2 (c.matrix_trace.congr h')
    exact this.comp (continuous_const.mul ι).continuousOn fun τ h => mul_mem hg h
  obtain ⟨r, hr⟩ := dv g hg
  lift r to ℕ+ using (mul_pos_iff_of_pos_left (Nat.cast_pos.2 (degree_pos v))).1 (hr ▸ k)
  have hS : IsClopen {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := IsClopen.preimage ⟨(CompletionLanglandsSubgroup t).isClosed_of_isOpen (isOpen_embeddingStabilizer t), isOpen_embeddingStabilizer t⟩ ι
  have avg : ∀ {f f' : Form K}, Eigen f → Eigen f' → ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, R t (FunctorialLifts₂.sat f) (g * (τ.1, 1)) * conj (R t (FunctorialLifts₂.sat f') (g * (τ.1, 1))) ∂Measure.haar =
      ((lr (product f (bar f')) v).map (sp (q v) r g.2)).sum := fun a b => by
    obtain ⟨F, h1, h2⟩ := pair ur i l a b pl
    exact (setAverage_congr_fun hS.2.measurableSet (.of_forall fun τ h => h2 _ (mul_mem hg h))).symm.trans (h1.2 g hg r hr)
  have same : ∀ f' : Form K, f'.n ≤ n → Eigen f' → lr (product ⟨n, hn, φ, hφ⟩ f') v = lr (product ⟨n, hn, φ', hφ'⟩ f') v := fun f' le a => by
    obtain ⟨ξ, hξ⟩ := (free K).1.ne f' a
    obtain ⟨V', -, π', d⟩ := (free K).1.ex f' v ξ hξ
    obtain ⟨_, h1⟩ := factors (h21 P) (L v) (hL v) le c d
    obtain ⟨_, h2⟩ := factors (h21 P) (L v) (hL v) le c' d
    exact le_antisymm (roots_le h1 h2 (Twisted.AsaiLift.lr_ne _ _)) (roots_le h2 h1 (Twisted.AsaiLift.lr_ne _ _))
  simpa [← Prod.one_eq_mk] using eq_of_means _ hS (cont e) (cont e') (by rw [avg e e, avg e' e, same _ le_rfl (bar_eigen e)]) (by rw [avg e e', avg e' e', same _ le_rfl (bar_eigen e')])
    (x := 1) (CompletionLanglandsSubgroup t).one_mem

end GeneralLinearForms.Pairs
