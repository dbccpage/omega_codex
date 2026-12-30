import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Averaging
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.ConjugateTheta
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.AlgebraicClosure

open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels
open Five hiding Qb
open ThetaFieldEmbedding (Qb)
open scoped InnerProductSpace
noncomputable section
namespace ThetaUniformization

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Fld} [NumberField M] {e : Qb →+* ℂ} {ε : ℚ → Qb}
section
variable (q : n ≃ n')

def rv (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def rq : RationalVectorPair n' →ₗ[ℚ] RationalVectorPair n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem rv_rv_symm (a : V n) : rv q (rv q.symm a) = a := by ext <;> simp [rv]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem rq_rq_symm (a : RationalVectorPair n) : rq q (rq q.symm a) = a := by ext <;> simp [rq]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem rq_mem_La {a : RationalVectorPair n'} (h : a ∈ IntegralVectors₂ n') : rq q a ∈ IntegralVectors₂ n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem sym_rv_rv (a b : V n') : sym (rv q a) (rv q b) = sym a b := by
  simp only [sym, rv, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem sy_rq_rq (a b : RationalVectorPair n') : sy (rq q a) (rq q b) = sy a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_mulVec_comp (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem per_submatrix_rv (Ω : Matrix n' n' ℂ) (a : V n') : per (Ω.submatrix q q) (rv q a) = per Ω a ∘ q :=
  congrArg (· + cx a.2 ∘ q) (submatrix_mulVec_comp q Ω (cx a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem dotProduct_per_submatrix_rv (Ω : Matrix n' n' ℂ) (a : V n') :
    cx (rv q a).1 ⬝ᵥ per (Ω.submatrix q q) (rv q a) = cx a.1 ⬝ᵥ per Ω a := by
  rw [per_submatrix_rv]
  exact comp_equiv_dotProduct_comp_equiv (cx a.1) (per Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem theta_submatrix_rv (Ω : Matrix n' n' ℂ) (a : V n') : ThetaSeriesValue (Ω.submatrix q q) (rv q a) = ThetaSeriesValue Ω a := by
  rw [ThetaSeriesValue, ThetaSeriesValue, dotProduct_per_submatrix_rv, per_submatrix_rv]
  congr 1
  unfold AnalyticThetaSeries.K.theta
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (per Ω a ∘ q)) (submatrix_mulVec_comp q Ω fun i => (l i : ℂ))

theorem sg_submatrix (h : InSiegelHalfSpace₂ Ω') : InSiegelHalfSpace₂ (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem sec_submatrix_rv_symm {F : V n' → ℂ} (h : Sec Ω' (IntegralVectors₂ n') F) :
    Sec (Ω'.submatrix q q) (IntegralVectors₂ n) fun a => F (rv q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = rv q x := ⟨_, (rv_rv_symm q a).symm⟩
    have := rv_rv_symm q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, dotProduct_per_submatrix_rv, f2]
    rw [per_submatrix_rv]
    congr 2
    funext i
    simp
  · refine (s _ (rq_mem_La q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (rv q.symm a)
    simp only [tr, Pi.smul_apply] at this ⊢
    rw [← this, ← sym_rv_rv q.symm]
    rfl

end

theorem conj_gen (h : InSiegelHalfSpace₂ Ω) (σ : RingAut ℂ) : ∃ Ω' F, InSiegelHalfSpace₂ Ω' ∧ Sec Ω' (IntegralVectors₂ n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n, (∀ l ∈ IntegralVectors₂ n, U l ∈ IntegralVectors₂ n) ∧ ∀ a, N • a ∈ IntegralVectors₂ n →
      σ (ThetaSeriesValue Ω (re a)) = F (re (U a)) ∧
        ∀ b, N • b ∈ IntegralVectors₂ n → σ (ex (sy a b : ℚ)) = ex (sy (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := ConjugateThetaModels.J.conj_th (sg_submatrix q.symm h) σ
  refine ⟨_, _, sg_submatrix q s, sec_submatrix_rv_symm q f, fun N hN => ?_⟩
  obtain ⟨U, u1, u2⟩ := k N hN
  have m : ∀ a, N • a ∈ IntegralVectors₂ n → N • rq q.symm a ∈ IntegralVectors₂ _ := fun a ha => by
    rw [← map_nsmul]
    exact rq_mem_La _ ha
  refine ⟨rq q ∘ₗ U ∘ₗ rq q.symm, fun l hl => rq_mem_La _ (u1 _ (rq_mem_La _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← theta_submatrix_rv q.symm]
    refine (u2 _ (m a ha)).1.trans (congrArg F ?_)
    exact (rv_rv_symm q.symm _).symm
  · rw [← sy_rq_rq q.symm, (u2 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, sy_rq_rq]

theorem av_of_galois_law_of_inert {c : ℂ} {θ : RationalVectorPair n → Qb} {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)}
    (h : ComplexPlaceModel e Ω c ε θ) (k : ConjugateThetaModels.Lw ε θ Φ)
    (u : ∃ m, ∀ g : Gal M, InertAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicThetaWithGaloisLaw ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (exists_ratThetaTranslate_ne_zero h 0).choose_spec
  refine ⟨fun r hr => ThetaRelations₂.of_map e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.th] using thetaRelations_theta_re h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_aut e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, f3⟩ := conj_gen h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [tr, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (f3 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.th, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ThetaUniformization

end
