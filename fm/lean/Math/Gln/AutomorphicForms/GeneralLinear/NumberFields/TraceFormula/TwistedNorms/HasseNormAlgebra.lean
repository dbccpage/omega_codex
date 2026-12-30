import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HasseNormTheorem

noncomputable section
namespace GeneralLinearForms.TwistedTrace.Has
open Module TensorProduct Matrix Polynomial SteinbergForms.Hasse
open GeneralLinearForms.NoTransfers (nrm)

theorem nrm_map {M N F : Type} [Monoid M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (f : F) {σ : M → M} {τ : N → N} (h : ∀ x, f (σ x) = τ (f x)) (y : M) (n : ℕ) :
    f (nrm σ y n) = nrm τ (f y) n := by
  induction n with
  | zero => simp [nrm]
  | succ n ih => simp [nrm, h, ih]

theorem nrm_fix {M : Type} [Monoid M] (σ : M →* M) {y : M} (h : σ y = y) (n : ℕ) : nrm σ y n = y ^ n := by
  induction n with
  | zero => simp [nrm]
  | succ n ih => simp [nrm, h, ih, pow_succ']

theorem nrm_prod {T H : Type} [CommRing T] [Monoid H] {R : Type} [CommRing R] [Algebra R T] (ρ : H →* T →ₐ[R] T) (σ : H) (y : T) (n : ℕ) :
    nrm (ρ σ) y n = ∏ i ∈ Finset.range n, ρ (σ ^ i) y := by
  induction n with
  | zero => simp [nrm]
  | succ n ih => rw [nrm, ih, Finset.prod_range_succ', map_prod, mul_comm]; simp [pow_succ']

theorem eig (hc : St_comp) {T : Type} [CommRing T] (τ : T →+* T) {m r : ℕ} (m0 : 0 < m) {g x : Matrix (Fin m) (Fin m) T} {α : T} (hα : τ α = α) (c : Comp g)
    (z : g.charpoly.eval α = 0) (cm : Commute x g) (n : nrm τ.mapMatrix x r = g) : ∃ l, nrm τ l r = α := by
  nontriviality T
  let ℓ : Fin m → T := fun a => α ^ a.val
  have col (v : Fin m → T) (b : Fin m) (h : b.val + 1 < m) : (v ᵥ* g) b = v ⟨_, h⟩ := by
    simp only [vecMul, dotProduct, c _ b h]
    rw [Finset.sum_eq_single ⟨_, h⟩] <;> simp +contextual [Fin.ext_iff]
  have e : ℓ ᵥ* g = α • ℓ := by
    funext b
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt b.2) with h | h
    · rw [col _ _ h]; simp [ℓ, pow_succ']
    · have d : g.charpoly.natDegree = m := by simp
      rw [eval_eq_sum_range, Finset.sum_range_succ, g.charpoly_monic.coeff_natDegree, d, Finset.sum_range] at z
      simp only [vecMul, dotProduct, hc.last _ _ g c _ b h, ℓ, Pi.smul_apply, smul_eq_mul, ← pow_succ', show b.val + 1 = m from h, neg_mul, Finset.sum_neg_distrib, mul_comm (α ^ _)]
      linear_combination -z
  have e' : ℓ ᵥ* x = (ℓ ᵥ* x) ⟨0, m0⟩ • ℓ := by
    have k : (ℓ ᵥ* x) ᵥ* g = α • (ℓ ᵥ* x) := by rw [vecMul_vecMul, cm.eq, ← vecMul_vecMul, e, smul_vecMul]
    funext ⟨b, hb⟩
    induction b with
    | zero => simp [ℓ]
    | succ b ih =>
      rw [← col (ℓ ᵥ* x) ⟨b, by omega⟩ hb, k, Pi.smul_apply, ih]; simp [ℓ, pow_succ]; ring
  generalize (ℓ ᵥ* x) ⟨0, m0⟩ = l at e'
  have k (j : ℕ) : ℓ ᵥ* nrm τ.mapMatrix x j = nrm τ l j • ℓ := by
    induction j with
    | zero => simp [nrm]
    | succ j ih =>
      rw [nrm, nrm, ← vecMul_vecMul, e', smul_vecMul, mul_smul]
      congr 1; funext b
      have := congrArg τ (congrFun ih b)
      simpa [vecMul, dotProduct, ℓ, hα] using this
  have := congrFun (k r) ⟨0, m0⟩
  rw [n, e] at this
  exact ⟨l, by simpa [ℓ] using this.symm⟩

theorem exists_lift {k K R R' T : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CommRing R] [Algebra k R] [CommRing R'] [CommRing T] {θ : K}
    (hθ : Algebra.adjoin k {θ} = ⊤) (l : R →+* R') (j : K →+* R') (h : ∀ a : k, l (algebraMap k R a) = j (algebraMap k K a))
    (b : ∀ x, ∃! c : Fin (finrank k K) → R, x = ∑ i, l (c i) * j θ ^ i.val) (l' : R →+* T) (j' : K →+* T) (h' : ∀ a : k, l' (algebraMap k R a) = j' (algebraMap k K a)) :
    ∃ ψ : R' →+* T, (∀ a, ψ (l a) = l' a) ∧ ∀ x, ψ (j x) = j' x := by
  let _ : Algebra k R' := (l.comp (algebraMap k R)).toAlgebra
  let _ : Algebra k T := (l'.comp (algebraMap k R)).toAlgebra
  let μ : R ⊗[k] K →ₐ[k] R' := Algebra.TensorProduct.productMap ⟨l, fun _ => rfl⟩ ⟨j, fun a => (h a).symm⟩
  let ν : R ⊗[k] K →ₐ[k] T := Algebra.TensorProduct.productMap ⟨l', fun _ => rfl⟩ ⟨j', fun a => (h' a).symm⟩
  have sp : Submodule.span k (.range fun i : Fin (finrank k K) => θ ^ i.val) = ⊤ := by
    let p := PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral θ) hθ
    have : p.gen = θ := PowerBasis.ofAdjoinEqTop'_gen _ _
    rw [p.finrank, ← this, ← p.coe_basis]; exact p.basis.span_eq
  have e (c : Fin (finrank k K) → R) : μ (∑ i, c i ⊗ₜ (θ ^ i.val)) = ∑ i, l (c i) * j θ ^ i.val := by simp [μ]
  have bij : Function.Bijective μ := by
    refine ⟨fun s t st => ?_, fun x => ?_⟩
    · obtain ⟨c, rfl⟩ := exists_eq_sum sp s
      obtain ⟨d, rfl⟩ := exists_eq_sum sp t
      rw [e, e] at st
      rw [(b _).unique rfl st]
    · obtain ⟨c, rfl, -⟩ := b x
      exact ⟨_, e c⟩
  let ε := AlgEquiv.ofBijective μ bij
  refine ⟨(ν.comp ε.symm.toAlgHom).toRingHom, fun a => ?_, fun x => ?_⟩
  · have : ε.symm (l a) = a ⊗ₜ 1 := ε.symm_apply_eq.2 (by simp [ε, μ])
    show ν (ε.symm _) = _
    rw [this]; simp [ν]
  · have : ε.symm (j x) = 1 ⊗ₜ x := ε.symm_apply_eq.2 (by simp [ε, μ])
    show ν (ε.symm _) = _
    rw [this]; simp [ν]

variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K] (P : k[X])
abbrev Up := AdjoinRoot (P.map (algebraMap k K))
@[reducible] def alg : Algebra (AdjoinRoot P) (Up K P) := (AdjoinRoot.map (algebraMap k K) P _ dvd_rfl).toAlgebra
attribute [local instance] alg
variable {K P}
theorem alg_of (a : k) : algebraMap (AdjoinRoot P) (Up K P) (AdjoinRoot.of P a) = AdjoinRoot.of _ (algebraMap k K a) := AdjoinRoot.map_of ..
theorem alg_root : algebraMap (AdjoinRoot P) (Up K P) (AdjoinRoot.root P) = AdjoinRoot.root _ := AdjoinRoot.map_root ..
theorem tower : IsScalarTower k (AdjoinRoot P) (Up K P) := .of_algebraMap_eq fun a => (alg_of a).symm

theorem exists_gen [FiniteDimensional k K] [IsGalois k K] [i : Fact (Irreducible P)] [i' : Fact (Irreducible (P.map (algebraMap k K)))] (σ : Gal(K/k)) (gen : ∀ ρ, ρ ∈ Subgroup.zpowers σ) :
    FiniteDimensional (AdjoinRoot P) (Up K P) ∧ ∃ σ' : Gal(Up K P/AdjoinRoot P), Generates σ' (finrank k K) ∧ ∀ x, σ' (AdjoinRoot.of _ x) = AdjoinRoot.of _ (σ x) := by
  have := tower (K := K) (P := P)
  let p := AdjoinRoot.powerBasis i.out.ne_zero
  let p' := AdjoinRoot.powerBasis i'.out.ne_zero
  have := p.finite
  have := p'.finite
  have : FiniteDimensional k (Up K P) := .trans k K _
  have fd : FiniteDimensional (AdjoinRoot P) (Up K P) := .right k _ _
  have fx : (P.map (algebraMap k K)).map (σ : K →+* K) = P.map (algebraMap k K) := by rw [Polynomial.map_map]; congr 1; ext; simp
  let s : Up K P →ₐ[AdjoinRoot P] Up K P := ⟨AdjoinRoot.map (σ : K →+* K) _ _ fx.symm.dvd, fun x => RingHom.congr_fun
    (f := (AdjoinRoot.map (σ : K →+* K) _ _ fx.symm.dvd).comp (algebraMap _ _)) (AdjoinRoot.ringHom_ext (by ext; simp [alg_of]) (by simp [alg_root])) x⟩
  let σ' := AlgEquiv.ofBijective s s.bijective
  have e (x : K) : σ' (AdjoinRoot.of _ x) = AdjoinRoot.of _ (σ x) := AdjoinRoot.map_of _ _ _ fx.symm.dvd x
  have e' (n : ℕ) (x : K) : (σ' ^ n) (AdjoinRoot.of _ x) = AdjoinRoot.of _ ((σ ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ih, e]; rfl
  refine ⟨fd, σ', ⟨?_, ?_⟩, e⟩
  · have a := finrank_mul_finrank k (AdjoinRoot P) (Up K P)
    rw [← finrank_mul_finrank k K (Up K P), p.finrank, p'.finrank, mul_comm] at a
    simp only [p, p', AdjoinRoot.powerBasis_dim, natDegree_map] at a
    exact Nat.eq_of_mul_eq_mul_right i.out.natDegree_pos a
  · rw [← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_forall_mem_zpowers gen, orderOf_eq_orderOf_iff]
    refine fun n => ⟨fun h => AlgEquiv.ext fun x => (AdjoinRoot.of (P.map (algebraMap k K))).injective (by rw [← e', h]; rfl), fun h => AlgEquiv.ext fun x => ?_⟩
    refine RingHom.congr_fun (f := (σ' ^ n : Gal(Up K P/AdjoinRoot P))) (g := .id _) (AdjoinRoot.ringHom_ext (RingHom.ext fun y => (e' n y).trans (by rw [h]; rfl)) ?_) x
    rw [← alg_root]; exact (σ' ^ n).commutes _

end GeneralLinearForms.TwistedTrace.Has
