import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Johnson
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.RankOne
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.UniversalCocycle

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility.UniversalCocycle

open Characters Matrix Module

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
  {P D : Type} [Group P] [AddCommGroup D] [Module ℤ_[p] D] {L W : Subgroup Φ.group}
  {π : P →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  (M : UniversalCocycle π σ D) (hL : derived Φ.kernel 1 ≤ L)

def toClass : M.functionals →ₗ[ZMod p] DualModule Φ := restrict hL ∘ₗ M.character

theorem finrank_ker_toClass_le (h : IsOpenIn L Φ.kernel) :
    finrank (ZMod p) (LinearMap.ker (M.toClass hL)) ≤ 2 * g := by
  have := finite_characters h
  exact (LinearMap.finrank_le_finrank_of_injective
    (f := M.character.restrict (p := LinearMap.ker (M.toClass hL)) (q := LinearMap.ker (restrict hL))
      fun _ h => h) fun _ _ e => Subtype.ext (M.character_injective (Subtype.mk.inj e))).trans
    (finrank_ker_restrict_le hL h)

variable {C : Subgroup Φ.group} {Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)} {c : Φ.group}
  (hQ : L ≤ Φ.kernel) (hZ : IsStableSpace C σ Z) (hC : c ∈ C)
  (hσ : ∀ x : L, ∃ hx : c * x * c⁻¹ ∈ L, σ ⟨_, hx⟩ = σ x)

include hQ hZ hC hσ

theorem johnson_mem_inducedAlgebra [W.Normal] (hp : p ≠ 2)
    (hW : IsOpenIn W (derived Φ.kernel 1)) (hc : c ∈ magnusKernel Φ W) {a : P} {ξ : PadicAlgCl p}
    (ha : π a = ξ • 1) {j : ℕ} (hξ : IsPrimitiveRoot (ξ ^ j) p) {s : DualModule Φ}
    (hs : ∀ u : derived Φ.kernel 1, u.1 ∈ W →
      ∃ m : ℕ, m = s u ∧ σ (Subgroup.inclusion hL u) = ξ ^ m • 1) :
    johnson c s ∈ inducedAlgebra (M.residualOperators (Z.comap (cocycleSpace σ).subtype))
      (M.toClass hL) := by
  have ht : ξ - 1 ≠ 0 := fun h => hξ.ne_one (Fact.out : p.Prime).one_lt (by rw [sub_eq_zero.1 h, one_pow])
  let τ : D →+ D := (M.act a - 1).toAddMonoidHom
  have hτ (d z) : M.toHom (τ d) z = (ξ - 1) • M.toHom d z := by
    change M.toHom (M.act a d - d) z = _
    rw [map_sub, LinearMap.sub_apply, M.toHom_act, ha, smul_mulVec, one_mulVec, sub_smul, one_smul]
  choose m hm hm' using fun u : W => hs (Subgroup.inclusion hW.le u) u.2
  let i := Subgroup.inclusion (hW.le.trans hL)
  have hy : HasDefect τ (fun u => M.cocycle (i u))
      fun u v => ∑ l ∈ .range (m u), M.act (a ^ l) (M.cocycle (i v)) := by
    refine ⟨fun d d' h => M.ext_apply fun z => smul_right_injective _ ht (by simp only [← hτ, h]),
      fun d => ?_, fun ℓ => (M.continuous ℓ).comp (continuous_inclusion (hW.le.trans hL)),
      fun u v => ?_⟩
    · obtain ⟨k, hk, e⟩ := exists_eq_sq_mul hp hξ
      have mem (l : ℕ) := pow_mem (Algebra.self_mem_adjoin_singleton ℤ ξ) l
      obtain ⟨f, hf⟩ := M.exists_toHom_eq_smul ha (k := (∑ l ∈ .range j, ξ ^ l) ^ 2 * k)
        (mul_mem (pow_mem (sum_mem fun l _ => mem l) 2) (Algebra.adjoin_singleton_le (mem j) hk))
      refine ⟨f d, M.ext_apply fun z => ?_⟩
      rw [hτ, hτ, hf, map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul (PadicAlgCl p), e,
        ← geom_sum_mul, smul_smul, smul_smul]
      congr 1
      ring
    · have : π (a ^ m u) = σ (i u) := by rw [map_pow, ha, smul_pow, one_pow]; exact (hm' u).symm
      have e := LinearMap.congr_fun (mul_geom_sum (M.act a) (m u)) (M.cocycle (i v))
      simp only [End.mul_apply, LinearMap.sum_apply, ← map_pow] at e
      rw [map_mul, M.cocycle_mul this, add_assoc]
      exact congrArg _ (eq_add_of_sub_eq' e.symm)
  have hw (x : L) := mem_centralizerModulo.1 hc x (hQ x.2)
  choose e he using fun x : L => hy.exists_eq hW
    (w := ⟨_, normalFrattini_le (hW.isClosed (isClosed_derived_kernel Φ 1)) (hw x)⟩) (hw x)
  obtain ⟨T, hT, hTe⟩ := M.exists_operator (Z := Z)
    (Profinite.restrict (Profinite.conjMap c) fun x hx => (hσ ⟨x, hx⟩).1) (fun x => (hσ x).2)
    (hZ.conj c hC fun x hx => (hσ ⟨x, hx⟩).1) (ξ - 1)⁻¹ e fun x z => by
      rw [eq_inv_smul_iff₀ ht, ← hτ, ← he, M.toHom_cocycle]
      rfl
  refine ⟨M.residual hT, ⟨T, hT, fun _ _ => rfl⟩, fun ℓ => Characters.ext fun u => ?_⟩
  refine (congrArg ℓ.1 (hTe (Subgroup.inclusion hL u))).trans <|
    (hy.apply_eq_johnson hW hc ℓ.1 (fun d => (map_sub ℓ.1 _ _).trans (sub_eq_zero.2 (ℓ.2 a d))) s
      (M.toClass hL ℓ) 0 0 (fun u v => ?_) (u := u) rfl (he (Subgroup.inclusion hL u))).trans (by simp)
  simp only [map_sum, ℓ.2 _ _, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hm, map_zero,
    Characters.zero_apply, mul_zero, add_zero]
  rfl

theorem exists_toClass_eq_johnson (hc : c ∈ magnusKernel Φ (derived Φ.kernel 1)) {s : DualModule Φ}
    {t : P → ZMod p} (hs : ∀ u, ∃ a, π a = σ (Subgroup.inclusion hL u) ∧ t a = s u) {y : M.functionals}
    {y' : D →+ ZMod p} (hy : ∀ a d, y' (M.act a d) = y' d + t a * y.1 d) :
    ∃ T ∈ M.operators (Z.comap (cocycleSpace σ).subtype), ∃ ℓ : M.functionals,
      (∀ d, ℓ.1 d = y' (T d)) ∧ M.toClass hL ℓ = johnson c s (M.toClass hL y) := by
  obtain ⟨T, hT, hTe⟩ := M.exists_operator (Z := Z)
    (Profinite.restrict (Profinite.conjMap c) fun x hx => (hσ ⟨x, hx⟩).1) (fun x => (hσ x).2)
    (hZ.conj c hC fun x hx => (hσ ⟨x, hx⟩).1) 1 _
    fun x z => (M.toHom_cocycle _ z).trans (one_smul _ _).symm
  have zero : M.residual hT y = 0 := M.character_injective <| Characters.ext fun x => by
    have hw := (M.toClass hL y).proPFrattini_le_ker (isClosed_derived_kernel Φ 1)
      (mem_magnusKernel.1 hc x (hQ x.2))
    exact (congrArg y.1 (hTe x)).trans
      ((Characters.mem_ker (M.toClass hL y) (x := ⟨_, (isOpenIn_ker _).le hw⟩)).1 hw)
  have cup : IsCupPrimitive s (M.toClass hL y) fun u => y' (M.cocycle (Subgroup.inclusion hL u)) := by
    refine ⟨(M.continuous y').comp (continuous_inclusion hL), fun u v => ?_⟩
    obtain ⟨a, ha, e⟩ := hs u
    simp only [map_mul, M.cocycle_mul ha, map_add, hy, e, add_assoc]
    rfl
  refine ⟨T, hT, ⟨y'.comp T.toAddMonoidHom, fun a d => ?_⟩, fun _ => rfl, Characters.ext fun u =>
    (congrArg y' (hTe (Subgroup.inclusion hL u))).trans (johnson_apply_eq hc cup u).symm⟩
  change y' (T _) = y' (T d)
  rw [M.apply_act hT, hy, show y.1 (T d) = 0 from congrArg (·.1 d) zero, mul_zero, add_zero]

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility.UniversalCocycle
