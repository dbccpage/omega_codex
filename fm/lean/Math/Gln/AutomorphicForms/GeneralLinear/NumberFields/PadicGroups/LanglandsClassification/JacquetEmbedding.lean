import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.FlathLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Exponents

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace JacquetInducedEmbedding
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {L : Place v} {h : m + m' = n} {c : ℂ} {J J' : Type} [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
theorem half_mul_sqrtDelta (L : Place v) (h : m + m' = n) : half v n m * sqrtDelta (blockScalarDiagonal m L.ϖ : GLv v m) (1 : GLv v m') = 1 := by
  have := sqrtDelta_dia_uniformizer (m := m) (m' := m') L.unif le_rfl m'.zero_le
  rw [partialScalar_zero] at this
  rw [this, half, ← h, Nat.add_sub_cancel_left, ← zpow_natCast, ← zpow_add₀ (by simp [Real.sqrt_eq_zero', q_pos])]
  simp
section
variable {π : Adm v n} {ℓ : π.V →ₗ[ℂ] J}
theorem eigenmap_comp {k} (H : π.Eigenmap L k c ℓ) (f : J →ₗ[ℂ] J') : π.Eigenmap L k c (f ∘ₗ ℓ) :=
  ⟨H.1, fun x => ⟨fun u hu => congrArg f ((H.2 x).1 u hu), by simpa using congrArg f (H.2 x).2⟩⟩
theorem eigenmap_pull {k} {σ : Adm v n} (H : π.Eigenmap L k c ℓ) (f : σ.V →ₗ[ℂ] π.V) (hf : ∀ g x, f (σ.ρ g x) = π.ρ g (f x)) : σ.Eigenmap L k c (ℓ ∘ₗ f) :=
  ⟨H.1, fun x => by simpa only [LinearMap.comp_apply, hf] using H.2 _⟩
theorem eigenmap_blocks (H : π.Eigenmap L m c ℓ) {g a b} (B : Blocks h g a b) (x) : ℓ (π.ρ g x) = ℓ (π.ρ (bd h (a, b)) x) := by
  rw [← (H.2 (π.ρ (bd h (a, b)) x)).1 _ B.left, ← rep_mul, inv_mul_cancel_right]
theorem eigenmap_of_jacquet (L : Place v) {τ : Irr v m} {τ' : Irr v m'} {ℓ} (H : π.IsJacquet h τ τ' ℓ) : π.Eigenmap L m (τ.central L.ϖ) ℓ :=
  ⟨τ.central_ne_zero _, fun x => ⟨fun u hu => by rw [H _ _ _ _ (blocks_one_one.2 hu), levi_one]; rfl, by
    rw [dia_eq_blockDiagonal_left h le_rfl, H _ _ _ _ (blocks_bd ..), levi_eq, LinearMap.smul_apply, smul_smul, half_mul_sqrtDelta L h, one_smul, map_one,
      show τ.ρ (blockScalarDiagonal m L.ϖ) = τ.central L.ϖ • 1 from LinearMap.ext (τ.scalarMatrix_action_eq_central_smul _), TensorProduct.map_smul_left, TensorProduct.map_one]; rfl⟩⟩
end
variable (π : Irr v n)
variable (h) in
def res : Representation ℂ (GLv v m × GLv v m') π.V where
  toFun p := (sqrtDelta p.1 p.2)⁻¹ • π.ρ (bd h p)
  map_one' := by rw [map_one, map_one, sqrtDelta_unit (by simp) (by simp), inv_one, one_smul]
  map_mul' p p' := by rw [map_mul, map_mul, Prod.fst_mul, Prod.snd_mul, sqrtDelta_mul, mul_inv, smul_mul_smul_comm]
variable {π} {ρ : Representation ℂ (GLv v m × GLv v m') J} {ℓ : π.V →ₗ[ℂ] J} (H : π.Eigenmap L m c ℓ) (hs : Function.Surjective ℓ) (hρ : ∀ p x, ℓ (res h π p x) = ρ p (ℓ x))
include H hρ
theorem apply_blocks {g a b} (B : Blocks h g a b) (x) : ℓ (π.ρ g x) = sqrtDelta a b • ρ (a, b) (ℓ x) := by
  rw [eigenmap_blocks H B, ← hρ, ← map_smul]
  exact congrArg ℓ (smul_inv_smul₀ (sqrtDelta_ne_zero a b) _).symm
theorem apply_level {e : Level v} {a b} (ha : a ∈ e.grp m) (hb : b ∈ e.grp m') (x) : ℓ (π.ρ (bd h (a, b)) x) = ρ (a, b) (ℓ x) := by
  rw [apply_blocks H hρ (blocks_bd ..), sqrtDelta_unit (Level.norm_det ha) (Level.norm_det hb), one_smul]
include hs
theorem finitely_generated : ∃ s : Set J, s.Finite ∧ generated ρ s = ⊤ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.V)
  refine ⟨_, (π.smooth.finite_orbit Pairs.isCompact_integralGL₇ x).image ℓ, sub_eq_top.2 (hs.forall.2 fun y => ?_)⟩
  rw [← Submodule.mem_comap, π.submodule_eq_top (S := Submodule.comap _ _) hx fun g => ?_]
  · trivial
  · obtain ⟨y, a, b, B, κ, hκ, rfl⟩ := iwasawa_blocks h g
    rw [Submodule.mem_comap, rep_mul, apply_blocks H hρ B]
    exact Submodule.smul_mem _ _ (Subrepresentation.apply_mem_toSubmodule _ _ (mem_generated ⟨_, ⟨κ, hκ, rfl⟩, rfl⟩))
theorem pair (i : ρ.IsIrreducible) : Pair (ρ.comp (.inl _ _)) (ρ.comp (.inr _ _)) := by
  have k a b x : ρ (a, 1) (ρ (1, b) x) = ρ (a, b) x := by simp [← rep_mul]
  have s y : ∃ e : Level v, ∀ a ∈ e.grp m, ∀ b ∈ e.grp m', ρ (a, b) y = y := by
    obtain ⟨x, rfl⟩ := hs y
    exact (π.exists_level x).imp fun e he a ha b hb => by rw [← apply_level H hρ ha hb, he _ (bd_mem_grp.2 ⟨ha, hb⟩)]
  refine ⟨fun a b x => by simp [← rep_mul], smooth_iff_level.2 fun y => (s y).imp fun e he a ha => he a ha 1 Level.one_mem,
    smooth_iff_level.2 fun y => (s y).imp fun e he => he 1 Level.one_mem, fun S x hx hS => eq_top_iff.2 fun y _ => ?_,
    fun e => Submodule.finiteDimensional_of_le (S₂ := (π.fixed e).map ℓ) (hs.forall.2 fun x hx => JacquetExponents.jacquet e H fun g hg => ?_)⟩
  · obtain ⟨ν, rfl⟩ := (isIrreducible_iff_comb.1 i).2 x hx y
    exact comb_mem fun g _ => k g.1 g.2 x ▸ hS _ _
  · obtain ⟨a, b, rfl⟩ := exists_bd h hg.2
    have ⟨ha, hb⟩ := bd_mem_grp.1 hg.1
    rw [apply_level H hρ ha hb, ← k]
    exact (congrArg _ (hx.2 b hb)).trans (hx.1 a ha)
end JacquetInducedEmbedding
open JacquetInducedEmbedding JacquetExponents

theorem s_jacquet {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_jacquet L := by
  intro n m m' h π c pos pos' e
  obtain ⟨l, l0, hl⟩ := (functional e.1).1 e
  let N : Subrepresentation (res h π) := ⟨⨅ l ∈ {l : Module.Dual ℂ π.V | π.Eigenmap L m c l}, LinearMap.ker l, fun p x => by
    simp only [Submodule.mem_iInf]
    exact fun hx l a => Submodule.smul_mem _ _ (hx _ (eigenmap_move a (bd_mem_diagBlocks h p.1 p.2)))⟩
  have eq {x y} : N.toSubmodule.mkQ x = N.toSubmodule.mkQ y ↔ ∀ l : Module.Dual ℂ π.V, π.Eigenmap L m c l → l x = l y := by simp [Submodule.Quotient.eq, N, sub_eq_zero]
  have H : π.Eigenmap L m c N.toSubmodule.mkQ := ⟨hl.1, fun x => ⟨fun u hu => eq.2 fun l a => (a.2 x).1 u hu, by
    rw [← map_smul, ← map_smul]
    exact eq.2 fun l a => by simpa using (a.2 x).2⟩⟩
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 l0
  have : Nontrivial (π.V ⧸ N.toSubmodule) := ⟨_, _, fun i => hx ((eq.1 i l hl).trans (map_zero l))⟩
  obtain ⟨s, a, b⟩ := finitely_generated (ρ := quotRep N) H N.toSubmodule.mkQ_surjective fun _ _ => rfl
  obtain ⟨S, hS⟩ := exists_coatom a b
  have H := eigenmap_comp H S.toSubmodule.mkQ
  have hs := S.toSubmodule.mkQ_surjective.comp N.toSubmodule.mkQ_surjective
  have := (isIrreducible_iff.1 (irreducible_quot hS)).1
  obtain ⟨τ, τ', F, hF⟩ := (pair H hs (fun _ _ => rfl) (irreducible_quot hS)).flath pos pos'
  have j : π.IsJacquet h τ τ' (F.toLinearMap ∘ₗ S.toSubmodule.mkQ ∘ₗ N.toSubmodule.mkQ) := fun g a b x B => by
    rw [LinearMap.comp_apply, apply_blocks (ρ := quotRep S) H (fun _ _ => rfl) B, map_smul]
    exact congrArg _ ((congrArg F (by simp [← rep_mul])).trans (hF a b _))
  obtain ⟨y, hy⟩ := exists_ne (0 : _ ⧸ S.toSubmodule)
  obtain ⟨y, rfl⟩ := hs y
  have hy := F.map_ne_zero_iff.2 hy
  exact ⟨τ, τ', ⟨_, DFunLike.ne_iff.2 ⟨y, hy⟩, j⟩, (exponent_top τ).2 (smul_left_injective ℂ hy (((eigenmap_comp H _).2 y).2.symm.trans ((eigenmap_of_jacquet L j).2 y).2))⟩

end GeneralLinearForms.LocalBijection
