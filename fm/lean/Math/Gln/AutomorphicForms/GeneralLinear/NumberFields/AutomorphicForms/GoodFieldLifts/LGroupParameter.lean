import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.RestrictionOfScalars
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.GlobalParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.LGroup

open NumberField Filter RamanujanSelberg Matrix Topology
open GaussianFoundations.Motives (Qbar)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel.Par
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.GoodFieldModel.LLifts
open GeneralLinearForms.Twisted.Par (right_pow trace_conj)
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N]

structure Global (M : Model) (D : Datum K N) where
  P : M.H K →* D.L
  y₀ : M.Z
  y : ∀ i, D.X i → M.Z
  ψ : ∀ i, C(M.H (D.E i), ℂ)
  hy₀ : ∀ a, M.gal y₀ (M.ε K a) = M.ε N (algebraMap K N a)
  hy : ∀ i x a, M.gal (y i x) (M.ε _ a) = M.ε N (D.em i x a)
  tr : ∀ i, M.Tr (ψ i) (D.δ i)
  right : ∀ u a, M.ε N ((P u).right a) = M.gal (y₀ * u * y₀⁻¹) (M.ε N a)
  left : ∀ u i x, (P u).right • x = x → ((P u).left i x).val.trace = extend (ψ i) ((y i x)⁻¹ * (y₀ * u * y₀⁻¹) * y i x)
  sys : ∀ m (r : D.L →* UnitaryMatrixGroup₂ m), IsContinuousOnDual r → ∃ φ γ, M.Tr φ γ ∧ ∀ u, φ u = (r (P u)).val.trace

theorem exists_gal [IsGalois K N] (M : Model) : ∃ s : M.H K →* Gal(N/K), ∀ u a,
    M.ε N (s u a) = M.gal (y M ((M.ε N).comp (algebraMap K N)) * u * (y M ((M.ε N).comp (algebraMap K N)))⁻¹) (M.ε N a) := by
  let : Algebra K Qbar := ((M.ε N).comp (algebraMap K N)).toAlgebra
  let : Algebra N Qbar := (M.ε N).toAlgebra
  have : IsScalarTower K N Qbar := .of_algebraMap_eq fun _ => rfl
  exact ⟨(AlgEquiv.restrictNormalHom N).comp (σ M K), fun u a => (σ M K u).restrictNormal_commutes N a⟩

theorem exists_global [IsGalois K N] (M : Model) (R : M.Rules) (D : Datum K N) (gK : GoodField K) (ok : ∀ i, IsGoodFieldOrRankOne (D.δ i)) : Nonempty (Global M D) := by
  obtain ⟨s, hs⟩ := exists_gal (K := K) (N := N) M
  set y₀ := y M ((M.ε N).comp (algebraMap K N))
  choose ψ tψ using fun i => (M.aut (D.E i) _).1 ⟨((R (D.E i)).1.sat _ _ (D.has i)).1, ok i⟩
  choose ρ cρ eρ using fun i => Automorphic.isChar_iff.1 ((R (D.E i)).2.2.1.dim _ _ _ (tψ i) (D.has i)).1
  let Y : ∀ i, D.X i → M.Z := fun i x => y M ((M.ε N).comp (D.em i x))
  let k : ∀ i, D.X i → M.H K → M.H (D.E i) := fun i x u => ⟨(Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i ((s u)⁻¹ • x), (mem M ..).2 fun a => by
    rw [RingHom.comp_apply, ← hs, ← D.embeddingEquivariant, smul_inv_smul]; rfl⟩
  have k_mul : ∀ i x u v, k i x (u * v) = k i x u * k i ((s u)⁻¹ • x) v := fun i x u v => Subtype.ext <| by
    simp only [k, map_mul, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, _root_.mul_inv_rev, mul_smul]
  let P : M.H K →* D.L := .mk' (fun u => ⟨fun i x => ρ i (k i x u), s u⟩) fun u v =>
    SemidirectProduct.ext (funext₂ fun i x => (congrArg (ρ i) (k_mul i x u v)).trans (map_mul ..)) (map_mul ..)
  have lc : IsLocallyConstant s := IsLocallyConstant.iff_isOpen_fiber.2 fun τ => by
    convert (isOpen M ((M.ε N).comp (τ : N →+* N)) (M.ε N)).preimage (f := fun u : M.H K => y₀ * u * y₀⁻¹) (by fun_prop) using 1
    exact Set.ext fun u => AlgEquiv.ext_iff.trans (forall_congr' fun a => by rw [← hs]; exact (M.ε N).injective.eq_iff.symm)
  have cl' : Continuous fun u => (P u).left := continuous_pi fun i => continuous_pi fun x => (cρ i).comp <|
    Continuous.subtype_mk (Continuous.mul (by fun_prop) (lc.comp fun τ => Y i (τ⁻¹ • x)).continuous) _
  refine ⟨P, y₀, Y, ψ, gal_y M _, fun i x => gal_y M _, tψ, hs, fun u i x h => ?_, fun m r cr => ?_⟩
  · have e : (k i x u).1 = (Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i x := by
      simp only [k]; rw [inv_smul_eq_iff.2 (show x = s u • x from h.symm)]
    rw [← e]
    exact (eρ ..).trans (by simp only [extend, (k i x u).2, dite_true])
  · have cP : Continuous (r.comp P) := by
      convert (cr.comp cl').mul (lc.comp fun τ => r (.inr τ)).continuous using 1
      exact funext fun u => (congrArg r (SemidirectProduct.inl_left_mul_inr_right (P u)).symm).trans (map_mul ..)
    let φ : C(M.H K, ℂ) := ⟨fun u => (r (P u)).val.trace, (continuous_subtype_val.comp cP).matrix_trace⟩
    obtain ⟨γ, tφ⟩ := M.sys K φ m (Automorphic.isChar_iff.2 ⟨r.comp P, cP, fun _ => rfl⟩) (.inl gK)
    exact ⟨φ, γ, tφ, fun _ => rfl⟩

variable {M : Model} {D : Datum K N} (G : Global M D)

theorem Global.cy (z g : M.Z) (h : (z * G.y₀)⁻¹ * g * (z * G.y₀) ∈ M.H K) (i) (x : D.X i) (k : ℕ) (hx : (G.P ⟨_, h⟩).right ^ k • x = x) :
    Twisted.cycleEntryTrace (G.P ⟨_, h⟩) i x k = extend (G.ψ i) ((z * G.y i x)⁻¹ * g ^ k * (z * G.y i x)) := by
  rw [← right_pow, ← map_pow] at hx
  rw [Twisted.cycleEntryTrace, ← map_pow, G.left _ i x hx, SubgroupClass.coe_pow, show ((z * G.y₀)⁻¹ * g * (z * G.y₀)) ^ k = (z * G.y₀)⁻¹ * g ^ k * (z * G.y₀) by simpa only [inv_inv] using conj_pow (a := (z * G.y₀)⁻¹)]
  congr 1; simp [mul_assoc]

theorem Global.gal (z g : M.Z) (h : (z * G.y₀)⁻¹ * g * (z * G.y₀) ∈ M.H K) (a : N) :
    M.gal z (M.ε N ((G.P ⟨_, h⟩).right a)) = M.gal (g * z) (M.ε N a) := by
  rw [G.right, ← AlgEquiv.mul_apply, ← map_mul]
  congr 2; simp [mul_assoc]

theorem Global.exact (wr : WreathRulesAndCycleRepresentatives) (w : M.Well) {m} (r : D.L →* UnitaryMatrixGroup₂ m) {φ γ} (tφ : M.Tr φ γ) (eφ : ∀ u, φ u = (r (G.P u)).val.trace) : D.Exact M.fam r γ := fun p t => by
  obtain ⟨z, hz⟩ := Rules.ex M N p t
  have a₀ : M.GivesPadicEmbedding (z * G.y₀) (t.comp (algebraMap K N)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy₀, hz]; rfl
  have a : ∀ i x, M.GivesPadicEmbedding (z * G.y i x) (t.comp (D.em i x)) := fun i x a => by rw [map_mul, AlgEquiv.mul_apply, G.hy, hz]; rfl
  let J : CompletionLanglandsSubgroup (t.comp (algebraMap K N)) →* M.H K := .mk' (fun g => ⟨_, (Rules.mem a₀ g).2 g.2⟩) fun g h => Subtype.ext (by simp [mul_assoc])
  have v : ∀ g : CompletionLanglandsSubgroup (t.comp (algebraMap K N)), D.Value M.fam t g.1 (G.P (J g)) := fun g => ⟨fun b => by
      rw [← hz, ← hz, ← M.usual, ← AlgEquiv.mul_apply, ← map_mul]; exact congrArg _ (G.gal z _ _ b),
    fun i x k h => by
      beta_reduce
      rw [w _ _ _ (G.tr i), Rules.eq (a i x) (G.tr i).1.choose_spec.map_conj, map_pow]; exact G.cy z _ _ i x k h⟩
  refine ⟨⟨G.P.comp J, v⟩, fun g A hA => ?_⟩
  have hg : g ∈ CompletionLanglandsSubgroup (t.comp (algebraMap K N)) := Subgroup.mem_iInf.2 fun b => (hA.1 _).symm.trans (congrArg t (A.right.commutes b))
  have e : (G.P (J ⟨g, hg⟩)).right = A.right := AlgEquiv.ext fun b => t.injective (((v ⟨g, hg⟩).1 b).trans (hA.1 b).symm)
  beta_reduce
  rw [← trace_conj r ((wr.1 ..).conj _ _ e fun i x k h => ((v ⟨g, hg⟩).2 i x k h).trans (hA.2 i x k (e ▸ h)).symm), ← eφ, w _ _ _ tφ,
    Rules.eq a₀ tφ.1.choose_spec.map_conj]
  exact dite_eq_left (J ⟨g, hg⟩).2

end GeneralLinearForms.GoodFieldModel.Par

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open QuaternionForms (WeilGroup)

def Always (P : ∀ {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N], Datum K N → Prop) : Prop :=
  ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N), GoodField K → (∀ i, IsGoodFieldOrRankOne (D.δ i)) → P D

def Global (R : Family) : Prop := Always fun D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m), IsContinuousOnDual r → ∃ γ, IsWeaklyAutomorphic γ ∧ (∀ Y, Has Y γ → Y.rank = m) ∧ D.Exact R r γ

def Bridge (R : Family) : Prop := Always fun {K N} _ _ _ _ _ D => ∀ (p : Nat.Primes) (t : N →+* PadicAlgCl p) Q a (j : ℕ) (g : LG p) (G : D.L), PlaceOf t Q → D.Good Q a →
  WeilGroup.deg g.1 = primeDegreeK (Q.under (𝓞 K)) * j → ActsAs₂ t g G.right → (D.Value R t g G ↔ D.Cls Q a j G)

theorem s_par {M : Model} (h : GoodFieldModelHypotheses M) : Global M.fam := fun K N _ _ _ _ _ _ D gK ok m r cr => by
  obtain ⟨G⟩ := Par.exists_global M h.rules D gK ok
  obtain ⟨φ, γ, tφ, eφ⟩ := G.sys m r cr
  exact ⟨γ, ((M.aut K γ).2 ⟨φ, tφ⟩).1, fun Y hY => by simpa [eφ] using ((h.rules K).2.2.1.dim _ _ _ tφ hY).2.symm, G.exact wreathRulesAndCycleRepresentatives_holds h.well r tφ eφ⟩

end GeneralLinearForms.GoodFieldModel
