import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne.Measure
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.GaloisCriticalValue
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.CharacterCase.GlobalRankOne
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc Op
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K]

variable {B : Base p} {𝔰 : Fam.Source B} [Algebra B.F₀ K] [IsScalarTower B.F₀ K Qb] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {X : Op.Frame 𝔰.Q K 𝒦} {g : P → GQ} {t : Bool}

theorem exists_meas (F : ∀ v, Loc.Model 𝔰.𝔈 (𝒦 v)) (hX : X.Along g) {G : Subgroup GQ} (hG : K.fixingSubgroup = G) (le : G ≤ biquadraticSubgroup B)
    (hΩ : ∀ g ∈ half B t, (halfSystemType B t).Ω g = -𝔰.𝔭.Ω t) : ∃ u : WeightSign B, ∀ S, C.IsLev p G S → ∀ q q' φ φ', q ∉ S → q' ∉ S → q.char ≠ q'.char →
    Z.IsFrob G q φ → Z.IsFrob G q' φ' → ∃ μ : Pole p (Op.Idx F 1) → (FiniteAdeles₈ K)ˣ →₀ Witt p, ∀ χ k, Z.IsChar G S χ → (∀ x ∈ G, ‖χ x ^ 2 - 1‖ < 1) →
      C.IsAlg B.toZ G χ k → (halfSystemType B t).Crit k → (∀ v, (F v).PosOn t .one ((idelic K χ).comp (X.inc v))) ∧ ∀ b : ∀ v, GL (Fin 1) (𝒦 v),
      HasSum (fun α => (μ α).sum (fun y c => c * χ (recip K y)) * X.t F t .one (idelic K χ) (fun v g => Φ₀ (b v * g * 1)) α default default)
        ((1 - χ φ) * (1 - χ φ' / algebraMap ℚ_[p] ℂ_[p] (eps p (ofAbsGaloisRat p φ') : ℤ_[p])) * ((u.u k : ℤ) * (halfSystemType B t).val G S ∅ χ)) := by
  subst hG
  have := X.totallyComplex
  have : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  obtain ⟨u, hu⟩ := exists_sign K.fixingSubgroup_isOpen le hΩ
  refine ⟨u, fun S hS q q' φ φ' hq hq' ne fr fr' => ?_⟩
  obtain ⟨A, hA, un⟩ := exists_aux (p := p) (K := K) ⟨hS.1, hS.2⟩ (mt (hS.2 q) hq) hq' ne
  obtain ⟨Y⟩ := nonempty_zeta (F := F) one_pos 𝔰.𝔭 X
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, RamanujanSelberg.Unif A.q' ϖ := by
    obtain ⟨x, h⟩ := A.q'.valuedAdicCompletion_surjective K (WithZero.exp (-1))
    exact ⟨.mk0 x fun e => WithZero.exp_ne_zero (h.symm.trans (by simp [e])), h⟩
  obtain ⟨μ, hμ⟩ := exists_core X Y A t (idele _ ϖ)
  refine ⟨fun α => (μ α).coeff, fun χ k hχ sm alg cr => ?_⟩
  obtain ⟨f, fG, av, fw⟩ := (Fam.hasWt_zero_iff (B := B) (χ := 1) (fun _ h => (le h).1) K.fixingSubgroup_isOpen).2
    ⟨⟨continuousOn_const, rfl, by simp, by simp⟩, 1, by simp⟩
  have hf : Fam.IsBasic B .one f := ⟨fun _ h => (le (fG.le h)).1, fun _ h => (le (fG.le h)).2, av.rank, fw⟩
  have hw : Fam.HasWt B f.G χ k := fG ▸ alg
  have c := hX.isCrit (s := t) Nat.one_pos hf fG hw (by
    rw [Fam.Crit, type_eq]; exact ⟨fun g => (cr g).2, fun g h => not_lt.1 (mt (cr g).1 h)⟩)
  have c : X.IsCrit t .one (idelic K χ) f (Fam.twist B f χ) := by
    obtain ⟨a, b, c, d, e⟩ := c
    rw [show (𝔰.𝒱 .one).wt = fun _ => 0 from funext fun (i : Fin 1) => by obtain rfl := Fin.eq_zero i; exact 𝔰.basic .one Nat.one_pos _] at b c d
    exact ⟨a, b, c, d, e⟩
  obtain ⟨id, ev⟩ := idelic_spec (K := K) (Fam.HasWt.isChar (B := B) alg)
  have H v : f.H B.ι v = 1 - .X := by simp [Z.Form.H, (C.trivial_euler av v).2]
  have tw := Fam.Aut.isTwist hw
  have np := mt (hS.2 q') hq'
  have eφ := id.frob _ _ un (hχ.unr _ hq') _ _ fr' hϖ
  refine ⟨fun v => ⟨c.alg v, fun i => (c.crit v _ 0).2 (by simp)⟩, fun b => hs_congr (hμ _ _ _
    (isTwist_idelic A.finite A.sub { hχ with unr := fun v h => hχ.unr v fun k => h (hA.ge (.inl k)) })
    (fun y => by rw [ev]; exact sm _ (recip K y).2) c (fun w => ?_) ?_ b) (fun α => congrArg (· * _) ?_) ?_⟩
  · obtain ⟨v, rfl⟩ := C.Zeta.place_surjective_of_field (F := K) w
    rw [eulerAt_eq fG (v := v) (w := C.Zeta.pl K v) rfl, 𝔰.ι_eq]; exact H v
  · rw [eulerAt_eq (tw.field.trans fG) un, 𝔰.ι_eq, eφ, ← Z.Form.H, Fam.twist_H hf.le_E hw np (fG ▸ hχ.unr _ hq') (fG ▸ fr'), H]; simp
  · simp only [← ev]; exact MonoidAlgebra.lift_apply ..
  rw [𝔰.ι_eq, hu _ χ k _ (tw.field.trans fG) ⟨c.wt'.2.1, tw.field ▸ hw.isChar, by simpa [H, tw.field] using tw.frob⟩
    (by simp [Fam.twist_wt hf.le_E hw, fw]) cr, hA, (good B t).val_norm alg cr hS hχ (Set.empty_subset _) hq fr, div_eq_mul_inv, eps_frob un np fr', eφ]
  ring
end ArtinSoluble.L.CharacterCase.GlobalRankOne
