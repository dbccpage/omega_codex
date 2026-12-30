import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.MultivectorRatioHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TameFreeQuotients
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology IsLocalRing
variable {p : ℕ} [Fact p.Prime] {G H Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A] [FiniteDimensional C A] [IsLocalRing A]
  {E : Edge p G} {ι : Λ →+* A}

namespace ResidualNonvanishing
variable [NormedAlgebra ℚ_[p] C] {D : Edge p H} {π : H →ₜ* G} (h : D.IsHom E π) {x : D.𝔸 Λ}

theorem exists_ne (hι : IsPoint ι) (hx : x.IsOver) (prim : (Edge.map h (.id Λ) x).Primitive) (χ : Chars H C) :
    ∀ᶠ ψ in E.near C, ∃ ν : Chars G C, (∀ d ∈ E.D, ν d = 1) ∧ D.val ι x (χ * (ψ * ν).comp π) ≠ 0 := by
  let f := algebraMap Λ (Iwasawa Λ H)
  have : IsLocalHom f := inferInstance
  have pt := hι.isPoint_evHom (p := p) χ
  let η := (Iwasawa.of Λ (G := H)).toHomUnits
  have hη (g) : (η g : Iwasawa Λ H) - 1 ∈ maximalIdeal _ := by rw [Iwasawa.maximalIdeal_eq (p := p)]; exact Iwasawa.of_sub_one_mem_adicIdeal _ g
  have o : (D.spec f x).IsOver := Edge.isOver_map _ _ hx
  have o' := D.isOver_twist η hη o
  have pr : (Edge.map h (.id _) (D.twist η hη (D.spec f x))).Primitive := fun k => (E.primitive_spec f).2 prim <| by
    have := sub_mem k (Ideal.le_radical ((Edge.extends_map (.id _) h).mem (D.twist_sub_mem η hη (D.spec f x))))
    rwa [map_sub, sub_sub_cancel, ← Edge.spec_map] at this
  filter_upwards [E.exists_val_ne_zero (C := C) pt (Edge.isOver_map _ _ o') pr, E.eventually_mul_ball ((D.val_map (C := C) pt h (.id _) o').and
    ((h.tendsto C).eventually ((D.val_twist pt η hη χ (fun g => ev_of ι g χ) o).and
      ((D.tendsto_mul χ).eventually (D.val_map pt D.isHom_id f hx))))) zero_lt_one] with ψ ⟨ν, _, hν, ne⟩ k
  obtain ⟨a, b, c⟩ := k ν (Chars.mem_ball_of_eq_one le_rfl hν)
  rw [a, RingHom.comp_id, b, c, show (hι.evHom χ).comp f = ι from RingHom.ext fun a => ev_algebraMap ι a χ] at ne
  exact ⟨ν, hν, ne⟩

theorem exists_unit (hι : IsPoint ι) (hx : x.IsOver) (prim : (Edge.map h (.id Λ) x).Primitive) (χ : Chars H C) :
    ∀ᶠ ψ in E.near C, ∃ ν : Chars G C, (∀ d ∈ E.D, ν d = 1) ∧ IsUnit (D.val ι x (χ * (ψ * ν).comp π)) := by
  obtain ⟨r, j, nil⟩ := AnalyticCoordinates.exists_res C A
  let l := r.toLinearMap.toContinuousLinearMap
  have unit {a : A} (h : r a ≠ 0) : IsUnit a := by
    simpa using (IsNilpotent.neg ⟨j, nil a⟩).isUnit_add_left_of_commute (h.isUnit.map (algebraMap C A)) (.all _ _)
  have pt : IsPoint (r.toRingHom.comp ι) := let ⟨M, ρ, a, b, h⟩ := hι
    ⟨‖l‖ * M, ρ, a, b, fun k x m => (l.le_opNorm_of_le (h k x m)).trans_eq (mul_assoc _ _ _).symm⟩
  have e : ∀ᶠ χ in D.near C, r (D.val ι x χ) = D.val (r.toRingHom.comp ι) x χ := by
    obtain ⟨c, m, b, hb⟩ := hx
    filter_upwards [D.eventually_conv hι c, D.eventually_conv pt c] with χ a k
    exact ((Bdry.Conv.hasSum a hb).map r l.continuous).unique ((Bdry.Conv.hasSum k hb).congr_fun fun n => by
      rw [Function.comp_apply, map_smul, hι.map_ev r l.continuous])
  filter_upwards [exists_ne h pt hx prim χ, E.eventually_mul_ball ((h.tendsto C).eventually ((D.tendsto_mul χ).eventually e)) zero_lt_one]
    with ψ ⟨ν, hν, ne⟩ k using ⟨ν, hν, unit ((k ν (Chars.mem_ball_of_eq_one le_rfl hν)).trans_ne ne)⟩

include h in
theorem frequently_P [NormedAlgebra (PadicAlgCl p) C] {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]
    {loc : ∀ v, (K v)ˣ →ₜ* H} (hl : ∀ v, Blk.IsLocal D (loc v)) (hℓ : ∀ g, E.ℓ (π g) = D.ℓ g) (W : Basic) (χ : Chars H C) :
    ∃ᶠ ψ in E.near C, ∀ ν : Chars G C, (∀ d ∈ E.D, ν d = 1) → ∏ v, W.P p ((χ * (ψ * ν).comp π).comp (loc v)) ≠ 0 := by
  choose e he using hl
  obtain ⟨a, ha⟩ : ∃ a : C, ∀ v (σ : Emb p (K v)) j, ∀ i ∈ Finset.Ico (W.wt j) W.top, wt (χ.comp (loc v)) σ + e v • a + i ≠ 0 :=
    Eventually.exists (f := cofinite) (eventually_all.2 fun v => eventually_all.2 fun σ => eventually_all.2 fun _ => (eventually_all_finset _).2 fun i _ =>
      (((add_left_injective (i : C)).comp (add_right_injective (wt (χ.comp (loc v)) σ))).comp (MulAction.injective (e v))).tendsto_cofinite.eventually
        (eventually_cofinite_ne 0))
  obtain ⟨δ, hδ⟩ := Chars.exists_char_padicLog_eq (p := p) (l := fun g => (E.ℓ g).toAdd • a) ((continuous_toAdd.comp E.ℓ.continuous).smul continuous_const)
    (by simp [add_smul])
  obtain ⟨ζ⟩ : Nonempty (Roots p C) := inferInstance
  refine (E.tendsto_θ_mul ζ δ).frequently (.of_forall fun n ν hν => ?_)
  simp only [Basic.P, Basic.poly, Finset.prod_ne_zero_iff]
  intro v _ σ _ _ _ i hi
  rw [show ∀ a b : Chars H C, (a * b).comp (loc v) = a.comp (loc v) * b.comp (loc v) from fun _ _ => rfl,
    wt_mul, wt_of_log_norm (δ := ((E.θ ζ n * δ * ν).comp π).comp (loc v)) (a := e v • a)]
  · exact ha v σ _ i hi
  filter_upwards [(Units.continuous_val.tendsto (1 : (K v)ˣ)).eventually (eventually_norm_sub_lt _ one_pos)] with u hu
  have z (g) : P.padicLogarithm (E.θ ζ n g : C) = 0 := by simpa [Chars.logForm] using Chars.logForm_of_finOrder (.single g (1 : C)) (E.isOfFinOrder_θ ζ n)
  rw [algebraLog_eq_padicLog]
  change P.padicLogarithm ((E.θ ζ n (π (loc v u)) : C) * δ (π (loc v u)) * ν (π (loc v u))) = _
  rw [hν _ (h.1 _ (he v u hu).1), Units.val_one, mul_one, (HasLog.of_compact p _ _).padicLog_mul (.of_compact p δ _),
    z, zero_add, (hδ _).1, hℓ, (he v u hu).2, smul_assoc, smul_comm]

end ResidualNonvanishing

open Fam hiding Generic decompositionEmbedding₂ twist
variable {B : Base p} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {V : Values B W} {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)]
  [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {X : Forms B W L Λ} {𝔏 : Locals p} {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {ν : Ch L}

theorem Multivector.frequently_unit (Z : Multivector C V 𝔏 X ν ι η) (wide : Wide B X.S₀ ν S)
    {π : Cl L.toSubgroup S →ₜ* G} (h : (edge B L S).IsHom E π) (hℓ : ∀ g, E.ℓ (π g) = (edge B L S).ℓ g)
    (prim : ∀ t, (Edge.map h (.id Λ) (V.Θ X ν S t)).Primitive) (χ : Chars (Cl L.toSubgroup S) C) : ∃ᶠ ψ : Chars G C in E.near C, ∀ t,
      IsUnit (Z.z S (χ * ψ.comp π) _ (hPos (fun v : B.PrimesAboveP L => 𝔏.Bd v.K) t (blk (base W ν η) (localToClassGroup B L S) (χ * ψ.comp π)))) := fun no => by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨s, -, hs⟩ := Z.boundary wide fun t => Edge.primitive_of_map _ _ (prim t)
  have o := (Z.hasΘ S wide).2
  refine ResidualNonvanishing.frequently_P h (loc := localToClassGroup B L S) fits_edge.isLocal hℓ W χ ?_
  filter_upwards [ResidualNonvanishing.exists_unit h Z.point ((o false).mul (o true)) (by rw [map_mul, E.primitive_mul]; exact ⟨prim _, prim _⟩) χ,
    E.eventually_mul_ball (no.and ((h.tendsto C).eventually (((edge B L S).tendsto_mul χ).eventually
      ((hs S subset_rfl wide).2.and ((edge B L S).val_mul Z.point (o false) (o true)))))) zero_lt_one] with ψ ⟨μ, hμ, un⟩ k ne
  obtain ⟨no, ⟨a, b⟩, c⟩ := k μ (Chars.mem_ball_of_eq_one le_rfl hμ)
  have us := (ne μ hμ).isUnit.map (algebraMap C A)
  rw [← a, IsUnit.prod_univ_iff] at us
  rw [c, IsUnit.mul_iff] at un
  refine no fun t => ?_
  rw [b, Algebra.smul_def]
  exact (us t).mul (((Units.isUnit _).map _).mul (by cases t; exacts [un.1, un.2]))

end ArtinSoluble.L.Multivectors
