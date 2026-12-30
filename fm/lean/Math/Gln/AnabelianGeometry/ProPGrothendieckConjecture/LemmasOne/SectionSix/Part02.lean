import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part07

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {r r' : ℕ} {S : Sv Λ.P r} {S' : Sv Λ.P r'}
theorem r_key (c c' : ℂ_[l]) (e e' : S.Z) (x) (o : ∀ γ, po (S.C.co (S.C.h x)) γ = c * Λ.P.θ (S.V.lg γ e) + c' * Λ.P.θ (S.V.lg γ e')) : S.C.h x = S.C.c c * lg0 S e + S.C.c c' * lg0 S e' := by
  have hc : ∀ c x, S.C.h (S.C.c c * x) = S.C.c c * S.C.h x := fun c x => ((hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 c x).2.2
  refine r_ext (splitting_h_h S.C _) (by rw [map_add, hc, hc, projection_log_eq_log e, projection_log_eq_log e']) fun γ => ?_
  rw [o, r_th γ e, r_th γ e', map_add, coeff_const_mul_eq_smul, coeff_const_mul_eq_smul]
  simp only [po, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
theorem r_det (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) (p0 : P0) {M M' : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {X : ModelInDiscsAtInfinity M τ S.C} {X' : ModelInDiscsAtInfinity M' τ S'.C} {n n' : ℕ} {Φ : Fa Λ.E S (Fin n)} {Φ' : Fa Λ.E S' (Fin n')} (s : LatticesFilledFormDefinite Φ Λ.Y X) (t : LatticesFilledFormDefinite Φ' Λ.Y X') (i : Fin n) (j : Fin n')
    {A B : Fin n' → PolarIndex r' → ℂ_[l]} {p q : Fin n → S.Z → ℂ_[l]} (fm : ∀ i j γ z, S.at z 0 = 0 → Λ.P.θ (S'.V.lg γ (Φ'.J' j (Φ.J i z))) = A j γ * q i z - B j γ * p i z) :
    ∃ i i' z, S.at z 0 = 0 ∧ q i z * p i' z - p i z * q i' z ≠ 0 := by
  by_contra! d
  obtain ⟨sr, bl, s1, s2, -⟩ := s
  obtain ⟨-, bl', t1, -, t3, -⟩ := t
  have j0 : Φ'.J j ≠ 0 := fun e => (t1 j).2.2 (by rw [e, LinearMap.zero_comp])
  have i0 : Φ.J i ≠ 0 := fun e => (s1 i).2.2 (by rw [e, LinearMap.zero_comp])
  refine i0 (r_k1 X sr bl (s1 i).1 fun z z0 => r_sep X' nl up p0 bl' (t1 j).1 j0 _ fun u m γ => ?_)
  obtain ⟨_, v, v', N, bl⟩ := bl
  obtain ⟨_, _, _, _, _, -, -, -, g⟩ := hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X _ v v' N bl
  exact r_two (J := Φ.J) (J' := Φ'.J') (Λ.P.θ.toAddMonoidHom.comp (S'.V.lg γ)) (A := (A · γ)) (B := (B · γ)) (p := (p · z)) (q := (q · z)) (fun i j => fm i j γ z z0) (fun i i' => d i i' z z0) Λ.Y.I (r_q Λ).1 (r_q Λ).2
    (InducedHomLattice X Λ.E) (fun j o => (g j o).2.1) s2 (t3 u m) (fun t => t3 _ (comp_mem_rationalPullbacks X' m t)) (s1 i).1
end
theorem r2_of (bf : ObstructionBilinear) (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) (p0 : P0) : R2 := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X M' r' S' X' n n' Φ Φ' s t nn lk
  obtain rfl | n0 := eq_or_ne n' 0
  · exact ⟨0, 0, 0, (·.elim0)⟩
  obtain ⟨p, q, fm⟩ : ∃ p q : Fin n → S.Z → ℂ_[l], ∀ i j γ z, S.at z 0 = 0 → Λ.P.θ (S'.V.lg γ (Φ'.J' j (Φ.J i z))) = po (S'.C.co (S'.C.h (Φ'.u j))) γ * q i z - po (S'.C.co (S'.C.h (Φ'.v j))) γ * p i z :=
    let ⟨ω, fm⟩ := reciprocity_two_terms Φ Φ' bf lk; ⟨fun i z => S.C.re (S.C.h (Φ.u i) * ω z), fun i z => S.C.re (S.C.h (Φ.v i) * ω z), fm⟩
  obtain ⟨i, i', z, z0, d⟩ := r_det nl up p0 s t ⟨0, Nat.pos_of_ne_zero (mt nn.1 n0)⟩ ⟨0, Nat.pos_of_ne_zero n0⟩ fm
  obtain ⟨δ, hδ⟩ : ∃ δ, q i z * p i' z - p i z * q i' z = δ := ⟨_, rfl⟩
  rw [hδ] at d
  refine ⟨![Φ.J i z, Φ.J i' z], ![p i' z / δ, -p i z / δ], ![q i' z / δ, -q i z / δ], fun j => ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨r_key _ _ _ _ _ fun γ => ?_, r_key _ _ _ _ _ fun γ => ?_⟩ <;> rw [fm i j γ z z0, fm i' j γ z z0]
  exacts [(r_sol hδ d).1, (r_sol hδ d).2]
end ProPGrothendieck.ProPGrothendieckLemmas
