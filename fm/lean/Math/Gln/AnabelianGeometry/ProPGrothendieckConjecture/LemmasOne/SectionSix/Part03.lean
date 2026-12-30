import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part08

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {r r' : ℕ} {S : Sv Λ.P r} {S' : Sv Λ.P r'}
theorem r_l0 {n : ℕ} {m : Fin n → ℤ} {x : Fin n → Λ.E.toSv.Z →ₗ[ℚ_[l]] S.Z} (o : ∑ i, m i • x i = 0) (e) : ∑ i, m i • lg0 S (x i e) = 0 :=
  sum_zsmul_apply_eq_zero S.C.h (fun γ : PolarIndex r => .mk' (fun x => po (S.C.co x) γ) fun x y => congrArg (po · γ) (S.C.co.map_add x y)) (fun γ => Λ.P.θ.toAddMonoidHom.comp (S.V.lg γ)) (lg0 S) (fun _ h o => r_h h fun γ _ => o γ) projection_log_eq_log r_th o e
variable {M M' : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {X : ModelInDiscsAtInfinity M τ S.C} {X' : ModelInDiscsAtInfinity M' τ S'.C} {n n' : ℕ} {Φ : Fa Λ.E S (Fin n)} {Φ' : Fa Λ.E S' (Fin n')}
theorem r_one (bf : ObstructionBilinear) (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) (p0 : P0) (s : LatticesFilledFormDefinite Φ Λ.Y X) (t : LatticesFilledFormDefinite Φ' Λ.Y X') (j : Fin n') (lk : LinkingTerms Φ Φ') (rl : ClassesAreLogarithms Φ) (m : Fin n → ℤ) (o : ∑ i, m i • Φ.J' i = 0) : ∑ i, m i • Φ.J i = 0 := by
  obtain ⟨sr, bl, s1, -⟩ := s
  obtain ⟨-, bl', t1, -, t3, -⟩ := t
  obtain ⟨e, c, d, rl⟩ := rl
  obtain ⟨ω, fm⟩ := reciprocity_two_terms Φ Φ' bf lk
  have j0 : Φ'.J j ≠ 0 := fun e => (t1 j).2.2 (by rw [e, LinearMap.zero_comp])
  have l0 := r_l0 o
  have lin := fun (x : Fin n → S.K) (c : Fin 2 → ℂ_[l]) h => r_lin (.mk' S.C.re (bundledCover_residue_add S)) (m := m) (x := x) (c := fun s => S.C.c (c s)) (y := fun s i => lg0 S (Φ.J' i (e s))) h fun s => l0 (e s)
  refine r_k1 X sr bl (sum_mem fun i _ => zsmul_mem (s1 i).1 _) fun z z0 => r_sep X' nl up p0 bl' (t1 j).1 j0 _ fun u g γ => ?_
  exact r_van (J := Φ.J) (J' := Φ'.J') (L := Λ.P.θ.toAddMonoidHom.comp (S'.V.lg γ)) (fun i j => fm i j γ z z0) (lin _ c (fun i => (rl i).1) (ω z)) (lin _ d (fun i => (rl i).2) (ω z)) (t3 u g)
theorem r_two' (s : LatticesFilledFormDefinite Φ Λ.Y X) (one : ∀ m : Fin n → ℤ, ∑ i, m i • Φ.J' i = 0 → ∑ i, m i • Φ.J i = 0) : FirstAuxCondition₂ Φ := by
  intro m o
  obtain ⟨-, ⟨_, v, v', N, bl⟩, s1, s2, -⟩ := s
  have N0 : N ≠ 0 := ((bl (X.w 0).1).1).1.ne'
  obtain ⟨_, _, _, J, J', w1, w2, -, w⟩ := hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X _ v v' N bl
  have jl : ∀ s, J s ∈ InducedHomLattice X Λ.E := fun s => AddSubgroup.subset_closure ⟨_, _, (w1 s).2.2.1⟩
  exact r_ad N0 (fun s => (w1 s).2.2.2.1) (fun i z => w2 _ (((s1 i).2.1.1 z).trans ((congrArg (Φ.J' i) (r_pi Λ z)).trans (map_zsmul (Φ.J' i) _ _)))) Λ.Y.I (InducedHomLattice X Λ.E) jl (fun j o => (w j o).2.1)
    (fun i s => (s1 i).2.1.2 _ (jl s)) s2 one m o
end
theorem r3_of (bf : ObstructionBilinear) (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) (p0 : P0) : R3 := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X M' r' S' X' n n' Φ Φ' s t nn lk rl
  obtain rfl | n0 := eq_or_ne n 0
  · exact fun _ _ => Finset.sum_empty
  exact r_two' s (r_one bf nl up p0 s t ⟨0, Nat.pos_of_ne_zero (mt nn.2 n0)⟩ lk rl)
end ProPGrothendieck.ProPGrothendieckLemmas
