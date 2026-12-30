import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DistinguishedClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Pushforward
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
namespace Lift
open CompactSupportDeRham
variable {F : Model 𝔈 K} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} {N : ℕ} {U V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ}
  {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} {β : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N)))} (D : Data 𝔅 N) (hϑ : IsLocallyConstant ϑ)

def Data.Y : Res (CompactSupportDeRham (InvertibleLocus F N) (dimY F N)) (CompactSupportDeRham (InvertibleLocus F N ∩ Tri F N) (dimY F N)) (Delta D.u D.L) := (acts_invertibleLocus F N).res D.hY ϑ hϑ
theorem Data.is_detChar_smul_map_rho {φ a} (i : RepresentsClass₃ φ a) (g : GG K N) : RepresentsClass₃ (detChar ϑ g • AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F g.1⁻¹ g.2) φ) ((D.Y hϑ).ρ g a) :=
  (acts_invertibleLocus F N).is_ρ D.hY ϑ hϑ i g
theorem Data.is_detChar_smul_map_tau {φ a} (i : RepresentsClass₃ φ a) (t : TT K N) : RepresentsClass₃ (detChar ϑ (inc t) • AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F (diag t.1⁻¹) (diag t.2)) φ) ((D.Y hϑ).τ t a) := by
  rw [map_inv]; exact (acts_invertibleLocus F N).is_τ D.hY ϑ hϑ i t
theorem Data.isY_r {φ a} (i : RepresentsClass₃ φ a) : RepresentsClass₃ φ ((D.Y hϑ).r a) := Acts.is_r _ _ _ _ i

variable [NeZero N] (hU : IsEigenclassSheet U V ε ϑ β)
include hU

variable (𝔅) in
theorem exists_rel {T Z Z'} (hT : IsClosed T) (e : Z = above (prY Λ N) (𝔅.X .univ V) T) (e' : Z' = InvertibleLocus F N ∩ T) :
    ∃ R : CompactSupportDeRham Z (dimSubLegCount F N) → CompactSupportDeRham Z' (dimY F N) → Prop, (∀ {φ ψ a b}, RepresentsClass₃ φ a → RepresentsClass₃ ψ b → (R a b ↔ 𝔅.IsPush U T ϑ β φ ψ)) ∧
      (∀ {a b c d}, R a b → R c d → R (a + c) (b + d)) ∧ ∀ {a b}, R a b → ∀ c : ℂ_[p], R (c • a) (c • b) := by
  have key {φ φ' ψ ψ'} {a : CompactSupportDeRham Z (dimSubLegCount F N)} {b : CompactSupportDeRham Z' (dimY F N)} (i : RepresentsClass₃ φ a) (j : RepresentsClass₃ ψ b) (i' : RepresentsClass₃ φ' a) (j' : RepresentsClass₃ ψ' b)
      (H : 𝔅.IsPush U T ϑ β φ ψ) : 𝔅.IsPush U T ϑ β φ' ψ' := by
    subst e e'
    have := hU.add ((hU.push_iff hT ((i'.eq_iff i).2 rfl)).2 ((j'.eq_iff j).2 rfl)) H
    rwa [sub_add_cancel, sub_add_cancel] at this
  exact ⟨fun a b => 𝔅.IsPush U T ϑ β a.out b.out, fun i j => ⟨key (is_out _) (is_out _) i j, key i j (is_out _) (is_out _)⟩,
    fun x y => key ((is_out _).add (is_out _)) ((is_out _).add (is_out _)) (is_out _) (is_out _) (hU.add x y),
    fun x c => key ((is_out _).smul c) ((is_out _).smul c) (is_out _) (is_out _) (hU.smul x c)⟩

theorem Data.push (hε : ∀ k, IsLocallyConstant (ε k)) (J : Proj ε) {ψ b} (i : RepresentsClass₃ ψ b) (H : 𝔅.IsPush U (Tri F N) ϑ β (𝔅.std V (torusFn ε)) ψ) :
    𝔅.IsPush U .univ ϑ β (D.e V J) ((D.Y hϑ).can J b).out := by
  have h : IsCompactApartSubset V := ⟨hU.apart, hU.compact⟩
  obtain ⟨R, r, ra, rs⟩ := exists_rel 𝔅 hU (Z := 𝔅.X .univ V) (Z' := InvertibleLocus F N) isClosed_univ (Set.inter_univ _).symm (Set.inter_univ _).symm
  obtain ⟨S, s, sa, ss⟩ := exists_rel 𝔅 hU (Z := 𝔅.TriangularPart V) isClosed_tri rfl rfl
  obtain ⟨φ, P⟩ := hU.exists_push (D.isEigen h hε J hU.stable)
  have c : deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) φ := by
    obtain ⟨φ', a, b, -⟩ := P
    simpa only [sub_add_cancel, Set.inter_univ] using (isSoft_deRham.closed b).add a
  refine (r (D.is_e h J) (is_out _)).1 (Res.can_rel J (D.X h) (D.Y hϑ) hε (R := R) (S := S) ⟨ra, rs, fun {a b} x g => ?_⟩ ⟨sa, ss, fun {a b} x t => ?_⟩
    (fun a m b x y => ?_) (D.std_eigen h hε) ((s (is_std 𝔅 h hε) i).2 H) ((r (is_out _) (is c)).2 P))
  · exact (r (D.is_ρ h a.is_out g) (D.is_detChar_smul_map_rho hϑ b.is_out g)).2 (hU.act ((r a.is_out b.is_out).1 x) _ _ fun _ _ => Iff.rfl)
  · rw [s (D.is_τ h a.is_out t) (D.is_detChar_smul_map_tau hϑ b.is_out t), detChar_apply, inc_apply, ← map_inv diag]
    exact hU.act ((s a.is_out b.is_out).1 x) _ _ (tri_iff _ _)
  · have := sa ((s (D.is_r h a.is_out) (D.isY_r hϑ m.is_out)).2 (hU.restrict ((r a.is_out m.is_out).1 x))) (ss y (-1))
    rwa [neg_one_smul, neg_one_smul, add_neg_cancel, s .zero (is_out _), hU.push_iff isClosed_tri .zero, (is_out _).exact_iff, add_neg_eq_zero] at this
end ArtinSoluble.L.BerkovichSpaces.Lift
