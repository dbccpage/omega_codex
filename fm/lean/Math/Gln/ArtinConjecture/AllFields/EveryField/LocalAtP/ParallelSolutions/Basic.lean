import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.JetDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Points
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {𝔭 𝔮 : Ideal (PlainUniversalRing O D J n)}
  {B : Type} [CommRing B] [Algebra O B] [IsCNL B] {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {σ τ : Type}

theorem exists_scal {𝔭 : Ideal (Ser O σ)} [𝔭.IsPrime] [IsNoetherianRing (_ ⧸ 𝔭)] (h : (p : Ser O σ) ∉ 𝔭) {P : Polynomial (Ser O σ)} (m : P.Monic) :
    ∃ (E : Scal O) (f : Ser O σ →ₐ[O] E.Λ), IsLocalHom f ∧ RingHom.ker f = 𝔭 ∧ f.Finite ∧ (P.map f.toRingHom).Splits := Lat.exists_scal_ser IsScal.p_mem h m

variable (D) in
structure Std (d : Exp J n) (H : Subgroup (𝔾 p)) : Prop extends d.Ok where
  grp : H = D.K.G ∨ H = D.F

namespace Std
variable (h : Std D d H)
include h
theorem base_le : D.K.G ≤ H := h.grp.elim (·.ge) (· ▸ D.K_le_F)
theorem plainSolutionIdeal_le (f : PlainUniversalRing O D J n →ₐ[O] B) [IsLocalHom f] : plainSolutionIdeal O d H S ≤ RingHom.ker f ↔ IsPlainSolution d H B S ((uP O D J n).map f) := by
  rw [h.1.plainSolutionIdeal_def, (h.1.problem O S h.base_le).le_ker, imp_iff_right (h.1.units (Pl.uP_mem f))]
theorem plainLocalIdeal_le (f : PlainLocalUniversalRing O D J n →ₐ[O] B) [IsLocalHom f] :
    plainLocalIdeal O D d H ≤ RingHom.ker f ↔ IsPlainLocalData d H B ((uQ O D J n).map f) fun a => f (Ser.X O (.inr a)) := by
  rw [h.1.plainLocalIdeal_def, (h.1.problem_loc O D H).le_ker, imp_iff_right (h.1.locUnits (Pl.uQ_map_co_mem_maximalIdeal f))]
theorem isCNL_quotient_plainSolutionIdeal₂ : IsCNL (PlainUniversalRing O D J n ⧸ plainSolutionIdeal O d H S) := by rw [h.1.plainSolutionIdeal_def]; exact (h.1.problem O S h.base_le).universal.1
theorem isCNL_quotient_plainLocalIdeal : IsCNL (PlainLocalUniversalRing O D J n ⧸ plainLocalIdeal O D d H) := by rw [h.1.plainLocalIdeal_def]; exact (h.1.problem_loc O D H).universal.1
theorem anti (l : S ≤ T) : plainSolutionIdeal O d H T ≤ plainSolutionIdeal O d H S := by
  simp only [h.1.plainSolutionIdeal_def]; exact RankInduction₂.Rep.le_ideal fun _ _ _ _ f _ s => RankInduction₂.Rep.ideal_le f fun u => (s u).mono l
theorem plainSolutionIdeal_le_comap_toK : plainSolutionIdeal O d D.K.G S ≤ (plainSolutionIdeal O d H S).comap (toK O D J n) := 
  h.1.plainSolutionIdeal_le_cut (P := (uP O D J n).toK) (Pl.plain_mem (fun a => Pl.uP_mem' (.inl a)) fun _ => Ser.X_mem _) fun _ _ _ _ f _ l => by
    rw [Pl.toK, Pl.plain_map]; exact ((h.plainSolutionIdeal_le f).1 l).toK h.1 h.base_le
theorem toChain_le (s : H = D.F → ∀ a i k, d a i k = d a k i) : plainSolutionIdeal O 0 H S ≤ (plainSolutionIdeal O d H S).comap (((uP O D J n).toChain d).hom O) := 
  isAssociativeExponents_zero.plainSolutionIdeal_le_cut (Pl.toChain_mem h.1 Pl.uP_mem') fun _ _ _ _ f _ l => by
    rw [Pl.toChain_map]
    exact ((h.plainSolutionIdeal_le f).1 l).toChain h.1 (h.1.units (Pl.uP_mem f)) fun g a b => s (h.grp.resolve_left fun e => b (D.K.le (e.le a)))
theorem jet_iff (x : Tay E (PlainUniversalRing O D J n) R) [IsLocalHom x.pt] : plainSolutionIdeal O d H S ≤ x.ker ↔ IsPlainSolution d H E.Λ S x.sol := by
  obtain ⟨B, g, _, _, _, e⟩ := x.exists_ring
  have u := h.1.units (Pl.uP_mem g)
  rw [show x.ker = RingHom.ker g from Ideal.ext fun a => by simp [← e], h.plainSolutionIdeal_le, Tay.sol, show ⇑x.f = _ from (funext e).symm]
  exact ⟨fun s => (s.map h.1 B.val.toRingHom (Lat.cont_iff B).1 u.j :),
    fun s => .of_maps (A := fun _ => E.Λ) h.1 (fun _ : Unit => B.val.toRingHom) (fun e => Subtype.ext (e ())) (fun c => (Lat.cont_iff B).2 (c ())) u fun _ => s⟩
theorem jet_loc_iff (x : Tay E (PlainLocalUniversalRing O D J n) R) [IsLocalHom x.pt] :
    plainLocalIdeal O D d H ≤ x.ker ↔ IsPlainLocalData d H E.Λ ((uQ O D J n).map x.f) fun a => x.f (Ser.X O (.inr a)) := by
  obtain ⟨B, g, _, _, _, e⟩ := x.exists_ring
  have u := h.1.locUnits (l := fun a => g (Ser.X O (.inr a))) (Pl.uQ_map_co_mem_maximalIdeal g)
  rw [show x.ker = RingHom.ker g from Ideal.ext fun a => by simp [← e], h.plainLocalIdeal_le, show ⇑x.f = _ from (funext e).symm]
  exact ⟨fun s => (s.map h.1 B.val.toRingHom (Lat.cont_iff B).1 :),
    fun s => .of_maps (A := fun _ => E.Λ) h.1 (fun _ : Unit => B.val.toRingHom) (fun e => Subtype.ext (e ())) (fun c => (Lat.cont_iff B).2 (c ())) u fun _ => s⟩
theorem exists_jet (f : PlainUniversalRing O D J n →ₐ[O] E.Λ) [IsLocalHom f] {P : Pl D J n R} (s : IsPlainSolution d H E.Λ S P)
    (r : P.map R.r = ((uP O D J n).map f).map (algebraMap _ _)) : ∃! x : Tay E (PlainUniversalRing O D J n) R, x.pt = f ∧ x.sol = P := by
  simp only [Pl.co_inj, Pl.co_map, uP, Pl.co_of] at r ⊢
  exact Tay.existsUnique f r s.fg
end Std

theorem plainSolutionIdeal_plainToLadder : plainSolutionIdeal O 0 D.K.G S ≤ (sols O n S).comap (plainToLadder O D n) := 
  isAssociativeExponents_zero.plainSolutionIdeal_le_cut (P := plain (uS O D.K n) Empty.elim) (Pl.plain_mem (fun a => by rw [uS, RankInduction₂.Rep.sol_co_of]; exact Ser.X_mem a) nofun) fun _ _ _ _ f _ l => by
    rw [Pl.plain_map]; exact .of_isSol ((sols_le_ker f).1 l) _
theorem plainSolutionIdeal_sub {c k} (h : Std D (0 : Exp Empty n) H) (le : c + k ≤ n) {I} (l : plainSolutionIdeal O 0 H S ≤ I)
    (t : ∀ j : Fin n, j.1 ∈ ends c k → (uP O D Empty n).t j ∈ I) : plainSolutionIdeal O 0 H S ≤ I.comap (((uP O D Empty n).sub c k).hom O) := by
  obtain rfl | ne := eq_or_ne I ⊤
  · exact le_top
  obtain ⟨B, _, _, _, f, loc, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : PlainUniversalRing O D Empty n →ₐ[O] B), IsLocalHom f ∧ RingHom.ker f = I :=
    have := Fact.mk ne; have := Ideal.Quotient.nontrivial_iff.2 ne; have := h.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
    ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective l), Ideal.Quotient.mkₐ O I, RankInduction₂.Rep.localMkₐ, Ideal.mk_ker⟩
  refine isAssociativeExponents_zero.plainSolutionIdeal_le_comap (Pl.sub_mem Pl.uP_mem' le) f ?_
  rw [Pl.sub_map f.toRingHom ⟨loc.1⟩]
  exact ((h.plainSolutionIdeal_le f).1 l).sub (h.1.units (Pl.uP_mem f)) le t

end ArtinAllFields.EF.LocalAtP
