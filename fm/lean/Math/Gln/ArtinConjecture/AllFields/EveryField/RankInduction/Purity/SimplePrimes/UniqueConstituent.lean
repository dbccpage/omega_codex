import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeEigenline
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes
open Filter MC MC.LValueAlgebra
open Pat (OO StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K}

section
variable {ι H V : Type} [AddCommGroup H] [Module k H] [AddCommGroup V] [Module k V] (fd : FiniteDimensional k H)
include fd

theorem lift_eig (u : ι → Module.End k H) (c : ∀ a b, Commute (u a) (u b)) (π : H →ₗ[k] V) (y : V) (N : Submodule k H) (st : ∀ a, ∀ x ∈ N, u a x ∈ N ∧ π (u a x) = 0)
    (m : y ∈ N.map π) : ∃ x ∈ N, π x = y ∧ ∀ a, ∃ r : ℕ, (u a ^ r) x = 0 := by
  induction N using WellFoundedLT.induction with | _ N ih
  obtain ⟨x, m, e⟩ := m
  by_cases! h : ∀ a, ∃ r : ℕ, (u a ^ r) x = 0
  · exact ⟨x, m, e, h⟩
  obtain ⟨a, h⟩ := h
  obtain ⟨r, eq⟩ := WellFoundedLT.antitone_chain_condition (f := fun r : ℕ => N.map (u a ^ r)) (antitone_nat_of_succ_le fun r _ ⟨z, m, e⟩ => ⟨_, (st a z m).1, e⟩)
  obtain ⟨z, mz, ez⟩ := (eq (r + 1) r.le_succ).le ⟨x, m, rfl⟩
  refine (ih (N ⊓ LinearMap.ker (u a ^ r)) (inf_lt_left.2 fun le => h r (le m)) (fun b x m => ⟨⟨(st b x m.1).1, ?_⟩, (st b x m.1).2⟩)
    ⟨x - u a z, ⟨N.sub_mem m (st a z mz).1, LinearMap.sub_mem_ker_iff.2 ez.symm⟩, by simp [e, (st a z mz).2]⟩).imp fun _ h => ⟨h.1.1, h.2⟩
  exact (LinearMap.congr_fun ((c a b).pow_left r) x).trans ((congrArg (u b) m.2).trans (map_zero _))
end

theorem sub_scalar {Y : ArtinAllFields.OperatorCalculus.Cx k} {L ι V : Type} [AddCommGroup V] [Module k V] {op : L → _} {ρ : L → Module.End k V} (h : Sub Y op ρ) (fd : ∀ d, FiniteDimensional k (Y.homology d))
    {U : ι → CategoryTheory.End Y} (c : ∀ a b, Commute (U a) (U b)) (t : ι → k) (e : ∀ a, ∃ l, op l = U a ∧ ρ l = t a • 1) (l) {θ : k}
    (sc : ∀ d, ∀ v ∈ Sh.genEig Y U t d, GeneralisedEigenspace₂.hm d (op l) v = θ • v) : ρ l = θ • 1 := LinearMap.ext fun y => by
  obtain ⟨j, N, π, su, h⟩ := h
  replace h (l x) (m : x ∈ N) : GeneralisedEigenspace₂.hm j (op l) x ∈ N ∧ π (GeneralisedEigenspace₂.hm j (op l) x) = ρ l (π x) := h l x m
  obtain ⟨x, m, rfl, g⟩ := lift_eig (fd j) (fun a => GeneralisedEigenspace₂.hm j (U a) - t a • 1)
    (fun a b => (((c a b).map (GeneralisedEigenspace₂.hm j)).sub_left ((Commute.one_left _).smul_left _)).sub_right ((Commute.one_right _).smul_right _)) π y N (fun a x m => by
      obtain ⟨l, e, r⟩ := e a
      rw [← e]; exact ⟨N.sub_mem (h l x m).1 (N.smul_mem _ m), by simp [(h l x m).2, r]⟩) (su.ge trivial)
  rw [← (h l x m).2, sc j x ((Submodule.mem_iInf _).2 fun a => (Module.End.mem_maxGenEigenspace ..).2 (g a)), π.map_smul]; rfl

theorem central {U : 𝔣.Ops 𝔫} (h : 𝔣.IsLetter U) : Central 𝔫 U := fun w i => by
  obtain ⟨v, e, -⟩ := 𝔫.existsUnique_prime fun _ => w
  filter_upwards [h.comm v i, show ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, 𝔫.pl v i.2 = w from eventually_bind.2 (.of_forall fun _ => eventually_map.2 e)] with j h e
  rw [← e]; exact h

theorem only_theta (𝔞 : LevelAlphabet 𝔱 S) {J : Ideal (𝕋 (OO W) D.K n)} (si : MC.Simple (𝔱.fr n S) 𝔱.𝔫 J) (χ : FractionRing (_ ⧸ J) →+* k) :
    𝔞.Only (χ.comp (RankInduction₂.gen J)) fun l => χ ((𝔱.fr n S).theta J (𝔞.op n l)) := fun M φ e h l => by
  have := si.prime
  rw [← RingHom.comp_assoc] at e
  have km : RingHom.ker M.g = J := by rw [e, RingHom.ker_comp_of_injective _ (φ.comp χ).injective, TowerConstituents.ker_gen]
  obtain ⟨_, -, o⟩ := si.isLine.line
  have sc := si.sc km (by rw [e]; exact o.has.map _) (central (𝔞.letter n l)) (val := φ.comp χ ∘ (𝔱.fr n S).theta J)
  exact sub_scalar h.2 (LValueAlgebra.fin _ _ si.deep _) (fun a b => (LValueAlgebra.comm (V := .univ) (V' := .univ) (𝔱.fr n S) 𝔱.𝔫 a b).map (LValueAlgebra.ρ _ _ M.g)) (fun a => M.g (tv a))
    (fun a => ⟨.inr (⟨⟨a.1, tame a.1.2.2⟩, a.1.2.2⟩, a.2), rfl, rfl⟩) (.inl l) sc

end ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes
