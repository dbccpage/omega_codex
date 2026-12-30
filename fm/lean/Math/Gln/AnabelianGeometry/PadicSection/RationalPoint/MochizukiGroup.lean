import Gln.AnabelianGeometry.PadicSection.RationalPoint.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.MochizukiProPIsomorphism
open Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf)

variable {p : ℕ} [Fact p.Prime]

theorem exists_proj_mul_ne {X : Curve p} {B : Constants X} (G : FundamentalGroup B) :
    ∃ σ ∈ X.geometric.fixingSubgroup, ∃ τ ∈ X.geometric.fixingSubgroup,
      G.proj (σ * τ) ≠ G.proj (τ * σ) := by
  have hg := G.two_le
  have hlift (d : G.Δ) : ∃ σ ∈ X.geometric.fixingSubgroup, G.proj σ = G.M.j d := by
    obtain ⟨σ, hσ⟩ := G.surjective (G.M.j d)
    exact ⟨σ, by rw [← B.ker, MonoidHom.mem_ker, ← G.π_proj, hσ, G.M.ex]; exact ⟨d, rfl⟩, hσ⟩
  obtain ⟨t, ⟨-, ht, -⟩, -⟩ := G.M.S.univ (Multiplicative (ZMod p))
    (IsPGroup.of_card (n := 1) (by simp)) (fun _ => ofAdd 1) 1 1 (by simp [ProPGrothendieck.CuspidalExtension.rel])
  let i : Fin G.g := ⟨0, by omega⟩
  have ha : G.M.S.a i ∉ Subgroup.center G.Δ := by
    rw [(ProPGrothendieck.CuspidalExtension.unitriangular_CU_holds p _ _ _ G.M.S (by omega)).1, Subgroup.mem_bot]
    exact fun h => by simpa [h] using (ht i).symm
  obtain ⟨d, hd⟩ := not_forall.1 (mt Subgroup.mem_center_iff.2 ha)
  obtain ⟨σ, hσ, h⟩ := hlift d
  obtain ⟨τ, hτ, h'⟩ := hlift (G.M.S.a i)
  exact ⟨σ, hσ, τ, hτ, fun e => hd (G.M.inj (by simpa only [map_mul, h, h'] using e))⟩

theorem cusp_malnormal {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F]
    (S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n F) (hg : 2 < 2 * g + n) {i : Fin n} {x : F} (hx : S.c i (ofAdd 1) = x) :
    x ≠ 1 ∧ ∀ d, ∀ y ∈ Cyc x, y ≠ 1 → d * y * d⁻¹ ∈ Cyc x → d ∈ Cyc x := by
  obtain ⟨hinj, descentField1, -⟩ := (ProPGrothendieck.CuspidalExtension.unitriangular_CU_holds p g n F S hg).2.2 i
  have hne : x ≠ 1 := fun h => by simpa using hinj (hx.trans (h.trans (map_one (S.c i)).symm))
  have hcyc (y : F) : y ∈ Cyc x ↔ Commute y x := by
    refine ⟨fun h => Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl))
      (Set.isClosed_centralizer _) h), fun h => ?_⟩
    obtain ⟨t, rfl⟩ := descentField1 y (hx ▸ h)
    refine PadicInt.denseRange_natCast.induction_on (p := fun t => S.c i (ofAdd t) ∈ Cyc x) t.toAdd
      ((Subgroup.isClosed_topologicalClosure _).preimage ((S.c i).continuous.comp continuous_ofAdd))
      fun m => ?_
    rw [← nsmul_one, ofAdd_nsmul, map_pow, hx]
    exact Subgroup.le_topologicalClosure _ (Subgroup.npow_mem_zpowers x m)
  obtain ⟨ξ, -, hξ, hmal⟩ := ProPGrothendieck.CuspidalExtension.finiteOrderExponent_CZ_holds p g n F S x hg hne
  simp only [hcyc, hξ]
  exact ⟨hne, fun d y ⟨s, hs⟩ hy ⟨t, ht⟩ => hmal d s t (fun h => hy (by simp [hs, h])) (hs ▸ ht)⟩

theorem mem_of_conj_mem_cusp {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [Pf E] {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
    (h : AbsoluteGrothendieck.MarkedGraphOfGroups.Hyp p π α β x) {i : Fin n} {T : Subgroup E} (hT : ∀ e, ∃ t ∈ T, π t = π e)
    (hx : ∀ y : π.ker, y ∈ Cyc (x i) ↔ y.1 ∈ T) {e : E} (he : ∃ y ∈ Cyc (x i), e * x i * e⁻¹ = y) :
    e ∈ T := by
  obtain ⟨-, hc, -, hpro, ⟨-, hg, hrel, huniv⟩, hmark, -⟩ := h
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hc).isCompact
  have : Pf π.ker := {}
  choose c hcc hcx _ using hmark
  obtain rfl : (fun i => c i (ofAdd 1)) = x := funext hcx
  obtain ⟨hne, hmal⟩ := cusp_malnormal (x := c i (ofAdd 1)) (i := i)
    ⟨α, β, fun i => ⟨c i, hcc i⟩, ProPGrothendieck.CuspidalExtension.Pp_of_proP hpro, hrel, huniv⟩ hg rfl
  obtain ⟨t, ht, hte⟩ := hT e
  obtain ⟨y, hy, hey⟩ := he
  have hxT := (hx _).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  have := hmal ⟨e * t⁻¹, by simp [hte]⟩ (MulAut.conjNormal t (c i (ofAdd 1)))
    ((hx _).2 (T.mul_mem (T.mul_mem ht hxT) (T.inv_mem ht))) (by simpa using hne)
    (by convert hy using 1; ext; simp [← hey, mul_assoc])
  simpa using T.mul_mem ((hx _).1 this) ht

end MainClauses.AnabelianReciprocity.PadicSection.Point.MochizukiProPIsomorphism
