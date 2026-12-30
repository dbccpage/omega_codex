import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.SelmerBundles
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.SignedPermutation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Main

set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinSoluble.R
open Bundle Setting Layer Charts Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D}
variable {B : D.Layer} {Q : Finset D.Probe} {y : D.Pt X.toSliceRing}

namespace Layers

variable (D) in
def strict : Option Bool → Set (Place p)
  | some t => (D.side t).ConjugatePlaces
  | none => ∅

variable (X B Q) in
abbrev galSpace (R : Type) [CommRing R] [Algebra (Iwasawa X.Λbar D.Γ) R] (o : Option Bool) :
    Submodule R (B.Places Q ⊕ B.Places Q → R) :=
  (((D.VΓ X.toSliceRing).base R).res (L := B.U.toSubgroup) B.le_K).lineSpace (Iwasawa X.Λbar D.Γ) (pPlaces p)
    (strict D o) (fun w : B.Places Q => B.marked w.1 w.2) fun w => (D.VΓ X.toSliceRing).base R (B.lift w.2)⁻¹ 0

local instance isLocalHom_residue : IsLocalHom (algebraMap (Localization.AtPrime y.asIdeal) y.asIdeal.ResidueField) :=
  ⟨fun a h => (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h.ne_zero⟩

theorem galSpace_sup (h : B.Sufficient y Q) :
    galSpace X B Q (Localization.AtPrime y.asIdeal) (some false) ⊔ galSpace X B Q _ (some true) =
      galSpace X B Q _ none :=
  (h.lined D.K_le_E).bundle_sup (k := y.asIdeal.ResidueField) D.p_ne_two (h.isBundlePoint _)
    (h.lined (E := D.E.star) D.K_le_E).bal

theorem exists_dual_of_le {O R ι : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    (π : O →+* R) [IsLocalHom π] (hπ : Function.Surjective π) (J : Bool → Finset ι) (A : Bool → Matrix ι ι O)
    (e : (ι ⊕ ι → R) →ₗ[R] ι ⊕ ι → R) {n : ℕ} {Y : Matrix (ι ⊕ ι) (Fin n) R} {E : Matrix (Fin n) (ι ⊕ ι) R}
    (hE : E * Y = 1) (h : colSpan Y ≤ (graph (J false) ((A false).map π) ⊔ graph (J true) ((A true).map π)).map e) :
    ∃ (a : Fin n → ι ⊕ ι) (x : Bool → Fin n → ι ⊕ ι → O), (∀ t j, x t j ∈ graph (J t) (A t)) ∧
      ∀ j k, x false j (a k) + x true j (a k) = if j = k then 1 else 0 := by
  have up : ∀ t, ∀ v ∈ graph (J t) ((A t).map π), ∃ x ∈ graph (J t) (A t), π ∘ x = v := fun t v hv => by
    obtain ⟨c, hc⟩ := hπ.comp_left (v ∘ sel (J t))
    refine ⟨_, frame_mulVec_mem _ _ c, ?_⟩
    rw [eq_frame_mulVec hv, ← hc, ← frame_map]
    exact funext (π.map_mulVec _ _)
  have : ∀ j, ∃ x ∈ graph (J false) (A false) ⊔ graph (J true) (A true),
      (E * LinearMap.toMatrix' e) *ᵥ (π ∘ x) = Pi.single j 1 := fun j => by
    obtain ⟨v, v1, v2⟩ := h ⟨Pi.single j 1, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 v1
    obtain ⟨a, a1, rfl⟩ := up _ a ha
    obtain ⟨b, b1, rfl⟩ := up _ b hb
    refine ⟨a + b, Submodule.add_mem_sup a1 b1, ?_⟩
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, map_comp_add, v2, mulVecLin_apply, mulVec_mulVec, hE, one_mulVec]
  choose x x1 x2 using this
  obtain ⟨a, z, z1, z2⟩ := exists_dual ((IsLocalRing.residue R).comp π) _ x x1 (by
    refine .of_comp ((E * LinearMap.toMatrix' e).map (IsLocalRing.residue R)).mulVecLin ?_
    convert (Pi.basisFun (IsLocalRing.ResidueField R) (Fin n)).linearIndependent
    funext j k
    refine ((IsLocalRing.residue R).map_mulVec _ (π ∘ x j) k).symm.trans ?_
    rw [x2]; simp [Pi.single_apply])
  choose α α1 β β1 e using fun j => Submodule.mem_sup.1 (z1 j)
  exact ⟨a, fun t => cond t β α, by rintro (_ | _) <;> assumption, fun j k => by rw [← z2, ← e]; rfl⟩

variable [X.Principal]

structure Reduced (C : X.LagrangianModules) (j : Relabel D) (B : D.Layer) (Q : Finset D.Probe) (y : D.Pt X.toSliceRing) : Prop where
  isAnticyclotomic : B.IsAnticyclotomic₂
  sufficient : B.Sufficient y Q
  chart : ∀ t, ∃ (J : _) (A : Matrix (B.Places Q) (B.Places Q) (X.O y)), C.Unit t B Q y J ∧
    C.𝓛 t B Q = graph J (A.map ((X.reduction D.Γ).spec bot_le)) ∧
    (graph J (A.map ((X.reduction D.Γ).red y))).map (j.equiv B Q _).toLinearMap = galSpace X B Q _ (some t)

variable {C : X.LagrangianModules} {j : Relabel D}

theorem Reduced.charted (h : Reduced C j B Q y) : C.Charted B Q y := by
  choose J A h1 h2 h3 using h.chart
  have s := h.sufficient
  obtain ⟨n, Y, hn, ⟨E, hE⟩, hY, -⟩ :=
    (s.lined D.K_le_E).bundle_Y (k := y.asIdeal.ResidueField) D.p_ne_two (s.isBundlePoint _)
  obtain ⟨a, x, x1, x2⟩ := exists_dual_of_le ((X.reduction D.Γ).red y) (Reduction.red_surjective _ _) J A
    (j.equiv B Q _).toLinearMap hE (by rw [Submodule.map_sup, h3, h3, galSpace_sup s]; exact hY.ge)
  exact ⟨h.isAnticyclotomic, ⟨h.isAnticyclotomic.safe, s.splits, s.inU, s.simple⟩, fun t => ⟨_, h1 t⟩, n, a, x,
    by rw [hn, ZMod.card, mul_comm]; rfl,
    fun t k => (h2 t).ge (map_mem_graph ((X.reduction D.Γ).spec bot_le).toRingHom (x1 t k)), x2⟩

theorem Reduced.mem_iff (h : Reduced C j B Q y) [Algebra (Iwasawa X.Λ D.Γ) (Localization.AtPrime y.asIdeal)]
    (hA : ∀ a, algebraMap _ (Localization.AtPrime y.asIdeal) a = algebraMap _ _ ((X.reduction D.Γ).π a)) (o)
    (v : D.Probe ⊕ D.Probe → D.GK → Localization.AtPrime y.asIdeal) : (C.W o).Mem B.sub Q v ↔
      IsFn B.sub (Q.disjSum Q) v ∧ j.equiv B Q _ (B.toFin Q v) ∈ galSpace X B Q _ o := by
  have hφ := fun a => ((X.reduction D.Γ).red_algebraMap y a).trans (hA a).symm
  have hu : algebraMap _ (Localization.AtPrime y.asIdeal) (X.reduction D.Γ).u ^ 1 = 0 := by
    rw [hA, Reduction.π_u, map_zero, pow_one]
  have key : ∀ t (v : D.Probe ⊕ D.Probe → D.GK → Localization.AtPrime y.asIdeal), (C.W (some t)).Mem B.sub Q v ↔
      IsFn B.sub (Q.disjSum Q) v ∧ j.equiv B Q _ (B.toFin Q v) ∈ galSpace X B Q _ (some t) := fun t v => by
    obtain ⟨J, A, -, h2, h3⟩ := h.chart t
    rw [← h3, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact h.charted.mem_iff_graph _ hφ hu (Cube.self_mem_layers h.sufficient.splits) h.isAnticyclotomic.safe h2 v
  rcases o with _ | t
  swap; exact key t v
  rw [← galSpace_sup h.sufficient]
  refine ⟨fun hv => ⟨hv.isFn, ?_⟩, fun ⟨v1, v2⟩ => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ((h.charted.sec_none _ hφ hu).le hv)
    rw [show B.toFin Q (a + b) = B.toFin Q a + B.toFin Q b from rfl, map_add]
    exact Submodule.add_mem_sup ((key _ a).1 ha).2 ((key _ b).1 hb).2
  · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 v2
    obtain ⟨w, w1, w2⟩ : ∃ w, IsFn B.sub (Q.disjSum Q) w ∧ j.equiv B Q _ (B.toFin Q w) = a :=
      ⟨B.ofFin Q ((j.equiv B Q _).symm a), isFn_ofFin _, by rw [toFin_ofFin, LinearEquiv.apply_symm_apply]⟩
    rw [← add_sub_cancel w v]
    refine (((key false w).2 ⟨w1, w2 ▸ ha⟩).mono (C.W_le _) le_rfl).add
      (((key true _).2 ⟨v1.sub w1, ?_⟩).mono (C.W_le _) le_rfl)
    rwa [show B.toFin Q (v - w) = B.toFin Q v - B.toFin Q w from rfl, map_sub, w2, ← e, add_sub_cancel_left]

end Layers
end ArtinSoluble.R
