import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.FunctionalEquationTwoLevels
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.CrossRelation
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

theorem Values.IsΘ.flip_two [Fact (IsLevel L.toSubgroup T)] {X : Z.Family B.toZ L A} {hX : HasLims B W X} {Θ F} (h : V.IsΘ hX.forms ν S Θ)
    (k : V.IsΘ hX.forms ν T F) (hV : V.Laws) {c : 𝔾 p} (hc : X.Polarised c) (h₀ : c ∉ B.E₀) (sq : ν ^ 2 = 1) (νc : Ch.conj ν c hc.conj_mem = ν)
    (unr : Z.UnrOut ∅ ν) (hS : ∀ w, c • w ∈ S ↔ w ∈ T) (le : X.S₀ ⊆ S) (le' : X.S₀ ⊆ T) (deep : ∀ w ∈ S, w ∉ pPlaces p → w.IsDeep L)
    (η : Cl L.toSubgroup S →* Aˣ) (hη) (η' : Cl L.toSubgroup T →* Aˣ) (hη') (same : ∀ g, η' (toCl _ T g) = η (toCl _ S g))
    (e : ∀ x ∈ X.pts, ∀ g : L.toSubgroup, x (η (toCl _ S g)) ^ 2 = Z.ofZp p (eps p g)) {t : Bool} (prim : (Θ t).Primitive) :
    ∃ (b : (edge B L S).units.𝔸 A) (v : (Iwasawa A (Cl L.toSubgroup S))ˣ),
      Edge.map (isHom_conj_inv B (L := L) (L₁ := L) c hc.conj_mem fun w => (hS w).1) (.id A) ((edge B L T).twist η' hη' (F t)) =
        (edge B L S).ofD A b * algebraMap _ _ v.1 * (edge B L S).twist η hη (Θ t) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X.pts := by_contra fun n => one_ne_zero (X.dense 1 fun x h => (n ⟨x, h⟩).elim)
  obtain ⟨η₀, e₀, cy⟩ := FamilyFunctionalEquation.exists_half η hη hx₀ (e _ hx₀)
  obtain ⟨η₁, e₁, -⟩ := FamilyFunctionalEquation.exists_half η' hη' hx₀ fun g => same g ▸ e _ hx₀ g
  have indep (x) (hx : x ∈ X.pts) (g) : x (η (toCl _ S g)) = x₀ (η (toCl _ S g)) := by
    have near (x) (hx : x ∈ X.pts) : ‖x (η (toCl _ S g)) - 1‖ < 1 := by simpa using X.norm_lt x hx _ (hη (toCl _ S g))
    rw [← dist_eq_zero, FamilyFunctionalEquation.dist_sq B.odd (near x hx) (near _ hx₀), e x hx, e _ hx₀, dist_self]
  have hom := isHom_conj_inv B (L := L) (L₁ := L) c hc.conj_mem fun w => (hS w).1
  let φ := (Cl.conj (K := L.toSubgroup) (L := L.toSubgroup) c hc.conj_mem fun w => (hS w).1)⁻¹
  obtain ⟨δ, g, v, H⟩ := FamilyFunctionalEquation.cross (X := FamilyFunctionalEquation.restrict hX) (φ := φ) (ε := η₁ / η₀.comp φ) hV (fun _ h => h.2) (FamilyFunctionalEquation.polarised hX hc) h₀ hS le h.fix
    (fun w _ => unr w id) deep hom (fun g => by
      rw [show φ g = (Cl.conj (K := L.toSubgroup) c hc.conj_mem (fun w => (hS w).1) g)⁻¹ from rfl, map_inv, toAdd_inv, ell_conj, Base.sign,
        if_neg (show c ∉ B.LimitFieldOfE from hc.not_mem), Units.neg_smul, one_smul, neg_neg]) (fun χ g => by
      let g' : L.toSubgroup := ⟨_, hc.conj_mem g g.2⟩
      have a : η₁ (toCl _ T g) = η₀ (toCl _ S g) := Units.ext ((algebraMap _ (Ultra ℂ_[p])).injective (by rw [← e₀, ← e₁, same]))
      have b : ν g' = (ν g)⁻¹ := DFunLike.congr_fun (νc.trans (eq_inv_of_mul_eq_one_left ((pow_two ν).symm.trans sq))) g
      change _ = (ν g' * χ (toCl _ S g') * (ν g * (η₁ (toCl _ T g) / η₀ (toCl _ S g')⁻¹ * χ (toCl _ S g')⁻¹))).1
      rw [cy g g' (by simp only [g', map_mul, map_inv, mul_inv_cancel_comm]), a, b, map_inv, map_inv, div_inv_eq_mul, mul_mul_mul_comm, inv_mul_cancel,
        one_mul, mul_inv_cancel_comm_assoc, Units.val_mul]) t
  refine FamilyFunctionalEquation.of_cross prim η hη η₀ δ V.z g v (Dense.mono hX fun x hx => ?_)
  have a := h.out x hx t
  have b := k.out x hx t
  obtain ⟨y, rfl, -⟩ := hx.2
  have o := b.overAt.twist η' hη'
  refine ⟨a.overAt, y.overAt_map _ hom o, (toCl_surjective _ _).forall.2 fun g => (indep _ hx.1 g).trans (e₀ _),
    fun χ => valAt _ y.x (F t) (η₁ / η₀.comp φ * χ.comp φ), ?_, H _ hx _ _ a b⟩
  filter_upwards [y.valAt_map (.id A) hom o, (hom.tendsto (C := ℂ_[p])).eventually (b.overAt.valAt_twist η' hη' η₁
    ((toCl_surjective _ _).forall.2 fun g => by rw [← e₁, same, indep _ hx.1]))] with χ a b
  rw [a, RingHom.comp_id, b, show (η₀ * χ).comp φ = η₀.comp φ * χ.comp φ from rfl, ← mul_assoc, div_mul_cancel]

end ArtinSoluble.L.Fam
