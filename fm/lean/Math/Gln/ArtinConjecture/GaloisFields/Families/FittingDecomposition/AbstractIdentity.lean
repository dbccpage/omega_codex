import Gln.ArtinConjecture.GaloisFields.Families.FittingDecomposition.Complement
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FittingPartsCommutingFamily
open ArtinGalois.Fam

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def opS {ι κ : Type} (U : ι → Module.End R M) (N : κ → Module.End R M) : ι ⊕ κ → Module.End R M := Sum.elim U N
def isLeftSummand {ι κ : Type} : ι ⊕ κ → Bool := Sum.elim (fun _ => true) (fun _ => false)

lemma part_eq {ι κ : Type} (U : ι → Module.End R M) (N : κ → Module.End R M) :
    (⨅ j, fittingInvertiblePart (U j)) ⊓ (⨅ k, fittingNilpotentPart (N k)) = ⨅ t, good (opS U N) isLeftSummand t := by
  rw [iInf_sum]; rfl

lemma comp_eq {ι κ : Type} (U : ι → Module.End R M) (N : κ → Module.End R M) :
    (⨆ j, fittingNilpotentPart (U j)) ⊔ (⨆ k, fittingInvertiblePart (N k)) = ⨆ t, bad (opS U N) isLeftSummand t := by
  rw [iSup_sum]; rfl

lemma comm_apply (a b : Module.End R M) (h : Commute a b) (x : M) : a (b x) = b (a x) := by
  have := LinearMap.congr_fun h.eq x
  simpa [Module.End.mul_apply] using this

theorem abs_eq4 [IsArtinian R M] [IsNoetherian R M] {ι κ : Type} (U : ι → Module.End R M) (N : κ → Module.End R M)
    (hc : ∀ a b, Commute (opS U N a) (opS U N b)) (Y Φ : Module.End R M) {m : ℕ} (f g g' : Fin m → Module.End R M)
    (hf : ∀ k a, Commute (f k) (opS U N a)) (hg' : ∀ k a, Commute (g' k) (opS U N a))
    (hΦ : ∀ a, Commute Φ (opS U N a))
    (hid : ∀ x, ∑ k, f k (Y (g k x)) = Φ x)
    (hfg : ∀ y ∈ (⨅ j, fittingInvertiblePart (U j)) ⊓ (⨅ k, fittingNilpotentPart (N k)), ∑ k, f k (g k y) = Φ y)
    (hgg : ∀ k, ∀ y ∈ (⨅ j, fittingInvertiblePart (U j)) ⊓ (⨅ k, fittingNilpotentPart (N k)), g k y = g' k y)
    (hgY : ∀ k, Commute (g' k) Y)
    (hinj : ∀ y ∈ (⨅ j, fittingInvertiblePart (U j)) ⊓ (⨅ k, fittingNilpotentPart (N k)), Φ y = 0 → y = 0) :
    ∀ x ∈ (⨅ j, fittingInvertiblePart (U j)) ⊓ (⨅ k, fittingNilpotentPart (N k)), Y x - x ∈ (⨆ j, fittingNilpotentPart (U j)) ⊔ (⨆ k, fittingInvertiblePart (N k)) := by
  intro x hx
  rw [part_eq] at hx hfg hgg hinj
  rw [comp_eq]
  have hcpl := all_compl (opS U N) isLeftSummand hc
  obtain ⟨y, hy, z, hz, hyz⟩ := decomp hcpl (Y x)
  have hsum : ∑ k, f k (g' k z) ∈ ⨆ t, bad (opS U N) isLeftSummand t :=
    Submodule.sum_mem _ fun k _ =>
      comp_inv (opS U N) isLeftSummand (f k) (hf k) _ (comp_inv (opS U N) isLeftSummand (g' k) (hg' k) z hz)
  have h1 : Φ x = Φ y + ∑ k, f k (g' k z) := by
    rw [← hid x, ← hfg y hy]
    have e : ∀ k, f k (Y (g k x)) = f k (g k y) + f k (g' k z) := by
      intro k
      rw [hgg k x hx, ← comm_apply _ _ (hgY k), ← hyz, map_add, map_add, hgg k y hy]
    simp only [e, Finset.sum_add_distrib]
  have hxy : x - y ∈ ⨅ t, good (opS U N) isLeftSummand t := Submodule.sub_mem _ hx hy
  have hP : Φ (x - y) ∈ ⨅ t, good (opS U N) isLeftSummand t := part_inv (opS U N) isLeftSummand Φ hΦ _ hxy
  have hC : Φ (x - y) ∈ ⨆ t, bad (opS U N) isLeftSummand t := by
    rw [map_sub, h1, add_sub_cancel_left]; exact hsum
  have h0 := (Submodule.disjoint_def.mp hcpl.disjoint) _ hP hC
  have hxy0 := hinj _ hxy h0
  have : y = x := (sub_eq_zero.mp hxy0).symm
  rw [← hyz, this, add_sub_cancel_left]; exact hz

end ArtinGaloisProofs.FittingPartsCommutingFamily
