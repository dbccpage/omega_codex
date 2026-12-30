import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing

variable {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] {t : Fin n → R} {up : Bool} {k k' y β : Mat n R}

theorem isUni_map (f : R →+* ResidueField R) (h : IsUni up k) : IsUni up (k.map f) :=
  ⟨fun i j o => by simp [h.1 i j o], fun i => by simp [h.2 i]⟩

theorem flag_res (hk : IsUni (!up) k) (hk' : IsUni (!up) k') (hβ : β ∈ tri n R up) (hy : y.map (residue R) = 1)
    (e : triangularAlgebraMul t y k = triangularAlgebraMul t k' β) : k.map (residue R) = k'.map (residue R) := by
  have e' := congrArg (fun m : Mat n R => m.map (residue R)) e
  simp only [map_orderMul, hy, one_orderMul] at e'
  refine luDecomposition_unique (residue R ∘ t) (isUni_map _ hk) (isUni_map _ hk') (x := 1) (y := β.map (residue R))
    (fun i j o => ?_) (fun i j o => by simp [hβ i j o]) (by simp) (by simpa using e')
  have : i ≠ j := by rintro rfl; simp only [Out] at o; split_ifs at o <;> omega
  simp [Matrix.one_apply, this]

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E}

theorem mem_iff_of_stable {A : Set (Place p)} (hA : IsStable F.G A) (w : Place p) : (F.prime w).place ∈ A ↔ w ∈ A := by
  rw [← F.mover_smul w]; exact hA.smul_mem_iff (F.mover_mem w)

theorem wild_prime (w : Place p) : Wild (F.prime w) ↔ w ∈ pPlaces p := by
  show (F.prime w).place ∈ pPlaces p ↔ _
  rw [← F.mover_smul w]; exact Place.smul_mem_pPlaces

theorem up_prime (u : F'.Prime) : Gal.up (F.prime u.place) = Gal.up u := by
  classical
  exact decide_eq_decide.2 (mem_iff_of_stable (E.isPrimeSet_P (K := F.G) F.le).1 u.place)

theorem tors_conj (le : F' ≤ F) (u : F'.Prime) {g : F'.G} (hg : g ∈ Tors u) :
    let m : F.G := ⟨F.mover u.place, F.mover_mem u.place⟩
    m * Fld.res le g * m⁻¹ ∈ Tors (F.prime u.place) := by
  intro m
  have hD : ∀ x ∈ u.D, (m : 𝔾 p) * x * (m : 𝔾 p)⁻¹ ∈ (F.prime u.place).D := fun x hx =>
    Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_D_smul.2 (Subgroup.mem_inf.1 hx).1,
      mul_mem (mul_mem m.2 (le (Subgroup.mem_inf.1 hx).2)) (inv_mem m.2)⟩
  have hgD : (g : 𝔾 p) ∈ u.D := Subgroup.mem_inf.2 ⟨hg.1, g.2⟩
  refine ⟨(Subgroup.mem_inf.1 (hD _ hgD)).1, ?_⟩
  have := (Cl.conj (m : 𝔾 p) hD (S := Set.univ) (T := Set.univ) (fun _ _ => trivial)).toMonoidHom.isOfFinOrder hg.2
  refine Eq.mp (congrArg IsOfFinOrder ?_) this
  exact Cl.conj_cl hD (fun _ _ => trivial) hgD

end ArtinAllFieldsProofs.YRes2
end
