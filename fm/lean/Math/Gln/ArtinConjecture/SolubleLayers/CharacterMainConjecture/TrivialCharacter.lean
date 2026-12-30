import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family

namespace ArtinSoluble.C
open Z
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {π : Form}

variable (ι) in
theorem exists_trivial (G : OpenSubgroup GQ) : ∃ π : Form, π.G = G ∧ π.IsPadicAvatar ι 1 := by
  obtain ⟨K, _, e⟩ := Zeta.exists_field (G := G) G.isOpen
  have al : LocalCoefficients.Alg (.one K) (-0) := fun _ _ _ => by simp [AutomorphicRepresentationsGL.Hecke.one]
  exact ⟨.ofHecke al, e, (Form.isHecke_ofHecke al).isPadicAvatar_iff.2 .one⟩

theorem trivial_euler (h : π.IsPadicAvatar ι 1) (v : QPlace) : π.Unr v ∧ π.euler (π.pl v) = 1 - .X := by
  obtain ⟨η, k, h, a⟩ := h.exists_hecke
  obtain rfl := a.unique .one
  have o : ∀ x, (AutomorphicRepresentationsGL.Hecke.one π.K).loc (π.pl v) x = 1 := fun x => AutomorphicRepresentationsGL.Hecke.loc_apply ..
  obtain ⟨a, _, _, ha, -⟩ := Form.FC.llc.2.2.1
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf (π.pl v))
  refine ⟨(h.unr_iff v).2 fun x _ => o x, ?_⟩
  rw [h.euler_unr (fun x _ => o x) (((ha _).2.1 Φ).trans (by rw [hΦ, zpow_neg_one])), o]; simp

variable (p) in
theorem exists_closed_subfield_integers_eq : ∃ F : Subfield ℂ_[p], IsClosed (F : Set ℂ_[p]) ∧ WittSubring p ≤ F.toSubring ∧ ∀ z ∈ F, ‖z‖ ≤ 1 → z ∈ WittSubring p :=
  Z.WittSubring.exists_field

end ArtinSoluble.C
