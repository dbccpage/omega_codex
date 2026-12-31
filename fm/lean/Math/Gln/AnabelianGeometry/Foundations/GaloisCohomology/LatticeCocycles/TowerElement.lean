import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.StableLatticeStatement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

namespace GeometricLiftSelection

variable {K : Type} [Field K] {p l : ℕ} [Fact l.Prime] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}

theorem bar_mul {g h : X.G} (hg : g.1 ∈ HE.barPart (K := K) p X.G) (hh : h.1 ∈ HE.barPart (K := K) p X.G) :
    (g * h).1 ∈ HE.barPart (K := K) p X.G :=
  ⟨(g * h).2, fun x hx => by
    change g.1 (h.1 x) = x
    rw [hh.2 x hx, hg.2 x hx]⟩

theorem bar_inv {g : X.G} (hg : g.1 ∈ HE.barPart (K := K) p X.G) : (g⁻¹).1 ∈ HE.barPart (K := K) p X.G :=
  ⟨(g⁻¹).2, fun x hx => by
    have h1 : g.1 x = x := hg.2 x hx
    change g.1.symm x = x
    conv_lhs => rw [← h1]
    exact g.1.symm_apply_apply x⟩

theorem bar_one : (1 : X.G).1 ∈ HE.barPart (K := K) p X.G := ⟨(1 : X.G).2, fun _ _ => rfl⟩

theorem bar_conj (g₀ : X.G) {h : X.G} (hh : h.1 ∈ HE.barPart (K := K) p X.G) :
    (g₀⁻¹ * h * g₀).1 ∈ HE.barPart (K := K) p X.G :=
  ⟨(g₀⁻¹ * h * g₀).2, fun x hx => by
    obtain ⟨n, hn, hxn⟩ := hx
    have hk : g₀.1 x ∈ HE.kSet (K := K) p := ⟨n, hn, by rw [← map_pow, hxn]⟩
    change g₀.1.symm (h.1 (g₀.1 x)) = x
    rw [hh.2 _ hk]; exact g₀.1.symm_apply_apply x⟩

def sel (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)) (g : X.G) :
    towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S :=
  open Classical in
  if h : ∃ σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, ∀ t, rs g t = σ t then Classical.choose h else 1

theorem towerElement_eq {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)} {g : X.G}
    {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S} (h : ∀ t, rs g t = σ t) : sel rs g = σ := by
  have he : ∃ σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, ∀ t, rs g t = σ t := ⟨σ, h⟩
  unfold sel; rw [dif_pos he]
  ext t; rw [← Classical.choose_spec he t, h t]

theorem towerElement_spec {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)} {g : X.G}
    (h : ∃ σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, ∀ t, rs g t = σ t) : ∀ t, rs g t = sel rs g t := by
  obtain ⟨σ, hσ⟩ := h; rw [towerElement_eq hσ]; exact hσ

theorem ex_of_bar {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
    (hC : GeometricFunctionFieldClauses p l X L S rs) {g : X.G} (hg : g.1 ∈ HE.barPart (K := K) p X.G) :
    ∃ σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, ∀ t, rs g t = σ t := by
  obtain ⟨_, hF, _, _, _, _, hco, _⟩ := hC
  have hfix : ∀ x : L, rs g (algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S) x) =
      algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S) x := by
    intro x
    apply Subtype.ext
    rw [hco]
    change g.1 (algebraMap L (HE.Cl K) x) = algebraMap L (HE.Cl K) x
    have hm : algebraMap L (HE.Cl K) x ∈ (algebraMap L (HE.Cl K)).fieldRange := ⟨x, rfl⟩
    rw [hF] at hm
    have hle : Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤
        RingHom.eqLocusField g.1.toRingHom (RingHom.id _) := by
      rw [Subfield.closure_le]
      rintro y (hy | hy)
      · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.2 y hy
      · exact hg.2 y hy
    exact hle hm
  exact ⟨AlgEquiv.ofRingEquiv (f := rs g) hfix, fun t => rfl⟩

end GeometricLiftSelection

end AffineCurveCorrespondences
end G
end PadicSections
