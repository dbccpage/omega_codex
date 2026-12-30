import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Crystalline
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.TameDefs
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Lines Matrix Main.CrystallineBoundaryPoints
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A n : Type} [CommRing A] [Algebra (PadicAlgCl p) A] [Module.Finite (PadicAlgCl p) A]
  [Fintype n] [DecidableEq n] {g a : 𝔾 p}

def IsCrystallineAtEmb (r : MatRep D.GK n A) (g : 𝔾 p) : Prop :=
  P.IsCrys (D.K.toSubgroup.comap (D.B.dec g).toMonoidHom) (P.ofMatrix fun s => r (inK _ (D.B.dec g s)))

variable {D} {r r' : MatRep D.GK n A}

theorem IsCrystallineAtEmb.left {s} (h : IsCrystallineAtEmb D r (D.B.dec₀ s * g)) : IsCrystallineAtEmb D r g := by
  obtain ⟨m, σ, ⟨b, hb⟩, c⟩ := h
  have e (t) : D.B.dec (D.B.dec₀ s * g) (s⁻¹⁻¹ * t * s⁻¹) = D.B.dec g t := by simp [D.B.dec_apply, mul_assoc]
  have k (t) (h : D.B.dec g t ∈ D.K) : D.B.dec (D.B.dec₀ s * g) (s⁻¹⁻¹ * t * s⁻¹) ∈ D.K := by rwa [e]
  refine ⟨m, fun t => σ (s⁻¹⁻¹ * t * s⁻¹), ⟨b, fun t h => (hb _ (k t h)).trans (by simp only [P.ofMatrix, e])⟩,
    ((PadicHodge.local_admissibility_laws p).res m _ _ σ _ 1 s⁻¹ ?_ ?_ (by simp)).1 c⟩
  exacts [D.K.isOpen.preimage (D.B.dec g).continuous, k]

theorem IsCrystallineAtEmb.right (ha : a ∈ D.F) (h : IsCrystallineAtEmb D r (g * a⁻¹)) : IsCrystallineAtEmb D (r.pull (D.conjGaloisGroupK a ha).toMonoidHom) g := by
  have e (t) : D.B.dec (g * a⁻¹) t = a * D.B.dec g t * a⁻¹ := by simp [D.B.dec_apply, mul_assoc]
  have k : D.K.toSubgroup.comap (D.B.dec (g * a⁻¹)).toMonoidHom = D.K.toSubgroup.comap (D.B.dec g).toMonoidHom := Subgroup.ext fun s => by
    change D.B.dec _ s ∈ D.K ↔ D.B.dec _ s ∈ D.K
    rw [e]; exact ⟨fun k => by simpa [mul_assoc] using D.conj_mem_K (inv_mem ha) k, D.conj_mem_K ha⟩
  rw [IsCrystallineAtEmb, k] at h
  refine crys_conj h isUnit_one fun s (m : D.B.dec g s ∈ D.K.toSubgroup) => ?_
  rw [e, mul_one, one_mul, inK_of_mem m, inK_of_mem (K := D.K.toSubgroup) (D.conj_mem_K ha m)]; rfl

theorem IsCrystallineAtEmb.dual (h : IsCrystallineAtEmb D r g) : IsCrystallineAtEmb D r.dual g :=
  crys_dual (r' := fun s => r (inK _ (D.B.dec g s))⁻¹) h fun s _ => by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]

variable [IsLocalRing A]

theorem IsCrystallineAtEmb.congr (h : IsCrystallineAtEmb D r' g) (irr : (Det.of r).Irreducible) (e : ∀ g, (r' g).trace = (r g).trace) : IsCrystallineAtEmb D r g :=
  have ⟨_, u, k⟩ := irr.conj e
  crys_conj h u fun _ _ => k _

theorem everywhere (irr : (Det.of r).Irreducible) (pol : ∀ g, (r (D.cK g⁻¹)).trace = (r g).trace)
    (h : ∀ g ∈ D.B.E₀, g ∉ D.B.LimitFieldOfE → (D.B.pr D.K g).emb = g → IsCrystallineAtEmb D r g) (g) : IsCrystallineAtEmb D r g := by
  have bar (g) (n : g ∉ D.B.LimitFieldOfE) : IsCrystallineAtEmb D r g := by
    obtain ⟨s, x, m, e⟩ := D.B.pr_eq_iff_exists_mul.1 (D.B.pr D.K g).prime_of_embedding_eq.symm
    have c := h _ (D.B.pr D.K g).emb_mem (by
      rwa [e, mul_mem_cancel_right (H := D.B.LimitFieldOfE) (Base.Over.le_E (L := D.K.toSubgroup) m), ← D.B.dec_one, mul_mem_cancel_left D.B.auxElement_mem_limitFieldOfE]) (by simp)
    rw [e, ← inv_inv x] at c
    refine (c.right (D.K_le_F (inv_mem m))).left.congr irr fun y => ?_
    lift x to D.GK using m
    change (r (x⁻¹ * y * x⁻¹⁻¹)).trace = _
    rw [_root_.map_mul, trace_mul_comm, ← _root_.map_mul, inv_mul_cancel_left]
  by_cases m : g ∈ D.B.LimitFieldOfE
  · exact ((bar _ (by rw [mul_mem_cancel_left m, inv_mem_iff, ← D.E_eq]; exact D.c_notMem_E)).right D.c_mem_F).dual.congr irr pol
  · exact bar g m

end ArtinSoluble.L.Crys.CrystallineJets
