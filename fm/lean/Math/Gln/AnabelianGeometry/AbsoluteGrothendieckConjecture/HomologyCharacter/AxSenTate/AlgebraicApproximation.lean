import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.AxLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.CongruenceSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def padicIntToPadicAlgCl₂ : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem norm_padicIntToPadicAlgCl (a : ℤ_[p]) : ‖padicIntToPadicAlgCl₂ a‖ = ‖a‖ := PadicAlgCl.norm_extends p (a : ℚ_[p])

theorem galois_apply_padicIntToPadicAlgCl (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ (padicIntToPadicAlgCl₂ a) = padicIntToPadicAlgCl₂ a := σ.commutes (a : ℚ_[p])

def padicIntToPadicComplex₃ : ℤ_[p] →+* ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).comp padicIntToPadicAlgCl₂

theorem adm_j_norm (x : PadicAlgCl p) : ‖algebraMap (PadicAlgCl p) ℂ_[p] x‖ = ‖x‖ :=
  PadicComplex.norm_extends p x

theorem norm_padicIntToPadicComplex (a : ℤ_[p]) : ‖padicIntToPadicComplex₃ a‖ = ‖a‖ := (adm_j_norm _).trans (norm_padicIntToPadicAlgCl a)

theorem padicIntToPadicComplex_eq_algebraMap (a : ℤ_[p]) : padicIntToPadicComplex₃ a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) :=
  (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] _).symm

variable {G : Subgroup (padicInertiaSubgroup p)} {η : G →* ℤ_[p]} {c : ℂ_[p]}

theorem adm_dist (hc : ∀ σ : G, galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c = padicIntToPadicComplex₃ (η σ) * c) (σ : G) :
    ‖galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c - c‖ = ‖η σ - 1‖ * ‖c‖ := by
  rw [hc, ← sub_one_mul, norm_mul, ← norm_padicIntToPadicComplex, map_sub, map_one]

theorem adm_open (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (hc0 : c ≠ 0)
    (hc : ∀ σ : G, galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c = padicIntToPadicComplex₃ (η σ) * c) {a : ℤ_[p]}
    (ha : a ≠ 0) : IsOpen (((adm_B η a).map G.subtype : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
  have hpos := norm_pos_iff.2 hc0
  have h1 : Continuous fun σ : padicInertiaSubgroup p => ‖galoisExtendCompletion (σ : padicAbsGaloisGroup p) c - c‖ :=
    (((continuous_padicAbsGalois_orbit c).comp continuous_subtype_val).sub continuous_const).norm
  have h2 : IsOpen ((G : Set (padicInertiaSubgroup p)) ∩ {σ | ‖galoisExtendCompletion (σ : padicAbsGaloisGroup p) c - c‖ < ‖a‖ * ‖c‖}) :=
    hG.inter (isOpen_lt h1 continuous_const)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (h2.mem_nhds ⟨G.one_mem, ?_⟩) ?_)
  · have h3 := adm_dist hc 1
    rw [map_one, sub_self, norm_zero, zero_mul] at h3
    exact h3.trans_lt (mul_pos (norm_pos_iff.2 ha) hpos)
  · rintro σ ⟨hσ, h⟩
    refine ⟨⟨σ, hσ⟩, adm_dvd_of_norm ha ?_, rfl⟩
    have h3 := (adm_dist hc ⟨σ, hσ⟩).symm.trans_lt h
    exact (lt_of_mul_lt_mul_right h3 hpos.le).le

theorem adm_eig (hc0 : c ≠ 0)
    (hc : ∀ σ : G, galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c = padicIntToPadicComplex₃ (η σ) * c) {a : ℤ_[p]}
    (ha : a ≠ 0) (ha1 : ‖a‖ * (p : ℝ) ^ 2 < 1) (γ : G) :
    ∃ x ∈ adm_F (PadicAlgCl p) (adm_B η a), x ≠ 0 ∧
      ‖γ • x - padicIntToPadicAlgCl₂ (η γ) * x‖ ≤ (p : ℝ) ^ 2 * (‖a‖ * ‖x‖) := by
  have hpos := norm_pos_iff.2 hc0
  obtain ⟨x, hx, hcx⟩ := adm_ax (((adm_B η a).map G.subtype).map (padicInertiaSubgroup p).subtype) c (‖a‖ * ‖c‖)
    (mul_pos (norm_pos_iff.2 ha) hpos) (by
      rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact (adm_dist hc σ).trans_le (mul_le_mul_of_nonneg_right (adm_norm_of_dvd hσ) hpos.le))
  rw [PadicComplex.coe_eq] at hcx
  have hlt : ‖c - algebraMap (PadicAlgCl p) ℂ_[p] x‖ < ‖c‖ := by
    refine hcx.trans_lt ?_
    rw [← mul_assoc, mul_comm _ ‖a‖]
    exact mul_lt_of_lt_one_left hpos ha1
  have hle : ‖c‖ ≤ ‖x‖ := by
    by_contra h
    have h1 := adm_add_lt hlt ((adm_j_norm x).trans_lt (not_le.1 h))
    rw [sub_add_cancel] at h1
    exact lt_irrefl _ h1
  refine ⟨x, adm_mem.2 fun σ hσ => hx _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩, norm_pos_iff.1 (hpos.trans_le hle), ?_⟩
  have h1 : algebraMap (PadicAlgCl p) ℂ_[p] (γ • x) =
      galoisExtendCompletion ((γ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (algebraMap (PadicAlgCl p) ℂ_[p] x) :=
    (galoisExtendCompletion_coe _ x).symm
  have e : algebraMap (PadicAlgCl p) ℂ_[p] (γ • x - padicIntToPadicAlgCl₂ (η γ) * x) =
      padicIntToPadicComplex₃ (η γ) * (c - algebraMap (PadicAlgCl p) ℂ_[p] x) -
        galoisExtendCompletion ((γ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (c - algebraMap (PadicAlgCl p) ℂ_[p] x) := by
    rw [map_sub, map_mul, h1, map_sub, hc, show algebraMap (PadicAlgCl p) ℂ_[p] (padicIntToPadicAlgCl₂ (η γ)) =
      padicIntToPadicComplex₃ (η γ) from rfl]
    ring
  have h2 : ‖c - algebraMap (PadicAlgCl p) ℂ_[p] x‖ ≤ (p : ℝ) ^ 2 * (‖a‖ * ‖x‖) :=
    hcx.trans (by gcongr)
  rw [← adm_j_norm, e]
  refine adm_sub_le ?_ (by rwa [galoisExtendCompletion_norm])
  rw [norm_mul, norm_padicIntToPadicComplex]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h2

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
