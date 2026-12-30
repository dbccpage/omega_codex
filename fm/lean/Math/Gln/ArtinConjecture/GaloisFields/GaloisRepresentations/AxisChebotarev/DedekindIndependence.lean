import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.RadicalStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InfiniteOrderQuotients

set_option autoImplicit false
open ArtinGalois.Fam ArtinGaloisProofs.F8E_8a
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
noncomputable section
namespace ArtinGaloisProofs.DedekindIndependence
variable {B : Base} {D : Datum B} (A : F0 D)

def chi {N : Fld} (hN : D.kF ≤ N) (e : ℕ) (x : ZMod B.p) : G0 A N →* Ql B.p where
  toFun g := cj A (ps A) x g.1 ^ e
  map_one' := by
    have h := conjugateCharacter_mul A (e := ps A) (fun u hu v hv => ps_mul A hu hv) hN (one_mem (G0 A N)) (one_mem _) x
    rw [one_mul] at h
    have : cj A (ps A) x 1 = 1 := (mul_eq_left₀ (show cj A (ps A) x 1 ≠ 0 from ps_ne A _)).1 h.symm
    simp [this]
  map_mul' g h := by
    simp only [Subgroup.coe_mul, conjugateCharacter_mul A (fun u hu v hv => ps_mul A hu hv) hN g.2 h.2, mul_pow]

theorem chi_inj {N : Fld} [FiniteDimensional ℚ N] (hN : D.kF ≤ N) {e : ℕ} (he : 0 < e) :
    Function.Injective (chi A hN e) := by
  have := A.finiteDimensional_Mt
  intro x y h
  refine conjugateWeight_injective A (mul_left_cancel₀ (Int.natCast_ne_zero.2 he.ne') ?_)
  refine HasHodgeTateWeight₂.unique ((weight_conjugateCharacter A x).pow e) ((weight_conjugateCharacter A y).pow e) (res_open B.jp (N ⊔ A.Mt))
    (fun γ hγ => DFunLike.congr_fun h (⟨DworkFamily.St.res B.jp γ, hγ⟩ : G0 A N)) fun γ _ => pow_ne_zero _ (ps_ne A _)

end ArtinGaloisProofs.DedekindIndependence

theorem ArtinGalois.Fam.AugmentationLimit.dedekindIndependencePowers_holds : ArtinGalois.Fam.AugmentationLimit.DedekindIndependencePowers := by
  intro B D A N fd hKN e he cf hcf
  have hN : D.kF ≤ N := le_trans (sup_le D.hEK D.hFK) hKN
  by_contra hcon
  push Not at hcon
  apply hcf
  have li := (linearIndependent_monoidHom (G0 A N) (Ql B.p)).comp
    (fun a : Fin B.p => ArtinGaloisProofs.DedekindIndependence.chi A hN e (ix A a))
    ((ArtinGaloisProofs.DedekindIndependence.chi_inj A hN he).comp (ix A).injective)
  funext a
  refine Fintype.linearIndependent_iff.1 li cf (funext fun g => ?_) a
  obtain ⟨g, hg⟩ := g
  obtain ⟨h1, h2⟩ := mem_sup.1 (show g ∈ Gal (N ⊔ A.Mt) from hg)
  have hm : g ∈ Gal N ⊓ Gal A.TildeCompositumField := ⟨h1, mem_sup.2 ⟨gal_mono hKN h1, h2⟩⟩
  have := hcon g hm
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this
  congr 1
  change cj A (ps A) (ix A x) g ^ e = ps A ((A.t x)⁻¹ * g ^ e * A.t x)
  rw [cj_ix_eq_conj]
  have hu := (G0_entry A hN hg x x).2 rfl
  have key : ∀ n : ℕ, 0 < n → ps A (((A.t x)⁻¹ * g * A.t x) ^ n) = ps A ((A.t x)⁻¹ * g * A.t x) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · simp
      · rw [pow_succ, pow_succ, ps_mul A (pow_mem hu n) hu, ih h0]
  rw [← key e he]
  exact congrArg (ps A) (by simpa using conj_pow (i := e) (a := (A.t x)⁻¹) (b := g))
