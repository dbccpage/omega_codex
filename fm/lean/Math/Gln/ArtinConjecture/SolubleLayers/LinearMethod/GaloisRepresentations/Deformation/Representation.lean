import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.CharacterDeformation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.RepresentationDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.FormalNeighbourhood
noncomputable section
namespace ArtinSoluble.L.Rep.CharacterDeformation
open IsLocalRing Iwasawa ArtinSoluble.R.Main
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

variable (X) in
theorem exists_push : ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (f : Iwasawa X.Λ D.Γ →ₐ[X.Λ] Iwasawa X.Λ H),
    (lineIdeal D X.Λ).comap (algebraMap (Iwasawa X.Λ D.Γ) _) = RingHom.ker f := by
  let N := (edgeΓ D).ℓ.toMonoidHom.ker
  have : IsClosed (N : Set D.Γ) := isClosed_singleton.preimage (edgeΓ D).ℓ.continuous
  have : IsMulTorsionFree (D.Γ ⧸ N) := (QuotientGroup.kerLift_injective (edgeΓ D).ℓ.toMonoidHom).isMulTorsionFree _
  let π : D.Γ →ₜ* D.Γ ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have e : lineIdeal D X.Λ = (RingHom.ker (push X.Λ π)).map (algebraMap (Iwasawa X.Λ D.Γ) _) := by
    rw [ker_push, lineIdeal]; congr 2; exact Set.ext fun d => (QuotientGroup.eq_one_iff (N := N) d).symm
  have := RingHom.ker_isPrime (push X.Λ π)
  have := isPrime_lineIdeal (D := D) X.Λ
  have le := Ideal.map_le_iff_le_comap.1 e.ge
  obtain ⟨P, -, -, o⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := (lineIdeal D X.Λ).under (Iwasawa X.Λ D.Γ)) (lineIdeal D X.Λ) le
  exact ⟨_, _, _, push X.Λ π, le_antisymm ((Ideal.comap_mono (e.trans_le (Ideal.map_le_iff_le_comap.2 o.over.le))).trans o.over.ge) le⟩

variable (X) in
def shift : D.GK →* Iwasawa X.Λ D.Γ :=
  ⟨⟨fun g => algebraMap X.Λ _ (algebraMap ℤ_[p] X.Λ (D.sqrtEps g)) * of X.Λ (D.toΓ g), by simp⟩, fun _ _ => by simp; ring⟩

theorem shift_apply (g) : shift X g = algebraMap X.Λ _ (algebraMap ℤ_[p] X.Λ (D.sqrtEps g)) * of X.Λ (D.toΓ g) := rfl

theorem shift_sub_mem (g) : shift X g - 1 ∈ maximalIdeal _ := fun u => by
  have h : (D.sqrtEps g : ℤ_[p]) - 1 ∈ RingHom.ker PadicInt.toZMod := by simp [D.sqrtEps_spec.2.1 g]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  exact X.p_mem_maximalIdeal (isUnit_of_dvd_unit (by simpa [shift_apply] using map_dvd (algebraMap ℤ_[p] X.Λ) h) (u.map (aug _ _)))

variable {Y : SelmerModules X} (M : Y.Lift)

def rho : MatRep D.GK (ZMod p) M.A := M.V.twist ((algebraMap _ M.A).toMonoidHom.comp (shift X)).toHomUnits⁻¹

theorem V_eq (g) : M.V g = algebraMap _ M.A (shift X g) • rho M g :=
  (smul_inv_smul (((algebraMap _ M.A).toMonoidHom.comp (shift X)).toHomUnits g) (M.V g)).symm

theorem isLift_rho : IsLift D.toR (maximalIdeal M.A) (rho M) := by
  have h (g : D.GK) (a : eps p g = 1) (b : D.toΓ g = 1) : ((algebraMap _ M.A).toMonoidHom.comp (shift X)).toHomUnits g = 1 := by
    ext; simp [shift_apply, b, D.sqrtEps_eq_one a]
  refine M.isLift.twist_inv ?_ (fun g a => h g (D.eps_N a) (D.map_N _ a)) (fun g ⟨w, a, b⟩ => h g (Place.eps_eq_one_of_mem_I a b) ?_)
    fun g => ?_
  · exact (((IsCont.padic X.p_mem_maximalIdeal (algebraMap ℤ_[p] X.Λ) D.sqrtEps_spec.2.2).localHom (algebraMap X.Λ (Iwasawa X.Λ D.Γ))).mul
      ((isCont_univChar (A := X.Λ) (G := D.Γ)).comp D.toΓ.continuous)).localHom (algebraMap _ M.A)
  · rw [← D.clToΓ_toCl subset_rfl, ← cl_coe, cl_eq_one_of_mem_I a b, map_one]
  · have := map_nonunit (algebraMap _ M.A) _ (shift_sub_mem (X := X) g)
    rwa [map_sub, map_one] at this

def toA : X.Λ →+* M.A := (algebraMap _ M.A).comp (algebraMap X.Λ (Iwasawa X.Λ D.Γ))

theorem frob_rho {k : Type} [Field k] (j : M.A →+* k) {φ : D.GK} (e : eps p φ = 1) {H : Polynomial X.Λ}
    (h : (M.V φ).charpolyRev.map j = ((H.map (algebraMap X.Λ (Iwasawa X.Λ D.Γ))).comp
      (.C (of X.Λ (D.toΓ φ)) * .X)).map (j.comp (algebraMap _ _))) : (rho M φ).charpolyRev.map j = H.map (j.comp (toA M)) := by
  rw [V_eq, Amitsur.charpolyRev_smul, show shift X φ = of X.Λ (D.toΓ φ) by simp [shift_apply, D.sqrtEps_eq_one e]] at h
  ext n
  have := congrArg (·.coeff n) h
  simp only [Polynomial.coeff_map, Polynomial.comp_C_mul_X_coeff, map_mul, map_pow] at this ⊢
  exact mul_right_cancel₀ (pow_ne_zero _ ((univChar X.Λ _ (D.toΓ φ)).isUnit.map (j.comp (algebraMap _ M.A))).ne_zero) this

variable {M} {μ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (Φ : Formal μ M)

theorem eq_zero_of {a} (h : algebraMap _ Φ.k (toA M a) = 0) : a = 0 := by
  obtain ⟨H, _, _, f, e⟩ := exists_push X
  have : f (algebraMap _ _ a) = 0 := e.le (Φ.ker.le ((Φ.comm _).trans h))
  simpa using congrArg (aug _ _) this

theorem exists_eq {a : M.A} {u v} (hv : v ≠ 0) (h : algebraMap _ Φ.k a * algebraMap _ _ (toA M v) = algebraMap _ _ (toA M u)) :
    ∃ c, algebraMap _ Φ.k (toA M c) = algebraMap _ _ a := by
  suffices v ∣ u from this.imp fun c e => mul_right_cancel₀ (mt (eq_zero_of Φ) hv) (by rw [h, e, map_mul, map_mul, mul_comm])
  obtain ⟨H, _, _, f, e⟩ := exists_push X
  have s := Φ.solid
  rw [e] at s
  obtain ⟨m, m0, hm⟩ := s
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 m0
  let F := Ideal.kerLiftAlg f
  obtain ⟨U, g, n⟩ : ∃ U g, (proj U (F (m z))).coeff g ≠ 0 := by
    by_contra! c
    exact hz (Ideal.kerLiftAlg_injective f (ext_coeff fun U g => by simpa using c U g))
  have lin (c y) : (proj U (F (m (toA M c * y)))).coeff g = c * (proj U (F (m y))).coeff g := by
    rw [toA, RingHom.comp_apply, ← Algebra.smul_def, m.map_smul, algebraMap_smul, map_smul, map_smul]; rfl
  refine dvd_of_forall hv n fun n => ⟨(proj U (F (m (a ^ n * z)))).coeff g, ?_⟩
  have := hm (toA M (u ^ n) * z - toA M (v ^ n) * (a ^ n * z)) (by simp only [map_sub, map_mul, map_pow, ← h]; ring)
  rw [m.map_sub, sub_eq_zero] at this
  rw [← lin, ← lin, this]

variable (M) in
def ext₀ : LocalExt X.Λ where
  A := M.A
  algebra := (toA M).toAlgebra
  isLocalHom := RingHom.isLocalHom_comp _ _
  injective := M.injective.comp (FaithfulSMul.algebraMap_injective X.Λ (Iwasawa X.Λ D.Γ))
  residue a := by
    obtain ⟨l, hl⟩ := M.residue a
    have := add_mem hl (map_nonunit (algebraMap _ M.A) (l - algebraMap X.Λ _ (aug _ _ l)) (mem_maximalIdeal_of_aug (by simp)))
    rw [map_sub, sub_add_sub_cancel] at this
    exact ⟨aug _ _ l, this⟩

theorem exists_image (h : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ = 0 →
      (rho M φ).charpolyRev.map (algebraMap _ Φ.k) = (X.H w).map ((algebraMap _ Φ.k).comp (toA M))) :
    ∃ (N : PreRep X) (j : N.A →+* Φ.k), Function.Injective j ∧ (∀ a, ∃ b, j a = algebraMap M.A _ b) ∧
      (∀ a, j (algebraMap _ _ a) = algebraMap _ _ (toA M a)) ∧ N.ρ.map j = (rho M).base Φ.k := by
  let E := (ext₀ M).quot (RingHom.ker (algebraMap M.A Φ.k)) (le_bot_iff.1 fun _ a => eq_zero_of Φ a)
  let q : M.A →+* E.A := Ideal.Quotient.mk (R := M.A) (RingHom.ker (algebraMap M.A Φ.k))
  let j : E.A →+* Φ.k := (algebraMap M.A Φ.k).kerLift
  have inj : Function.Injective j := RingHom.kerLift_injective _
  have s : Function.Surjective q := Quot.mk_surjective
  have := inj.isDomain
  have := IsLocalHom.of_surjective q s
  refine ⟨⟨E, (rho M).map q, (isLift_rho M).map q (map_nonunit q), fun w a b c φ d e => Polynomial.map_injective j inj ?_⟩,
    j, inj, s.forall.2 fun a => ⟨a, rfl⟩, fun _ => rfl, rfl⟩
  rw [MatRep.map_apply, Amitsur.charpolyRev_map, Polynomial.map_map, Polynomial.map_map]
  exact h w a b c φ d e

end ArtinSoluble.L.Rep.CharacterDeformation
