import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8_pol
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

section gal
variable {L : Fld} [NumberField L] {g : AbsGaloisRat}

theorem pres_inv (hg : ∀ x ∈ L, g x ∈ L) : ∀ x ∈ L, g⁻¹ x ∈ L := by
  intro x hx
  have hle : L.map (g : AbsGaloisRat).toAlgHom ≤ L := by
    rintro _ ⟨y, hy, rfl⟩
    exact hg y hy
  have e : L.map (g : AbsGaloisRat).toAlgHom = L := IntermediateField.eq_of_le_of_finrank_eq hle
    ((L.intermediateFieldMap g).toLinearEquiv.finrank_eq.symm)
  rw [← e] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  show g.symm (g y) ∈ L
  rw [AlgEquiv.symm_apply_apply]
  exact hy

def galoisRingOfIntegersEquiv (hg : ∀ x ∈ L, g x ∈ L) : 𝓞 L ≃+* 𝓞 L :=
  RingOfIntegers.mapRingEquiv
    ({ toFun := fun x => (⟨g x.1, hg x.1 x.2⟩ : L)
       invFun := fun x => ⟨g⁻¹ x.1, pres_inv hg x.1 x.2⟩
       left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
       right_inv := fun x => Subtype.ext (g.apply_symm_apply x.1)
       map_mul' := fun x y => Subtype.ext (map_mul g x.1 y.1)
       map_add' := fun x y => Subtype.ext (map_add g x.1 y.1) } : L ≃+* L)

theorem algebraMap_galoisRingOfIntegersEquiv (hg : ∀ x ∈ L, g x ∈ L) (x : 𝓞 L) :
    algebraMap (𝓞 L) Zb (galoisRingOfIntegersEquiv hg x) = g • algebraMap (𝓞 L) Zb x :=
  RingOfIntegers.ext rfl

theorem lies_iff (hg : ∀ x ∈ L, g x ∈ L) {P : Ideal Zb} {w u : RamanujanSelberg.Pl L} (hP : Lies P w) (hu : Lies (g • P) u)
    (x : 𝓞 L) : x ∈ u.asIdeal ↔ (galoisRingOfIntegersEquiv hg).symm x ∈ w.asIdeal := by
  rw [← hu.2, ← hP.2, Ideal.mem_comap, Ideal.mem_comap]
  conv_lhs => rw [← (galoisRingOfIntegersEquiv hg).apply_symm_apply x, algebraMap_galoisRingOfIntegersEquiv]
  exact Ideal.smul_mem_pointwise_smul_iff

theorem lies_unique (hg : ∀ x ∈ L, g x ∈ L) {P Q : Ideal Zb} {w w₂ u : RamanujanSelberg.Pl L} (hP : Lies P w)
    (hu : Lies (g • P) u) (hQ : Lies Q w₂) (hu₂ : Lies (g • Q) u) : w = w₂ :=
  HeightOneSpectrum.ext (Ideal.ext fun x => by
    have h1 := lies_iff hg hP hu (galoisRingOfIntegersEquiv hg x)
    have h2 := lies_iff hg hQ hu₂ (galoisRingOfIntegersEquiv hg x)
    simp only [RingEquiv.symm_apply_apply] at h1 h2
    exact h1.symm.trans h2)

theorem lies_norm (hg : ∀ x ∈ L, g x ∈ L) {P : Ideal Zb} {w u : RamanujanSelberg.Pl L} (hP : Lies P w) (hu : Lies (g • P) u) :
    Ideal.absNorm u.asIdeal = Ideal.absNorm w.asIdeal := by
  have e : u.asIdeal = w.asIdeal.map (galoisRingOfIntegersEquiv hg : 𝓞 L →+* 𝓞 L) := by
    refine Ideal.ext fun x => ?_
    rw [lies_iff hg hP hu x]
    refine ⟨fun hx => (Ideal.mem_map_of_equiv (galoisRingOfIntegersEquiv hg) x).2 ⟨_, hx, (galoisRingOfIntegersEquiv hg).apply_symm_apply x⟩, fun hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_of_equiv (galoisRingOfIntegersEquiv hg) x).1 hx
    rw [← hyx]
    simpa using hy
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv w.asIdeal u.asIdeal (galoisRingOfIntegersEquiv hg) e).toEquiv).symm

theorem smul_max (g : AbsGaloisRat) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  have := hP
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g⁻¹)

theorem cof_image (hg : ∀ x ∈ L, g x ∈ L) {Q : RamanujanSelberg.Pl L → Prop} (hQ : ∀ᶠ u in cofinite, Q u) :
    ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∀ (P : Ideal Zb) (u : RamanujanSelberg.Pl L), Lies P w → Lies (g • P) u → Q u := by
  rw [Filter.eventually_cofinite] at hQ ⊢
  refine (hQ.biUnion (t := fun u => {w : RamanujanSelberg.Pl L | ∃ P : Ideal Zb, Lies P w ∧ Lies (g • P) u})
    fun u _ => ?_).subset fun w hw => ?_
  · refine Set.Subsingleton.finite fun w₁ h₁ w₂ h₂ => ?_
    obtain ⟨P, hP, hu⟩ := h₁
    obtain ⟨Q', hQ', hu'⟩ := h₂
    exact lies_unique hg hP hu hQ' hu'
  · simp only [Set.mem_ofPred_eq] at hw
    push Not at hw
    obtain ⟨P, u, hP, hu, hn⟩ := hw
    exact Set.mem_biUnion hn ⟨P, hP, hu⟩

theorem conj_mem (hg : ∀ x ∈ L, g x ∈ L) {x : AbsGaloisRat} (hx : x ∈ Gal L) : g * x * g⁻¹ ∈ Gal L := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hx ⊢
  intro y hy
  show g (x (g⁻¹ y)) = y
  rw [hx _ (pres_inv hg y hy)]
  exact g.apply_symm_apply y

theorem under_smul_fix {k : AbsGaloisRat} (hk : k ∈ Gal L) (P : Ideal Zb) : (k • P).under (𝓞 L) = P.under (𝓞 L) := by
  refine Ideal.ext fun x => ?_
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap]
  have hx : k • algebraMap (𝓞 L) Zb x = algebraMap (𝓞 L) Zb x :=
    RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hk _ (x : L).2)
  conv_lhs => rw [← hx]
  exact Ideal.smul_mem_pointwise_smul_iff
end gal

section sat
variable {K : Fld} [NumberField K] {n : ℕ}

theorem sph_of_mem {φ ψ : RamanujanSelberg.G K n → ℂ} (h : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (h0 : ψ ≠ 0) : ArtinGalois.Aut.Sph φ := by
  by_contra hs
  apply h0
  unfold ArtinGalois.Aut.SatakeSpan at h
  have e : {ψ : RamanujanSelberg.G K n → ℂ | ArtinGalois.Aut.Sph φ ∧ RamanujanSelberg.IsCuspForm ψ ∧
      ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a} = ∅ := by
    ext x; simp [hs]
  rw [e, Submodule.span_empty] at h
  exact (Submodule.mem_bot ℂ).1 h

theorem mem_span_self_of_isCuspForm {φ : RamanujanSelberg.G K n → ℂ} (hs : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hs, hc, Filter.Eventually.of_forall fun _ _ h => h⟩
end sat

section gl1
theorem glOne_mul_comm₂ {R : Type} [CommRing R] (a b : GL (Fin 1) R) : a * b = b * a := by
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem glOne_entry_eq_neg_one {R : Type} [Field R] (u : GL (Fin 1) R) (h1 : u ≠ 1) (h2 : u * u = 1) : u.val 0 0 = -1 := by
  have e : u.val 0 0 * u.val 0 0 = 1 := by
    have := congrArg (fun v : GL (Fin 1) R => v.val 0 0) h2
    simpa [Matrix.mul_apply] using this
  rcases mul_self_eq_one_iff.1 e with h | h
  · exfalso
    apply h1
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    simpa using h
  · exact h
end gl1

end ArtinGaloisProofs.F8_pol
