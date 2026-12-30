import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.KrasnerGlobalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.gwSol

theorem conj_mem_Dec_inf_Gal (z : Pt) (s : G) (hs : s ∈ Dec z.P) (h : G) (hh : h ∈ z.D) :
    s * h * s⁻¹ ∈ Dec z.P ⊓ Gal (z.k.map (s : G).toAlgHom) := by
  refine ⟨(Dec z.P).mul_mem ((Dec z.P).mul_mem hs hh.1) ((Dec z.P).inv_mem hs), mem_Gal.2 fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 hy
  have := mem_Gal.1 hh.2 a ha
  simp only [AlgEquiv.mul_apply] at this ⊢
  have e : s⁻¹ (s a) = a := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  change s (h (s⁻¹ (s a))) = s a
  rw [e, this]

theorem ext_comp {x y w : Pt} {f : x.K →+* y.K} {f' : y.K →+* w.K} (hxy : x.IsLocalExtension y) (h : x.IsExt y f)
    (h' : y.IsExt w f') : x.IsExt w (f'.comp f) := by
  refine ⟨h'.1.comp h.1, fun a b hab => ?_⟩
  rw [RingHom.comp_apply, h.2 a ⟨(a : Qb), hxy.1 a.2⟩ rfl]
  exact h'.2 _ b hab

theorem over_conj (z : Pt) (s : G) (hs : s ∈ Dec z.P) (fd₂ : FiniteDimensional ℚ (z.k.map (s : G).toAlgHom)) :
    AutomorphicRepresentationsGL.Over (IntermediateField.equivMap z.k (s : G).toAlgHom).toRingEquiv z.v (ptP _ fd₂ z.P z.max).v := by
  intro a
  rw [← z.ov]
  show algebraMap _ Zb a ∈ z.P ↔ algebraMap _ Zb _ ∈ z.P
  have e : algebraMap _ Zb (RingOfIntegers.mapRingHom (IntermediateField.equivMap z.k (s : G).toAlgHom).toRingEquiv.toRingHom a)
      = s • algebraMap _ Zb a := rfl
  rw [e]
  conv_rhs => rw [← show s • z.P = z.P from hs]
  exact (Ideal.smul_mem_pointwise_smul_iff).symm

theorem csm {K B : Type} [Field K] [TopologicalSpace K] [Field B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : K →+* B) (hf : Continuous f) : letI := f.toAlgebra; ContinuousSMul K B := by
  let _ := f.toAlgebra
  exact ⟨continuous_mul.comp (hf.prodMap continuous_id)⟩

theorem normD (x z : Pt) (hz : x.IsLocalExtension z) (g : x.K →+* z.K) (hg : x.IsExt z g)
    (hN : letI := g.toAlgebra; Normal x.K z.K) (s : G) (hs : s ∈ x.D) (h : G) (hh : h ∈ z.D) :
    s * h * s⁻¹ ∈ z.D := by
  have hsP : s ∈ Dec z.P := hz.2 ▸ hs.1
  have hsF : s ∈ Gal x.k := hs.2
  have fdz := z.fd
  have fd₂ : FiniteDimensional ℚ (z.k.map (s : G).toAlgHom) := IntermediateField.finiteDimensional_map _
  have : NumberField (z.k.map (s : G).toAlgHom) := { to_finiteDimensional := fd₂ }
  let z₂ : Pt := ptP (z.k.map (s : G).toAlgHom) fd₂ z.P z.max
  have hc : s * h * s⁻¹ ∈ z₂.D := conj_mem_Dec_inf_Gal z s hsP h hh
  suffices hle : z₂.D ≤ z.D from hle hc
  have fdu : FiniteDimensional ℚ (z.k ⊔ (z.k.map (s : G).toAlgHom) : Fld) := inferInstance
  let u : Pt := ptP (z.k ⊔ (z.k.map (s : G).toAlgHom)) fdu z.P z.max
  have hzu : z.IsLocalExtension u := ⟨le_sup_left, rfl⟩
  have hz₂u : z₂.IsLocalExtension u := ⟨le_sup_right, rfl⟩
  have hxu : x.IsLocalExtension u := ⟨hz.1.trans le_sup_left, hz.2⟩
  have huD : u.D ≤ z.D := fun t ht => ⟨ht.1, Gal_anti le_sup_left ht.2⟩
  have hxk2 : x.k ≤ (z.k.map (s : G).toAlgHom) := fun a ha => (IntermediateField.mem_map _).2 ⟨a, hz.1 ha, mem_Gal.1 hsF a ha⟩
  have hxz₂ : x.IsLocalExtension z₂ := ⟨hxk2, hz.2⟩
  obtain ⟨c, hci, hc'⟩ : ∃ c : z.K ≃+* z₂.K, Isometry c ∧ ∀ e : z.k, c (algebraMap z.k z.K e) =
      algebraMap z₂.k z₂.K ((IntermediateField.equivMap z.k (s : G).toAlgHom).toRingEquiv e) :=
    AutomorphicRepresentationsGL.Over.equiv (over_conj z s hsP fd₂)
  obtain ⟨ι₁, hι₁, -⟩ := WeilDeligneTheory.F.ext z u hzu
  obtain ⟨ι₂, hι₂, -⟩ := WeilDeligneTheory.F.ext z₂ u hz₂u
  let g₂ : x.K →+* z₂.K := c.toRingHom.comp g
  have hg₂ : x.IsExt z₂ g₂ := by
    refine ⟨hci.continuous.comp hg.1, fun a b hab => ?_⟩
    show c (g _) = _
    rw [hg.2 a ⟨(a : Qb), hz.1 a.2⟩ rfl]
    have := hc' ⟨(a : Qb), hz.1 a.2⟩
    refine this.trans (congrArg _ (Subtype.ext ?_))
    show s (a : Qb) = (b : Qb)
    rw [mem_Gal.1 hsF a a.2, hab]
  have huniq : ι₁.comp g = ι₂.comp g₂ :=
    (WeilDeligneTheory.F.ext x u hxu).unique (ext_comp hz hg hι₁) (ext_comp hxz₂ hg₂ hι₂)
  let _ : Algebra x.K z.K := g.toAlgebra
  let _ : Algebra x.K z₂.K := g₂.toAlgebra
  let _ : Algebra x.K u.K := (ι₁.comp g).toAlgebra
  let ι₂' : z₂.K →ₐ[x.K] u.K := { ι₂ with commutes' := fun a => (RingHom.congr_fun huniq a).symm }
  let ι₁' : z.K →ₐ[x.K] u.K := { ι₁ with commutes' := fun a => rfl }
  let c' : z.K ≃ₐ[x.K] z₂.K := { c with commutes' := fun a => rfl }
  have hN₂ : Normal x.K z₂.K := Normal.of_algEquiv c'
  have : FiniteDimensional x.K z₂.K := WeilDeligneTheory.F.fin_ext hxz₂.1 hg₂
  let E := ι₂'.fieldRange
  let e₂ : z₂.K ≃ₐ[x.K] E := AlgEquiv.ofInjectiveField ι₂'
  have : Normal x.K E := Normal.of_algEquiv e₂
  have hf := AlgHom.fieldRange_of_normal ((ι₁'.comp c'.symm.toAlgHom).comp e₂.symm.toAlgHom)
  have h1 : ∀ y : z.K, ι₁ y ∈ E := fun y => by
    rw [← hf, AlgHom.mem_fieldRange]
    refine ⟨e₂ (c' y), ?_⟩
    simp [ι₁']
  have : FiniteDimensional x.K E := LinearEquiv.finiteDimensional e₂.toLinearEquiv
  have := csm (ι₁.comp g) (hι₁.1.comp hg.1)
  have hcl : IsClosed (E : Set u.K) := Submodule.closed_of_finiteDimensional E.toSubalgebra.toSubmodule
  have hsup : ∀ y, y ∈ IntermediateField.adjoin ℚ ((z.k : Set Qb) ∪ (z.k.map (s : G).toAlgHom)) →
      y ∈ (z.k ⊔ z.k.map (s : G).toAlgHom) := fun y h => by rw [IntermediateField.sup_def]; exact h
  have hmem : ∀ y : u.k, algebraMap u.k u.K y ∈ E := by
    suffices H : ∀ y (_ : y ∈ IntermediateField.adjoin ℚ ((z.k : Set Qb) ∪ (z.k.map (s : G).toAlgHom)))
        (hu : y ∈ (z.k ⊔ z.k.map (s : G).toAlgHom)), algebraMap u.k u.K ⟨y, hu⟩ ∈ E from
      fun y => H y.1 (by rw [← IntermediateField.sup_def]; exact y.2) y.2
    intro y hy'
    induction hy' using IntermediateField.adjoin_induction with
    | mem a ha =>
      intro hu
      rcases ha with ha | ha
      · rw [← hι₁.2 ⟨a, ha⟩ ⟨a, hu⟩ rfl]
        exact h1 _
      · rw [← hι₂.2 ⟨a, ha⟩ ⟨a, hu⟩ rfl, AlgHom.mem_fieldRange]
        exact ⟨_, rfl⟩
    | algebraMap r =>
      intro hu
      have h := RingHom.congr_fun (RingHom.ext_rat ((algebraMap u.k u.K).comp (algebraMap ℚ u.k))
        ((algebraMap x.K u.K).comp (algebraMap ℚ x.K))) r
      have e : algebraMap u.k u.K ⟨algebraMap ℚ Qb r, hu⟩ = algebraMap x.K u.K (algebraMap ℚ x.K r) := h
      rw [e]
      exact E.algebraMap_mem _
    | add a b hx hy ha hb =>
      intro hu
      have e : (⟨a + b, hu⟩ : u.k) = ⟨a, hsup a hx⟩ + ⟨b, hsup b hy⟩ := rfl
      rw [e, map_add]
      exact E.add_mem (ha _) (hb _)
    | inv a hx ha =>
      intro hu
      have e : (⟨a⁻¹, hu⟩ : u.k) = (⟨a, hsup a hx⟩ : u.k)⁻¹ := rfl
      rw [e, map_inv₀]
      exact E.inv_mem (ha _)
    | mul a b hx hy ha hb =>
      intro hu
      have e : (⟨a * b, hu⟩ : u.k) = ⟨a, hsup a hx⟩ * ⟨b, hsup b hy⟩ := rfl
      rw [e, map_mul]
      exact E.mul_mem (ha _) (hb _)
  have hsurj : Function.Surjective ι₂ := by
    intro b
    have hb : b ∈ E := (HeightOneSpectrum.denseRange_algebraMap u.k u.v).induction_on b hcl hmem
    obtain ⟨a, ha⟩ := (AlgHom.mem_fieldRange).1 hb
    exact ⟨a, ha⟩
  let e : z₂.K ≃+* u.K := RingEquiv.ofBijective ι₂ ⟨ι₂.injective, hsurj⟩
  have hD := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.d_eq hz₂u (e := e) ⟨hι₂.1, fun a => hι₂.2 a _ rfl⟩
  exact hD.le.trans huD

end ArtinGaloisProofs.gwSol
