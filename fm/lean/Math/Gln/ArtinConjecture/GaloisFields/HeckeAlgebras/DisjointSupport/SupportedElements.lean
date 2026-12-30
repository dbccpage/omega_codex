import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.SupportRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorSupportExpansion
open ArtinGalois.Fam CategoryTheory
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

variable {B : Base} {D : Datum B}

def IsSupportedOnPPlaces (C : RamanujanSelberg.Pl D.K → Prop) (g : PadicGeneralLinearProduct D) : Prop := ∀ w : PlP D, ¬ C w.1 → g w = 1

def IsSupportedOnPlaces (C : RamanujanSelberg.Pl D.K → Prop) (x : FiniteAdelicGL₁₁ D) : Prop := ∀ w, ¬ C w → atW D w x = 1

def Disj (C C' : RamanujanSelberg.Pl D.K → Prop) : Prop := ∀ w, C w → C' w → False

lemma mul_comm_of_isSupportedOnPlaces_disjoint {C C' : RamanujanSelberg.Pl D.K → Prop} (hd : Disj C C') {x y : FiniteAdelicGL₁₁ D} (hx : IsSupportedOnPlaces C x) (hy : IsSupportedOnPlaces C' y) :
    x * y = y * x := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w => by
  rw [map_mul, map_mul]
  by_cases h : C w
  · rw [hy w (fun h' => hd w h h'), one_mul, mul_one]
  · rw [hx w h, one_mul, mul_one]

lemma mul_comm_of_isSupportedOnPPlaces_disjoint {C C' : RamanujanSelberg.Pl D.K → Prop} (hd : Disj C C') {g g' : PadicGeneralLinearProduct D} (hg : IsSupportedOnPPlaces C g) (hg' : IsSupportedOnPPlaces C' g') :
    g * g' = g' * g := funext fun w => by
  show g w * g' w = g' w * g w
  by_cases h : C w.1
  · rw [hg' w (fun h' => hd _ h h'), one_mul, mul_one]
  · rw [hg w h, one_mul, mul_one]

lemma isSupportedOnPPlaces_pPart {C : RamanujanSelberg.Pl D.K → Prop} {x : FiniteAdelicGL₁₁ D} (hx : IsSupportedOnPlaces C x) : IsSupportedOnPPlaces C (pPart D x) :=
  fun w h => hx w.1 h

lemma isSupportedOnPPlaces_one (C : RamanujanSelberg.Pl D.K → Prop) : IsSupportedOnPPlaces (D := D) C 1 := fun _ _ => rfl

section sc
variable {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
  [Algebra O A]

lemma scAct_comm (r r' : Ql B.p) (g g' : PadicGeneralLinearProduct D) (h : g * g' = g' * g) :
    scAct D Lt A r g * scAct D Lt A r' g' = scAct D Lt A r' g' * scAct D Lt A r g := by
  unfold scAct
  by_cases h1 : ∀ x ∈ Lt, (r • WeylModulePadicRepresentation W g) x ∈ Lt
  · by_cases h2 : ∀ x ∈ Lt, (r' • WeylModulePadicRepresentation W g') x ∈ Lt
    · rw [dif_pos h1, dif_pos h2, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.baseChange_comp,
        ← LinearMap.baseChange_comp]
      congr 1
      refine LinearMap.ext fun x => Subtype.ext ?_
      show (r • WeylModulePadicRepresentation W g) ((r' • WeylModulePadicRepresentation W g') x.1) = (r' • WeylModulePadicRepresentation W g') ((r • WeylModulePadicRepresentation W g) x.1)
      simp only [LinearMap.smul_apply, map_smul]
      rw [smul_comm r r']
      congr 2
      rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply]
    · rw [dif_neg h2]; simp
  · rw [dif_neg h1]; simp

lemma scAct_one : scAct D Lt A 1 (1 : PadicGeneralLinearProduct D) = 1 := by
  unfold scAct
  have h : ∀ x ∈ Lt, ((1 : Ql B.p) • WeylModulePadicRepresentation W (1 : PadicGeneralLinearProduct D)) x ∈ Lt := fun x hx => by simpa using hx
  rw [dif_pos h]
  have e : (((1 : Ql B.p) • WeylModulePadicRepresentation W (1 : PadicGeneralLinearProduct D)).restrictScalars O).restrict h = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp
  rw [e, LinearMap.baseChange_id]
  rfl

def Gen1 (C : RamanujanSelberg.Pl D.K → Prop) (L : Module.End A (TensorProduct O A Lt)) : Prop :=
  ∃ (c : A) (r : Ql B.p) (g : PadicGeneralLinearProduct D), IsSupportedOnPPlaces C g ∧ L = c • scAct D Lt A r g

def Gen (C : RamanujanSelberg.Pl D.K → Prop) (L : Module.End A (TensorProduct O A Lt)) : Prop :=
  ∃ (c : A) (r r' : Ql B.p) (g g' : PadicGeneralLinearProduct D), IsSupportedOnPPlaces C g ∧ IsSupportedOnPPlaces C g' ∧
    L = c • (scAct D Lt A r g * scAct D Lt A r' g')

variable {Lt A}

lemma gen_of_gen1 {C : RamanujanSelberg.Pl D.K → Prop} {L : Module.End A (TensorProduct O A Lt)} (h : Gen1 Lt A C L) :
    Gen Lt A C L := by
  obtain ⟨c, r, g, hg, rfl⟩ := h
  exact ⟨c, r, 1, g, 1, hg, isSupportedOnPPlaces_one C, by rw [scAct_one, mul_one]⟩

lemma gen_mul {C : RamanujanSelberg.Pl D.K → Prop} {L L' : Module.End A (TensorProduct O A Lt)} (h : Gen1 Lt A C L)
    (h' : Gen1 Lt A C L') : Gen Lt A C (L * L') := by
  obtain ⟨c, r, g, hg, rfl⟩ := h
  obtain ⟨c', r', g', hg', rfl⟩ := h'
  exact ⟨c * c', r, r', g, g', hg, hg', by rw [smul_mul_smul_comm]⟩

lemma gen_comm {C C' : RamanujanSelberg.Pl D.K → Prop} (hd : Disj C C') {L L' : Module.End A (TensorProduct O A Lt)}
    (h : Gen Lt A C L) (h' : Gen Lt A C' L') : L * L' = L' * L := by
  obtain ⟨c, r1, r2, g1, g2, h1, h2, rfl⟩ := h
  obtain ⟨c', r3, r4, g3, g4, h3, h4, rfl⟩ := h'
  have k : ∀ {r r' : Ql B.p} {g g' : PadicGeneralLinearProduct D}, IsSupportedOnPPlaces C g → IsSupportedOnPPlaces C' g' →
      Commute (scAct D Lt A r g) (scAct D Lt A r' g') := fun hg hg' =>
    scAct_comm Lt A _ _ _ _ (mul_comm_of_isSupportedOnPPlaces_disjoint hd hg hg')
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c c']
  congr 1
  exact (((k h1 h3).mul_right (k h1 h4)).mul_left ((k h2 h3).mul_right (k h2 h4))).eq
end sc

section fu
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma comm_of {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (ψ ψ' : FuR D U ρ ⟶ FuR D U ρ)
    (Rs Rs' : Finset (FiniteAdelicGL₁₁ D)) (a b : FiniteAdelicGL₁₁ D → Module.End R M)
    (h1 : ∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, a x (f.1 (g * x)))
    (h2 : ∀ f g, (Rep.fn D ψ' f).1 g = ∑ y ∈ Rs', b y (f.1 (g * y)))
    (hc : ∀ x ∈ Rs, ∀ y ∈ Rs', x * y = y * x ∧ a x * b y = b y * a x) : ψ ≫ ψ' = ψ' ≫ ψ := by
  apply ArtinGaloisProofs.DoubleCosetLeftReps.hom_eq
  intro f g
  rw [ArtinGaloisProofs.DoubleCosetLeftReps.fn_comp, ArtinGaloisProofs.DoubleCosetLeftReps.fn_comp]
  simp only [h1, h2, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨e1, e2⟩ := hc x hx y hy
  rw [mul_assoc, mul_assoc, ← e1]
  exact (LinearMap.congr_fun e2 _).symm
end fu

section mask
lemma adelicRestrictToPlaces_mul (C : RamanujanSelberg.Pl D.K → Prop) (a b : FiniteAdelicGL₁₁ D) :
    ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C (a * b) = ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C a * ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C b :=
  ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w => by
    rw [map_mul, ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, map_mul]
    split_ifs <;> simp

lemma adelicRestrictToPlaces_eq_self {C : RamanujanSelberg.Pl D.K → Prop} {x : FiniteAdelicGL₁₁ D} (hx : IsSupportedOnPlaces C x) : ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x = x :=
  ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w => by
    rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces]
    split_ifs with h
    · rfl
    · exact (hx w h).symm

lemma isSupportedOnPlaces_adelicRestrictToPlaces (C : RamanujanSelberg.Pl D.K → Prop) (x : FiniteAdelicGL₁₁ D) : IsSupportedOnPlaces C (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x) := fun w h => by
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, if_neg h]

lemma isSupportedOnPlaces_compl_restrict_inv_mul (C : RamanujanSelberg.Pl D.K → Prop) (x : FiniteAdelicGL₁₁ D) :
    IsSupportedOnPlaces (fun w => ¬ C w) ((ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x)⁻¹ * x) := fun w h => by
  have h' : C w := not_not.1 h
  rw [map_mul, map_inv, ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, if_pos h', inv_mul_cancel]

lemma isSupportedOnPlaces_inv {C : RamanujanSelberg.Pl D.K → Prop} {x : FiniteAdelicGL₁₁ D} (hx : IsSupportedOnPlaces C x) : IsSupportedOnPlaces C x⁻¹ := fun w h => by
  rw [map_inv, hx w h, inv_one]

lemma proj_key {C : RamanujanSelberg.Pl D.K → Prop} {U : Subgroup (FiniteAdelicGL₁₁ D)} (hU : ∀ u ∈ U, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ U)
    {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces C t) {x : FiniteAdelicGL₁₁ D} (hx : ∃ u ∈ U, ∃ u' ∈ U, x = u * t * u') :
    (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x)⁻¹ * x ∈ U ∧ ∃ u ∈ U, ∃ u' ∈ U, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x = u * t * u' := by
  obtain ⟨u, hu, u', hu', rfl⟩ := hx
  have em : ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C (u * t * u') =
      ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u * t * ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u' := by
    rw [adelicRestrictToPlaces_mul, adelicRestrictToPlaces_mul, adelicRestrictToPlaces_eq_self ht]
  refine ⟨?_, ⟨_, hU u hu, _, hU u' hu', em⟩⟩
  rw [em]
  set m := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u
  set m' := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u'
  have hc : (m⁻¹ * u) * t = t * (m⁻¹ * u) :=
    mul_comm_of_isSupportedOnPlaces_disjoint (C := fun w => ¬ C w) (C' := C) (fun w h h' => h h') (isSupportedOnPlaces_compl_restrict_inv_mul C u) ht
  have e : (m * t * m')⁻¹ * (u * t * u') = m'⁻¹ * (m⁻¹ * u) * u' := by
    calc (m * t * m')⁻¹ * (u * t * u') = m'⁻¹ * t⁻¹ * ((m⁻¹ * u) * t) * u' := by group
      _ = m'⁻¹ * t⁻¹ * (t * (m⁻¹ * u)) * u' := by rw [hc]
      _ = m'⁻¹ * (m⁻¹ * u) * u' := by group
  rw [e]
  exact U.mul_mem (U.mul_mem (U.inv_mem (hU u' hu')) (U.mul_mem (U.inv_mem (hU u hu)) hu)) hu'

lemma proj_reps {C : RamanujanSelberg.Pl D.K → Prop} {U : Subgroup (FiniteAdelicGL₁₁ D)} (hU : ∀ u ∈ U, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ U)
    {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces C t) {Rs0 : Finset (FiniteAdelicGL₁₁ D)} (hR : IsReps D U t Rs0) :
    IsReps D U t (Rs0.image (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C)) ∧
    ((∀ x ∈ Rs0, x * t⁻¹ ∈ U) → ∀ x ∈ Rs0.image (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C), x * t⁻¹ ∈ U) ∧
    ∀ x ∈ Rs0.image (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C), IsSupportedOnPlaces C x := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun hT x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    exact (proj_key hU ht (hR.1 x0 hx0)).2
  · obtain ⟨x0, ⟨hx0, hx0y⟩, huniq⟩ := hR.2 y hy
    have k0 := (proj_key hU ht (hR.1 x0 hx0)).1
    refine ⟨ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x0, ⟨Finset.mem_image.2 ⟨x0, hx0, rfl⟩, ?_⟩, ?_⟩
    · have := U.mul_mem k0 hx0y
      simpa [mul_assoc] using this
    · rintro z ⟨hz, hzy⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hz
      have k1 := (proj_key hU ht (hR.1 x1 hx1)).1
      have h1 : x1⁻¹ * y ∈ U := by
        have := U.mul_mem (U.inv_mem k1) hzy
        simpa [mul_assoc] using this
      rw [huniq x1 ⟨hx1, h1⟩]
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    have e : ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x0 * t⁻¹ = ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C (x0 * t⁻¹) := by
      rw [adelicRestrictToPlaces_mul, adelicRestrictToPlaces_eq_self (isSupportedOnPlaces_inv ht)]
    rw [e]
    exact hU _ (hT x0 hx0)
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    exact isSupportedOnPlaces_adelicRestrictToPlaces C x0

lemma canon {G : Type} [Group G] (H : Subgroup G) (P : G → Prop) (Cs : Finset G)
    (hC : ∀ y, P y → ∃ x ∈ Cs, x⁻¹ * y ∈ H) (hCP : ∀ x ∈ Cs, P x) :
    ∃ Rs : Finset G, (∀ x ∈ Rs, P x) ∧ ∀ y, P y → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ H := by
  let rep : G → G := fun y => Classical.epsilon (fun x => x ∈ Cs ∧ x⁻¹ * y ∈ H)
  have rep_congr : ∀ y y', y⁻¹ * y' ∈ H → rep y = rep y' := by
    intro y y' h
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext x
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := H.mul_mem h2 h
      simpa [mul_assoc] using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := H.mul_mem h2 (H.inv_mem h)
      simpa [mul_assoc] using this
  have rep_spec : ∀ y, (∃ x ∈ Cs, x⁻¹ * y ∈ H) → rep y ∈ Cs ∧ (rep y)⁻¹ * y ∈ H := fun y hy =>
    Classical.epsilon_spec (p := fun x => x ∈ Cs ∧ x⁻¹ * y ∈ H) hy
  have self_spec : ∀ c ∈ Cs, rep c ∈ Cs ∧ (rep c)⁻¹ * c ∈ H := fun c hc =>
    rep_spec c ⟨c, hc, by simp⟩
  refine ⟨Cs.image rep, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact hCP _ (self_spec c hc).1
  · intro y hy
    obtain ⟨hr1, hr2⟩ := rep_spec y (hC y hy)
    refine ⟨rep y, ⟨Finset.mem_image.2 ⟨rep y, hr1, rep_congr _ _ hr2⟩, hr2⟩, ?_⟩
    rintro x ⟨hx, hxy⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    apply rep_congr
    have := H.mul_mem (H.inv_mem (self_spec c hc).2) hxy
    simpa [mul_assoc] using this
end mask

end ArtinGaloisProofs.OperatorSupportExpansion
