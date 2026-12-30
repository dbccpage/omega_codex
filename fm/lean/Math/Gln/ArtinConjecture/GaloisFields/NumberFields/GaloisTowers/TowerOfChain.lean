import Gln.ArtinConjecture.GaloisFields.NumberFields.GaloisTowers.GaloisCompositum
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField
noncomputable section
namespace ArtinGaloisProofs.fields
open DworkFamily.St
open ArtinGalois.GaloisTowerLayers (IsPrimeDegreeGaloisStep NormalQ)

section tw
variable {K K' : Fld} (hK : K ≤ K')

def towerInclusionAlgHom : letI := ArtinGalois.alg hK; ↥K' →ₐ[↥K] Qb :=
  letI := ArtinGalois.alg hK
  { K'.val.toRingHom with commutes' := fun _ => rfl }

def iota (b : Fld) (h : K ≤ b) : letI := ArtinGalois.alg hK; IntermediateField K K' :=
  letI := ArtinGalois.alg hK
  (IntermediateField.extendScalars h).comap (towerInclusionAlgHom hK)

theorem mem_iota (b : Fld) (h : K ≤ b) (x : K') : letI := ArtinGalois.alg hK; x ∈ iota hK b h ↔ (x : Qb) ∈ b := Iff.rfl

theorem iota_top : letI := ArtinGalois.alg hK; iota hK K' hK = ⊤ := by
  letI := ArtinGalois.alg hK
  ext x
  exact ⟨fun _ => trivial, fun _ => x.2⟩

theorem iota_bot : letI := ArtinGalois.alg hK; iota hK K le_rfl = ⊥ := by
  letI := ArtinGalois.alg hK
  ext x
  rw [mem_iota, IntermediateField.mem_bot]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  · rintro ⟨a, rfl⟩
    exact a.2

theorem iota_mono {b c : Fld} (hb : K ≤ b) (hc : K ≤ c) (h : b ≤ c) :
    letI := ArtinGalois.alg hK; iota hK b hb ≤ iota hK c hc := fun _ hx => h hx

theorem iota_step {b c : Fld} (hb : K ≤ b) (hc : K ≤ c) (hcK : c ≤ K') (hs : IsPrimeDegreeGaloisStep b c) :
    letI := ArtinGalois.alg hK; ∃ h : iota hK b hb ≤ iota hK c hc,
      IsGalois ↥(iota hK b hb) ↥(IntermediateField.extendScalars h) ∧
      (Module.finrank ↥(iota hK b hb) ↥(IntermediateField.extendScalars h)).Prime := by
  letI := ArtinGalois.alg hK
  obtain ⟨h, _, hG, hp⟩ := hs
  letI := ArtinGalois.alg h
  have hle := iota_mono hK hb hc h
  refine ⟨hle, ?_⟩
  let i : ↥(iota hK b hb) ≃+* ↥b :=
    { toFun := fun x => ⟨((x : K') : Qb), x.2⟩
      invFun := fun y => ⟨⟨y, hcK (h y.2)⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let j : ↥(IntermediateField.extendScalars hle) ≃+* ↥c :=
    { toFun := fun x => ⟨((x : K') : Qb), x.2⟩
      invFun := fun y => ⟨⟨y, hcK y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hcomp : (algebraMap ↥b ↥c).comp i.toRingHom = j.toRingHom.comp
      (algebraMap ↥(iota hK b hb) ↥(IntermediateField.extendScalars hle)) := RingHom.ext fun _ => rfl
  refine ⟨IsGalois.of_equiv_equiv (F := ↥b) (E := ↥c) (f := i.symm) (g := j.symm) ?_, ?_⟩
  · refine RingHom.ext fun _ => rfl
  · rw [Algebra.finrank_eq_of_equiv_equiv i j hcomp]
    exact hp

theorem tower_of_chain' {K'' : Fld} (h : Relation.ReflTransGen IsPrimeDegreeGaloisStep K K'') (hK' : K ≤ K'') :
    letI := ArtinGalois.alg hK'; SolubleTowers.IsTower K K'' := by
  letI := ArtinGalois.alg hK'
  have key : ∀ b, ∀ hch : Relation.ReflTransGen IsPrimeDegreeGaloisStep K b, ∀ _ : b ≤ K'',
      Relation.ReflTransGen (fun E E' : IntermediateField K K'' => ∃ h : E ≤ E',
        IsGalois E (IntermediateField.extendScalars h) ∧
        (Module.finrank E (IntermediateField.extendScalars h)).Prime) ⊥ (iota hK' b (chain_le hch)) := by
    intro b hch
    induction hch with
    | refl => intro _; rw [iota_bot]
    | @tail c d hcd hs ih =>
      intro hd
      exact (ih (hs.1.trans hd)).tail (iota_step hK' (chain_le hcd) (chain_le (hcd.tail hs)) hd hs)
  have := key K'' h le_rfl
  unfold SolubleTowers.IsTower
  rwa [iota_top] at this

end tw
end ArtinGaloisProofs.fields
