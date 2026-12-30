import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
open ArtinAllFields ArtinAllFields.EF.Sh IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {n : ℕ}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem isPrimeSet_pPlaces (K : ArtinSoluble.LimitField p) : ArtinSoluble.IsPrimeSet K.toSubgroup (ArtinSoluble.pPlaces p) where
  stable := fun g _ w hw => by
    show (g • w).char = _
    rw [ArtinSoluble.Place.char_smul]
    exact hw
  finite := (Set.finite_singleton (Filter.Germ.const p)).subset fun _ ⟨w, hw, e⟩ => e ▸ hw

def congr (r : ArtinSoluble.MatRep F.G (Fin n) O) (m : ℕ) : Subgroup F.G :=
  MonoidHom.ker (((Ideal.Quotient.mk (maximalIdeal O ^ m)).mapMatrix : Matrix (Fin n) (Fin n) O →+* _).toMonoidHom.comp r)

theorem mem_congr (r : ArtinSoluble.MatRep F.G (Fin n) O) (m : ℕ) (g : F.G) :
    g ∈ congr r m ↔ ∀ i j, (r g - 1) i j ∈ maximalIdeal O ^ m := by
  simp only [congr, MonoidHom.mem_ker, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · intro h
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    have := h i j
    rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

theorem rep_eq_one_of_toAbsGaloisRat_eq_one (D : Num F) {r : ArtinSoluble.MatRep F.G (Fin n) O} (hrep : ArtinSoluble.MatRep.IsRep O r (ArtinSoluble.pPlaces p))
    (x : F.G) (hx : ArtinSoluble.toAbsoluteGalois p x = 1) : r x = 1 := by
  have hK : ArtinSoluble.IsFixedField F.K.toSubgroup := fun g hg => by
    show g ∈ (F.K : Subgroup (ArtinSoluble.𝔾 p))
    rw [D.eq]
    show ArtinSoluble.toAbsoluteGalois p g ∈ D.fld.fixingSubgroup
    rw [hg]
    exact one_mem _
  have hc := ArtinSoluble.MatRep.cont_iff.1 hrep.cont
  have key : ∀ m : ℕ, x ∈ congr r m := by
    intro m
    have hopen : IsOpen ((congr r m : Set F.G)) := Subgroup.isOpen_of_mem_nhds _ (by
      filter_upwards [hc m] with g hg
      exact (mem_congr r m g).2 hg)
    let L : ArtinSoluble.LimitField p := ⟨(congr r m).map F.G.subtype, by
      have := (F.K.isOpen).isOpenMap_subtype_val _ hopen
      exact this⟩
    have hun : ArtinSoluble.UnramOutside F.K.toSubgroup L.toSubgroup (ArtinSoluble.pPlaces p) := by
      intro w hw g hg
      refine ⟨⟨g, hg.2⟩, ?_, rfl⟩
      have h1 : r ⟨g, hg.2⟩ = 1 := hrep.unr _ ⟨w, hw, hg.1⟩
      exact (mem_congr r m _).2 fun i j => by rw [h1, sub_self]; exact zero_mem _
    have hL := ArtinSoluble.isFixedField_of_unramOutside hK (isPrimeSet_pPlaces F.K) (fun w hw => ⟨p, hw⟩) hun
    obtain ⟨y, hy, e⟩ := hL x hx
    rw [Subtype.ext e] at hy
    exact hy
  ext i j
  have h0 : (r x - 1) i j ∈ ⨅ m : ℕ, maximalIdeal O ^ m := Submodule.mem_iInf _ |>.2 fun m => (mem_congr r m x).1 (key m) i j
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top, Ideal.mem_bot, Matrix.sub_apply,
    sub_eq_zero] at h0
  exact h0

end ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
