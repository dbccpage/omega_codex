import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
noncomputable section
namespace ArtinSoluble
open Function Filter
variable {p : ℕ} [Fact p.Prime]

namespace Place
variable {v : QPlace} {x : GQ}

theorem ofAbsGaloisRat_smul_ofQ (x : GQ) (v : QPlace) : ofAbsGaloisRat p x • ofQ p v = ofQ p (x • v) := ofSeq_smul _ _

theorem bijOn_ofQ (v : QPlace) :
    Set.BijOn (toAbsoluteGalois p) (ofQ p v).D v.D ∧ Set.BijOn (toAbsoluteGalois p) (ofQ p v).I v.I := by
  obtain ⟨_, -, -, b, -⟩ := IsFixed.exists_qPlace (w := ofQ p v) ⟨v.char, char_ofSeq _⟩
  have key : ∀ C : Subgroup GQ, IsClosed (C : Set GQ) → ∀ H ≤ (ofQ p v).D, H = limSub p (fun _ => C) →
      Set.BijOn (toAbsoluteGalois p) H C := by
    rintro C hC _ l rfl
    refine ⟨fun x hx => ?_, b.injOn.mono l, fun x hx => ⟨ofAbsGaloisRat p x, ?_, by simp⟩⟩
    · refine closure_minimal ?_ (hC.preimage (toAbsoluteGalois p).continuous) hx
      rintro _ ⟨s, hs, rfl⟩
      exact (show toAbsoluteGalois p (ofSeq p s) ∈ C by
        rw [toAbsGaloisRat_ofSeq]; exact hC.mem_of_tendsto (tendsto_ultralimit s) hs)
    · exact subset_closure ⟨fun _ => x, Eventually.of_forall fun _ => hx, rfl⟩
  exact ⟨key _ v.isClosed_D _ le_rfl (D_ofSeq _), key _ v.isClosed_I _ (I_le_D _) (I_ofSeq _)⟩

theorem ofAbsGaloisRat_mem_D_ofQ : ofAbsGaloisRat p x ∈ (ofQ p v).D ↔ x ∈ v.D :=
  ⟨fun h => by simpa using (bijOn_ofQ v).1.mapsTo h,
    fun h => mem_D.2 (by rw [ofAbsGaloisRat_smul_ofQ, QPlace.mem_D.1 h])⟩

theorem ofAbsGaloisRat_toGQ_of_mem_decomposition {y : 𝔾 p} (h : y ∈ (ofQ p v).D) : ofAbsGaloisRat p (toAbsoluteGalois p y) = y :=
  (bijOn_ofQ v).1.injOn (ofAbsGaloisRat_mem_D_ofQ.2 ((bijOn_ofQ v).1.mapsTo h)) h (by simp)

theorem ofAbsGaloisRat_mem_I_ofQ : ofAbsGaloisRat p x ∈ (ofQ p v).I ↔ x ∈ v.I := by
  refine ⟨fun h => by simpa using (bijOn_ofQ v).2.mapsTo h, fun h => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (bijOn_ofQ (p := p) v).2.surjOn h
  rwa [ofAbsGaloisRat_toGQ_of_mem_decomposition (I_le_D _ hy)]

theorem toGQ_smul_eq_of_smul_ofQ_eq {a : 𝔾 p} {v' : QPlace} (h : a • ofQ p v = ofQ p v') : toAbsoluteGalois p a • v = v' := by
  have c := congrArg char h
  rw [char_smul, ofQ, ofQ, char_ofSeq, char_ofSeq] at c
  obtain ⟨x, rfl⟩ := QPlace.exists_smul_eq (Germ.const_inj.1 c)
  have := (bijOn_ofQ v).1.mapsTo (mem_D.2 (show ((ofAbsGaloisRat p x)⁻¹ * a) • ofQ p v = _ by
    rw [mul_smul, h, ← ofAbsGaloisRat_smul_ofQ, inv_smul_smul]))
  simpa [QPlace.mem_D, mul_smul, inv_smul_eq_iff] using this

end Place

namespace Z.Base
open PadicHodge
variable (B : Base p) (g h : GQ) (s : Γ p)

theorem exists_emb : ∃ j : Qb →+* PadicAlgCl p, ∀ x, (j x : ℂ_[p]) = B.ι (Qb.toC x) := by
  let j : Qb →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  let _ : Algebra Qb ℂ_[p] := ((algebraMap _ ℂ_[p]).comp j.toRingHom).toAlgebra
  let ψ := (B.ι.comp Qb.toC).toRatAlgHom
  exact ⟨j.toRingHom.comp (ψ.restrictNormal Qb).toRingHom, ψ.restrictNormal_commutes Qb⟩

def emb : Qb →+* PadicAlgCl p := B.exists_emb.choose.comp (g : Qb →+* Qb)

theorem coe_emb (x : Qb) : (B.emb g x : ℂ_[p]) = B.ι (Qb.toC (g x)) := B.exists_emb.choose_spec _
theorem emb_mul (x : Qb) : B.emb (g * h) x = B.emb g (h x) := rfl

theorem emb_bijective : Bijective B.emb := by
  refine ⟨fun g h e => AlgEquiv.ext fun x => (B.emb 1).injective congr($e x), fun j => ?_⟩
  let _ := (B.emb 1).toAlgebra
  exact ⟨j.toRatAlgHom.restrictNormal' Qb, RingHom.ext (j.toRatAlgHom.restrictNormal_commutes Qb)⟩

theorem emb_loc (x : Qb) : B.emb g (B.loc g s x) = s (B.emb g x) := by
  apply UniformSpace.Completion.coe_injective
  rw [coe_emb]
  refine (Classical.epsilon_spec (p := fun h : GQ => ∀ (x : Qb) (y : PadicAlgCl p),
    (y : ℂ_[p]) = B.ι (Qb.toC (g x)) → ((s y : PadicAlgCl p) : ℂ_[p]) = B.ι (Qb.toC (g (h x))))
    ⟨PadicHodge.res (B.emb g) s, fun x y e => ?_⟩ x _ (B.coe_emb g x)).symm
  rw [← coe_emb] at e ⊢
  rw [UniformSpace.Completion.coe_injective _ e]
  exact congrArg _ (res_spec _ s x).symm

theorem loc_eq_res : B.loc g = PadicHodge.res (B.emb g) := funext fun s => AlgEquiv.ext fun x =>
  (B.emb g).injective ((B.emb_loc g s x).trans (res_spec _ s x).symm)

def locHom : Γ p →ₜ* GQ :=
  ⟨MonoidHom.mk' (B.loc g) (by simp [loc_eq_res]),
    show Continuous (B.loc g) from B.loc_eq_res g ▸ ((PadicHodge.trans p).inj _).2.1⟩

@[simp] theorem locHom_apply : B.locHom g s = B.loc g s := rfl
theorem loc_injective : Injective (B.loc g) := B.loc_eq_res g ▸ ((PadicHodge.trans p).inj _).1

theorem loc_mul_left : B.loc (g * h) s = h⁻¹ * B.loc g s * h := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact AlgEquiv.ext fun x => (B.emb g).injective ((B.emb_loc (g * h) s x).trans (B.emb_loc g s (h x)).symm)

def inducedPlace : QPlace := ⟨_, ((PadicHodge.trans p).ind (B.emb g)).choose_spec.1⟩

theorem ind_inducedPlace : PadicHodge.Ind (B.emb g) (B.inducedPlace g).ideal := ((PadicHodge.trans p).ind (B.emb g)).choose_spec.2.2

@[simp] theorem char_inducedPlace : (B.inducedPlace g).char = p :=
  QPlace.char_eq_of_mem Fact.out ((PadicHodge.trans p).ind (B.emb g)).choose_spec.2.1

theorem placesOf_eq (Φ : Set GQ) : placesOf B.ι Φ = B.inducedPlace '' Φ := by
  ext v
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [eq_comm, QPlace.ext_iff, Ideal.ext_iff]
  exact forall_congr' fun x => iff_congr .rfl (by
    rw [← coe_emb, UniformSpace.Completion.norm_coe]; exact (B.ind_inducedPlace g x).symm)

open scoped Pointwise in
theorem inducedPlace_mul : B.inducedPlace (g * h) = h⁻¹ • B.inducedPlace g := by
  ext x
  rw [QPlace.smul_ideal, Ideal.mem_inv_pointwise_smul_iff]
  exact (B.ind_inducedPlace (g * h) x).trans (B.ind_inducedPlace g (h • x)).symm

theorem exists_inducedPlace {v : QPlace} (hv : v.char = p) : ∃ g, B.inducedPlace g = v :=
  let ⟨h, e⟩ := QPlace.exists_smul_eq ((B.char_inducedPlace 1).trans hv.symm)
  ⟨1 * h⁻¹, by rw [inducedPlace_mul, inv_inv, e]⟩

theorem mem_D_inducedPlace {x : GQ} : x ∈ (B.inducedPlace g).D ↔ ∃ s, B.loc g s = x := by
  rw [loc_eq_res, QPlace.D_eq]; exact (SetLike.ext_iff.1 ((PadicHodge.trans p).range _ _ (B.ind_inducedPlace g)) x).symm

theorem inducedPlace_eq_iff : B.inducedPlace h = B.inducedPlace g ↔ ∃ s, h = g * B.loc g s := by
  obtain ⟨x, rfl⟩ := mul_left_surjective g h
  simp only [inducedPlace_mul, ← QPlace.mem_D, inv_mem_iff, mem_D_inducedPlace, mul_right_inj]
  simp only [eq_comm]

theorem loc_mem_I : B.loc g s ∈ (B.inducedPlace g).I ↔ PadicHodge.Deg s 0 0 := by
  rw [loc_eq_res]; exact (PadicHodge.trans p).ine _ _ s (B.ind_inducedPlace g)

def place : Place p := Place.ofQ p (B.inducedPlace g)

theorem place_mem : B.place g ∈ pPlaces p := (Place.char_ofSeq _).trans (by rw [char_inducedPlace]; rfl)

theorem place_mul : B.place (g * h) = (ofAbsGaloisRat p h)⁻¹ • B.place g := by
  rw [place, inducedPlace_mul, ← Place.ofAbsGaloisRat_smul_ofQ, map_inv]; rfl

theorem exists_place {w : Place p} (hw : w ∈ pPlaces p) : ∃ g a, toAbsoluteGalois p a = 1 ∧ w = a • B.place g := by
  obtain ⟨v, c, H, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, hw⟩
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace (Germ.const_inj.1 (c.symm.trans hw))
  exact ⟨g, H⟩

def dec : Γ p →ₜ* 𝔾 p where
  toMonoidHom := (ofAbsGaloisRat p).comp (B.locHom g).toMonoidHom
  continuous_toFun := by
    have : CompactSpace (B.place g).D := isCompact_iff_compactSpace.1 (B.place g).isClosed_D.isCompact
    have e : Topology.IsClosedEmbedding fun x : (B.place g).D => toAbsoluteGalois p x :=
      ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).isClosedEmbedding
        (Place.bijOn_ofQ (B.inducedPlace g)).1.injOn.injective
    refine continuous_subtype_val.comp ((e.continuous_iff (f := fun s =>
      ⟨ofAbsGaloisRat p (B.loc g s), Place.ofAbsGaloisRat_mem_D_ofQ.2 ((B.mem_D_inducedPlace g).2 ⟨s, rfl⟩)⟩)).2 ?_)
    exact (map_continuous (B.locHom g)).congr fun s => by simp

theorem dec_apply : B.dec g s = ofAbsGaloisRat p (B.loc g s) := rfl
@[simp] theorem toAbsoluteGalois_decomposition_eq_local : toAbsoluteGalois p (B.dec g s) = B.loc g s := by simp [dec_apply]

theorem dec_injective : Injective (B.dec g) := fun _ _ e =>
  B.loc_injective g (by simpa using congrArg (toAbsoluteGalois p) e)

theorem dec_mem_D : B.dec g s ∈ (B.place g).D := Place.ofAbsGaloisRat_mem_D_ofQ.2 ((B.mem_D_inducedPlace g).2 ⟨s, rfl⟩)

theorem exists_dec {x : 𝔾 p} (hx : x ∈ (B.place g).D) : ∃ s, B.dec g s = x :=
  ((B.mem_D_inducedPlace g).1 ((Place.bijOn_ofQ _).1.mapsTo hx)).imp fun s e => by
    rw [dec_apply, e, Place.ofAbsGaloisRat_toGQ_of_mem_decomposition hx]

theorem dec_mem_I : B.dec g s ∈ (B.place g).I ↔ PadicHodge.Deg s 0 0 := Place.ofAbsGaloisRat_mem_I_ofQ.trans (B.loc_mem_I g s)

theorem dec_mul_left : B.dec (g * h) s = (ofAbsGaloisRat p h)⁻¹ * B.dec g s * ofAbsGaloisRat p h := by
  simp [dec_apply, loc_mul_left]

theorem dec_mul_loc (t : Γ p) : B.dec (g * B.loc g t) s = B.dec g (t⁻¹ * s * t) := by
  rw [dec_mul_left, map_mul, map_mul, map_inv]; rfl

theorem eps_dec : ArtinSoluble.eps p (B.dec g s) = cyclotomicCharacter (Qp p) p s.toRingEquiv := by
  change cyclotomicCharacter Qb p (toAbsoluteGalois p (B.dec g s)).toRingEquiv = _
  rw [toAbsoluteGalois_decomposition_eq_local, loc_eq_res]
  exact Units.ext (Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective ((PadicHodge.trans p).eps (B.emb g) s)))

variable (L : LimitField p)

def locSub : Subgroup (Γ p) := L.toSubgroup.comap (B.dec g).toMonoidHom

theorem mem_locSub : s ∈ B.locSub g L ↔ B.dec g s ∈ L := .rfl
theorem isOpen_locSub : IsOpen (B.locSub g L : Set (Γ p)) := L.isOpen.preimage (B.dec g).continuous

def locEquiv : B.locSub g L ≃ₜ* ↥((B.place g).D ⊓ L.toSubgroup) :=
  have : CompactSpace (B.locSub g L) :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (B.isOpen_locSub g L)).isCompact
  .mk' (Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective (fun s : B.locSub g L => ⟨B.dec g s, B.dec_mem_D g s, s.2⟩)
      ⟨fun _ _ e => Subtype.ext (B.dec_injective g congr($e.1)), by
        rintro ⟨x, a, b⟩; obtain ⟨s, rfl⟩ := B.exists_dec g a; exact ⟨⟨s, b⟩, rfl⟩⟩)
    (((B.dec g).continuous.comp continuous_subtype_val).subtype_mk _))
    fun a b => Subtype.ext (map_mul (B.dec g) a.1 b.1)

@[simp] theorem coe_locEquiv (s) : (B.locEquiv g L s : 𝔾 p) = B.dec g s := rfl

end Z.Base
end ArtinSoluble
