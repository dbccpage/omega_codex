import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
noncomputable section
namespace ArtinSoluble.D
open PadicHodge (Γ Qp)
open Lines
variable {p : ℕ} [Fact p.Prime]

theorem isLoc_dec (B : Z.Base p) (g : GQ) : IsLoc (B.place g) (B.dec g) :=
  ⟨⟨B.emb g, fun s x => by rw [B.toAbsoluteGalois_decomposition_eq_local, B.emb_loc]⟩, B.dec_injective g,
    (Set.range_subset_iff.2 (B.dec_mem_D g)).antisymm fun _ => B.exists_dec g⟩

def conjLoc (g : 𝔾 p) (loc : Γ p →ₜ* 𝔾 p) : Γ p →ₜ* 𝔾 p :=
  ⟨(MulAut.conj g).toMonoidHom.comp loc.toMonoidHom, show Continuous fun s => g * loc s * g⁻¹ by fun_prop⟩

@[simp] theorem conjLoc_apply (g : 𝔾 p) (loc : Γ p →ₜ* 𝔾 p) (s) : conjLoc g loc s = g * loc s * g⁻¹ := rfl

namespace IsLoc
variable {w : Place p} {loc : Γ p →ₜ* 𝔾 p} (h : IsLoc w loc)
include h

theorem mem_D (s) : loc s ∈ w.D := h.range.le ⟨s, rfl⟩
theorem surj {x} (hx : x ∈ w.D) : ∃ s, loc s = x := h.range.ge hx

theorem smul (g : 𝔾 p) : IsLoc (g • w) (conjLoc g loc) := by
  obtain ⟨j, hj⟩ := h.emb
  exact ⟨⟨j.comp ((toAbsoluteGalois p g).symm : Qb →+* Qb), fun s x => by simp [hj]⟩, (MulAut.conj g).injective.comp h.injective,
    (Set.range_subset_iff.2 fun s => by simpa using h.mem_D s).antisymm fun x hx =>
      (h.surj (Place.mem_D_smul.1 hx)).imp fun s e => by simp [e, mul_assoc]⟩

theorem exists_res : ∃ j : Qb →+* Qp p, ∀ s, toAbsoluteGalois p (loc s) = PadicHodge.res j s :=
  h.emb.imp fun j hj s => AlgEquiv.ext fun x => j.injective ((hj s x).symm.trans (PadicHodge.res_spec j s x).symm)

theorem eps (s) : ArtinSoluble.eps p (loc s) = cyclotomicCharacter (Qp p) p s.toRingEquiv := by
  obtain ⟨j, hj⟩ := h.exists_res
  change cyclotomicCharacter Qb p (toAbsoluteGalois p (loc s)).toRingEquiv = _
  rw [hj]
  exact Units.ext (Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective ((PadicHodge.trans p).eps j s)))

theorem toGQ_loc_injective : Function.Injective fun s => toAbsoluteGalois p (loc s) := by
  obtain ⟨j, hj⟩ := h.exists_res
  simpa only [hj] using ((PadicHodge.trans p).inj j).1

theorem exists_inducedPlace : ∃ v : QPlace, v.char = p ∧ (∀ x, x ∈ v.D ↔ ∃ s, toAbsoluteGalois p (loc s) = x) ∧
    ∀ s, toAbsoluteGalois p (loc s) ∈ v.I ↔ PadicHodge.Deg s 0 0 := by
  obtain ⟨j, hj⟩ := h.exists_res
  obtain ⟨P, m, c, i⟩ := (PadicHodge.trans p).ind j
  simp only [hj, QPlace.D_eq]
  exact ⟨⟨P, m⟩, QPlace.char_eq_of_mem Fact.out c,
    fun x => (SetLike.ext_iff.1 ((PadicHodge.trans p).range _ _ i) x).symm, fun s => (PadicHodge.trans p).ine _ _ s i⟩

def equiv (K : LimitField p) : K.toSubgroup.comap loc.toMonoidHom ≃ₜ* ↥(w.D ⊓ K.toSubgroup) :=
  have : CompactSpace (K.toSubgroup.comap loc.toMonoidHom) :=
    isCompact_iff_compactSpace.1 (K.isClosed.preimage loc.continuous).isCompact
  .mk' (Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective (fun s : K.toSubgroup.comap loc.toMonoidHom => ⟨loc s, h.mem_D s, s.2⟩)
      ⟨fun _ _ e => Subtype.ext (h.injective congr($e.1)), by
        rintro ⟨x, a, b⟩; obtain ⟨s, rfl⟩ := h.surj a; exact ⟨⟨s, b⟩, rfl⟩⟩)
    ((loc.continuous.comp continuous_subtype_val).subtype_mk _))
    fun a b => Subtype.ext (map_mul loc a.1 b.1)

end IsLoc

namespace Local
variable {D : Fields p} (L : D.TotallyRealLayer) {g : 𝔾 p} {s t : Γ p}

theorem F_le : L.F ≤ D.F := by
  obtain ⟨F, h⟩ := L
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact fun x hx => ih (h.galois.1 hx)

theorem F_fixed : IsFixedField L.F.toSubgroup := by
  obtain ⟨F, _ | ⟨_, h⟩⟩ := L
  exacts [fun g h => D.K_le_F (D.K_fixed g h), h.fixed]

theorem w_mem (D : Fields p) : D.w ∈ pPlaces p := by
  obtain ⟨g, -, e⟩ := D.w_mem
  simpa [← e] using D.E.v_mem

theorem loc_mem_E (D : Fields p) (s) : D.loc s ∈ D.E.E := by
  obtain ⟨g, hg, e⟩ := D.w_mem
  have := D.E.split (Place.mem_D_smul.1 (e ▸ D.isLoc.mem_D s))
  simpa [mul_assoc] using mul_mem (mul_mem hg this) (inv_mem hg)

theorem mem_H : s ∈ L.H g ↔ g * D.loc s * g⁻¹ ∈ L.K := .rfl

theorem mem_H_iff : s ∈ L.H g ↔ g * D.loc s * g⁻¹ ∈ L.F :=
  ⟨fun h => h.2, fun h => ⟨D.K1_le_K (D.K1_split (g • D.w) (by simpa using w_mem D)
    ⟨(D.isLoc.smul g).mem_D s, F_le L h⟩), h⟩⟩

theorem isOpen_H (g) : IsOpen (L.H g : Set (Γ p)) := L.K.isOpen.preimage (conjLoc g D.loc).continuous

theorem loc_eq (h : s ∈ L.H g) : L.loc g s = ⟨g * D.loc s * g⁻¹, h⟩ := dif_pos h

theorem loc_mul (h : s ∈ L.H g) (k : t ∈ L.H g) : L.loc g (s * t) = L.loc g s * L.loc g t := by
  rw [loc_eq L h, loc_eq L k, loc_eq L (mul_mem h k)]; exact Subtype.ext (map_mul (conjLoc g D.loc) s t)

theorem continuousOn_loc (g) : ContinuousOn (L.loc g) (L.H g) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    ((conjLoc g D.loc).continuous.continuousOn.congr fun _ h => congrArg Subtype.val (loc_eq L h))

theorem isHom_loc {M : Type} [Add M] [TopologicalSpace M] {l : L.G → M} (h : ∀ a b, l (a * b) = l a + l b)
    (c : Continuous l) (g) : P.IsHom (L.H g) (l ∘ L.loc g) :=
  ⟨fun a ha b hb => by simp [loc_mul L ha hb, h], c.comp_continuousOn (continuousOn_loc L g)⟩

theorem isChar_loc (χ : L.G →* (Qp p)ˣ) (c : Continuous fun g => (χ g : Qp p)) (g) :
    P.IsChar (L.H g) (χ ∘ L.loc g) :=
  ⟨fun a ha b hb => by simp [loc_mul L ha hb], c.comp_continuousOn (continuousOn_loc L g)⟩

theorem K_le_𝔨 (D : Fields p) : D.K ≤ D.𝔨 := fun _ h => D.le_𝔨 ⟨D.K_le_F h, D.K_le_E h⟩

theorem isExt_H (hg : g ∈ D.𝔨) : P.IsExt D.f (L.H g) :=
  ⟨isOpen_H L g, fun s h => (D.loc_mem s).1 (by
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hg) (K_le_𝔨 D ((mem_H L).1 h).1)) hg)⟩

theorem exists_localHom {M : Type} [AddCommGroup M] [TopologicalSpace M] {l : Γ p → M} (h : P.IsHom (L.H g) l) :
    ∃ f : ↥((g • D.w).D ⊓ L.K) →ₜ* Multiplicative M, ∀ s x, x.1 = g * D.loc s * g⁻¹ → (f x).toAdd = l s := by
  let e : L.H g ≃ₜ* _ := (D.isLoc.smul g).equiv L.K
  refine ⟨⟨.mk' (fun x => .ofAdd (l (e.symm x))) fun a b => ?_, h.2.restrict.comp e.symm.continuous⟩, fun s x hx => ?_⟩
  · rw [map_mul]; exact h.1 _ (e.symm a).2 _ (e.symm b).2
  · exact congrArg l ((D.isLoc.smul g).injective ((congrArg Subtype.val (e.apply_symm_apply x)).trans hx))

end Local
end ArtinSoluble.D
