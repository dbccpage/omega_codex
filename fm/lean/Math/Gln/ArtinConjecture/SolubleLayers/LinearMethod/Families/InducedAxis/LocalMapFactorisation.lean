import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.AbstractAxis
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ScalarConstants

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open IsLocalRing Iwasawa Main.LayerFamilies

section
variable {p : ℕ} [Fact p.Prime] {O T W U G O' T' W' U' G' : Type} [CommRing O] [CommRing T] [CommRing W] [CommRing U] [CommRing O'] [CommRing T']
  [CommRing W'] [CommRing U'] [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']

theorem move_family [CA.IsCNL U] {B : Z.Base p} {L} (X : Z.Family B L U') (e : U ≃+* U') (H : Place p → Polynomial U) (s : ∀ w, ∀ g ∈ L, H (g • w) = H w)
    (h : ∀ v, Place.ofSeq p v ∉ X.S₀ → ∀ i, e ((H (.ofSeq p v)).coeff i) = (X.H (.ofSeq p v)).coeff i) {N S} (eN : X.N = N) (eS : X.S₀ = S) :
    ∃ Y : Z.Family B L U, Y.N = N ∧ Y.S₀ = S ∧ (∀ x, x ∈ Y.pts ↔ x.comp e.symm.toRingHom ∈ X.pts) ∧
      (∀ x, Y.π x = X.π (x.comp e.symm.toRingHom)) ∧ ∀ w, Y.H w = H w :=
  ⟨{le_E := X.le_E, isLocalRing := inferInstance, isNoetherianRing := inferInstance, complete := inferInstance
    pts := (·.comp e.symm.toRingHom) ⁻¹' X.pts
    countable := X.countable.preimage fun _ _ => (RingHom.cancel_right e.symm.surjective).1
    dense a z := e.map_eq_zero_iff.1 (X.dense _ fun x m => z (x.comp e.toRingHom) (by simpa [RingHom.comp_assoc] using m))
    norm_lt x m a n := by simpa using X.norm_lt _ m (e a) (by simpa using n)
    consts c := (X.consts c).elim fun b h => ⟨e.symm b, fun x m => h _ m⟩
    residue a := (X.residue (e a)).imp fun c ⟨b, h, n⟩ => ⟨e.symm b, fun x m => h _ m, fun u => n (by simpa only [map_sub, e.apply_symm_apply] using u.map e)⟩
    N := X.N, S₀ := X.S₀, level := X.level, π x := X.π (x.comp e.symm.toRingHom)
    field _ := X.field _, rank _ := X.rank _, unr _ := X.unr _, H, H_smul := s
    euler x m v n i := by simpa [← h v n] using X.euler _ m v n i }, eN, eS, fun _ => .rfl, fun _ => rfl, fun _ => rfl⟩

structure Rings (t : T →+* U) (κ : W →+* U) (α : T →+* Iwasawa O G) (i : O →+* W) (β : U →+* Iwasawa W G) : Prop where
  onT : ∀ a, β (t a) = mapCoeff G i (α a)
  onW : ∀ w, β (κ w) = algebraMap _ _ w
  ofO : ∀ o, ∃ a, α a = algebraMap _ _ o ∧ t a = κ (i o)
  ext : ∀ (A : Type) [CommRing A] [CA.IsCNL A] (j k : U →+* A) [IsLocalHom j] [IsLocalHom k], (∀ a, j (t a) = k (t a)) → (∀ w, j (κ w) = k (κ w)) → j = k

variable {t : T →+* U} {κ : W →+* U} {α : T →+* Iwasawa O G} {i : O →+* W} {β : U →+* Iwasawa W G}

theorem scalars_ext [IsLocalRing T] [IsLocalRing U] {o} (h : CA.IsScalars o i t κ) (A : Type) [CommRing A] [CA.IsCNL A] (j k : U →+* A)
    [a : IsLocalHom j] [b : IsLocalHom k] (e : ∀ a, j (t a) = k (t a)) (e' : ∀ w, j (κ w) = k (κ w)) : j = k :=
  RingHom.ext fun u => (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun n => by
    obtain ⟨v, m, d⟩ := h.dense u n
    have d := Ideal.pow_right_mono h.le n d
    have : t.range ⊔ κ.range ≤ j.eqLocus k := sup_le (Set.range_subset_iff.2 e) (Set.range_subset_iff.2 e')
    simpa [SModEq.sub_mem, show j v = k v from this m] using sub_mem (CompletedScalarExtension.map_mem_pow j a d) (CompletedScalarExtension.map_mem_pow k b d)

theorem Rings.move [IsTopologicalGroup G] [IsTopologicalGroup G'] (h : Rings t κ α i β) {t' : T' →+* U'} {κ' : W' →+* U'} {α' : T' →+* Iwasawa O' G'} {i' : O' →+* W'}
    (eO : O' ≃+* O) (eT : T' ≃+* T) (eW : W' ≃+* W) (eU : U' ≃+* U) {f : G' →ₜ* G} {g : G →ₜ* G'} (inv : g.comp f = .id _)
    (ht : ∀ a, eU (t' a) = t (eT a)) (hκ : ∀ w, eU (κ' w) = κ (eW w)) (hα : ∀ a, push O f (mapCoeff _ eO.toRingHom (α' a)) = α (eT a))
    (hi : ∀ o, i (eO o) = eW (i' o)) : ∃ β', Rings t' κ' α' i' β' := by
  have back : ∀ a, α' a = mapCoeff _ eO.symm.toRingHom (push O g (α (eT a))) := fun a => by
    rw [← hα, push_push, inv, push_id, mapCoeff_mapCoeff, eO.symm_toRingHom_comp_toRingHom, mapCoeff_id]
  refine ⟨(mapCoeff _ eW.symm.toRingHom).comp ((push W g).toRingHom.comp (β.comp eU.toRingHom)), fun a => ?_, by simp [hκ, h.onW], fun o => ?_,
    fun A _ _ j k _ _ a b => ?_⟩
  · have : i'.comp eO.symm.toRingHom = eW.symm.toRingHom.comp i := RingHom.ext (eO.surjective.forall.2 (by simp [hi]))
    rw [back, mapCoeff_mapCoeff, this, ← mapCoeff_mapCoeff]
    simp [ht, h.onT, push_mapCoeff]
  · obtain ⟨a, e, e'⟩ := h.ofO (eO o)
    exact ⟨eT.symm a, by simp [back, e], eU.injective (by simp [ht, hκ, e', hi])⟩
  have : IsLocalHom eU.symm.toRingHom := ⟨fun a => IsUnit.of_map eU.symm a⟩
  exact (RingHom.cancel_right eU.symm.surjective).1 (h.ext A (j.comp eU.symm.toRingHom) (k.comp eU.symm.toRingHom)
    (eT.surjective.forall.2 (by simp [← ht, a])) (eW.surjective.forall.2 (by simp [← hκ, b])))

theorem Rings.isLocalHom [IsLocalRing U] [Nontrivial W] (h : Rings t κ α i β) : IsLocalHom β :=
  have := IsLocalHom.of_surjective ((aug W G).toRingHom.comp β) fun w => ⟨κ w, by simp [h.onW]⟩
  isLocalHom_of_comp β (aug W G).toRingHom

theorem Rings.factor [IsLocalRing O] [PComplete p O] [IsLocalRing W] [IsNoetherianRing W] [PComplete p W] [IsAdicComplete (maximalIdeal W) W] [IsFiniteZpModule p G]
    (h : Rings t κ α i β) [IsLocalHom κ] [IsLocalHom β] {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] (j : U →+* A) [IsLocalHom j]
    (a : Iwasawa O G →+* A) [IsLocalHom a] (e : ∀ s, j (t s) = a (α s)) : ∃ b : Iwasawa W G →+* A, IsLocalHom b ∧
      j.comp κ = b.comp (algebraMap _ _) ∧ j = b.comp β ∧ ∀ x, b (mapCoeff G i x) = a x := by
  obtain ⟨b, l, c, rfl⟩ := exists_extend p i (j.comp κ) a (fun o => (h.ofO o).elim fun s k => by rw [← k.1, ← e, k.2]; rfl) (PComplete.mem_maximalIdeal p A)
  exact ⟨b, l, .symm (RingHom.ext c), h.ext A _ _ (by simp [e, h.onT]) (by simp [h.onW, c]), fun _ => rfl⟩

theorem loc_aux (eT : T' ≃+* T) (eU : U' ≃+* U) (t' : T' →+* U') [IsLocalHom t'] (h : ∀ a, eU (t' a) = t (eT a)) : IsLocalHom t :=
  ⟨eT.surjective.forall.2 (by simp [← h])⟩

theorem iwasawaAlgebraMap_const (f : G →* G') (c) (o : O) : ArtinGalois.Fam.iwasawaAlgebraMap (.id O) f c (algebraMap _ _ o) = algebraMap _ _ o := by simp [ArtinGalois.Fam.iwasawaAlgebraMap]
end

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Z.Base J.p} (M : G.Model B)

abbrev coef (c : ArtinGalois.Fam.Coef J) : Coef J.p := @Coef.mk _ _ c.Ep c.2

def toO : M.Y.O →+* (coef c).O := M.eO.toRingHom

theorem exists_ultralimitRing_equiv (c : ArtinGalois.Fam.Coef J) : ∃ e : (coef c).WW ≃+* c.WW, ∀ w, (e w).1 = w.1 :=
  have k (A A' : Subring (Ultra ℂ_[J.p])) (h : A = A') : ∃ e : A ≃+* A', ∀ w, (e w).1 = w.1 := ⟨.subringCongr h, fun _ => rfl⟩
  k _ _ ((Coef.WW_def _).trans (congrArg ArtinGalois.Fam.WW (show (coef c).O = ArtinGalois.Fam.Oof J c.Ep from rfl)))

variable (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements)
include M hF hM

theorem scalars [IsLocalRing G.fam.TT] [IsLocalRing G.fam.HeckeRingScalarExtension] :
    CA.IsScalars ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT).comp (algebraMap c.O _)) (ArtinGalois.Fam.oW c) G.fam.toW (CompletedScalarExtension.cst G) := by
  obtain ⟨⟨_, _, -, -, -, -, _, _, -, m, -⟩, -⟩ := hM.rings J c
  obtain ⟨_, _⟩ := CompletedScalarExtension.pComplete hM c
  obtain ⟨⟨n, ⟨e⟩⟩, -⟩ := hM.weights J G.D c
  have b := CompletedScalarExtension.prodBasis e G.D.r
  exact CompletedScalarExtension.isScalars' (A := G.fam.TT) (S := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) (S' := ArtinGalois.Fam.SrW G.D c) (hF.f8_0 _ _ _ _ _ G.fam).2.2.2.1 (CompletedScalarExtension.finite hF hM G) m (coords c.O b)
    (coords c.WW b) (coords_mapCoeff b (ArtinGalois.Fam.oW c)) (loc_aux M.e M.eW (algebraMap M.Y.𝕋 M.Y.𝕋W) (t := G.fam.toW) M.extendedEquiv_algebraMap)

theorem rings : Rings G.fam.toW (CompletedScalarExtension.cst G) G.axis.α (ArtinGalois.Fam.oW c) G.axis.αW :=
  have := M.e.isLocalRing
  have := M.X.isLocalRing
  ⟨G.axis.αWT, fun w => (G.axis.αWS (algebraMap _ _ w)).trans (iwasawaAlgebraMap_const _ _ w), fun o => ⟨_, (G.axis.αS _).trans (iwasawaAlgebraMap_const _ _ o), CompletedScalarExtension.toW_algebraMap_const o⟩,
    scalars_ext (scalars M hF hM)⟩

theorem exists_rings {e : (coef c).WW ≃+* c.WW} (he : ∀ w, (e w).1 = w.1) {κ : _ →+* _} (h : ∀ w, M.eW (κ w) = CompletedScalarExtension.cst G (e w)) :
    ∃ β, Rings (algebraMap M.Y.𝕋 M.Y.𝕋W) κ M.Y.axis ((oW _).comp (toO M)) β := by
  let i : G.A.Wax →ₜ* M.S.W := ⟨⟨⟨fun x => .ofAdd fun i => x.toAdd (Fin.cast M.fits.d i), rfl⟩, fun _ _ => rfl⟩,
    continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd)⟩
  have inv : i.comp M.toAxisHom = .id _ := DFunLike.ext _ _ fun x => Multiplicative.toAdd.injective (funext (M.toWax_apply x))
  exact (rings M hF hM).move M.eO M.e e M.eW inv M.extendedEquiv_algebraMap h M.axis fun o => Subtype.ext (by rw [he]; exact CompletedScalarExtension.subtype_oW_eq_cstQ (M.eO o))

end ArtinSoluble.L.Fam.Tr
