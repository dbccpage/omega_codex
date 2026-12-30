import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.HeckeAlgebra
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Family
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.FamilyStatements
namespace ArtinSoluble.L.Crys.CrystallineJets
open Fam
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

section
open IsLocalRing
variable {O T W U O' T' W' U' : Type} [CommRing O] [CommRing T] [CommRing W] [CommRing U] [CommRing O'] [CommRing T'] [CommRing W'] [CommRing U']
  [IsLocalRing T] [IsLocalRing U] [IsLocalRing T'] [IsLocalRing U']

theorem scalars_move {o : O →+* T} {i : O →+* W} {t : T →+* U} {κ} (h : CA.IsScalars o i t κ) {o' : O' →+* T'} {i' : O' →+* W'} {t' : T' →+* U'}
    {κ' : W' →+* U'} (eO : O' ≃+* O) (eT : T' ≃+* T) (eW : W' ≃+* W) (eU : U' ≃+* U) (ht : ∀ a, eU (t' a) = t (eT a))
    (hκ : ∀ w, eU (κ' w) = κ (eW w)) (ho : ∀ a, eT (o' a) = o (eO a)) (hi : ∀ a, i (eO a) = eW (i' a)) : CA.IsScalars o' i' t' κ' := by
  have mT := map_maximalIdeal_of_surjective eT.symm.toRingHom eT.symm.surjective
  have mU := map_maximalIdeal_of_surjective eU.symm.toRingHom eU.symm.surjective
  have m : (maximalIdeal T').map t' = ((maximalIdeal T).map t).map eU.symm.toRingHom := by
    rw [← mT, Ideal.map_map, Ideal.map_map]; congr 1; exact RingHom.ext (eT.surjective.forall.2 (by simp [← ht]))
  refine ⟨m ▸ mU ▸ Ideal.map_mono h.le, h.ge.imp fun n k => ?_, fun u n => ?_, fun Q _ f g n e z => ?_⟩
  · rw [m, ← mU, ← Ideal.map_pow]; exact Ideal.map_mono k
  · obtain ⟨v, a, b⟩ := h.dense (eU u) n
    have : t.range ⊔ κ.range ≤ (t'.range ⊔ κ'.range).map eU.toRingHom := sup_le
      (Set.range_subset_iff.2 (eT.surjective.forall.2 fun a => ⟨_, le_sup_left (a := t'.range) ⟨a, rfl⟩, ht a⟩))
      (Set.range_subset_iff.2 (eW.surjective.forall.2 fun a => ⟨_, le_sup_right (b := κ'.range) ⟨a, rfl⟩, hκ a⟩))
    obtain ⟨v, a', rfl⟩ := this a
    exact ⟨v, a', by rw [m, ← Ideal.map_pow]; convert Ideal.mem_map_of_mem eU.symm.toRingHom b; simp⟩
  · obtain ⟨r, a, b⟩ := h.lift Q (f.comp eT.symm.toRingHom) (g.comp eW.symm.toRingHom) n (eO.surjective.forall.2 (by simp [← ho, hi, e]))
      (by rwa [← Ideal.map_map, mT])
    exact ⟨r.comp eU.toRingHom, by simp [ht, a], by simp [hκ, b]⟩

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} {w : Basic} {Y : Z.Family B.toZ L U} {X : Z.Family B.toZ L T}
  {Y' : Z.Family B.toZ L' U'} {X' : Z.Family B.toZ L' T'} {e : U ≃+* T} {e' : U' ≃+* T'}

theorem moved_pt (h : Tr.Moved Y X e) (l : HasLims B w Y) (k : ∀ x ∈ X.pts, ∃ y : Pt p T, y.x = x ∧ IsLim B w L (X.π x) X.S₀ y.C) :
    ∀ x ∈ X.pts, x.comp e.toRingHom ∈ l.forms.pts ∧ l.forms.π (x.comp e.toRingHom) = X.π x := fun x m => by
  obtain ⟨y, rfl, l⟩ := k x m
  have : IsLocalHom e.toRingHom := ⟨fun a => IsUnit.of_map e a⟩
  have c : (y.x.comp e.toRingHom).comp e.symm.toRingHom = y.x := RingHom.ext (by simp)
  exact ⟨⟨by rwa [h.pts, c], ⟨y.C, y.f.comp e.toRingHom⟩, rfl, by rwa [h.π, c, h.level]⟩, (h.π _).trans (congrArg _ c)⟩

omit [IsLocalRing T] [IsLocalRing T'] in
theorem rel_move {F : Forms B w L U} {F' : Forms B w L' U'} (h : ∀ x ∈ X.pts, x.comp e.toRingHom ∈ F.pts ∧ F.π (x.comp e.toRingHom) = X.π x)
    (h' : ∀ x ∈ X'.pts, x.comp e'.toRingHom ∈ F'.pts ∧ F'.π (x.comp e'.toRingHom) = X'.π x) {j r} (o : X.OnOpen X' j r) (_ : IsLocalHom j) :
    ∃ k : U' →+* U, IsLocalHom k ∧ (∀ a b, j (e' a) = e b → k a = b) ∧ F.Rel F' k fun _ => r := by
  obtain ⟨d, n, o⟩ := o
  refine ⟨e.symm.toRingHom.comp (j.comp e'.toRingHom), ⟨fun a => by simp⟩, fun _ _ => e.symm_apply_eq.2, fun a z =>
    e.map_eq_zero_iff.1 (n.2 _ (X.dense _ fun x m => ?_))⟩
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  refine fun n => z (x.comp e.toRingHom) ⟨(h x m).1, ?_⟩
  obtain ⟨m', k⟩ := o x m n
  rw [show (x.comp e.toRingHom).comp (e.symm.toRingHom.comp (j.comp e'.toRingHom)) = (x.comp j).comp e'.toRingHom from RingHom.ext (by simp),
    (h x m).2, (h' _ m').2]
  exact ⟨(h' _ m').1, k⟩
end

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (M' : Model G' B)

theorem eW_cst_eq_cst {e : (Tr.coef c).WW ≃+* c.WW} (he : ∀ w, (e w).1 = w.1) : ∀ w, M.eW (M.cst w) = Main.LayerFamilies.CompletedScalarExtension.cst G (e w) :=
  (M.moved.cst e (Main.LayerFamilies.CompletedScalarExtension.cst G) fun _ m w => (Main.LayerFamilies.CompletedScalarExtension.pt_cst M.fake m _).trans (he w)).2 M.cst M.exists_cst.choose_spec.2

theorem mu_mem (hc : Δ.Large c) {z : ℂ_[J.p]} (h : z ^ J.p = 1) : algebraMap ℂ_[J.p] _ z ∈ (Coef.mk c.Ep).WW := by
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb J.p
  obtain ⟨n, -, rfl⟩ := (r.map_of_injective ((algebraMap _ ℂ_[J.p]).comp J.jp).injective).eq_pow_of_pow_eq_one h
  have m := hc.K J.jp ζ (le_sup_right (b := DworkFamily.St.cyc J.p) (IntermediateField.subset_adjoin _ _ r.1))
  have u : ‖J.jp ζ‖ ≤ 1 := ((r.map_of_injective J.jp.injective).isOfFinOrder (NeZero.ne _)).norm_eq_one.le
  rw [map_pow]; exact pow_mem (Tr.oW (Coef.mk c.Ep) ⟨J.jp ζ, m, u⟩).2 n

end ArtinSoluble.L.Crys.CrystallineJets
