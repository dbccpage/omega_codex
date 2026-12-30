import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.NormRelations
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.ArtinNorm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open Lines Polynomial
variable {p : ℕ} [Fact p.Prime] {B : Base p} [Fam.IsIso B] {W : Basic} {V : Values B W} {K : LimitField p} [B.Over K.toSubgroup]
  {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']
  {H : Place p → Λ[X]} {H' : Place p → Λ'[X]} {S₁ Z : Set (Place p)}

theorem Carries.norm {Y : Forms B W K Λ} (c : Carries V Y H S₁) (hV : V.Laws) {S T U : Lev K} (h₁ : S₁ ⊆ T.S) (h : S.S ⊆ T.S) (k : T.S ⊆ U.S)
    {w} (hw : w ∉ T.S) (e : U.S = T.S ∪ w.prime K) {φ : K.toSubgroup} (hφ : w.IsFrob K φ) :
    ofCl B Λ S (Fam.down B le_rfl (h.trans k) (.id Λ) (V.Θ Y 1 U.S true)) =
      at' B S φ (H w) * ofCl B Λ S (Fam.down B le_rfl h (.id Λ) (V.Θ Y 1 T.S true)) := by
  rw [← down_down h k, (c.has U.S (h₁.trans k)).norm hV hw e hφ (c.has T.S h₁) (c.euler w fun m => hw (h₁ m)), map_mul, map_mul, ofCl_eul]

theorem Carries.norm_set {Y : Forms B W K Λ} (c : Carries V Y H S₁) (hV : V.Laws) {S : Lev K} (h₁ : S₁ ⊆ S.S) (hZ : IsPrimeSet K Z)
    (dis : ∀ w ∈ Z, w ∉ S.S) : ∀ (U : Lev K) (h : S.S ⊆ U.S), U.S = S.S ∪ Z →
    ofCl B Λ S (Fam.down B le_rfl h (.id Λ) (V.Θ Y 1 U.S true)) = theta V Y S * eul B H S Z := by
  apply System.prime_induction hZ
  · rintro ⟨U, hU⟩ h e
    obtain rfl : U = S.S := e.trans (Set.union_empty _)
    exact (ofCl_self S _).trans (by simp [eul, theta])
  intro Z' _ hZ' w wZ nw ih U h e
  let T : Lev K := ⟨_, S.level.union hZ'⟩
  let v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) := ⟦w⟧
  have hv : v.out ∈ w.prime K := System.mem_prime_iff.2 v.out_eq
  have nv : v.out ∉ T.S := (System.disjoint_prime T.level.stable fun m => m.elim (dis w wZ) nw).notMem_of_mem_right hv
  have hφ := Classical.epsilon_spec (Place.exists_isFrob K v.out)
  rw [c.norm hV (T := T) (h₁.trans Set.subset_union_left) Set.subset_union_left (e ▸ Set.union_subset_union_right _ Set.subset_union_left)
    nv (by rw [Place.prime_eq_of_mem hv, e, ← Set.union_assoc]) (φ := inK K (Classical.epsilon (v.out.IsFrob K)))
    (by rwa [inK, dif_pos hφ.1]), ih T _ rfl, mul_left_comm]
  refine congrArg _ ((finprod_mem_insert (fun v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) =>
    at' B S (inK K (Classical.epsilon (v.out.IsFrob K))) (H v.out)) (fun m => nv (.inr m)) (System.finite_out hZ')).symm.trans ?_)
  simp only [eul, Set.mem_insert_iff, Set.mem_setOf, Set.mem_union, System.mem_prime_iff, Quotient.out_eq, or_comm, v]

variable {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup] {Y : Forms B W D.K Λ} {Y' : Forms B W D'.K Λ'}

theorem Carries.normRel (c : Carries V Y H D.pR) (hV : V.Laws) : NormRel D (theta V Y) H 1 :=
  ⟨fun w n _ d => (c.euler w fun h => h.elim d.1.not_mem_pPlaces n).coeff_zero, fun S T h hS _ w hw e φ hφ =>
    (push_ofCl ..).trans ((c.norm hV (pR_subset_of_isGoodModulus₂ hS) subset_rfl h hw e hφ).trans (by rw [ofCl_self]; simp [theta]))⟩

variable {n : ℕ} (hV : V.Laws) (le : D'.K ≤ D.K) {π : D.GK →ₜ* Ups (p ^ n)} (sur : Function.Surjective π) (ker : ∀ g, π g = 1 ↔ g.1 ∈ D'.K)
  (unr : ∀ w ∉ Z, ∀ g : D.GK, g.1 ∈ w.I → π g = 1) {b : Λ' →+* Λ} [IsLocalHom b] (rel : Y.Rel Y' b fun _ => ArtinSoluble.Z.Form.IsBC)
  (c : Carries V Y H (D.pR ∪ Z)) (c' : Carries V Y' H' D.pR)

include unr
variable [∀ T : Lev D.K, Fact (IsLevel D'.K.toSubgroup T.S)]
include hV sur ker rel c c'

theorem primitive_up {T : Lev D.K} (h : D.pR ∪ Z ⊆ T.S) (pr : ∀ t, (V.Θ Y 1 T.S t).Primitive) (t) :
    (Fam.down B le (subset_refl T.S) (.id Λ') (V.Θ Y' 1 T.S t)).Primitive := by
  obtain ⟨F, hF⟩ := exists_piCl unr (Set.subset_union_right.trans h)
  rw [← Edge.primitive_spec _ b, Grp.spec_down]
  exact (Grp.artin_top isPGroup_upsilon le sur ker rel hV.isU hF (c.has _ h) (c'.has _ (Set.subset_union_left.trans h)) (.inl pr) t).1

theorem exists_twisted (hZ : IsPrimeSet D.K Z) (tame : ∀ z ∈ Z, z.IsFixed ∧ z ∉ pPlaces p)
    (prim : ∀ S : Lev D.K, D.pR ∪ Z ⊆ S.S → ∃ T : Lev D.K, S.S ⊆ T.S ∧
      ∀ t, (Fam.down B le (subset_refl T.S) (.id Λ') (V.Θ Y' 1 T.S t)).Primitive) :
    ∃ t : Twisted D le π.toMonoidHom Z (theta V Y') H' b H, ∀ S : Lev D.K, D.IsGoodModulus S.S →
      (Carries V Y H D.pR → atChar S (.id Λ) 1 (t.Θ S) = theta V Y S * eul B H S Z) ∧
      ∀ z ∈ Z, ∀ φ : D.GK, z.IsFrob D.K φ → ∀ (η : Ups (p ^ n) →* Λˣ) (ξ : Ups (p ^ n) →* ℂ_[p]ˣ) E,
        (∀ x ∈ Y.pts, ∀ u, x (η u) = algebraMap ℂ_[p] _ (ξ u)) → Y.Euler (Grp.ch π ξ) z E → at' B S φ E ∣ atChar S (.id Λ) η (t.Θ S) := by
  obtain ⟨U, eU⟩ : ∃ U : Lev D.K → Lev D.K, ∀ S, (U S).S = S.S ∪ Z := ⟨fun S => ⟨_, S.level.union hZ⟩, fun _ => rfl⟩
  have sub (S) : S.S ⊆ (U S).S := eU S ▸ Set.subset_union_left
  have big {S : Lev D.K} (h : D.IsGoodModulus S.S) : D.pR ∪ Z ⊆ (U S).S := eU S ▸ Set.union_subset_union_left _ (pR_subset_of_isGoodModulus₂ h)
  have dis {S} (hS : D.IsGoodModulus S) (w) (hw : w ∈ Z) : w ∉ S := fun h => (hS.deep w h (tame w hw).2).1 (tame w hw).1
  choose F hF using fun S => exists_piCl unr (S := (U S).S) (eU S ▸ Set.subset_union_right)
  have eF (S g) : (F S).toMonoidHom (toCl _ _ g) = π g := DFunLike.congr_fun (hF S) g
  have hom (S) := (isHom_ofCl B S).comp (Fam.isHom_map B (le_refl D.K) (sub S))
  have mm (S x) : Edge.map (hom S) (.id Λ) x = ofCl B Λ S (Fam.down B le_rfl (sub S) (.id Λ) x) :=
    (Grp.map_map' _ _ (hom S) (fun _ => rfl) (.id Λ) (.id Λ) x).symm
  have val (S η x) := (atChar_eq S η _).trans (Grp.val_tw isPGroup_upsilon (F S).toMonoidHom (hom S) (.id Λ) η x)
  refine ⟨⟨fun S => Grp.tw isPGroup_upsilon (F S).toMonoidHom (hom S) (V.Θ Y 1 (U S).S true),
    fun w n _ d => (c.euler w fun h => h.elim (·.elim d.1.not_mem_pPlaces n) fun h => d.1 (tame w h).1).coeff_zero,
    fun S T h hS hT w hw e φ hφ => ?_, fun S hS => ?_⟩, fun S hS => ⟨fun c => ?_, fun z hz φ hφ η ξ E e hE => ?_⟩⟩
  · have e' : (U T).S = (U S).S ∪ w.prime D.K := by rw [eU, eU, e, Set.union_right_comm]
    have nw : w ∉ (U S).S := eU S ▸ fun m => m.elim hw fun m => dis hT w m (e ▸ .inr (Place.mem_prime_self _ _))
    have k : (U S).S ⊆ (U T).S := e' ▸ Set.subset_union_left
    refine (Grp.tw_map _ _ (hom T) (hom S) (F S).toMonoidHom (Fam.isHom_map B le_rfl k) (isHom B le_rfl h)
      ((toCl_surjective _ _).forall.2 fun g => ⟨by simp [map_toCl], by rw [map_toCl, eF, eF]⟩) _).symm.trans ?_
    refine (congrArg _ ((c.has _ (big hT)).norm hV nw e' hφ (c.has _ (big hS)) (c.euler w fun m => nw (big hS m)) k true)).trans ?_
    rw [map_mul, Fam.eul, Grp.tw_aeval, eF, ContinuousMonoidHom.comp_toFun, map_toCl]; rfl
  · obtain ⟨T, h, pr⟩ := prim _ (big hS)
    have k := Grp.artin isPGroup_upsilon le sur ker rel hV.isU h (hF S) (c.has (U S).S (big hS)) (c'.has (U S).S ((pR_subset_of_isGoodModulus₂ hS).trans (sub S)))
      (c.has T.S ((big hS).trans h)) (c'.has T.S ((pR_subset_of_isGoodModulus₂ hS).trans ((sub S).trans h))) (fun t => by
        have := ((Fam.edge B D.K T.S).primitive_spec b).2 (pr t)
        rw [Grp.spec_down] at this; exact this) true
    have := k.map (Edge.map (hom S) (.id Λ))
    rw [Grp.map_nm_eq_algebraNorm _ Y, mm] at this
    rw [← c'.norm_set hV (S := S.up le) (pR_subset_of_isGoodModulus₂ hS) (hZ.mono le) (dis hS) ((U S).up le) (sub S) (eU S), down, push_ofCl]
    refine this.trans (.of_eq (congrArg (ofCl B Λ S) (Eq.symm ?_)))
    exact (Grp.map_map' _ _ (Fam.isHom_map B le (sub S)) ((toCl_surjective _ _).forall.2 fun g => by simp only [map_toCl]) ..).trans
      (Grp.map_map' _ _ (Fam.isHom_map B le (sub S)) ((toCl_surjective _ _).forall.2 fun g => by simp only [map_toCl]) b (.id Λ) _).symm
  · have h := c.has _ ((pR_subset_of_isGoodModulus₂ hS).trans (sub S))
    have k := h.twist 1 (by simp) (ξ := 1) .one (by simp)
    rw [show Fam.tw (1 : Fam.Ch D.K) (1 : Chars (Cl D.K.toSubgroup (U S).S) ℂ_[p]) = 1 from one_mul _] at k
    rw [val, Edge.spec_id, ← c.norm_set hV (pR_subset_of_isGoodModulus₂ hS) hZ (dis hS) _ (sub S) (eU S), ← mm]
    exact congrArg _ (congrFun (k.unique hV h) true)
  · have k := (c.has _ (big hS)).twist (η.comp (F S).toMonoidHom) (fun _ => Grp.sub_one_mem isPGroup_upsilon _ _) (Grp.isOfFinOrder_ch (F S) ξ)
      fun x hx g => e x hx _
    rw [show Fam.tw 1 (Grp.ch (F S) ξ) = Grp.ch π ξ from (one_mul _).trans (congrArg (Grp.ch · ξ) (hF S))] at k
    have s : S.S ⊆ (U S).S \ z.prime D.K := Set.subset_diff.2 ⟨sub S, System.disjoint_prime S.level.stable (dis hS z hz)⟩
    obtain ⟨T, eT⟩ : ∃ T : Lev D.K, T.S = (U S).S \ z.prime D.K :=
      ⟨⟨_, (U S).level.toIsPrimeSet.diff (z.isPrimeSet_prime _).stable, S.level.pPlaces_subset.trans s⟩, rfl⟩
    rw [← eT] at s
    have s' : T.S ⊆ (U S).S := eT ▸ Set.diff_subset
    rw [val, Edge.spec_id, mm, ← ofCl_eul s, ← down_down s s']
    exact _root_.map_dvd _ (_root_.map_dvd _ (k.dvd hV (eT ▸ fun h => h.2 (Place.mem_prime_self _ _))
      (by rw [eT, Set.diff_union_of_subset (System.prime_subset (U S).level.stable (eU S ▸ .inr hz))]) hφ
      (frob_infinite (tame z hz).1 (tame z hz).2 hφ T) hE.coeff_zero (fun x hx => ⟨1, by rw [mul_one]; exact hE x hx⟩) s' true))

end ArtinSoluble.L.Fix
