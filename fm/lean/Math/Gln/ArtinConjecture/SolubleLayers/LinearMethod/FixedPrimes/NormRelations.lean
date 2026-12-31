import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArtinFormalismGroupRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ThetaDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.RegularPairs
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open Lines Polynomial
variable {p : ℕ} [Fact p.Prime] {B : Base p} [Fam.IsIso B] {W : Basic} {V : Values B W} {K : LimitField p} [B.Over K.toSubgroup]
  {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']
  {H : Place p → Λ[X]} {H' : Place p → Λ'[X]} {S₁ Z : Set (Place p)}

theorem map_toCl {K K' : Subgroup (𝔾 p)} {S T : Set (Place p)} (h : K' ≤ K) (k : S ⊆ T) (g) :
    Cl.map h k (toCl _ _ g) = toCl _ _ ⟨g, h g.2⟩ := by
  rw [← cl_coe, Cl.map_cl h k g.2, cl_of_mem]

variable (B Λ) in
abbrev ofCl (S : Lev K) : (Fam.edge B K S.S).𝔸 Λ →+* 𝔸 B Λ S := Edge.map (isHom_ofCl B S) (.id Λ)

omit [Fam.IsIso B] in
theorem push_ofCl {K' : LimitField p} [B.Over K'.toSubgroup] {T : Lev K'} {S : Lev K} (hK : K' ≤ K) (h : S.S ⊆ T.S) (b : Λ' →+* Λ)
    [IsLocalHom b] (x) : push B T S hK h b (ofCl B Λ' T x) = ofCl B Λ S (Fam.down B hK h b x) :=
  have c := (isHom_ofCl B S).comp (Fam.isHom_map B hK h)
  (Grp.map_map' _ _ c (fun _ => rfl) ..).trans (Grp.map_map' _ _ c (fun _ => rfl) b (.id Λ) x).symm

omit [Fam.IsIso B] in
theorem down_down {S T U : Lev K} (h : S.S ⊆ T.S) (k : T.S ⊆ U.S) (x) :
    Fam.down B (le_refl K) h (.id Λ) (Fam.down B le_rfl k (.id Λ) x) = Fam.down B le_rfl (h.trans k) (.id Λ) x :=
  Grp.map_map' _ _ _ ((toCl_surjective _ _).forall.2 fun g => by simp only [map_toCl]) ..

omit [Fam.IsIso B] in
theorem ofCl_eul {S T : Lev K} (h : S.S ⊆ T.S) (P : Λ[X]) (g) :
    ofCl B Λ S (Fam.down B le_rfl h (.id Λ) (Fam.eul _ P (toCl _ T.S g))) = at' B S g P := by
  refine Eq.trans ?_ (aeval_algebraMap_apply (𝔸 B Λ S) (Iwasawa.of Λ (toTorus _ S.S g)) P).symm
  simp [Fam.eul, ← aeval_algHom_apply, map_toCl]

omit [Fam.IsIso B] in
theorem push_self (S : Lev K) (b : Λ' →+* Λ) [IsLocalHom b] : push B S S le_rfl subset_rfl b = (S.edge B).spec b := RingHom.ext fun x =>
  (Edge.spec_id _ _).symm.trans (Grp.map_map' _ _ (S.edge B).isHom_id (toTorus_surjective.forall.2 fun g => by simp [map_toCl]) b (.id Λ) x)

omit [Fam.IsIso B] in
theorem atChar_eq {f : ℕ} (S : Lev K) (η : Ups f →* Λˣ) (x : MonoidAlgebra (𝔸 B Λ S) (Ups f)) :
    atChar S (.id Λ) η x = Grp.val ((S.edge B).spec (.id Λ)) ((algebraMap Λ _).toMonoidHom.comp ((Units.coeHom Λ).comp η)) x := by
  rw [← push_self]; rfl

omit [Fam.IsIso B] in
theorem ofCl_self (S : Lev K) (x) : ofCl B Λ S (Fam.down B le_rfl (subset_refl S.S) (.id Λ) x) = ofCl B Λ S x :=
  Grp.map_map' _ _ _ ((toCl_surjective _ _).forall.2 fun g => by rw [map_toCl]) ..

variable {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup] {Y : Forms B W D.K Λ} {Y' : Forms B W D'.K Λ'}

theorem pR_subset_of_isGoodModulus₂ {S : Set (Place p)} (h : D.IsGoodModulus S) : D.pR ⊆ S := Set.union_subset h.pPlaces_subset h.R_subset

theorem frob_infinite {z : Place p} (hz : z.IsFixed) (hp : z ∉ pPlaces p) {φ : D.GK} (hφ : z.IsFrob D.K φ) (T : Lev D.K) :
    ¬ IsOfFinOrder (toCl _ T.S φ) := fun h => by
  obtain ⟨e, he⟩ := ArtinSoluble.C.exists_epsCl (K := D.K) (fun g hg => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, D.eps_K g hg, map_one,
      sub_self]) T.level
  obtain ⟨n, n0, hn⟩ := (e.isOfFinOrder h).exists_pow_eq_one
  obtain ⟨v, hv, -⟩ := hz.exists_qPlace
  have := congrArg (· ^ n) (hφ.eps_mul_norm hp)
  have l : ulim (fun m => ((Quot.out z.char m : ℕ) : ℤ_[p])) = v.char := ulim_eq_of_tendsto (tendsto_const_nhds.congr'
    ((Filter.Germ.coe_eq.1 ((Quot.out_eq z.char).trans hv)).mono fun m h => congrArg _ h.symm))
  simp only [mul_pow, ← Units.val_pow_eq_pow_val, ← he, hn, Place.norm, l, Units.val_one, one_mul, one_pow] at this
  exact (Nat.one_lt_pow n0.ne' (Nat.one_lt_pow (Place.resDeg_pos D.K z).ne' v.char_prime.one_lt)).ne' (by exact_mod_cast this)

variable {n : ℕ} (hV : V.Laws) (le : D'.K ≤ D.K) {π : D.GK →ₜ* Ups (p ^ n)} (sur : Function.Surjective π) (ker : ∀ g, π g = 1 ↔ g.1 ∈ D'.K)
  (unr : ∀ w ∉ Z, ∀ g : D.GK, g.1 ∈ w.I → π g = 1) {b : Λ' →+* Λ} [IsLocalHom b] (rel : Y.Rel Y' b fun _ => ArtinSoluble.Z.Form.IsBC)
  (c : Carries V Y H (D.pR ∪ Z)) (c' : Carries V Y' H' D.pR)

theorem isPGroup_upsilon : IsPGroup p (Ups (p ^ n)) := .of_card (Nat.card_zmod _)

include unr
theorem exists_piCl {S} (h : Z ⊆ S) : ∃ F : Cl D.K.toSubgroup S →ₜ* Ups (p ^ n), F.comp (toCl _ S) = π :=
  (Cl.exists_lift (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, n, fun b => by
    have := pow_card_eq_one (x := b); rwa [Fintype.card_multiplicative, ZMod.card] at this⟩) π fun w hw => unr w fun m => hw (h m)).imp
    fun _ => ContinuousMonoidHom.ext

end ArtinSoluble.L.Fix
