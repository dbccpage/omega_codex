import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
namespace ArtinSoluble.L.Fix
open Lines Polynomial
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {Λ Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [CommRing R]
  {f : ℕ} {Z : Set (Place p)} {γ : D.GK}

section push
variable {K K' K'' : LimitField p} [B.Over K.toSubgroup] [B.Over K'.toSubgroup] [B.Over K''.toSubgroup] {T : Lev K'} {S : Lev K}
  (hK : K' ≤ K) (h : S.S ⊆ T.S) (b : Λ' →+* Λ) [IsLocalHom b]

omit [B.Over K.toSubgroup] [B.Over K'.toSubgroup] in
theorem torus_map (g : K'.toSubgroup) :
    Torus.map (Cl.map (K := K.toSubgroup) (L := K'.toSubgroup) hK h) (toTorus _ _ g) = toTorus _ _ ⟨g, hK g.2⟩ := by
  rw [Torus.map_toTorus, ← Torus.ofCl_toCl]
  exact congrArg (fun x => Torus.ofCl _ _ (toCl K.toSubgroup S.S x)) (Subtype.ext (by simp))
theorem push_algebraMap (a : Λ') : push B T S hK h b (algebraMap _ _ a) = algebraMap _ _ (b a) := by
  rw [IsScalarTower.algebraMap_apply Λ' (Iwasawa Λ' (Torus K'.toSubgroup T.S)), push, Edge.map_algebraMap,
    IsScalarTower.algebraMap_apply Λ (Iwasawa Λ (Torus K.toSubgroup S.S))]
  congr 1; simp
theorem push_univ (g : K'.toSubgroup) : push B T S hK h b (univ B Λ' T g) = univ B Λ S ⟨g, hK g.2⟩ := by
  refine (Edge.map_algebraMap _ _ (Iwasawa.of Λ' (toTorus _ _ g))).trans (congrArg _ (?_ : _ = Iwasawa.of Λ (toTorus K.toSubgroup S.S ⟨g, hK g.2⟩)))
  rw [Iwasawa.mapCoeff_of, Iwasawa.push_of, torus_map hK h]
theorem push_at (g : K'.toSubgroup) (P : Λ'[X]) : push B T S hK h b (at' B T g P) = at' B S ⟨g, hK g.2⟩ (P.map b) := by
  rw [at', at', ← push_univ hK h b]
  exact map_aeval_eq_aeval_map (RingHom.ext fun a => (push_algebraMap hK h b a).symm) _ _
theorem push_push {Λ'' : Type} [CommRing Λ''] [CA.IsCNL Λ''] [PComplete p Λ''] {U : Lev K''} (hK' : K'' ≤ K') (h' : T.S ⊆ U.S)
    (b' : Λ'' →+* Λ') [IsLocalHom b'] (y) :
    push B T S hK h b (push B U T hK' h' b' y) = push B U S (hK'.trans hK) (h.trans h') (b.comp b') y := by
  have key {φ} (k : (U.edge B).IsHom (S.edge B) φ) (e : φ = (Torus.map (Cl.map (K := K.toSubgroup) (L := K'.toSubgroup) hK h)).comp (Torus.map (Cl.map hK' h'))) :
      push B T S hK h b (push B U T hK' h' b' y) = Edge.map k (b.comp b') y := by
    subst e; exact Edge.map_map ..
  refine key _ (DFunLike.ext _ _ (toTorus_surjective.forall.2 fun g => ?_))
  rw [ContinuousMonoidHom.comp_toFun, torus_map hK' h', torus_map hK h, torus_map (hK'.trans hK) (h.trans h')]
theorem push_iwasawa : ∃ j : Iwasawa Λ' (Torus K'.toSubgroup T.S) →+* Iwasawa Λ (Torus K.toSubgroup S.S), IsLocalHom j ∧
    ∀ a, push B T S hK h b (algebraMap _ _ a) = algebraMap _ _ (j a) := by
  refine ⟨(Iwasawa.push Λ _).toRingHom.comp (Iwasawa.mapCoeff _ b), ⟨fun a u => ?_⟩, Edge.map_algebraMap (isHom B hK h) b⟩
  simpa using u.map (Iwasawa.aug Λ _)
end push

namespace Cyclic
omit [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
theorem ne_zero (C : Cyclic D D' f Z γ) : f ≠ 0 := C.pow.elim fun _ e => e ▸ NeZero.ne _
theorem pow_mem (C : Cyclic D D' f Z γ) {g : 𝔾 p} (hg : g ∈ D.K) : g ^ f ∈ D'.K := by
  obtain ⟨π, -, k⟩ := C.char
  exact (k (⟨g, hg⟩ ^ f)).1 (by rw [map_pow]; exact Multiplicative.toAdd.injective (by simp))
theorem goodElt (C : Cyclic D D' f Z γ) {g : 𝔾 p} (hg : D.IsNontrivialInGamma g) : D'.IsNontrivialInGamma (g ^ f) := by
  obtain ⟨m, n⟩ := hg
  refine ⟨C.pow_mem m, fun e => n ((pow_eq_one_iff_left C.ne_zero).1 ?_)⟩
  rw [← map_pow]
  refine toTor_eq_one.2 fun a ha => toTor_eq_one.1 e (fun g => a ⟨g, C.le g.2⟩)
    ⟨ha.continuous.comp (by fun_prop), fun g h => ha.map_mul ⟨g, C.le g.2⟩ ⟨h, C.le h.2⟩, fun w hw g hg => ha.unram w hw _ hg, fun g h e => ?_⟩
  let k : D.GK := ⟨_, C.c⟩
  have := ha.map_mul (k * ⟨g, C.le g.2⟩ * k⁻¹) k
  rw [inv_mul_cancel_right, ha.map_mul k] at this
  linear_combination this + ha.conj (k * ⟨g, C.le g.2⟩ * k⁻¹) ⟨h, C.le h.2⟩ (by simp [k, e, mul_assoc])
theorem good (C : Cyclic D D' f Z γ) {w : Place p} (hw : D.Good w) : D'.Good w := 
  ⟨hw.1, let ⟨_, m, g⟩ := hw.2; ⟨_, w.D.pow_mem m f, C.goodElt g⟩⟩
theorem goodModulus (C : Cyclic D D' f Z γ) {S : Set (Place p)} (hS : D.IsGoodModulus S) : D'.IsGoodModulus S := 
  ⟨⟨(Lev.up ⟨S, hS.toIsLevel⟩ C.le).level, C.R ▸ hS.R_subset⟩, fun w a b => C.good (hS.good w a b), fun w a b => (hS.deep w a b).mono C.le⟩
theorem inert (C : Cyclic D D' f Z γ) {S : Set (Place p)} {q : Marked p} (hq : Like D.K (D.pR ∪ Z) S γ q) :
    (up f q).IsDeep D'.K ∧ q.w.I ≤ D'.K ∧ ((γ : 𝔾 p) ^ f)⁻¹ * q.φ ^ f ∈ ramKer D'.K D'.pR ∧
      q.w.resDeg D'.K = f * q.w.resDeg D.K := by
  obtain ⟨π, one, k⟩ := C.char
  have u : UnramOutside D.K D'.K (D.pR ∪ Z) := fun w n => C.unr w fun m => n (.inr m)
  have uq := u _ fun m => hq.notMem (.inl m)
  have r (n : ℕ) : ((γ : 𝔾 p) ^ n)⁻¹ * q.φ ^ n ∈ ramKer D'.K (D.pR ∪ Z) := by
    rw [ramKer_eq (K := D.K.toSubgroup) (D.isGoodModulus_basePlaces.toIsLevel.union C.primeSet).stable C.le u]
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ, mul_assoc] using mul_mem (conj_mem_ramKer (inv_mem γ.2) ih) hq.frob
  have e := Place.Aux.resDeg_eq hq.deep.isFrob C.le uq (f := f) fun n => by
    rw [← mul_inv_cancel_left ((γ : 𝔾 p) ^ n) (q.φ ^ n), mul_mem_cancel_right (ramKer_le _ _ (r n))]
    exact (k (γ ^ n)).symm.trans (by simp [one, ← ofAdd_nsmul, ZMod.natCast_eq_zero_iff])
  exact ⟨⟨⟨hq.deep.moving, ⟨⟨hq.deep.isTau.1.1, uq hq.deep.isTau.1⟩, fun s m => hq.deep.isTau.2 s ⟨m.1, C.le m.2⟩⟩,
    Place.Aux.isFrob_pow hq.deep.isFrob e (C.pow_mem hq.deep.isFrob.1)⟩, hq.deep.deep.mono C.le⟩,
    fun g m => uq ⟨m, hq.le (q.w.I_le_D m)⟩, ramKer_mono le_rfl (show D'.pR ⊆ D.pR ∪ Z by rw [ArtinSoluble.R.Setting.pR, C.R]; exact Set.subset_union_left) (r f), e.trans (mul_comm _ _)⟩
end Cyclic

theorem Generic.up (C : Cyclic D D' f Z γ) {S : Lev D.K} {x : 𝔸 B Λ S →+* R} (hx : Generic D x) (b : Λ' →+* Λ) [IsLocalHom b] :
    Generic D' (x.comp (down B S C.le b)) := by
  obtain ⟨a, ⟨dec, v, hv, g, hg, n⟩, u⟩ := hx
  obtain ⟨a', e⟩ : ∃ a' : Cl D'.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p], ∀ g, a' (toCl _ _ g) = a (toCl _ _ ⟨g, C.le g.2⟩) :=
    ⟨a.comp (Cl.map C.le subset_rfl), fun g => congrArg (fun x => a (toCl D.K.toSubgroup S.S x)) (Subtype.ext (by simp))⟩
  have pw {g : D.GK} (n : a (toCl _ _ g) ≠ 1) : a' (toCl _ _ ⟨_, C.pow_mem g.2⟩) ≠ 1 := fun k =>
    n ((pow_eq_one_iff_left C.ne_zero).1 (by rw [← map_pow, ← map_pow]; rwa [e] at k))
  refine ⟨a', ⟨fun w m => let ⟨g, hg, n⟩ := dec w m; ⟨_, w.D.pow_mem hg f, pw n⟩, v, by rwa [ArtinSoluble.R.Setting.pR, C.R], _, v.I.pow_mem hg f, pw n⟩, fun g n P h => ?_⟩
  rw [RingHom.comp_apply, down, push_at]
  exact u _ (e g ▸ n) _ (by simp [h])

end ArtinSoluble.L.Fix
