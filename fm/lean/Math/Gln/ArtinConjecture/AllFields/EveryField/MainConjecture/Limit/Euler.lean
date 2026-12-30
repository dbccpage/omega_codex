import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S T : K.Lev} {S' T' : ℕ → K.Lev} (hK : IsFixedField K.G) (st : Stages S S')

namespace EulerFactorLimit

theorem mem_primes {w : Place p} : K.prime w ∈ S.primes ↔ w ∈ S := by
  rw [S.mem_primes, ← K.mover_smul]
  exact ⟨fun h => by simpa using S.isLevel.stable _ (inv_mem (K.mover_mem w)) _ h, S.isLevel.stable _ (K.mover_mem w) _⟩

theorem det_frob {ι Λ : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] {ρ : MatRep K.G ι Λ} (h : ρ.IsRep Λ S.set) {w : Place p} (n : K.prime w ∉ S.primes) {φ}
    (f : w.IsFrob K.G φ) : (1 - ρ (frob (K.prime w))).det = (1 - ρ.extZero φ).det := by
  let g : K.G := ⟨_, K.mover_mem w⟩
  have a : (K.prime w).place.IsFrob K.G (g * ⟨φ, f.1⟩ * g⁻¹).1 := K.mover_smul w ▸ f.smul g.2
  have b : (K.prime w).place.IsFrob K.G (frob (K.prime w)) := Classical.epsilon_spec (p := fun g : K.G => (K.prime w).place.IsFrob K.G g) ⟨_, a⟩
  rw [← mul_inv_cancel_left (g * ⟨φ, f.1⟩ * g⁻¹) (frob _), ρ.map_mul, h.unr ((g * ⟨φ, f.1⟩ * g⁻¹)⁻¹ * frob (K.prime w)) ⟨_, mt S.mem_primes.2 n, (a.isFrob_iff.1 b).1⟩,
    mul_one, ρ.map_mul, Matrix.det_one_sub_mul_comm, ← ρ.map_mul, inv_mul_cancel_left, ρ.extZero_of_mem]

include hK
theorem fieldSeq : Z.IsFieldSeq K.G fun _ => K.G.comap (ofAbsGaloisRat p) := fun _ => ofSeq_mem hK

theorem prime_eq (u v : ℕ → QPlace) : K.prime (.ofSeq p u) = K.prime (.ofSeq p v) ↔ ∀ᶠ m in NatHyperfilter, K.prime (.ofQ p (u m)) = K.prime (.ofQ p (v m)) := by
  have e (u v) : K.prime (.ofSeq p u) = K.prime (.ofSeq p v) ↔ _ := K.prime_eq_iff.trans ((fieldSeq hK).prime v u)
  simp only [Place.ofQ, e, eventually_const]

theorem isFrob_ofQ {v φ} (h : Z.IsFrob (K.G.comap (ofAbsGaloisRat p)) v φ) : (Place.ofQ p v).IsFrob K.G (ofAbsGaloisRat p φ) := by
  obtain ⟨m, a, f, i⟩ := h
  refine ⟨m, ofAbsGaloisRat p a, Place.isFrobQ_ofSeq fun _ => f, ?_⟩
  rw [eventually_const.1 ((fieldSeq hK).resDeg fun _ => v)] at i
  rwa [← map_pow, ← map_inv, ← map_mul, Place.ofAbsGaloisRat_mem_I_ofQ]

theorem exists_ofQ {w : Place p} {ℓ} (h : Germ.const ℓ = w.char) : ∃ v, K.prime (.ofQ p v) = K.prime w := by
  obtain ⟨v, e⟩ : ∃ v, (Place.ofQ p v).char = w.char := by
    obtain ⟨g, u, rfl⟩ := w.exists_eq_smul_ofSeq
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = (u m).char := (Germ.coe_eq.1 (h.trans (Place.Aux.char_eq g u))).exists
    exact ⟨u m, (Place.char_ofSeq _).trans h⟩
  obtain ⟨g, rfl⟩ := Place.char_eq_iff.1 e
  exact ⟨toAbsoluteGalois p g • v, K.prime_eq_iff.2 ⟨ofAbsGaloisRat p (toAbsoluteGalois p g) * g⁻¹, hK _ (by simp), by simp [mul_smul, Place.ofAbsGaloisRat_smul_ofQ]⟩⟩

end EulerFactorLimit

include hK st in
theorem eul_lim (tt : Stages T T') {ι Λ A : Type} {Λ' : ℕ → Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [CommRing A] [∀ m, CommRing (Λ' m)]
    (L : (∀ m, Λ' m) →+* A) (ae : ∀ a b, (∀ᶠ m in NatHyperfilter, a m = b m) → L a = L b) (f : Λ →+* A) {ρ : MatRep K.G ι Λ} {ρ' : ∀ m, MatRep K.G ι (Λ' m)}
    (h : ρ.IsRep Λ S.set) (h' : ∀ᶠ m in NatHyperfilter, (ρ' m).IsRep (Λ' m) (S' m).set)
    (lim : ∀ (s : ℕ → GQ) i k, L (fun m => (ρ' m).extZero (ofAbsGaloisRat p (s m)) i k) = f (ρ.extZero (ofSeq p s) i k)) :
    L (fun m => eul (ρ' m) (S' m) (T' m)) = f (eul ρ S T) := by
  have ex (v : K.Prime) : ∃ u, K.prime (.ofSeq p u) = v := (Z.exists_ofSeq_mem_prime K.K v.place).imp fun _ h => (K.prime_eq_iff.2 h).trans (K.prime_place v)
  choose u hu using ex
  choose φ φ' φf using fun v => (EulerFactorLimit.fieldSeq hK).exists_frob (u v)
  have mem (u) : K.prime (.ofSeq p u) ∈ T.primes \ S.primes ↔ ∀ᶠ m in NatHyperfilter, K.prime (.ofQ p (u m)) ∈ (T' m).primes \ (S' m).primes := by
    simp only [Finset.mem_sdiff, EulerFactorLimit.mem_primes, st.set, tt.set, eventually_and, Ultrafilter.eventually_not]
  have into := (eventually_all_finset (T.primes \ S.primes)).2 fun v hv => (mem (u v)).1 (by rwa [hu])
  have inj : ∀ᶠ m in NatHyperfilter, ∀ v ∈ T.primes \ S.primes, ∀ w ∈ T.primes \ S.primes, K.prime (.ofQ p (u v m)) = K.prime (.ofQ p (u w m)) → v = w := by
    simp only [eventually_all_finset]
    exact fun v _ w _ => Z.los_eventually_imp fun h => .of_forall fun _ => by simpa only [hu] using (EulerFactorLimit.prime_eq hK _ _).2 h
  have : Nonempty QPlace := ⟨u (K.prime E.v) 0⟩
  have surj : ∀ᶠ m in NatHyperfilter, ∀ w, K.prime (.ofQ p w) ∈ (T' m).primes \ (S' m).primes → ∃ v ∈ T.primes \ S.primes, K.prime (.ofQ p (u v m)) = K.prime (.ofQ p w) :=
    Z.los_eventually_forall fun w h => ((EulerFactorLimit.prime_eq hK _ w).1 (hu _)).mono fun m e => ⟨_, (mem w).2 h, e⟩
  let M (v) : Matrix ι ι (∀ m, Λ' m) := .of fun i k m => (ρ' m).extZero (ofAbsGaloisRat p (φ v m)) i k
  refine (ae _ (∏ v ∈ T.primes \ S.primes, (1 - M v).det) ?_).trans ?_
  · filter_upwards [into, inj, surj, h', (eventually_all_finset (T.primes \ S.primes)).2 fun v _ => φ' v] with m into inj surj h' φ'
    rw [Finset.prod_apply, eul]
    refine (Finset.prod_nbij (fun v => K.prime (.ofQ p (u v m))) into inj (fun w hw => ?_) fun v hv => ?_).symm
    · obtain ⟨ℓ, -, e⟩ := (tt.bdd.choose_spec m).choose_spec.2 _ ((T' m).mem_primes.1 (Finset.mem_sdiff.1 hw).1)
      obtain ⟨q, e⟩ := EulerFactorLimit.exists_ofQ hK e
      obtain rfl := e.trans (K.prime_place w)
      exact surj q hw
    rw [EulerFactorLimit.det_frob h' (Finset.mem_sdiff.1 (into v hv)).2 (EulerFactorLimit.isFrob_ofQ hK (φ' v hv))]
    refine ((Pi.evalRingHom Λ' m).map_det _).trans ?_
    rw [map_sub, map_one]; rfl
  rw [eul, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  have e := EulerFactorLimit.det_frob h (by rw [hu]; exact (Finset.mem_sdiff.1 hv).2) (φf v)
  rw [hu] at e
  rw [e, L.map_det, f.map_det, map_sub, map_sub, map_one, map_one]
  congr 2; exact Matrix.ext (lim _)

end ArtinAllFields.EF.MC.DeterminantLimit
