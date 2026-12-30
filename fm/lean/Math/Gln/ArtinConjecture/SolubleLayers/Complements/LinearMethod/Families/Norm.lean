import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.NormEulerLimit
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaNorm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}
  {X : Forms B W L A} {Θ Θ' : Bool → (edge B L S).𝔸 A} {w : Place p} {φ : L.toSubgroup} {P : Polynomial A}

theorem HasLims.euler {X : Z.Family B.toZ L A} (hX : HasLims B W X) (hν : IsFix ν) (hp : w ∉ pPlaces p) (h : X.EulerAt (w.prime L))
    (u : ∀ g : L.toSubgroup, g.1 ∈ w.I → ν g = 1) (hφ : w.IsFrob L φ) {a : A} (ha : ∀ x ∈ X.pts, x a = algebraMap ℂ_[p] _ (ν φ)) :
    hX.forms.Euler ν w ((X.H w).comp (.C a * .X)) := fun x hx => by
  obtain ⟨_, -, hπ⟩ := hx.2
  obtain ⟨U, hU, un⟩ := hν.unr
  obtain ⟨ν', n⟩ := exists_isLift B hν.fin
  obtain ⟨v, hv⟩ := Z.exists_ofSeq_mem_prime L w
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ha x hx.1]
  refine ⟨ν', v, n, hv, NormRelations.lim_twist hπ (π₁ := X.π x) n ((hπ.basic.and (n.alg _ hπ.field)).mono fun m k => ⟨rfl, isTwist_twist k.1.le_E k.2⟩)
    (NormRelations.level_diff hU hp) (by simp [w.mem_prime_self]) (fun w' nm g i => ?_) hφ hv fun i => ?_⟩
  · refine (em' (w' ∈ U)).elim (un w' · g i) fun m => ?_
    obtain ⟨s, hs, rfl⟩ := of_not_not (not_and.1 nm m)
    simpa only [map_mul, map_inv, inv_mul_cancel_comm] using u (⟨s, hs⟩⁻¹ * g * ⟨s, hs⟩) (Place.mem_I_smul.1 i)
  · have := h x hx.1 v hv i
    obtain ⟨s, hs, e⟩ := hv
    rwa [← e, X.H_smul _ _ hs, ← Polynomial.coeff_map] at this

theorem Forms.Euler.coeff_zero (h : X.Euler ν w P) : P.coeff 0 = 1 := sub_eq_zero.1 <| X.dense _ fun x hx => by
  obtain ⟨_, -, hπ⟩ := X.lim x hx
  obtain ⟨_, v, n, -, l⟩ := h x hx
  rw [map_sub, sub_eq_zero, map_one, ← Polynomial.coeff_map]
  exact (l 0).unique (HasLim.one.congr ((NormRelations.basic_twist hπ n).mono fun _ b => (b.coeff_zero _).symm))

namespace Values.IsΘ
variable (h : V.IsΘ X ν S Θ)
include h

theorem spec {X₁ : Forms B W L A₁} (j : A →+* A₁) [IsLocalHom j]
    (e : ∀ x ∈ X₁.pts, x.comp j ∈ X.pts ∧ ∀ᶠ m in NatHyperfilter, (X₁.π x m).IsConj 1 (X.π (x.comp j) m)) :
    V.IsΘ X₁ ν S fun t => (edge B L S).spec j (Θ t) := ⟨h.fix, fun x hx t => by
  obtain ⟨y, rfl, hπ⟩ := X₁.lim x hx
  exact (NormRelations.theta_spec y j).2 (NormRelations.theta_conj hπ (e _ hx).2 (h.out _ (e _ hx).1 t))⟩

variable (hV : V.Laws)
include hV

theorem spec_eq {X₁ : Forms B W L A₁} {Θ₁} (k : V.IsΘ X₁ ν S Θ₁) (j : A →+* A₁) [IsLocalHom j] (e : X₁.Rel X j fun _ π => π.IsConj 1) (t : Bool) :
    (edge B L S).spec j (Θ t) = Θ₁ t := eq_of_dense <| Dense.mono e fun x ⟨hx, m, e⟩ => by
  obtain ⟨y, rfl, hπ⟩ := X₁.lim x hx
  exact NormRelations.theta_unique hV h.fix hπ ((NormRelations.theta_spec y j).2 (NormRelations.theta_conj hπ e (h.out _ m t))) (k.out _ hx t)

variable [Fact (IsLevel L.toSubgroup T)] (hw : w ∉ T) (eS : S = T ∪ w.prime L) (hφ : w.IsFrob L φ)
include hw eS hφ

theorem norm {F} (k : V.IsΘ X ν T F) (hP : X.Euler ν w P) (le : T ⊆ S) (t : Bool) :
    down B le_rfl le (.id A) (Θ t) = eul _ P (toCl _ T φ) * F t := eq_of_dense <| X.dense.mono fun x hx => by
  obtain ⟨y, rfl, hπ⟩ := X.lim x hx
  exact NormRelations.theta_norm hV h.fix hw eS hφ le hπ (h.out _ hx t) (k.out _ hx t) (hP _ hx)

theorem dvd (inf : ¬ IsOfFinOrder (toCl _ T φ)) (h0 : P.coeff 0 = 1) (hP : ∀ x ∈ X.pts, ∃ Q, EulerLim B (X.π x) ν w (P.map x * Q))
    (le : T ⊆ S) (t : Bool) : eul _ P (toCl _ T φ) ∣ down B le_rfl le (.id A) (Θ t) := 
  (regular_eul h0 inf).dvd <| X.dense.mono fun x hx => (hP x hx).elim fun _ e => NormRelations.theta_dvd hV h.fix hw eS hφ le hx (h.out x hx t) e h0 inf

theorem remove (hP : X.Euler ν w P) (inf : P = 1 ∨ ¬ IsOfFinOrder (toCl _ T φ)) : V.HasΘ X ν T := by
  have le : T ⊆ S := eS ▸ Set.subset_union_left
  have one {R : Type} [CommRing R] [IsLocalRing R] : eul (edge B L T) (1 : Polynomial R) (toCl _ T φ) = 1 := by
    rw [eul, Polynomial.aeval_one, RingHom.map_one]
  have : ∀ t, eul _ P (toCl _ T φ) ∣ down B le_rfl le (.id A) (Θ t) := inf.elim (fun e t => by rw [e, one]; exact one_dvd _)
    fun inf => h.dvd hV hw eS hφ inf hP.coeff_zero (fun x hx => ⟨1, by rw [mul_one]; exact hP x hx⟩) le
  choose F e using this
  refine hasΘ (Θ := F) ⟨h.fix, fun x hx t => ?_⟩
  obtain ⟨y, F', rfl, hπ, k⟩ := NormRelations.exists_theta T t hV h.fix X hx
  have n := NormRelations.theta_norm (P := P.map y.f) hV h.fix hw eS hφ le hπ ((NormRelations.theta_spec (NormRelations.taut y.C) y.f).2 (h.out _ hx t)) k
    (by rw [Polynomial.map_map]; exact hP _ hx)
  obtain rfl := NormRelations.cancel_eul (isHom_map B le_rfl le) y hP.coeff_zero inf (e t) n
  exact (NormRelations.theta_spec (NormRelations.taut y.C) y.f).1 k

end Values.IsΘ

theorem Values.IsΘ.mem_span {X : Z.Family B.toZ L A} {hX : HasLims B W X} (h : V.IsΘ hX.forms ν S Θ) (hV : V.Laws)
    {q : Marked p} (hq : q.IsDeep L) {δ a : A} (hP : X.EulerDvd q.w ⟨q.τ, hq.isTau.1.2⟩ ⟨q.φ, hq.isFrob.1⟩ δ P) (hw : q.w ∈ S)
    (free : IsFreeFamily p ![cl L S q.τ, cl L S q.φ]) (hδ : ∀ x ∈ X.pts, ∃ n : ℕ, x δ ^ p ^ n = 1) (h0 : P.coeff 0 = 1)
    (u : Z.UnrOut (pPlaces p) ν) (ha : ∀ x ∈ X.pts, x a = algebraMap ℂ_[p] _ (ν ⟨q.φ, hq.isFrob.1⟩)) (t : Bool) :
    Θ t ∈ Ideal.span {algebraMap A _ δ * ((edge B L S).univ A (cl L S q.τ)).1 - 1, eul _ (P.comp (.C a * .X)) (cl L S q.φ)} := by
  have ne : ∃ x, x ∈ hX.forms.pts := of_not_not fun n => one_ne_zero (hX 1 fun x h => (n ⟨x, h⟩).elim)
  obtain ⟨T, le, _, nm, eS, ker⟩ := NormRelations.exists_level (A := A) Fact.out hq hw
  obtain ⟨η, hη, eτ, eφ, fin⟩ := NormRelations.exists_char (δ := δ) free <| ne.elim fun x hx => by
    obtain ⟨y, rfl, -⟩ := hx.2
    exact (hδ _ hx.1).elim fun _ => NormRelations.sub_mem_of_pt y
  have e : Cl.map le_rfl le (cl L S q.φ) = toCl _ T ⟨q.φ, hq.isFrob.1⟩ := by rw [System.map_cl, cl_of_mem]
  have inf := NormRelations.not_finOrder free ker
  rw [e] at inf
  have h0 : (P.comp (.C a * .X)).coeff 0 = 1 := by simp [h0]
  refine NormRelations.span_of_dvd (isHom_map B le_rfl le) (Cl.map_surjective _ le) (NormRelations.D_le B le) ker hη eτ eφ e
    ((regular_eul h0 inf).dvd (hX.forms.dense.mono fun x hx => ?_))
  obtain ⟨y, rfl, hπ⟩ := hx.2
  obtain ⟨ξ, f, eξ⟩ := (hδ _ hx.1).elim (fin y)
  have ev : ∀ g, algebraMap ℂ_[p] _ (tw 1 ξ g) = y.x (η (cl L S g)) := fun g => by rw [← eξ, cl_of_mem g.2, tw, one_mul]; rfl
  obtain ⟨Q, lim⟩ := NormRelations.eulerLim_of_dvd hP hx.1 hπ hq.moving.not_mem_pPlaces hq.isFrob (IsFix.one.tw f) (by rw [ev, ← map_mul, eτ, map_one])
    ((algebraMap _ (Ultra ℂ_[p])).injective (by rw [ev, eφ, map_one, map_one])) h.fix u (ha _ hx.1)
  rw [tw, one_mul, mul_comm _ ν] at lim
  exact NormRelations.theta_dvd hV (h.fix.tw f) nm eS (φ := ⟨_, hq.isFrob.1⟩) hq.isFrob le hx
    (NormRelations.theta_twist (h.out _ hx t) η hη fun g => (eξ g).symm) lim h0 inf

end ArtinSoluble.L.Fam
