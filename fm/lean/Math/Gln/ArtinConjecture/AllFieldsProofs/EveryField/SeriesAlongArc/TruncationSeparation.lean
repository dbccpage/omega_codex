import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}


theorem form_val_map {G ι A B : Type} [CommRing A] [CommRing B] (Φ : A →+* B) (c : Form G ι A) (z : G → ι → A) :
    (c.map Φ).val (fun g i => Φ (z g i)) = Φ (c.val z) := by
  unfold Form.val Form.map
  rw [Finsupp.sum_mapRange_index (by intro a; simp)]
  simp [Finsupp.sum, map_sum, map_mul]

theorem regular_comp {G ι Λ A B : Type} [CommRing Λ] [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι] [Group G]
    {g : Λ →+* A} {r : MatRep G ι Λ} {ε : G → Λ} (h : Regular g r ε) (Φ : A →+* B) (surj : Function.Surjective Φ)
    (loc : ∀ a, IsUnit (Φ a) → IsUnit a) : Regular (Φ.comp g) r ε := by
  have nu : ∀ a, Φ a ∈ nonunits B → a ∈ nonunits A := fun a ha hu => ha (hu.map Φ)
  have nu' : ∀ a, a ∈ nonunits A → Φ a ∈ nonunits B := fun a ha hu => ha (loc a hu)
  have lift : ∀ v : ι → B, ∃ w : ι → A, (fun k => Φ (w k)) = v :=
    fun v => ⟨fun k => (surj (v k)).choose, funext fun k => (surj (v k)).choose_spec⟩
  constructor
  · intro v hv i
    obtain ⟨w, rfl⟩ := lift v
    refine nu' _ (h.zero w (fun g' k => nu _ ?_) i)
    convert hv g' k using 1
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul, map_sub, Matrix.map_apply]
  · intro v hv i
    obtain ⟨w, rfl⟩ := lift v
    refine nu' _ (h.two w (fun g' k => nu _ ?_) i)
    convert hv g' k using 1
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul, map_sub, Matrix.map_apply, smul_eq_mul]

theorem isHalf_comp {A B : Type} [CommRing A] [CommRing B] {f : Iwasawa (𝕆 R) 𝒯.G →+* A}
    {c : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) A}
    (h : IsHalf x f c) (Φ : A →+* B) (surj : Function.Surjective Φ) (loc : ∀ a, IsUnit (Φ a) → IsUnit a) :
    IsHalf x (Φ.comp f) fun i => (c i).map Φ := by
  have hat : atU (Φ.comp f) = Φ.comp (atU f) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hat]; exact regular_comp h.reg Φ surj loc
  · rw [hat]
    refine ⟨fun i v => ?_, ?_⟩
    · obtain ⟨w, rfl⟩ : ∃ w : Fin N → A, (fun k => Φ (w k)) = v :=
        ⟨fun k => (surj (v k)).choose, funext fun k => (surj (v k)).choose_spec⟩
      have hc := h.cond.cycle i w
      calc _ = ((c i).map Φ).val (fun g' k => Φ ((((locTw 𝒯.π (cpt x u)) g').map (atU f) *ᵥ w - w) k)) := by
            congr 1
            funext g' k
            simp [Matrix.mulVec, dotProduct, map_sum, map_mul, map_sub, Matrix.map_apply]
        _ = 0 := by rw [form_val_map, hc, map_zero]
    · obtain ⟨z, hz⟩ := h.cond.indep
      refine ⟨z, ?_⟩
      have e : (Matrix.of fun i k => Form.on (Φ.comp (atU f)) (locTw 𝒯.π (cpt x u)) ((c i).map Φ) (z k)) =
          (Matrix.of fun i k => Form.on (atU f) (locTw 𝒯.π (cpt x u)) (c i) (z k)).map Φ := by
        ext i k
        simp only [Matrix.map_apply, Matrix.of_apply, Form.on]
        rw [← form_val_map]
        rfl
      rw [e]
      have hz' := hz.map Φ
      rw [RingHom.map_det] at hz'
      exact hz'
  · obtain ⟨g, hd, hu⟩ := h.moves
    exact ⟨g, hd, fun n hn => by simpa [map_pow, map_sub, map_one] using (hu n hn).map Φ⟩

theorem phi_surj {A : Type} [CommRing A] [Algebra C A] {q : C⟦X⟧ →ₐ[C] A} (hq : Function.Surjective q)
    {Φ : PowerSeries (PowerSeries C) →+* PowerSeries A}
    (hΦ : ∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) : Function.Surjective Φ := by
  intro v
  choose w hw using fun n => hq (v.coeff n)
  refine ⟨PowerSeries.mk fun k => PowerSeries.mk fun n => (w n).coeff k, ?_⟩
  ext n
  rw [hΦ, ← hw n]
  congr 1
  ext k
  simp [PowerSeries.coeff_mk]

theorem phi_local {A : Type} [CommRing A] [Algebra C A] {k : ℕ} {q : C⟦X⟧ →ₐ[C] A}
    (hker : ∀ a, q a = 0 ↔ PowerSeries.X ^ (k + 1) ∣ a) {Φ : PowerSeries (PowerSeries C) →+* PowerSeries A}
    (hΦ : ∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) (s : PowerSeries (PowerSeries C))
    (hs : IsUnit (Φ s)) : IsUnit s := by
  have h1 : (1 : A) ≠ 0 := by
    intro h
    have := (hker 1).1 (by simpa using h)
    rw [PowerSeries.X_pow_dvd_iff] at this
    simpa using this 0 (Nat.succ_pos _)
  have : Nontrivial A := ⟨⟨1, 0, h1⟩⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro h0
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hΦ] at hs
  have hX : PowerSeries.X ∣ PowerSeries.mk fun k => (s.coeff k).coeff 0 := by
    rw [PowerSeries.X_dvd_iff]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  have hpow : q (PowerSeries.mk fun k => (s.coeff k).coeff 0) ^ (k + 1) = 0 := by
    rw [← map_pow, hker]
    exact pow_dvd_pow_of_dvd hX _
  exact not_isUnit_zero (hpow ▸ hs.pow (k + 1))

theorem trunc_local {A : Type} [CommRing A] [Algebra C A] {k : ℕ} {q : C⟦X⟧ →ₐ[C] A} (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 ↔ PowerSeries.X ^ (k + 1) ∣ a) : IsLocalRing A := by
  have h1 : (1 : A) ≠ 0 := by
    intro h
    have := (hker 1).1 (by simpa using h)
    rw [PowerSeries.X_pow_dvd_iff] at this
    simpa using this 0 (Nat.succ_pos _)
  have : Nontrivial A := ⟨⟨1, 0, h1⟩⟩
  exact IsLocalRing.of_surjective' q.toRingHom hq

theorem sep {s s' : PowerSeries (PowerSeries C)}
    (h : ∀ k : ℕ, ∃ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A) (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A),
      (∀ a, q a = 0 ↔ PowerSeries.X ^ (k + 1) ∣ a) ∧
      (∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) ∧ Φ s = Φ s') : s = s' := by
  refine PowerSeries.ext fun k => PowerSeries.ext fun n => ?_
  obtain ⟨A, q, Φ, hker, hΦ, he⟩ := h k
  have e := congrArg (PowerSeries.coeff n) he
  rw [hΦ, hΦ, ← sub_eq_zero, ← map_sub, hker, PowerSeries.X_pow_dvd_iff] at e
  have := e k (Nat.lt_succ_self k)
  simpa [sub_eq_zero] using this

end ArtinAllFieldsProofs.PowerSeriesAlongArc
