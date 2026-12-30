import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Stages
noncomputable section
namespace ArtinSoluble.R.Setting
open Moduli Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y : D.Pt X} {L B : D.Layer}

namespace Probe
variable {q q' : D.Probe}

theorem exists_φ_of_samePrime (h : q.w.prime D.K = q'.w.prime D.K) :
    ∃ g i : D.GK, (i : 𝔾 p) ∈ q'.w.I ∧ q'.φ = g * q.φ * (g : 𝔾 p)⁻¹ * i ∧ D.rot g = 0 ∧
      ∀ j, D.ξ (D.act g j) q'.φ = D.ξ j q.φ := by
  obtain ⟨g, hg, e⟩ : q'.w ∈ q.w.prime D.K := h ▸ Place.mem_prime_self _ _
  have h1 := q.isDeep.isFrob.smul hg
  rw [e] at h1
  obtain ⟨i, hi, e⟩ : ∃ i ∈ q'.w.I ⊓ D.K.toSubgroup, q'.φ = g * q.φ * g⁻¹ * i :=
    ⟨_, h1.isFrob_iff.1 q'.isDeep.isFrob, (mul_inv_cancel_left _ _).symm⟩
  have hξ : ∀ j, D.ξ (D.act g j) q'.φ = D.ξ j q.φ := fun j => by
    rw [e, D.ξ_mul_K1 h1.1 (D.K1_unram _ ⟨hi.1, D.K_le_F hi.2⟩), D.ξ_unram _ _ q'.notMem_pPlaces i hi.1 hi.2, mul_one,
      D.ξ_conj hg q.φ_mem_K1]
  exact ⟨⟨g, hg⟩, ⟨i, hi.2⟩, hi.1, e, by_contra fun hn => q'.ξ_ne_one _ hn (by simpa [Setting.act] using hξ 0), hξ⟩

theorem split_of_samePrime (h : q.w.prime D.K = q'.w.prime D.K) (hs : q.w.Split D.K L.U) : q'.w.Split D.K L.U := by
  obtain ⟨g, i, hi, e, -⟩ := exists_φ_of_samePrime h
  rw [split_iff, e]
  exact mul_mem (L.conj_mem _ (D.setting_le_conjugationFixedField g.2) _ ((q.split_iff L).1 hs)) (L.unram _ q'.notMem_pPlaces q'.not_good ⟨hi, i.2⟩)

theorem simple_of_samePrime (h : q.w.prime D.K = q'.w.prime D.K) (hs : D.Simple y q) : D.Simple y q' := by
  obtain ⟨g, -, -, -, -, e⟩ := exists_φ_of_samePrime h.symm
  intro j hj
  rw [← e j]
  exact hs _ fun h0 => q'.ξ_ne_one j hj (by rw [← e, h0, ξ_zero_φ])

variable (q)

def chosen : D.Probe := (Quotient.mk (Setoid.ker fun q : D.Probe => q.w.prime D.K) q).out

theorem prime_chosen : q.chosen.w.prime D.K = q.w.prime D.K :=
  Quotient.mk_out (s := Setoid.ker fun q : D.Probe => q.w.prime D.K) q

variable {q} in
theorem chosen_congr (h : q.w.prime D.K = q'.w.prime D.K) : q.chosen = q'.chosen :=
  congrArg Quotient.out (Quotient.sound (s := Setoid.ker fun q : D.Probe => q.w.prime D.K) h)

@[simp] theorem chosen_chosen : q.chosen.chosen = q.chosen := chosen_congr q.prime_chosen

end Probe

namespace Layer
variable {Q Q' : Finset D.Probe}

theorem splits_of_chosen (hc : ∀ q ∈ Q, q.chosen = q) (hs : ∀ q ∈ Q, q.w.Split D.K L.U) : L.Splits Q :=
  ⟨fun q hq q' hq' e => by rw [← hc q hq, ← hc q' hq', Probe.chosen_congr (Place.prime_eq_of_mem e)], hs⟩

theorem Detects.of_samePrimes {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {ρ : MatRep D.GK (ZMod p) R}
    (h : L.Detects A ρ (pPlaces p) Q) (hr : RowFixed ρ) (hm : ∀ g : D.GK, D.rot g = 0 → ∀ j, j ≠ 0 → ρ g 0 j = 0)
    (hs : L.Splits Q) (hs' : L.Splits Q') (hQ : ∀ q ∈ Q, ∃ q' ∈ Q', q'.w.prime D.K = q.w.prime D.K) :
    L.Detects A ρ (pPlaces p) Q' := by
  rw [detects_iff (hr.mulVec _) (φ_mem hs)] at h
  rw [detects_iff (hr.mulVec _) (φ_mem hs')]
  refine fun c hc => h ⟨hc.1, fun q hq k x hx => ?_⟩
  obtain ⟨q', hq', e⟩ := hQ q hq
  obtain ⟨g, i, hi, e, hg, -⟩ := Probe.exists_φ_of_samePrime e
  let a : L.U.toSubgroup := ⟨_, L.conj_mem _ (D.setting_le_conjugationFixedField (k * g).2) _ (φ_mem hs' q' hq')⟩
  have h1 : c (a⁻¹ * x) = 0 := hc.1.unr _ ⟨(k : 𝔾 p) • q.w, Place.smul_mem_pPlaces.not.2 q.notMem_pPlaces, by
    simpa [a, hx, e, Place.mem_I_smul, mul_assoc] using hi⟩
  have h2 := hc.1.mul a (a⁻¹ * x)
  rw [mul_inv_cancel_left, h1, map_zero, add_zero] at h2
  rw [h2, show k⁻¹ = g * (k * g)⁻¹ by group, ← mulVec_rep]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j 0 with rfl | hj
  · exact mul_eq_zero_of_right _ (hc.2 q' hq' (k * g) a rfl)
  · exact mul_eq_zero_of_left (hm g hg j hj) _

theorem Sufficient.of_samePrimes (h : L.Sufficient y Q) (hs : L.Splits Q') (hsim : ∀ q ∈ Q', D.Simple y q)
    (hQ : ∀ q ∈ Q, ∃ q' ∈ Q', q'.w.prime D.K = q.w.prime D.K) : L.Sufficient y Q' := by
  have h0 : ∀ (g : D.GK) i j, i ≠ D.act g j → algebraMap _ y.asIdeal.ResidueField (D.VΓ X g i j) = 0 := fun g i j e => by
    simp [Vtw, V_apply, e]
  refine ⟨h.inU, hs, hsim, Detects.of_samePrimes h.detects ((rowFixed_VΓ D X).map _) (fun g hg j hj => h0 g 0 j fun e => hj ?_)
    h.splits hs hQ, Detects.of_samePrimes h.detects_dual ((rowFixed_dual D X).map _) (fun g hg j hj => h0 g⁻¹ j 0 ?_) h.splits hs hQ⟩
  · rw [Setting.act, hg] at e
    linear_combination -j * D.ω_mul_self g - ((D.ω g : ℤ) : ZMod p) * e
  · rwa [Setting.act, show D.rot (g⁻¹ : D.GK) = 0 from D.basisVectorStabilizer.inv_mem hg, mul_zero, add_zero]

theorem Sufficient.image_chosen (h : L.Sufficient y Q) : L.Sufficient y (Q.image Probe.chosen) :=
  h.of_samePrimes (splits_of_chosen (by simp)
    (Finset.forall_mem_image.2 fun q hq => Probe.split_of_samePrime q.prime_chosen.symm (h.splits.split q hq)))
    (Finset.forall_mem_image.2 fun q hq => Probe.simple_of_samePrime q.prime_chosen.symm (h.simple q hq))
    fun q hq => ⟨_, Finset.mem_image_of_mem _ hq, q.prime_chosen⟩

end Layer

namespace Cover
variable {m : ℕ} (K : D.Cover X m) {Q Q' : Fin m → Finset D.Probe}

structure Good (L : D.Layer) (Q : Fin m → Finset D.Probe) : Prop where
  splits : L.Splits (Finset.univ.biUnion Q)
  suff : ∀ i (y : D.Pt X), K.f i ∉ y.asIdeal → L.Sufficient y (Q i)
  chosen : ∀ i, ∀ q ∈ Q i, q.chosen = q

variable {K}

theorem Good.splits_apply (h : K.Good L Q) (i) : L.Splits (Q i) :=
  h.splits.subset (Finset.subset_biUnion_of_mem Q (Finset.mem_univ i))

theorem splits_biUnion (hc : ∀ i, ∀ q ∈ Q i, q.chosen = q) (hs : ∀ i, ∀ q ∈ Q i, q.w.Split D.K L.U) :
    L.Splits (Finset.univ.biUnion Q) :=
  Layer.splits_of_chosen (fun q hq => (Finset.mem_biUnion.1 hq).elim fun i e => hc i q e.2)
    fun q hq => (Finset.mem_biUnion.1 hq).elim fun i e => hs i q e.2

theorem Good.of_le (h : K.Good L Q) (hle : L ≤ B) : K.Good B Q :=
  ⟨h.splits.mono hle, fun i y hy => (h.suff i y hy).of_le hle, h.chosen⟩

theorem Good.union (h : K.Good L Q) (hc : ∀ i, ∀ q ∈ Q' i, q.chosen = q) (hs : ∀ i, ∀ q ∈ Q' i, q.w.Split D.K L.U)
    (hsim : ∀ i (y : D.Pt X), K.f i ∉ y.asIdeal → ∀ q ∈ Q' i, D.Simple y q) : K.Good L fun i => Q i ∪ Q' i := by
  have a := fun i => Finset.forall_mem_union.2 ⟨h.chosen i, hc i⟩
  have b := fun i => Finset.forall_mem_union.2 ⟨(h.splits_apply i).split, hs i⟩
  exact ⟨splits_biUnion a b, fun i y hy => (h.suff i y hy).mono Finset.subset_union_left (Layer.splits_of_chosen (a i) (b i))
    (Finset.forall_mem_union.2 ⟨(h.suff i y hy).simple, hsim i y hy⟩), a⟩

theorem Good.sup (h : K.Good L Q) (h' : K.Good L Q') : K.Good L (Q ⊔ Q') :=
  h.union h'.chosen (fun i => (h'.splits_apply i).split) fun i y hy => (h'.suff i y hy).simple

variable (K)

theorem exists_good (L : D.Layer) {S : Set (Place p)} (hS : IsPrimeSet D.K S) : ∃ Q, K.Good L Q ∧ ∀ i, ∀ q ∈ Q i, q.w ∉ S := by
  choose Q h1 h2 h3 using fun i => K.exists_sufficient i L hS
  refine ⟨fun i => (Q i).image Probe.chosen, ⟨splits_biUnion (by simp) fun i => Finset.forall_mem_image.2 fun q hq =>
    Probe.split_of_samePrime q.prime_chosen.symm ((h1 i).split q hq), fun i y hy => (h3 i y hy).image_chosen, by simp⟩,
    fun i => Finset.forall_mem_image.2 fun q hq hm => (h2 i q hq).2.1 ?_⟩
  obtain ⟨g, hg, e⟩ : q.w ∈ q.chosen.w.prime D.K := q.prime_chosen ▸ Place.mem_prime_self _ _
  exact e ▸ hS.stable g hg _ hm

@[reducible] def probing (n : ℕ) : Probing (D.Adm n) where
  κ := Fin m → Finset D.Probe
  good L Q := K.Good L.L Q
  anti hle h := h.of_le hle
  exists_good L := (K.exists_good L.L (isLevel_pPlaces _).toIsPrimeSet).imp fun _ h => h.1
  directed h h' := ⟨_, h.sup h', le_sup_left, le_sup_right⟩

end Cover
end ArtinSoluble.R.Setting
