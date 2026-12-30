import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.Unobstructed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function

section Fix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ B V 𝒢 : Type} {v : σ → Place p} {Z : Set σ}
  [CommRing B] [AddCommGroup V] [Module B V] [Group 𝒢]

theorem exists_fix (st : IsStable K S)
    (solv : ∀ c t x y, Sha.IsLocallyTrivialisedCocycle S v Z (Representation.trivial B K.toSubgroup V) c t x y →
      ∃ u m, Sha.Solves S v Z (Representation.trivial B K.toSubgroup V) 1 c t u m)
    (X : V → 𝒢) (add : ∀ a b, X a * X b = X (a + b)) (inj : Injective X) (cen : ∀ m g, X m * g = g * X m)
    (r : K.toSubgroup → 𝒢) (c : K.toSubgroup → K.toSubgroup → V) (hc : ∀ a b, r a * r b = X (c a b) * r (a * b))
    (cc : IsCont B fun g : K.toSubgroup × K.toSubgroup => c g.1 g.2)
    (unr : ∀ a, ∀ j ∈ inertiaOff K.toSubgroup S, r (a * j) = r a)
    (loc : ∀ i ∈ Z, ∃ t : K.toSubgroup → V, IsCont B (fun g : LocalPair.LG K (v i) => t (LocalPair.incl _ g)) ∧
      ∀ a b : K.toSubgroup, ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = t b - t (a * b) + t a)
    (deep : ∀ i ∉ Z, ∃ τ φ : K.toSubgroup, Marked.IsDeep ⟨v i, τ, φ⟩ K ∧ τ * φ = φ * τ ∧ r τ * r φ = r φ * r τ) :
    ∃ u : K.toSubgroup → V, IsCont B u ∧ (∀ a, ∀ j ∈ inertiaOff K.toSubgroup S, u (a * j) = u a) ∧
      ∀ a b, X (-u a) * r a * (X (-u b) * r b) = X (-u (a * b)) * r (a * b) := by
  classical
  have iX {a b : V} {x : 𝒢} (h : X a * x = X b * x) : a = b := inj (mul_right_cancel h)
  choose! t ct ht using loc
  choose! τ φ hd hcm hr using deep
  let t' : σ → K.toSubgroup → V := fun i => if i ∈ Z then t i else 0
  have key (a b d : K.toSubgroup) : c a b + c (a * b) d = c b d + c a (b * d) := by
    have L : r a * r b * r d = X (c a b + c (a * b) d) * r (a * b * d) := by
      rw [hc a b, mul_assoc, hc (a * b) d, ← mul_assoc, add]
    have R : r a * (r b * r d) = X (c b d + c a (b * d)) * r (a * (b * d)) := by
      rw [hc b d, ← mul_assoc, ← cen, mul_assoc, hc a (b * d), ← mul_assoc, add]
    rw [mul_assoc a b d] at L
    exact iX (L.symm.trans ((mul_assoc _ _ _).trans R))
  have obs : Sha.IsLocallyTrivialisedCocycle S v Z (Representation.trivial B K.toSubgroup V) c t' (fun _ => 0) fun _ => 0 := by
    refine ⟨cc, fun a b d => ?_, fun a b j hj => ?_, fun i => ?_, fun i => ?_⟩
    · rw [Representation.trivial_apply, add_comm (c (a * b) d)]; exact key a b d
    · have m : b⁻¹ * j * b⁻¹⁻¹ ∈ inertiaOff K.toSubgroup S :=
        let ⟨w, n, m⟩ := hj; ⟨b⁻¹.1 • w, mt (st.smul_mem_iff b⁻¹.2).1 n, Place.conj_mem_I_smul.2 m⟩
      constructor
      · have e := hc (a * j) b
        rw [unr a j hj, show a * j * b = a * b * (b⁻¹ * j * b⁻¹⁻¹) by group, unr _ _ m, hc a b] at e
        exact (iX e).symm
      · have e := hc a (b * j)
        rw [unr b j hj, show a * (b * j) = a * b * j by group, unr _ _ hj, hc a b] at e
        exact (iX e).symm
    · by_cases h : i ∈ Z
      · simpa only [t', if_pos h] using ct i h
      · simp only [t', if_neg h]; exact (IsCont.const (0 : V)).congr fun _ => rfl
    · by_cases h : i ∈ Z
      · refine .inl fun a b ha hb => ?_
        simp only [t', if_pos h, Representation.trivial_apply]
        exact ht i h a b ha hb
      · refine .inr ⟨h, τ i, φ i, hd i h, ?_⟩
        simp only [Representation.trivial_apply, sub_self, add_zero]
        have e := hr i h
        rw [hc, hc, hcm i h] at e
        rw [iX e, sub_self]
  obtain ⟨u, mm, s⟩ := solv c t' _ _ obs
  refine ⟨u, s.cont, s.unr, fun a b => ?_⟩
  have e := s.rel a b
  simp only [one_smul, Representation.trivial_apply] at e
  rw [mul_assoc, ← mul_assoc (r a), ← cen (-u b) (r a), mul_assoc, hc, ← mul_assoc, ← mul_assoc, add, add, e]
  congr 2; abel
end Fix

theorem solv_pi {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {B κ : Type} [CommRing B] [AddCommGroup κ] [Module B κ] {ι : Type} [Fintype ι]
    (no : IsUnobstructedAtLevel S (Representation.trivial B D.K.K.toSubgroup κ)) {m : ℕ} {v : Fin m → Place p} (hv : IsReps D.K.K S.set v) :
    ∀ c t x y, Sha.IsLocallyTrivialisedCocycle S.set v {i | v i ∈ pPlaces p} (Representation.trivial B D.K.K.toSubgroup (ι → κ)) c t x y →
      ∃ u m, Sha.Solves S.set v {i | v i ∈ pPlaces p} (Representation.trivial B D.K.K.toSubgroup (ι → κ)) 1 c t u m := by
  intro c t x y h
  have hk (k : ι) : Sha.IsLocallyTrivialisedCocycle S.set v {i | v i ∈ pPlaces p} (Representation.trivial B D.K.K.toSubgroup κ) (fun a b => c a b k)
      (fun i g => t i g k) (fun i => x i k) (fun i => y i k) := by
    refine ⟨h.cont.map (LinearMap.proj k), fun a b d => ?_, fun a b j hj => ⟨congrFun (h.unr a b j hj).1 k, congrFun (h.unr a b j hj).2 k⟩,
      fun i => (h.tcont i).map (LinearMap.proj k), fun i => (h.loc i).imp (fun e a b ha hb => ?_) fun ⟨n, τ, φ, d, e⟩ => ⟨n, τ, φ, d, ?_⟩⟩
    · simpa only [Representation.trivial_apply, Pi.add_apply] using congrFun (h.rel a b d) k
    · simpa only [Representation.trivial_apply, Pi.add_apply, Pi.sub_apply] using congrFun (e a b ha hb) k
    · simpa only [Representation.trivial_apply, Pi.add_apply, Pi.sub_apply] using congrFun e k
  choose u mm hs using fun k => no m v hv _ _ _ _ (hk k)
  refine ⟨fun g k => u k g, fun i k => mm k i, IsCont.pi fun k => (hs k).cont, fun a j hj => funext fun k => (hs k).unr a j hj,
    fun a b => funext fun k => ?_, fun i hi g hg => funext fun k => ?_⟩
  · simpa only [one_smul, Representation.trivial_apply, Pi.add_apply, Pi.sub_apply] using (hs k).rel a b
  · simpa only [one_smul, Representation.trivial_apply, Pi.add_apply, Pi.sub_apply] using (hs k).loc i hi g hg

end ArtinAllFieldsProofs.LiftingAtP
