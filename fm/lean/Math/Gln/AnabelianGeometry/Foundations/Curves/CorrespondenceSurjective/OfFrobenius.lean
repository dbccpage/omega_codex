import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.ConstantsIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.FrobeniusDegree
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.ConstantFieldChange

noncomputable section

namespace PadicSections
namespace G
namespace PartnerFromFrobenius

open HE ConstantsValuationRigidity

variable {p : ℕ} [hp : Fact p.Prime]

theorem frob_bij {B : Type} [Field B] [CharP B p] (a : ℕ) :
    Set.BijOn (fun y : B => y ^ (p ^ a)) (cs p B) (cs p B) := by
  refine ⟨fun y hy => cs_pow hy _, ?_, ?_⟩
  · intro x _ y _ hxy
    exact (iterateFrobenius_inj B p a) hxy
  · intro z hz
    obtain ⟨n, hn, hzn⟩ := hz
    refine ⟨z ^ (p ^ (n * a - a)), cs_pow ⟨n, hn, hzn⟩ _, ?_⟩
    show (z ^ (p ^ (n * a - a))) ^ (p ^ a) = z
    rw [← pow_mul, ← pow_add]
    have : n * a - a + a = n * a := by
      have : a ≤ n * a := Nat.le_mul_of_pos_left a hn
      omega
    rw [this]
    exact cs_iter hzn a

theorem partner_of {K : Type} [Field K] [CharP (Cl K) p] (D : Datum K) [CharP D.Om p]
    (hFD : FrobeniusOfMultipleDegree) (hFE : LevelZeroConjugationFacts.FiniteFieldEmbeddingsFrobenius)
    (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (t : D.Om) (k0 : Set D.Om) (F : Subfield D.Om)
    [Finite F] (hF : (F : Set D.Om) = k0) (hk0 : k0 ⊆ algebraicConstants p D) (i : ℕ) (hti : t ∈ D.R i)
    (hk0R : ∀ z ∈ k0, z ∈ D.R i) (u : ValuationSubring (Cl K))
    (hev1 : D.ev i u 1 = 1)
    (hevr : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y)
    (hevk : ∀ x ∈ D.R i, D.ev i u x ∈ kSet (K := K) p)
    (g : GK K) (n : ℕ) (hFr : Fr p g u n)
    (ht : (D.ev i u t) ^ (p ^ n) = D.ev i u t)
    (hz : ∀ z ∈ k0, (D.ev i u z) ^ (p ^ n) = D.ev i u z) :
    ∃ x ∈ ConstantsFixingSubgroup₂ p D e1 k0, CPartner p D e1 t k0 g u n x := by
  classical
  obtain ⟨j0, hj0b, hj0r⟩ := ConstantsRingBijection.iso_exists p (A := RatFuncZModClosure p) (B := Cl K)
  have hj0 := PartnerConstantSubfield.j_zero_one j0 (cs_zero (p := p)) (cs_one (p := p)) hj0b.injOn
    hj0b.mapsTo hj0r
  have he0 := PartnerConstantSubfield.j_zero_one e1 (cs_zero (p := p)) (cs_one (p := p)) he1.1 he1.2.1
    he1.2.2.2
  have hmemk : ∀ c : F, (c : D.Om) ∈ k0 := fun c => by rw [← hF]; exact c.2
  have hR0 : (0 : D.Om) ∈ D.R i := (D.R i).zero_mem
  have hev0 : D.ev i u 0 = 0 := by
    have h := (hevr 0 hR0 0 hR0).1
    rw [add_zero] at h
    have h2 : D.ev i u 0 + D.ev i u 0 = D.ev i u 0 + 0 := by rw [← h, add_zero]
    exact add_left_cancel h2
  let φ : F →+* Cl K :=
    { toFun := fun c => j0 (e1 c)
      map_one' := by
        show j0 (e1 1) = 1
        rw [he1.2.2.1, hj0.2]
      map_mul' := fun a b => by
        show j0 (e1 ((a : D.Om) * b)) = j0 (e1 a) * j0 (e1 b)
        rw [(he1.2.2.2 _ (hk0 (hmemk a)) _ (hk0 (hmemk b))).2,
          (hj0r _ (he1.2.1 (hk0 (hmemk a))) _ (he1.2.1 (hk0 (hmemk b)))).2]
      map_zero' := by
        show j0 (e1 0) = 0
        rw [he0.1, hj0.1]
      map_add' := fun a b => by
        show j0 (e1 ((a : D.Om) + b)) = j0 (e1 a) + j0 (e1 b)
        rw [(he1.2.2.2 _ (hk0 (hmemk a)) _ (hk0 (hmemk b))).1,
          (hj0r _ (he1.2.1 (hk0 (hmemk a))) _ (he1.2.1 (hk0 (hmemk b)))).1] }
  let ψ : F →+* Cl K :=
    { toFun := fun c => D.ev i u c
      map_one' := hev1
      map_mul' := fun a b => (hevr _ (hk0R _ (hmemk a)) _ (hk0R _ (hmemk b))).2
      map_zero' := hev0
      map_add' := fun a b => (hevr _ (hk0R _ (hmemk a)) _ (hk0R _ (hmemk b))).1 }
  obtain ⟨a, ha⟩ := hFE p D.Om (Cl K) F φ ψ
  let j : RatFuncZModClosure p → Cl K := fun y => j0 y ^ (p ^ a)
  have hjb : Set.BijOn j (kSet (K := RatFunc (ZMod p)) p) (kSet (K := K) p) :=
    (frob_bij (B := Cl K) a).comp hj0b
  have hjr : ∀ x ∈ kSet (K := RatFunc (ZMod p)) p, ∀ y ∈ kSet (K := RatFunc (ZMod p)) p,
      j (x + y) = j x + j y ∧ j (x * y) = j x * j y := by
    intro x hx y hy
    show j0 (x + y) ^ (p ^ a) = j0 x ^ (p ^ a) + j0 y ^ (p ^ a) ∧
      j0 (x * y) ^ (p ^ a) = j0 x ^ (p ^ a) * j0 y ^ (p ^ a)
    rw [(hj0r x hx y hy).1, (hj0r x hx y hy).2]
    exact ⟨by rw [add_pow_char_pow], mul_pow _ _ _⟩
  have hjz : ∀ z ∈ k0, j (e1 z) = D.ev i u z := fun z hz' => by
    have := ha ⟨z, by rw [← hF] at hz'; exact hz'⟩
    exact this.symm
  have hj1 : j 1 = 1 := by
    show j0 1 ^ (p ^ a) = 1
    rw [hj0.2, one_pow]
  have hjpow : ∀ y ∈ kSet (K := RatFunc (ZMod p)) p, ∀ k : ℕ, j (y ^ k) = (j y) ^ k :=
    fun y hy k => (PartnerConstantSubfield.j_pow j (cs_one (p := p)) (fun a ha b hb => cs_mul ha hb) hj1
      (fun a ha b hb => (hjr a ha b hb).2) hy k).2
  obtain ⟨c, hc, hjc⟩ := hjb.surjOn (hevk t hti)
  have hn : 1 ≤ n := hFr.1
  have hcn : c ^ (p ^ n) = c :=
    hjb.injOn (cs_pow hc _) hc (by rw [hjpow c hc, hjc, ht])
  obtain ⟨W, hW, x, hx⟩ := hFD p c hc n hn hcn
  have hxfix : ∀ z ∈ k0, x (e1 z) = e1 z := by
    intro z hz'
    have hez := he1.2.1 (hk0 hz')
    rw [fr_const hx hez]
    exact hjb.injOn (cs_pow hez _) hez (by rw [hjpow _ hez, hjz z hz', hz z hz'])
  exact ⟨x, PartnerConstantSubfield.mem_cFix D e1 k0 x hxfix, hFr, i, hti, hk0R, W, hx, c, hc, hW, j, hjb,
    hjr, hjz, hjc⟩

end PartnerFromFrobenius
end G
end PadicSections

end
