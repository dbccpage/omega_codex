import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.IntegerDivisibility

noncomputable section

open Classical

namespace PadicSections.G.Mv

open B V

theorem nIb_of : NIb := by
  intro p l _ _ k _ _ hk hlp Z F _ _ _ _ hZ hF a b s hbs hd
  have hp : p.Prime := Fact.out
  have hl : l.Prime := Fact.out
  have _ := hk
  letI : Algebra Z F := a.toRingHom.toAlgebra
  have hst : IsScalarTower k Z F := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  obtain ⟨halg, hfd⟩ := SeparableDegreeFinrank.fd hZ hF
  refine ⟨?_, ?_⟩
  · intro hdvd
    have hmul := Field.finSepDegree_mul_finInsepDegree Z F
    have hcS : CharP (separableClosure Z F) p :=
      charP_of_injective_algebraMap (algebraMap k (separableClosure Z F)).injective p
    have hxS : ExpChar (separableClosure Z F) p := ExpChar.prime hp
    obtain ⟨m, hm⟩ := SeparableDegreeFinrank.pi_pow p (Field.finInsepDegree Z F) (separableClosure Z F) F rfl
    rw [← hmul, hm] at hdvd
    have hcop : Nat.Coprime (l ^ (b + 1)) (p ^ m) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hl hp).2 hlp)
    have h1 := hcop.dvd_of_dvd_mul_right hdvd
    have h2 : Field.finSepDegree Z F ≠ 0 := NeZero.ne _
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
    omega
  · intro f D hf hdiv
    have hB0Z := PadicSections.V.CBaseT_base k Z hZ
    have hB0F := PadicSections.V.CBaseT_base k F hF
    obtain ⟨Df, hDf⟩ := hB0Z.2.2.1 f hf
    have rel : ∀ (W : HPlace k F) (Vp : HPlace k Z) (e : ℕ), LiesOverWithRamificationIndex W Vp e →
        (e : ℤ) * Df Vp = (l : ℤ) ^ s * D W := by
      intro W Vp e he
      obtain ⟨t, ht⟩ := hB0Z.2.1 Vp
      obtain ⟨u, hu⟩ := hB0F.2.1 W
      have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero Vp ht (by simp [h0])
      have h1 : Vp.1.valuation f = Vp.1.valuation (t ^ (Df Vp)) := by rw [map_zpow₀]; exact hDf Vp t ht
      have h2 := RamificationValuationTransfer.val_transfer he.1 (zpow_ne_zero _ ht0) h1
      have h3 : W.1.valuation u ^ ((e : ℤ) * Df Vp) = W.1.valuation u ^ ((l : ℤ) ^ s * D W) := by
        calc W.1.valuation u ^ ((e : ℤ) * Df Vp) = (W.1.valuation u ^ e) ^ Df Vp := by rw [zpow_mul, zpow_natCast]
          _ = W.1.valuation (algebraMap Z F t) ^ Df Vp := by rw [he.2 t u ht hu]
          _ = W.1.valuation (algebraMap Z F (t ^ Df Vp)) := by rw [map_zpow₀, map_zpow₀]
          _ = W.1.valuation (algebraMap Z F f) := h2.symm
          _ = W.1.valuation u ^ ((l ^ s • D) W) := hdiv W u hu
          _ = W.1.valuation u ^ ((l : ℤ) ^ s * D W) := by rw [Finsupp.smul_apply, nsmul_eq_mul]; push_cast; rfl
      exact PlaceRestriction₂.exp_inj hu h3
    have hdivV : ∀ Vp : HPlace k Z, (l : ℤ) ^ (s - b) ∣ Df Vp := by
      intro Vp
      obtain ⟨W, hW⟩ := exists_place_comap_eq₆ (E := F) Vp
      obtain ⟨e, he0, he, hel⟩ := RamificationBound₂.ram_bound hp hl hlp hZ hF b hd W Vp hW
      exact IntegerPowerDivisibility.int_div l hl b s hbs e he0 hel _ _ (rel W Vp e he)
    let E : B.HDiv k Z := Df.mapRange (fun z => z / (l : ℤ) ^ (s - b)) (by simp)
    have hE : l ^ (s - b) • E = Df := by
      ext Vp
      rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
      push_cast
      exact Int.mul_ediv_cancel' (hdivV Vp)
    refine ⟨E, by rw [hE]; exact hDf, ?_⟩
    intro W Vp t u hWV ht hu
    obtain ⟨e, he0, he, -⟩ := RamificationBound₂.ram_bound hp hl hlp hZ hF b hd W Vp hWV
    have h4 := rel W Vp e he
    have h5 : (l : ℤ) ^ (s - b) * ((e : ℤ) * E Vp) = (l : ℤ) ^ (s - b) * ((l : ℤ) ^ b * D W) := by
      have h6 : (l : ℤ) ^ (s - b) * E Vp = Df Vp := by
        have := congrArg (fun X : B.HDiv k Z => X Vp) hE
        simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
        push_cast at this
        exact this
      calc (l : ℤ) ^ (s - b) * ((e : ℤ) * E Vp) = (e : ℤ) * ((l : ℤ) ^ (s - b) * E Vp) := by ring
        _ = (l : ℤ) ^ s * D W := by rw [h6, h4]
        _ = (l : ℤ) ^ (s - b) * ((l : ℤ) ^ b * D W) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hbs]
    have h7 := mul_left_cancel₀ (pow_ne_zero (s - b) (by exact_mod_cast hl.ne_zero : (l : ℤ) ≠ 0)) h5
    change W.1.valuation (algebraMap Z F t) ^ E Vp = W.1.valuation u ^ ((l ^ b • D) W)
    rw [he.2 t u ht hu, ← zpow_natCast, ← zpow_mul, h7, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    rfl

end PadicSections.G.Mv
