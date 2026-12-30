import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootCount.UnipotentMultiplier
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootCount.OpenLayer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TraceFormula

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.IR ProPGrothendieck.SO.C
open MulAut (conj)
theorem r2_of : R2 := by
  intro p _ Y u O V B N r c i oV no st ne nB kO kV lg _ rt
  classical
  obtain ⟨W, oW, bW, wV, nW, ⟨y₀, m₀, n₀⟩, hW⟩ := exists_open_normal_layer oV no st ne nB (fun (j : Fin r) y => (c j : Y.Q) * (y * (c i : Y.Q)⁻¹ * (u y)⁻¹)) fun j => continuous_const.mul ((continuous_id.mul continuous_const).mul kO.1.inv)
  have hm := hasMultiplier_one_of_unipotent oV kV.1 (fun y => (kV.2 y).1) lg
  have oO := Subgroup.isOpen_mono no.1 oV
  have wO : W ≤ O := wV.trans no.1
  have keW : ∀ y, u y ∈ W ↔ y ∈ W := fun y => by
    by_cases m : y ∈ V
    · simpa using Subgroup.mul_mem_cancel_left W (bW ((kV.2 y).2 m)) (y := y)
    · exact iff_of_false (fun a => m ((kV.2 y).1.1 (wV a))) fun a => m (wV a)
  obtain ⟨a, ha⟩ := lefschetz_integral_sum_of_intersection intersection_numbers_exist p Y u O W hm ⟨oO, fun y => (kO.2 y).1⟩ oW
  replace ha := ha W le_rfl ⟨wO, nW⟩ ⟨oW, keW⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  have nn : (W.subgroupOf O).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer wO).2 nW
  have := (W.subgroupOf O).quotient_finite_of_isOpen (oW.preimage continuous_subtype_val)
  have := Fintype.ofFinite (O ⧸ W.subgroupOf O)
  let uO : O →* O := (u.toMonoidHom.comp O.subtype).codRestrict O fun y => (kO.2 y).1.2 y.2
  let φ : O ⧸ W.subgroupOf O →* O ⧸ W.subgroupOf O := QuotientGroup.map _ _ uO fun y m => (keW y).2 m
  let cO : Fin r → O := fun j => ⟨c j, no.1 (c j).2⟩
  have mX : ∀ g : O, (g : Y.Q) * (c i : Y.Q)⁻¹ * (u g)⁻¹ ∈ V := fun g => by
    have := mul_mem ((no.2 g.2 _).1 (inv_mem (c i).2)) (inv_mem ((kO.2 g).2 g.2))
    simpa [mul_assoc] using this
  have H : ∀ y : O ⧸ W.subgroupOf O, -(W.relIndex V : ℤ_[p]) * (Nat.card {j // y * (((cO i)⁻¹ : O) : O ⧸ W.subgroupOf O) * (φ y)⁻¹ * (cO j : O ⧸ W.subgroupOf O) = 1} : ℤ_[p]) =
      ∑ h ∈ a.support, a h * (Nat.card {z : O ⧸ W.subgroupOf O // z⁻¹ * (y * (((cO i)⁻¹ : O) : O ⧸ W.subgroupOf O) * (φ y)⁻¹) * φ z * (h : O ⧸ W.subgroupOf O) = 1} : ℤ_[p]) := by
    refine QuotientGroup.mk_surjective.forall.2 fun g => zC_injective ?_
    let X : V := ⟨g * (c i : Y.Q)⁻¹ * (u g)⁻¹, mX g⟩
    have t := r2_tr oV oW wV (no.1.trans nW) st bW kV lg rt m₀ n₀ X
    have s := ha X.1 (no.1 X.2)
    have c1 : Nat.card {j // (g : O ⧸ W.subgroupOf O) * (((cO i)⁻¹ : O) : O ⧸ W.subgroupOf O) * (φ g)⁻¹ * (cO j : O ⧸ W.subgroupOf O) = 1} = Nat.card {j // (X * c j).1 ∈ W} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun j => QuotientGroup.eq_one_iff (N := W.subgroupOf O) (g * (cO i)⁻¹ * (uO g)⁻¹ * cO j))
    have aux : ∀ (h w : O) (z : O ⧸ W.subgroupOf O), (w : O ⧸ W.subgroupOf O) = z → (z⁻¹ * ((g : O ⧸ W.subgroupOf O) * (((cO i)⁻¹ : O) : O ⧸ W.subgroupOf O) * (φ g)⁻¹) * φ z * (h : O ⧸ W.subgroupOf O) = 1 ↔ w.1⁻¹ * X.1 * u w * h ∈ W) := by
      rintro h w _ rfl
      exact QuotientGroup.eq_one_iff (N := W.subgroupOf O) (w⁻¹ * (g * (cO i)⁻¹ * (uO g)⁻¹) * uO w * h)
    have c2 : ∀ h : O, Nat.card {z : O ⧸ W.subgroupOf O // z⁻¹ * ((g : O ⧸ W.subgroupOf O) * (((cO i)⁻¹ : O) : O ⧸ W.subgroupOf O) * (φ g)⁻¹) * φ z * (h : O ⧸ W.subgroupOf O) = 1} =
        Nat.card {z : O ⧸ W.subgroupOf O // z.out.1⁻¹ * X.1 * u z.out * h ∈ W} := fun h => Nat.card_congr (Equiv.subtypeEquivRight fun z => aux h z.out z z.out_eq')
    rw [c1]
    simp only [c2, map_mul, map_neg, map_natCast, map_sum]
    exact t.symm.trans s
  obtain ⟨s, hs⟩ := r2_cnt φ a.support a (fun h => (h : O ⧸ W.subgroupOf O)) (fun j => (cO j : O ⧸ W.subgroupOf O)) (((cO i)⁻¹ : O) : O ⧸ W.subgroupOf O) (-(W.relIndex V : ℤ_[p])) H
  have cT : Nat.card {j // ∃ y : O ⧸ W.subgroupOf O, (cO j : O ⧸ W.subgroupOf O) * (y * (((cO i)⁻¹ : O) : O ⧸ W.subgroupOf O) * (φ y)⁻¹) = 1} = Nat.card {j // ∃ y ∈ O, c j * (y * (c i : Y.Q)⁻¹ * (u y)⁻¹) ∈ B} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun j => ⟨fun ⟨y, e⟩ => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact hW j ⟨g, g.2, (QuotientGroup.eq_one_iff (N := W.subgroupOf O) (cO j * (g * (cO i)⁻¹ * (uO g)⁻¹))).1 e⟩,
      fun ⟨y, m, e⟩ => ⟨((⟨y, m⟩ : O) : O ⧸ W.subgroupOf O), (QuotientGroup.eq_one_iff (N := W.subgroupOf O) (cO j * ((⟨y, m⟩ : O) * (cO i)⁻¹ * (uO (⟨y, m⟩ : O))⁻¹))).2 (bW e)⟩⟩)
  rw [cT] at hs
  have i1 : Fintype.card (O ⧸ W.subgroupOf O) = W.relIndex V * V.relIndex O := by
    rw [← Nat.card_eq_fintype_card]
    exact (Subgroup.relIndex_mul_relIndex W V O wV no.1).symm
  have q0 : (W.relIndex V : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (i1 ▸ Fintype.card_ne_zero))
  obtain ⟨e, he⟩ : ∃ e, V.relIndex O = p ^ e := by
    obtain ⟨k, hk⟩ := Y.pro ⟨V, oV⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.relIndex_mul_index no.1).trans hk))).imp fun _ => And.right
  rw [i1, he] at hs
  have e1 : ((Nat.card {j // ∃ y ∈ O, c j * (y * (c i : Y.Q)⁻¹ * (u y)⁻¹) ∈ B} : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ e * -s := mul_left_cancel₀ q0 (by push_cast at hs; linear_combination -hs)
  have dv : ((p : ℤ) ^ e) ∣ ((Nat.card {j // ∃ y ∈ O, c j * (y * (c i : Y.Q)⁻¹ * (u y)⁻¹) ∈ B} : ℕ) : ℤ) := (PadicInt.pow_p_dvd_int_iff e _).1 ⟨-s, by exact_mod_cast e1⟩
  have : Nonempty {j // ∃ y ∈ O, c j * (y * (c i : Y.Q)⁻¹ * (u y)⁻¹) ∈ B} := ⟨⟨i, 1, O.one_mem, by simp⟩⟩
  rw [he]
  exact Nat.le_of_dvd Nat.card_pos (by exact_mod_cast dv)
end ProPGrothendieck.SO.A.B
