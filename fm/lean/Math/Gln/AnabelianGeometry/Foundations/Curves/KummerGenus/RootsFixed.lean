import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.RootsFixedLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.FibreIndex

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramifiedKernelFixesRoots_holds : UnramifiedKernelFixesRoots := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN f hd y hy
  have := hN
  have hgal := GenBCResConj.isGalois_proEllTower k₁ L A l (Set.range S)
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hbase : twBase k₁ L A l := ⟨‹IsAlgClosed k₁›, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k₁) l hl hlk
  have hz1 : IsPrimitiveRoot (z 1) l := by simpa using (hz 1).1
  have hopen : IsOpen ((grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) :
      Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := IntermediateField.fixingSubgroup_isOpen N
  have hK := towerKummerTheory_holds k₁ L A l (Set.range S) hbase z hz (grdOneH N) hopen 1
  have hE : IntermediateField.fixedField (grdOneH N) = N :=
    InfiniteGalois.fixedField_fixingSubgroup N
  obtain ⟨f', hf', hd'⟩ := hasDivisibleDivisor_of_eq (k₁ := k₁) l _ N hE f hd
  obtain ⟨D', hD', hDl'⟩ := hd'
  let _ := layerConstantAlgebra (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
  have hmem : f' ∈ twUSet k₁ (towerLayerField (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))))
      (layerPlaces₂ (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))) (l ^ 1) :=
    ⟨D', hD', fun V _ => by rw [pow_one]; exact hDl' V⟩
  obtain ⟨ch, -, hrel⟩ := hK.2.2.2.1 f' hmem
  let κ : k₁ →+* twT k₁ L A l (Set.range S) :=
    (algebraMap L (twT k₁ L A l (Set.range S))).comp (algebraMap k₁ L)
  have hy1 : y ^ (l ^ 1) = ((f' : towerLayerField (grdOneH N)) : twT k₁ L A l (Set.range S)) := by
    rw [pow_one, hy, hf']
  have hact : ∀ g : (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))),
      (g : towerGaloisGroup₂ k₁ L A l (Set.range S)) y = κ (z 1 ^ (Multiplicative.toAdd (ch g)).val) * y := by
    intro g
    rw [hrel g y hy1, map_pow]
    rfl
  have hact1 : ∀ g : (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))), ch g = 1 →
      (g : towerGaloisGroup₂ k₁ L A l (Set.range S)) y = y := by
    intro g hg
    rw [hact g, hg]
    simp
  have hfy : (f : N) ≠ 0 := Units.ne_zero f
  have hyint : IsIntegral L y := by
    have h1 : IsIntegral L (y ^ l) := by
      rw [hy]; exact (IsIntegral.of_finite L (f : N)).map N.val
    exact IsIntegral.of_pow hl.pos h1
  have := IntermediateField.adjoin.finiteDimensional hyint
  let Cy : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
    { carrier := {σ | σ y = y}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at ha hb ⊢
        rw [hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := grdOne2AbvFibG_apply_inv a y
        rw [ha] at this
        exact this }
  have hCyo : IsOpen (Cy : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
    Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin L {y}).fixingSubgroup)
      (fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y
        (IntermediateField.mem_adjoin_simple_self L y))
      (IntermediateField.fixingSubgroup_isOpen _)
  have hCyc : IsClosed (Cy : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := Subgroup.isClosed_of_isOpen Cy hCyo
  let _ := (grdOneIota (k₁ := k₁) N).toAlgebra
  have : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq' rfl
  have hFN : IsFunField k₁ N := isFunField_of_finiteDimensional₅ (k := k₁) (F := L) hC.1
  have hB := PadicSections.V.CBaseT_base k₁ N hFN
  obtain ⟨D, hD, hDl⟩ := hd
  have hstab : ∀ x ∈ grdOneH N, ∀ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W → x y = y := by
    intro x hx W hxW
    let V : ValuationSubring N := W.1.comap N.val.toRingHom
    have hVk : ∀ c : k₁, algebraMap k₁ N c ∈ V := fun c => W.2.2 c
    have hVne : V ≠ ⊤ := ptUpInt_ne_top (L := L) N.val.toRingHom (fun c => rfl)
      (fun y => Algebra.IsIntegral.isIntegral y) W.1 W.2.1
    let Vp : HPlace k₁ N := ⟨V, hVk, hVne⟩
    obtain ⟨t, ht⟩ := hB.2.1 Vp
    have ht0 : t ≠ 0 := isUnif_ne_zero₂ Vp ht
    obtain ⟨e, he⟩ := hDl Vp
    have hfv := hD Vp t ht
    let b : N := (f : N) / t ^ (D Vp)
    have hb0 : b ≠ 0 := div_ne_zero hfy (zpow_ne_zero _ ht0)
    have hbv : V.valuation b = 1 := by
      have hne : Vp.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
      show Vp.1.valuation ((f : N) / t ^ (D Vp)) = 1
      rw [map_div₀, map_zpow₀, hfv, div_self (zpow_ne_zero _ hne)]
    obtain ⟨c, hc⟩ := LimitDivisorLift.resid Vp (hB.2.2.2.2.2.1 Vp) b ((V.valuation_le_one_iff b).1 hbv.le)
    let tT : twT k₁ L A l (Set.range S) := N.val.toRingHom t
    let bT : twT k₁ L A l (Set.range S) := N.val.toRingHom b
    have htT0 : tT ≠ 0 := (map_ne_zero _).2 ht0
    have hbW : W.1.valuation bT = 1 := (comap_valuation_eq_one_iff_of_ne_zero N.val.toRingHom W.1 hb0).1 hbv
    have hcW : W.1.valuation (κ c - bT) < 1 := by
      have := (valuation_comap_lt_one_iff₁₀ N.val.toRingHom W.1 _).1 hc
      rw [map_sub] at this
      exact this
    let u : twT k₁ L A l (Set.range S) := y / tT ^ e
    have hul : u ^ l = bT := by
      show (y / tT ^ e) ^ l = N.val.toRingHom ((f : N) / t ^ (D Vp))
      rw [div_pow, hy, map_div₀, map_zpow₀, he, ← zpow_natCast (tT ^ e), ← zpow_mul, mul_comm e (l : ℤ)]
      rfl
    have hu1 : W.1.valuation u = 1 := valuation_eq_one_of_pow_eq_one₇ W.1 u hl.pos (by rw [hul]; exact hbW)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_sub, Valuation.map_neg, hbW] at hcW
      exact lt_irrefl _ hcW
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hl.pos
    have hc'0 : c' ≠ 0 := by rintro rfl; rw [zero_pow hl.pos.ne'] at hc'; exact hc0 hc'.symm
    have hκv : ∀ a : k₁, a ≠ 0 → W.1.valuation (κ a) = 1 := fun a ha =>
      (valuation_eq_one_iff_mem_and_inv_mem₂ W.1 ((map_ne_zero κ).2 ha)).2 ⟨W.2.2 a, by rw [← map_inv₀]; exact W.2.2 _⟩
    have hw : W.1.valuation ((u / κ c') ^ l - 1) < 1 := by
      have : (u / κ c') ^ l - 1 = (bT - κ c) / κ c := by
        rw [div_pow, hul, ← map_pow, hc', sub_div, div_self ((map_ne_zero κ).2 hc0)]
      rw [this, map_div₀, hκv c hc0, div_one, ← Valuation.map_neg, neg_sub]
      exact hcW
    obtain ⟨i, hi⟩ := exists_valuation_sub_primitiveRoot_pow_lt_one κ W.1 l hl.pos (z 1) hz1 (u / κ c') hw
    have hud : W.1.valuation (u - κ (c' * z 1 ^ i)) < 1 := by
      have : u - κ (c' * z 1 ^ i) = κ c' * (u / κ c' - κ (z 1 ^ i)) := by
        have hne := (map_ne_zero κ).2 hc'0
        rw [map_mul, mul_sub]
        congr 1
        field_simp
      rw [this, map_mul, hκv c' hc'0, one_mul]
      exact hi
    let g : (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) := ⟨x, hx⟩
    have hxt : x tT = tT := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx _ t.2
    have hxu : x u = κ (z 1 ^ (Multiplicative.toAdd (ch g)).val) * u := by
      show x (y / tT ^ e) = _ * (y / tT ^ e)
      rw [map_div₀, map_zpow₀, hxt, show x y = (g : towerGaloisGroup₂ k₁ L A l (Set.range S)) y from rfl, hact g,
        mul_div_assoc]
    have hε := eq_one_of_inertia_apply_unit_eq_mul κ W.1 (x : _ →+* _) (fun b => hxW b) (fun c => W.2.2 c)
      (fun c => x.commutes (algebraMap k₁ L c)) u _ _ hu1 hud hxu
    rw [show x y = (g : towerGaloisGroup₂ k₁ L A l (Set.range S)) y from rfl, hact g, hε, map_one, one_mul]
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hle : grdOneH0 (l := l) N ≤ Cy := by
    apply Subgroup.topologicalClosure_minimal _ _ hCyc
    rw [Subgroup.closure_le]
    rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨hx, W, hxW⟩)
    · let gh : (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) := ⟨h, hh⟩
      have h1 : ch (gh ^ l) = 1 := by
        rw [map_pow]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
        have : ((l : ℕ) : ZMod (l ^ 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ⟨1, by ring⟩
        rw [this, zero_mul]
      exact hact1 (gh ^ l) h1
    · let ga : (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) := ⟨a, ha⟩
      let gb : (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) := ⟨b, hb⟩
      have h1 : ch (ga * gb * ga⁻¹ * gb⁻¹) = 1 := by
        simp only [map_mul, map_inv]
        rw [mul_right_comm (ch ga), mul_inv_cancel, one_mul, mul_inv_cancel]
      exact hact1 (ga * gb * ga⁻¹ * gb⁻¹) h1
    · exact hstab x hx W hxW
  exact hle hσ

end G
end PadicSections
