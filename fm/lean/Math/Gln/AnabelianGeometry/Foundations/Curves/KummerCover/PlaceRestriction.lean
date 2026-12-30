import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.FieldTheory.Transcendence.Exchange
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LtL_Kcd_B
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LtL_Kcd_A

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem unit_val {K : Type} [Field K] (V : ValuationSubring K) {x : V} (hx : IsUnit x) : (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ V := by
  obtain ⟨u, rfl⟩ := hx
  have h : ((u⁻¹ : Vˣ) : V).1 * ((u : V) : K) = 1 := congrArg Subtype.val u.inv_mul
  have hne : ((u : V) : K) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  refine ⟨hne, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left h]; exact ((u⁻¹ : Vˣ) : V).2

theorem gs (M : GaussModel b F) (i : Fin M.n) : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩

theorem red_of (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ M.V i) : M.red i a = M.R i ⟨a, ha⟩ := dif_pos ha

theorem red_mul (M : GaussModel b F) (i : Fin M.n) {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a * c) = M.red i a * M.red i c := by
  rw [red_of M i ha, red_of M i hc, red_of M i (mul_mem ha hc), ← map_mul]; rfl

theorem red_one (M : GaussModel b F) (i : Fin M.n) : M.red i 1 = 1 := by
  rw [red_of M i (one_mem _), ← map_one (M.R i)]; rfl

theorem const_mem (M : GaussModel b F) (i : Fin M.n) (c : b.O) : algebraMap Ω F c.1 ∈ M.V i := ((gs M i).1 c.1).2 c.2

theorem red_const (M : GaussModel b F) (i : Fin M.n) (c : b.O) : M.red i (algebraMap Ω F c.1) = algebraMap κ (M.Fb i) (b.r c) := by
  rw [red_of M i (const_mem M i c)]; exact (M.rd i).2.2.2 c _

theorem red_zero_of_lt (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (h : (M.V i).valuation a < 1) : M.red i a = 0 := by
  rw [red_of M i ha]
  have := (M.rd i).2.1
  by_contra hne
  have hu : IsUnit (M.R i ⟨a, ha⟩) := isUnit_iff_ne_zero.2 hne
  have hu' : IsUnit (⟨a, ha⟩ : M.V i) := IsLocalHom.map_nonunit _ hu
  obtain ⟨ha0, hinv⟩ := unit_val _ hu'
  exact (lt_iff _ ha0).1 h hinv

theorem red_near (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (c : b.O)
    (h : (M.V i).valuation (a - algebraMap Ω F c.1) < 1) : M.red i a = algebraMap κ (M.Fb i) (b.r c) := by
  have hc := const_mem M i c
  have hd : a - algebraMap Ω F c.1 ∈ M.V i := sub_mem ha hc
  have e0 := red_zero_of_lt M i hd h
  rw [red_of M i hd] at e0
  rw [red_of M i ha, ← red_const M i c, red_of M i hc]
  have : (⟨a, ha⟩ : M.V i) = ⟨a - algebraMap Ω F c.1, hd⟩ + ⟨algebraMap Ω F c.1, hc⟩ := Subtype.ext (by simp)
  rw [this, map_add, e0, zero_add]

theorem rz (b : ConstantFieldWithResidueMap l Ω κ) (d : b.O) (hd : ¬ IsUnit d) : b.r d = 0 := by
  have hmax : (RingHom.ker b.r).IsMaximal := RingHom.ker_isMaximal_of_surjective b.r b.ok.2.1
  have e := IsLocalRing.eq_maximalIdeal hmax
  have : d ∈ RingHom.ker b.r := by rw [e]; exact (IsLocalRing.mem_maximalIdeal d).2 hd
  exact this

theorem nonunit_of_lt {F' : Type} [Field F'] [Algebra Ω F'] (t : F') (V : ValuationSubring F') (hV : LiesOverGaussPoint₂ b t V) (d : b.O)
    (h : V.valuation (algebraMap Ω F' d.1) < 1) : ¬ IsUnit d := by
  intro hu
  obtain ⟨hd0, hinv⟩ := unit_val b.O hu
  apply (lt_iff V ((map_ne_zero _).2 hd0)).1 h
  rw [← map_inv₀]
  exact (hV.1 _).2 hinv

theorem tr_red (M : GaussModel b F) (i : Fin M.n) : Transcendental κ (M.red i M.t) := by
  intro halg
  obtain ⟨e, he⟩ := (M.rd i).1.2.2 _ halg
  obtain ⟨c, rfl⟩ := b.ok.2.1 e
  have hG := gs M i
  have h1 := hG.2 c.1 c.2
  have hne : M.t - algebraMap Ω F c.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
  obtain ⟨hm, hinv⟩ := (one_iff _ hne).1 h1
  have hc := const_mem M i c
  have ht : M.t ∈ M.V i := by have := add_mem hm hc; simpa using this
  have e1 : M.red i (M.t - algebraMap Ω F c.1) = 0 := by
    rw [red_of M i hm]
    have : (⟨M.t - algebraMap Ω F c.1, hm⟩ : M.V i) = ⟨M.t, ht⟩ - ⟨algebraMap Ω F c.1, hc⟩ := Subtype.ext (by simp)
    rw [this, map_sub, ← red_of M i ht, ← red_of M i hc, red_const, ← he, sub_self]
  have e2 := red_mul M i hm hinv
  rw [mul_inv_cancel₀ hne, red_one, e1, zero_mul] at e2
  exact one_ne_zero e2
end

theorem place_down {κ Fi Fj : Type} [Field κ] [Field Fi] [Field Fj] [Algebra κ Fi] [Algebra κ Fj] (hj : IsFunField κ Fj)
    (q' : Fi →ₐ[κ] Fj) (z : Fi) (hz : Transcendental κ (q' z)) (W : ValuationSubring Fj) (hW : W ≠ ⊤) :
    W.comap q'.toRingHom ≠ ⊤ := by
  intro htop
  apply hW
  obtain ⟨x, -, halg⟩ := hj.2.1
  have h1 : Algebra.IsAlgebraic κ⟮q' z⟯ Fj := PadicSections.G.MvA3.isAlgebraic_adjoin_of_transcendental₂ x (q' z) halg hz
  have hin : ∀ c : κ⟮q' z⟯, (c : Fj) ∈ W := by
    intro c
    have hle : κ⟮q' z⟯ ≤ q'.fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]; exact ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := hle c.2
    rw [← hy]
    have : y ∈ W.comap q'.toRingHom := by rw [htop]; trivial
    exact this
  refine top_unique fun a _ => ?_
  have hai : IsIntegral κ⟮q' z⟯ a := (h1.isAlgebraic a).isIntegral
  let φ : κ⟮q' z⟯ →+* W := (algebraMap κ⟮q' z⟯ Fj).codRestrict W hin
  have hW' : IsIntegral W a := IsIntegral.map_of_comp_eq φ (RingHom.id Fj) (by ext c; rfl) hai
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := Fj)).1 hW'
  rw [← hy]; exact y.2

theorem map_mem_integralOverChart {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    (b : ConstantFieldWithResidueMap l Ω κ) (q : F →ₐ[Ω] F') {u a : F} (ha : a ∈ IntegralOverChart b u) : q a ∈ IntegralOverChart b (q u) := by
  have hSS : ∀ x ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))),
      q x ∈ Subring.closure (insert (q u) (algebraMap Ω F' '' (b.O : Set Ω))) := by
    intro x hx
    have : Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) ≤
        (Subring.closure (insert (q u) (algebraMap Ω F' '' (b.O : Set Ω)))).comap q.toRingHom := by
      rw [Subring.closure_le]
      rintro y (rfl | ⟨c, hc, rfl⟩)
      · exact Subring.subset_closure (Set.mem_insert _ _)
      · change q (algebraMap Ω F c) ∈ Subring.closure (insert (q u) (algebraMap Ω F' '' (b.O : Set Ω)))
        rw [q.commutes]; exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩)
    exact this hx
  exact IsIntegral.map_of_comp_eq (q.toRingHom.restrict _ _ hSS) q.toRingHom (by ext x; rfl) ha

end PadicSections.G.LtL_Kcd_B
