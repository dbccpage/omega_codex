import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.Approximation
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.FiniteAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.CoefficientResidue
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.AvoidingPoint
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.ResidueInvariance
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem tcr_of_residueApproximation (hM0 : M0) (hM7 : M7) (hAX : ResidueApproximation₂) : TCr := by
  intro l _ Ω κ F _ _ _ _ b M F' _ _ M' q F'' _ _ M'' q₀ d e c ε i u' x' y' hSs ht' ht'' hek hinj hall hfix hLt
  have : IsAlgClosed Ω := b.ok.1.1
  have : IsAlgClosed κ := b.ok.1.2.1
  have : CharP κ l := ((hM0 l Ω F).2 κ b).1
  obtain ⟨x₁, hx₁⟩ := hAX l Ω κ F' b M' (fun i' => M'.red i' (x' i'))
  obtain ⟨y₁, hy₁⟩ := hAX l Ω κ F' b M' (fun i' => M'.red i' (y' i'))
  have hL1 : ∀ i', M'.LiftsAffineCoordinates (b.r c) i' (u' i') x₁ y₁ := fun i' =>
    ⟨(hx₁ i').1, (hy₁ i').1, by rw [(hx₁ i').2, (hy₁ i').2]; exact (hLt i').2.2⟩
  have htk : ∀ k, M''.t = e k M'.t := fun k => by
    rw [ht'', ht']; exact (congrArg (fun h : F →ₐ[Ω] F'' => h M.t) (hek k)).symm
  have hv0 : ∀ j k, ∃ Q, M''.LiftsAffineCoordinates (b.r c) j Q (e k x₁) (e k y₁) := fun j k =>
    exists_lt_map_on_part hM7 M' M'' (e k) (htk k) (b.r c) hL1 j
  choose v hv using hv0
  obtain ⟨cx0, cy0, hcs, hav⟩ := exists_nonsingular_legendrePointOrZero_ne hSs.1 M''.Fb (fun j => -(∑ k, v j k))
  have hSne : ∀ j, ∑ k, v j k + LegendrePointOrZero (algebraMap κ (M''.Fb j) (b.r c)) (algebraMap κ (M''.Fb j) cx0)
      (algebraMap κ (M''.Fb j) cy0) ≠ 0 := fun j h =>
    hav j (by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h)
  have hXY := fun j => exists_co_of_ne_zero (hSne j)
  choose Xc Yc hXY using hXY
  obtain ⟨ξ, hξ⟩ := hAX l Ω κ F'' b M'' Xc
  obtain ⟨η, hη⟩ := hAX l Ω κ F'' b M'' Yc
  let G := {g : F'' ≃ₐ[Ω] F'' // (g : F'' →ₐ[Ω] F'').comp q₀ = q₀}
  have : Finite G := finite_algEquiv_comp_eq M.ff.1 M''.ff.1 q₀
  let : Fintype G := Fintype.ofFinite G
  have : Nonempty G := ⟨⟨AlgEquiv.refl, AlgHom.ext fun _ => rfl⟩⟩
  have hinv := fun (g : G) j => red_apply_eq_of_comp_eq hM7 M'' q q₀ e hek hinj hall M.t ht'' (b.r c) x₁ y₁ v hv cx0 cy0 hcs
    Xc Yc hXY ξ η hξ hη (g.1 : F'' →ₐ[Ω] F'') g.2 j
  have hN0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨s, n', hn'l, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 l (Fact.out : l.Prime).ne_one
  have hn'0 : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; exact hN0 (by rw [hN, mul_zero]))
  have hg1 : ∀ (g : G) (x : F), g.1 (q₀ x) = q₀ x := fun g x => congrArg (fun f : F →ₐ[Ω] F'' => f x) g.2
  have hfixP : ∀ (z : F'') (h : F'' ≃ₐ[Ω] F''), (h : F'' →ₐ[Ω] F'').comp q₀ = q₀ →
      h ((∏ g : G, (Polynomial.X - Polynomial.C (g.1 z))).coeff (l ^ s * (n' - 1))) =
        (∏ g : G, (Polynomial.X - Polynomial.C (g.1 z))).coeff (l ^ s * (n' - 1)) := by
    intro z h hh
    have hh1 : ∀ x, h (q₀ x) = q₀ x := fun x => congrArg (fun f : F →ₐ[Ω] F'' => f x) hh
    let eh : G ≃ G :=
      { toFun := fun g => ⟨h * g.1, AlgHom.ext fun x => by
          change h (g.1 (q₀ x)) = q₀ x; rw [hg1 g x, hh1 x]⟩
        invFun := fun g => ⟨h⁻¹ * g.1, AlgHom.ext fun x => by
          change h.symm (g.1 (q₀ x)) = q₀ x; rw [hg1 g x, AlgEquiv.symm_apply_eq, hh1 x]⟩
        left_inv := fun g => Subtype.ext (inv_mul_cancel_left h g.1)
        right_inv := fun g => Subtype.ext (mul_inv_cancel_left h g.1) }
    have hm : (∏ g : G, (Polynomial.X - Polynomial.C (g.1 z))).map (h : F'' →+* F'') =
        ∏ g : G, (Polynomial.X - Polynomial.C (g.1 z)) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Fintype.prod_equiv eh _ _ (fun g => rfl)
    calc h ((∏ g : G, (Polynomial.X - Polynomial.C (g.1 z))).coeff (l ^ s * (n' - 1)))
        = ((∏ g : G, (Polynomial.X - Polynomial.C (g.1 z))).map (h : F'' →+* F'')).coeff (l ^ s * (n' - 1)) :=
          by rw [Polynomial.coeff_map]; rfl
      _ = _ := by rw [hm]
  obtain ⟨cw, hcw⟩ := b.ok.2.1 (-(n' : κ))⁻¹
  have key : ∀ (z : F'') (Z : ∀ j, M''.Fb j), (∀ (g : G) j, g.1 z ∈ M''.V j ∧ M''.red j (g.1 z) = Z j) →
      ∃ w : F, ∀ j, q₀ w ∈ M''.V j ∧ M''.red j (q₀ w) = Z j ^ l ^ (4 * s) := by
    intro z Z hz
    obtain ⟨w₀, hw₀⟩ := hfix _ (fun h hh => hfixP z h hh)
    refine ⟨(w₀ * algebraMap Ω F cw) ^ l ^ (3 * s), fun j => ?_⟩
    have : CharP (M''.Fb j) l := charP_of_injective_algebraMap (algebraMap κ (M''.Fb j)).injective l
    obtain ⟨hm, hr⟩ := coeff_prod_X_sub_C_mem_and_residue_eq l (M''.V j) (M''.R j) (fun g : G => g.1 z) (Z j)
      (fun g => ⟨(hz g j).1, by rw [← red_eq_R_of_mem₂]; exact (hz g j).2⟩) s n' hN hn'0
    have hq : q₀ ((w₀ * algebraMap Ω F cw) ^ l ^ (3 * s)) =
        ((∏ g : G, (Polynomial.X - Polynomial.C (g.1 z))).coeff (l ^ s * (n' - 1)) * algebraMap Ω F'' cw) ^ l ^ (3 * s) := by
      rw [map_pow, map_mul, hw₀, AlgHom.commutes]
    rw [hq]
    obtain ⟨hA, hA'⟩ := algebraMap_mem_and_red_algebraMap M'' j cw
    obtain ⟨hB, hB'⟩ := mul_mem_and_red_mul₂ M'' hm hA
    obtain ⟨hC, hC'⟩ := pow_mem_and_red_pow₂ M'' hB (l ^ (3 * s))
    refine ⟨hC, ?_⟩
    rw [hC', hB', hA', hcw, red_eq_R_of_mem₂ M'' hm, hr]
    have hn : (n' : M''.Fb j) ≠ 0 := fun h => hn'l ((CharP.cast_eq_zero_iff (M''.Fb j) l n').1 h)
    rw [map_inv₀, map_neg, map_natCast]
    rw [show -((n' : M''.Fb j) * Z j ^ l ^ s) * (-(n' : M''.Fb j))⁻¹ = Z j ^ l ^ s by field_simp]
    rw [← pow_mul]
    congr 1
    ring
  obtain ⟨x, hx⟩ := key ξ Xc (fun g j => ⟨(hinv g j).1, (hinv g j).2.1⟩)
  obtain ⟨y, hy⟩ := key η Yc (fun g j => ⟨(hinv g j).2.2.1, (hinv g j).2.2.2⟩)
  obtain ⟨cx, hcx⟩ := b.ok.2.1 (cx0 ^ l ^ (4 * s))
  obtain ⟨cy, hcy⟩ := b.ok.2.1 (cy0 ^ l ^ (4 * s))
  have hmain : ∀ j, M''.LiftsAffineCoordinates (b.r c) j ((l ^ (2 * s) : ℕ) • (∑ k, v j k) + (l ^ (2 * s) : ℕ) • LegendrePointOrZero
      (algebraMap κ (M''.Fb j) (b.r c)) (algebraMap κ (M''.Fb j) cx0) (algebraMap κ (M''.Fb j) cy0)) (q₀ x) (q₀ y) := by
    intro j
    refine ⟨(hx j).1, (hy j).1, ?_⟩
    rw [(hx j).2, (hy j).2, ← smul_add]
    exact co_pow_smul_frobenius_pow hSs s (hXY j)
  obtain ⟨j₀, hj₀⟩ := exists_comap_eq_V M M'' q₀ ht'' i
  obtain ⟨u, hu⟩ := exists_lt_of_lt_map hM7 M M'' q₀ i j₀ hj₀ (b.r c) (hmain j₀)
  refine ⟨x₁, y₁, x, y, 2 * s, u, cx, cy, hu, hL1, fun j => ⟨v j, _, hv j, ?_, hmain j⟩⟩
  obtain ⟨hA, hA'⟩ := algebraMap_mem_and_red_algebraMap M'' j cx
  obtain ⟨hB, hB'⟩ := algebraMap_mem_and_red_algebraMap M'' j cy
  refine ⟨hA, hB, ?_⟩
  rw [hA', hB', hcx, hcy, map_pow, map_pow]
  exact co_pow_smul_frobenius_pow hSs s (co_legendrePointOrZero_algebraMap hcs)
end PadicSections.G.LocalCurveModels
