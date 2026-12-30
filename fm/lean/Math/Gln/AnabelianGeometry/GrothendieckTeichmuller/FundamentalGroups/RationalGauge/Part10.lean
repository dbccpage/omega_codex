import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open Polynomial PadicSections.GrothendieckTeichmullerTheory.R

theorem isLinearOnLoops_of_isGaugeBetween (b : Base) {B : Fam} {γ : GaugeType ℚ} {E : Fam}
    (hlp : ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial I] (a : Option I ↪ ℚ) (α β : J → ℚ)
      (b : J ↪ ℚ), (∀ j, b j = α j * a none + β j) → GaugesKeepFormGraph B (γ _ a) (γ J b) a α β)
    (hgv : IsGaugeBetween q0 B E γ) : IsLinearOnLoops q0 q0 E := by
  intro I J _ _ _ S h hdeg l l' hl hl' x x' hxx' p hp p' hp' hE
  obtain ⟨u, hxu, hx'u⟩ := hxx'
  have hxx : x' = x := Subtype.ext (hx'u.trans hxu.symm)
  have hll : l' = l := by
    ext z
    obtain ⟨c1, hc1, e1⟩ := hl z
    obtain ⟨c2, hc2, e2⟩ := hl' z
    rw [e1, e2, Subtype.ext (hc2.trans hc1.symm)]
  rw [hxx] at hp'
  rw [hll]
  have hu : ∀ i, S i ≠ u := by
    intro i hi
    exact x.2 ⟨i, by show q0 (S i) = x.1; rw [hi, hxu]⟩
  obtain ⟨a, rfl, rfl⟩ : ∃ a : Option I ↪ ℚ, Function.Embedding.some.trans a = S ∧ a none = u := by
    refine ⟨⟨fun o => o.elim u S, ?_⟩, ?_, rfl⟩
    · rintro (_ | i) (_ | k) hik
      · rfl
      · exact absurd hik.symm (hu k)
      · exact absurd hik (hu i)
      · exact congrArg some (S.injective hik)
    · ext i; rfl
  have hev : ∀ (j : J) (w : ℂ), (h j).eval₂ q0 w = (((h j).coeff 1 : ℚ) : ℂ) * w + (((h j).coeff 0 : ℚ) : ℂ) := by
    intro j w
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (hdeg j)]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eq_ratCast]
  have hl2 : Rep l (fun z j => (((h j).coeff 1 : ℚ) : ℂ) * z.1 + (((h j).coeff 0 : ℚ) : ℂ)) := by
    intro z
    obtain ⟨c, hc, e⟩ := hl z
    exact ⟨c, hc.trans (funext fun j => hev j z.1), e⟩
  obtain ⟨c0, hc0, e0⟩ := hl2 x
  have hinjb : Function.Injective (fun j => (h j).coeff 1 * a none + (h j).coeff 0) := by
    intro j k hjk
    apply c0.2
    rw [hc0]
    simp only [hxu, eq_ratCast] at hjk ⊢
    exact_mod_cast hjk
  let bb : J ↪ ℚ := ⟨fun j => (h j).coeff 1 * a none + (h j).coeff 0, hinjb⟩
  have hlx : l x = pt q0 bb := by
    rw [e0]
    show mk _ = mk _
    congr 1
    apply Subtype.ext
    rw [hc0]
    funext j
    simp only [cf, bb, hxu, eq_ratCast, Function.comp_apply, Function.Embedding.coeFn_mk]
    push_cast
    ring
  have hinc : inc _ x = pt q0 a := by
    show mk _ = mk _
    congr 1
    apply Subtype.ext
    funext o
    cases o with
    | none => exact hxu
    | some i => rfl
  obtain ⟨r', hr', h1, h2⟩ := hlp I J a (fun j => (h j).coeff 1) (fun j => (h j).coeff 0) bb
    (fun j => rfl) l x hl2 hxu p (mem_Pi.2 hp)
  have hmi : profinitePathMap (inc _) p ∈ P (pt q0 a) (pt q0 a) := by rw [← hinc]; exact P.map _ hp
  have hml : profinitePathMap l p ∈ P (pt q0 bb) (pt q0 bb) := by rw [← hlx]; exact P.map _ hp
  rw [hgv _ a a _ hmi] at hE
  have hpr : p' = r' := (b.ex I _ x x).injOn hp' (mem_Pi.1 hr') (hE.symm.trans h1)
  rw [hgv _ bb bb _ hml, h2, hpr]

theorem rationalGaugeImplication_holds : rationalGaugeClauseEight := by
  intro b ge l2 ga pq m B sys hs
  obtain ⟨s, hs2⟩ := l2 m B sys hs
  obtain ⟨γ, hγ, hlp⟩ := ga m B s sys hs2
  obtain ⟨E, hpre, hgv⟩ := (ge m B sys ℚ q0 q0).1 γ hγ
  exact ⟨E, hpre, pq B ℚ q0 q0 E hpre (isLinearOnLoops_of_isGaugeBetween b hlp hgv)⟩

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
