import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFive.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part09

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Ac PicardTorsionBasis)
open scoped Classical
set_option maxHeartbeats 800000 in
theorem q8_of (up : PullbacksCommuteWithFrobenius) (sk : LargerChartWithMaps) (ut : LiftsAndTerms) (sp : LatticesFilledClaim) (r2 : R2) (r3 : R3) (en : ObstructionVanishes) : Q8 := by
  intro l _ Ω κ F _ _ _ _ b a ε _ τ T l2 ss _ k Λ M c V _ _ _ m n ι g ψ hd hg ⟨j, hj⟩ rk hψ
  have ac := c.X.pl.1.1
  replace sk := sk l Ω κ F b a ε k τ T l2 ss ac
  replace ut := ut l Ω κ F b a ε k τ T l2 ss ac
  obtain ⟨t1, h1, f1, g1, d1, o1, n1, p1, v1, s1, m1⟩ := sk M ∅ Set.finite_empty (fun σ o => (c.X.pl.1.2 σ o).1) (isGoodChart_of_curveAtLevel c)
  obtain ⟨X1, k1, x1, u1⟩ := ut {M with t := t1, ff := h1} n1 v1 _ Set.finite_empty m1
  obtain ⟨t2, h2, f2, g2, d2, o2, n2, p2, v2, s2, m2⟩ := sk {M with t := t1, ff := h1} X1 x1 f1 g1
  obtain ⟨X2, k2, x2, u2⟩ := ut {M with t := t2, ff := h2} n2 v2 _ x1 m2
  obtain ⟨t3, h3, -, g3, -, -, n3, p3, v3, s3, m3⟩ := sk {M with t := t2, ff := h2} X2 x2 f2 g2
  obtain ⟨_, k3, -, u3⟩ := ut {M with t := t3, ff := h3} n3 v3 _ x2 m3
  obtain ⟨lv, ex⟩ := q1_holds l Ω κ F b a ε k τ T l2 ss ac
  obtain ⟨k4, e1⟩ := ex _ g1
  obtain ⟨k5, e2⟩ := ex {M with t := t2, ff := h2} g2
  obtain ⟨k6, e3⟩ := ex {M with t := t3, ff := h3} g3
  obtain ⟨ks, -, hs⟩ := exists_common_extension_field k ![k1, k2, k3, k4, k5, k6]
  obtain ⟨K, nl, le, ⟨L⟩⟩ := lv k ks
  obtain ⟨c1⟩ := e1 K ((hs 3).trans le) L
  obtain ⟨c2⟩ := e2 K ((hs 4).trans le) L
  obtain ⟨c3⟩ := e3 K ((hs 5).trans le) L
  obtain ⟨Φ1, i1, y1, -⟩ := u1 K L _ _ c1.X ((hs 0).trans le)
  obtain ⟨Φ2, i2, y2, z2⟩ := u2 K L _ _ c2.X ((hs 1).trans le)
  obtain ⟨Φ3, i3, -, z3⟩ := u3 K L _ _ c3.X ((hs 2).trans le)
  have q1 := sp l Ω κ b a ε K L F _ τ _ _ c1.X _ Φ1 p1 v1 c1.ok.2.2.1 c1.ok.2.2.2 s1 i1
  have q2 := sp l Ω κ b a ε K L F _ τ _ _ c2.X _ Φ2 p2 v2 c2.ok.2.2.1 c2.ok.2.2.2 s2 i2
  have q3 := sp l Ω κ b a ε K L F _ τ _ _ c3.X _ Φ3 p3 v3 c3.ok.2.2.1 c3.ok.2.2.2 s3 i3
  have z : ∀ {n : ℕ}, (Fin n → False) → n = 0 := fun {n} h => by_contra fun o => h ⟨0, Nat.pos_of_ne_zero o⟩
  have w1 : n2 = 0 ↔ n1 = 0 := ⟨by rintro rfl; exact z fun s => not_nonconstant_of_pushPullFamily_empty c2 Φ2 q2 (v1 s) _ (s1.1 s).1, by rintro rfl; exact z fun s => not_nonconstant_of_pushPullFamily_empty c1 Φ1 q1 (v2 s) _ (s2.1 s).1⟩
  have w2 : n3 = 0 ↔ n2 = 0 := ⟨by rintro rfl; exact z fun s => not_nonconstant_of_pushPullFamily_empty c3 Φ3 q3 (v2 s) _ (s2.1 s).1, by rintro rfl; exact z fun s => not_nonconstant_of_pushPullFamily_empty c2 Φ2 q2 (v3 s) _ (s3.1 s).1⟩
  have rl := r2 l Ω κ b a ε K L F _ τ _ _ c3.X _ _ _ c2.X _ _ Φ3 Φ2 q3 q2 w2 (z3 _ _ _ Φ2 y2)
  have lk := z2 _ _ _ Φ1 y1
  replace en := en l Ω κ b a ε K L F _ τ _ _ c2.X _ _ _ c1.X _ _ Φ2 Φ1 q2 q1 w1 lk rl (r3 l Ω κ b a ε K L F _ τ _ _ c2.X _ _ _ c1.X _ _ Φ2 Φ1 q2 q1 w1 lk rl) V m n
  obtain ⟨l1, η', a1, b1⟩ := red_notMem_change_parameter c c1 d1 o1
  replace b1 := exists_mem_lattice_restriction c c1 l1 η' b1
  obtain ⟨l2, η, a2, b3⟩ := red_notMem_change_parameter c c2 (fun w o => d2 w (d1 w o)) fun w Q => (o2 w Q).trans (o1 w Q)
  have b2 := exists_multiple_mem_lattice_extension c c2 l2 η b3
  replace b3 := exists_mem_lattice_restriction c c2 l2 η b3
  obtain rfl : η = η' := LinearEquiv.ext fun z => eq_of_tc_gamma_at_eq hG1 hN1 L.E fun n => (a2 z n).trans (a1 z n).symm
  clear rl lk w1 w2 z q3 z3 i3 Φ3 c3 z2 y2 i2 y1 i1 e1 e2 e3 u1 u2 u3 sk ut ex lv r2 r3 sp a1 a2
  have gk : ∀ σ, IsIsometryFixingField K σ → IsIsometryFixingField k σ := fun σ o => ⟨o.1, fun c h => o.2 c (nl.1 h)⟩
  obtain ⟨j', li⟩ := exists_linearIndependent_sum_comp ι (c2.ι ∘ₗ Submodule.inclusion l2) η b2 hj
  have eq : ∀ σ, IsIsometryFixingField K σ → ∀ i, ((c2.ι ∘ₗ Submodule.inclusion l2) ∘ₗ ι i) ∘ₗ g σ = c2.S.V.g σ ∘ₗ (c2.ι ∘ₗ Submodule.inclusion l2) ∘ₗ ι i := fun σ o i => LinearMap.ext fun v =>
    (galois_apply_inclusion_eq L.E L.Y c2.X T _ (compatible_comp_inclusion c2.X T l2 c2.ι c2.ok.2.1) c2.ok.2.2.1 o _ _ (((hg σ (gk σ o)).2 v).2 i)).symm
  obtain ⟨_, u, u', _, bl⟩ := c2.ok.2.2.2
  obtain ⟨_, _, _, _, _, -, -, -, w⟩ := hU4 l L.f _ K L.ρ L.R Ω κ F L.B L.P b a ε L.E L.Y _ τ _ c2.X _ u u' _ bl
  have eG := fun q σ o => g_eq (eq σ o) (fun j m => (w j m).2.2.1 σ o) (j' q)
  clear w bl
  obtain ⟨_, u, u', N, bl⟩ := c1.ok.2.2.2
  obtain ⟨_, _, _, J, J', w1, w2, -, w⟩ := hU4 l L.f _ K L.ρ L.R Ω κ F L.B L.P b a ε L.E L.Y _ τ _ c1.X _ u u' N bl
  obtain ⟨D, D0, x, ex⟩ := g_ex ι (c2.ι ∘ₗ Submodule.inclusion l2) η b2 ψ (c1.ι ∘ₗ Submodule.inclusion l1) Φ1.J' J J' ((bl (c1.X.w 0).1).1).1.ne'
    (fun v => w2 _ (frobenius_relation_on_image q2_holds q4_holds c1 nl g n hd (Submodule.inclusion l1 ∘ₗ ψ) (fun σ o => ⟨(hg σ (gk σ o)).1, fun v => ((hg σ (gk σ o)).2 v).1⟩) _ li eG v))
    (fun s => b1 (J s) (AddSubgroup.subset_closure ⟨_, _, (w1 s).2.2.1⟩)) (fun s => q1.2.2.2.2.1 (J' s) ⟨(up l Ω κ b a ε K L F _ τ _ _ c1.X).1 _ _ _ _ (w1 s).1 (w1 s).2.1, fun j m => (w j m).2.2.2 s⟩) hψ
  have i1 := compatible_comp_inclusion c1.X T l1 c1.ι c1.ok.2.1
  obtain ⟨φ, A, A0, cr, hφ⟩ := en (fun i => (c2.ι ∘ₗ Submodule.inclusion l2) ∘ₗ ι i) g x hd (fun σ o => ⟨(hg σ (gk σ o)).1, eq σ o⟩)
    (fun i v => ⟨exists_pow_smul_level_zero_eq_zero c2 (Submodule.inclusion l2 (ι i v)), frobenius_relation_on_image q2_holds q4_holds c2 nl g n hd (Submodule.inclusion l2 ∘ₗ ι i) (fun σ o => ⟨(hg σ (gk σ o)).1, fun v => ((hg σ (gk σ o)).2 v).2 i⟩) _ li eG v⟩) ⟨j', li⟩
    (g_rk ι _ η b3 rk) fun v => (congrArg (lg0 c1.S) (ex v)).trans (q6_L c1.X T _ i1 _)
  refine ⟨φ, A * D, mul_ne_zero A0 D0, cr, fun v => ?_⟩
  obtain ⟨s, hs⟩ := (Filter.eventually_all.2 fun i => eventually_pow_smul_eq_zero (T := T) (ι i v).1).exists
  have l0 : (l : ℚ_[l]) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have e0 := hφ ((l : ℚ_[l]) ^ s • v) (fun i n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (ι i ((l : ℚ_[l]) ^ s • v)).1))
    fun i => ⟨compatible_comp_inclusion c2.X T l2 c2.ι c2.ok.2.1 _, by simpa only [pow_zero, inv_one, one_smul, map_smul, Submodule.coe_smul] using hs i⟩
  replace e0 := (congrArg (c1.X.PicardSequenceMapsTo _) ((congrArg (A • ·) (ex _)).trans ((map_zsmul _ A _).symm.trans (congrArg _ (smul_smul A D _))))).mp e0
  obtain ⟨_, e1⟩ := e0 s
  obtain ⟨_, e2⟩ := i1 ((A * D) • ψ ((l : ℚ_[l]) ^ s • v)) s
  have := congrArg Subtype.val (c1.X.cls.1 (e1.symm.trans e2))
  refine Eq.trans ?_ (this.trans (congrArg T.b ?_))
  · simp only [Finset.sum_apply, comp_apply, map_smul, Submodule.coe_smul, inv_smul_smul₀ l0]
  · show _ • (A * D) • (ψ _).1 = _
    rw [map_smul, Submodule.coe_smul, smul_comm, inv_smul_smul₀ l0]
end ProPGrothendieck.ProPGrothendieckLemmas
