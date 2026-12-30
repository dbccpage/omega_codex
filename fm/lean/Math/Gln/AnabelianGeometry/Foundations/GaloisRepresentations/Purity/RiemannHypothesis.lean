import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part01
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands LocalFactorRoots FormalCombinationPowerSums FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
theorem riemann_hypothesis_of_weight_bounds : LC → K0 → W2 → CompleteLFunctionSymmetry → RiemannHypothesisForCuspFormPairs := by
  intro lc k0 w2 ws ka K _ _ _ _ l _ sq r hK hl hq r' S A A' io hS cu cu'
  obtain ⟨σ, ok, rt⟩ := (lc ka K l sq r hK hl hq).1 _ A (S.finite_toSet.image _) cu
  obtain ⟨τ, ok', rt'⟩ := (lc ka K l sq r' hK hl hq).1 _ A' (S.finite_toSet.image _) cu'
  obtain ⟨π, hπ⟩ := (k0 ka K l sq r hK hl hq σ).2.1 r' τ
  obtain ⟨_, -, u⟩ := ((lc ka K l sq r hK hl hq).2.2.2.2 _ ok).2.1
  obtain ⟨_, -, u'⟩ := ((lc ka K l sq r' hK hl hq).2.2.2.2 _ ok').2.1
  replace rt := fun V (hV : V ∉ S) => rt V (mt mS.1 hV)
  replace rt' := fun V (hV : V ∉ S) => rt' V (mt mS.1 hV)
  have hP : IsPureOffSet π S (A.mul A') io := ⟨hS, fun V hV => ⟨⟨fun s hs g hg => Units.ext (by rw [hπ, (rt V hV).1 s hs g hg, (rt' V hV).1 s hs g hg]; simp), fun s hs g hg => by
    rw [Sat.mul, ← (rt V hV).2 s hs g hg, ← (rt' V hV).2 s hs g hg]
    refine roots_of _ _ (fun h => ?_) fun n _ => ?_
    · obtain ⟨a, ha, h⟩ := Multiset.mem_bind.1 h
      obtain ⟨b, hb, h⟩ := Multiset.mem_map.1 h
      rcases mul_eq_zero.1 h with rfl | rfl
      exacts [nz _ ha, nz _ hb]
    · rw [← map_pow, hπ]
      refine (finProdFinEquiv.symm.sum_comp fun a => Matrix.kroneckerMap (· * ·) (σ.ρ _).val (τ.ρ _).val a a).trans ((Matrix.trace_kronecker _ _).trans ?_)
      simp only [map_pow, Units.val_pow_eq_pow_val, tr_pow, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow,
        Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]⟩, fun x hx => by
    obtain ⟨a, ha, h⟩ := Multiset.mem_bind.1 hx
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 h
    rw [map_mul, norm_mul, ((u V _ (rt V hV)).2 a ha).1, ((u' V _ (rt' V hV)).2 b hb).1, one_mul]⟩⟩
  obtain ⟨⟨B, B', h1, h2, h3⟩, Y, hY, -, G, G', g1, g2, -⟩ := w2 ka K l sq _ hK hl hq π S _ io hP
  obtain ⟨E, E', D, e1, e2, e3, -⟩ := ct_add_ct_card_div_star_eq ws hK hl hq hP hY
  refine ⟨B, B', h1, fun b hb => by_contra fun n => ?_, h3⟩
  have q1 := one_lt_card_constants (ka := ka)
  have z0 := (map_ne_zero io).2 fun e : b = 0 => h1.1 (e ▸ hb)
  have p1 := pair io (fun n hn => (h1.2 n hn).symm.trans (e1.2 n hn)) z0
  have p2 := pair io (fun n hn => (g1.2 n hn).symm.trans (e2.2 n hn)) z0
  rw [ct0 io (M := B') fun x hx e => by have := h2 b hb; rw [← e, h3 x hx] at this; nlinarith, ct_apply_eq_count io B] at p1
  rw [imageCount_add, ct0 io (M := D) fun x hx e => n (.inr (e ▸ (e3 x hx).2)), ct0 io (M := G) fun x hx e => n (.inl (e ▸ g2 x hx))] at p2
  have := Multiset.count_pos.2 hb
  omega
end PadicSections.G.PurityGeneralLinear
