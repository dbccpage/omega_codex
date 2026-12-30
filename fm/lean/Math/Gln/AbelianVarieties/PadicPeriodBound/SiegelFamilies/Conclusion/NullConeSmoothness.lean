import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.SymmetricMatrixCoordinates

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z
variable {g : ℕ}

def Nl (g : ℕ) : Set (CharacteristicVector₂ (g + g) → ℂ) := {x | ∃ Ω, Sieg Ω ∧ ∃ a : ℂ, x = a • nul Ω}

theorem exists_thetaNull_ne_zero (hK : Stk) {Ω : Mat ℂ g} (h : Sieg Ω) : ∃ b, nul Ω b ≠ 0 := by
  simpa [nul] using (hK.facts g).nz _ h 0

theorem tendsto_thetaNull {u : ℕ → Mat ℂ g} {u'} (h : ∀ k, Sieg (u k)) (h' : Sieg u') (t : Tendsto u atTop (𝓝 u')) (b) :
    Tendsto (fun k => nul (u k) b) atTop (𝓝 (nul u' b)) := by
  obtain ⟨Z, R, c, a, r⟩ := exists_lin g
  have := (analyticOnNhd_thetaNull₃ (sieg_open fun τ => (a τ).2) (fun _ h => h) b (R u') (by simpa [r _ h'.1] using h')).continuousAt.tendsto.comp (c.continuousAt.tendsto.comp t)
  simpa [Function.comp_def, r _ h'.1, r _ (h _).1] using this

theorem ends (hK : Stk) (hE : EndsRow) {x} (hx : x ∈ closure (Nl g)) : x ∈ Nl g ∨ ∃ β, ∀ δ : CharacteristicVector₂ (g + g), x (β + δ + δ) = 0 := by
  by_cases h0 : x = 0
  · exact .inr ⟨0, by simp [h0]⟩
  obtain ⟨y, hy, t⟩ := mem_closure_iff_seq_limit.1 hx
  choose Ω s a e using hy
  obtain ⟨_, -, H⟩ := hE g
  obtain ⟨φ, u, u', m, s', tu, hu⟩ | h := H Ω a x s h0 (by simpa only [← e] using t)
  · obtain ⟨b, hb⟩ := exists_thetaNull_ne_zero hK s'
    refine .inl ⟨u', s', x b / nul u' b, funext fun i => ?_⟩
    have tx := fun i => tendsto_pi_nhds.1 (t.comp m.tendsto_atTop) i
    have tn := tendsto_thetaNull (fun k => (hu k).1) s' tu
    have := tendsto_nhds_unique ((tx i).mul (tn b)) (((tx b).mul (tn i)).congr fun k => by
      obtain ⟨c, hc⟩ := (hu k).2
      simp only [Function.comp, e, hc, Pi.smul_apply, smul_eq_mul]
      ring)
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ hb]
  · exact .inr h.1

theorem isHomogeneous_and_eval_thetaNull_eq_zero {F} (h : F ∈ XC g) : (∃ e, F.IsHomogeneous e) ∧ ∀ Ω, Sieg Ω → MvPolynomial.eval (nul Ω) F = 0 := by
  obtain ⟨F, ⟨⟨e, he⟩, h⟩, rfl⟩ := h
  exact ⟨⟨e, he.map _⟩, fun Ω s => by rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, h Ω s]⟩

theorem mem_zeroSet_of_mem_nullCone {x} (h : x ∈ Nl g) (h0 : x ≠ 0) : x ∈ Zs (XC g) := by
  obtain ⟨Ω, s, a, rfl⟩ := h
  refine ⟨h0, fun F hF => ?_⟩
  obtain ⟨⟨e, he⟩, h⟩ := isHomogeneous_and_eval_thetaNull_eq_zero hF
  rw [D.eval_smul he, h Ω s, mul_zero]

theorem sheet (hK : Stk) (hP : SupRow) (hH : ShtRow) (hI : ImmRow) (hN : ThetaNullRelationsSpannedByAlgebraic) (hD : DepRow) (hE : EndsRow) (g : ℕ) :
    ¬Dm (XC g) (dm g) ∧ Zs (XC g) ⊆ closure (Nl g) ∧ (OpnRow → ∀ Ω, Sieg Ω → Smt (XC g) (dm g) (nul Ω)) := by
  obtain ⟨Z, R, c, a, r⟩ := exists_lin g
  have o := sieg_open fun τ => (a τ).2
  have an := analyticOnNhd_thetaNull₃ o fun _ h => h
  have an' : AnalyticOnNhd ℂ (fun τ => nul (Z τ)) {τ | Sieg (Z τ)} := AnalyticOnNhd.pi an
  have rm : ∀ Ω, Sieg Ω → Sieg (Z (R Ω)) := fun Ω s => by rwa [r _ s.1]
  choose δ hδ using (hP g _ sieg_I 0).1
  have eN : {x | ∃ m ∈ {τ | Sieg (Z τ)} ∩ {τ | Sieg (Z τ)}, ∃ a : ℂ, x = a • nul (Z m)} = Nl g :=
    Set.ext fun x => ⟨fun ⟨m, h, k⟩ => ⟨_, h.1, k⟩, fun ⟨Ω, s, k⟩ => ⟨R Ω, ⟨rm Ω s, rm Ω s⟩, by rwa [r _ s.1]⟩⟩
  set S : Set (MP (CharacteristicVector₂ (g + g)) ℂ) := {F | (∃ e, F.IsHomogeneous e) ∧ ∀ m ∈ {τ | Sieg (Z τ)}, MvPolynomial.eval (nul (Z m)) F = 0} with hS
  have s1 : XC g ⊆ S := fun F h => ⟨(isHomogeneous_and_eval_thetaNull_eq_zero h).1, fun m hm => (isHomogeneous_and_eval_thetaNull_eq_zero h).2 _ hm⟩
  have s2 : S ⊆ Submodule.span ℂ (XC g) := fun F ⟨⟨e, he⟩, h⟩ => hN g e F he fun Ω s => by simpa only [r _ s.1] using h _ (rm Ω s)
  have zs : Zs S = Zs (XC g) := by simpa using (zeroSet_union_eq_of_subset_span s1 s2 ∅).symm
  have H := hH _ (dm g) _ (fun τ => nul (Z τ)) (∑ _β : CharacteristicVector₂ (g + g), 1) (∏ β, MvPolynomial.X (β + δ β + δ β)) o (sieg_convex fun τ => (a τ).2) an'
    (fun m hm => ⟨fun h => (exists_thetaNull_ne_zero hK hm).elim fun b hb => hb (congrFun h b), fun v κ h => ?_⟩)
    (fun t => ?_) (MvPolynomial.IsHomogeneous.prod _ _ _ fun _ _ => MvPolynomial.isHomogeneous_X _ _) (fun h => ?_) ?_
  · dsimp only at H
    rw [eN, ← hS, zs] at H
    refine ⟨fun ⟨t, h1, h2⟩ => H.1 ⟨t, h1, zeroSet_union_eq_of_subset_span s1 s2 _ ▸ h2⟩, H.2.1, fun hO Ω s => ?_⟩
    have := H.2.2 (R Ω) (rm Ω s)
    rw [r _ s.1] at this
    refine (smoothPoint_iff_of_subset_span s1 s2 _ _).2 (this fun U hU => (hO g Ω s _ (c.continuousAt hU)).mono fun x hx h => ?_)
    obtain ⟨Ω', h1, h2, h3⟩ := hx h
    exact ⟨R Ω', ⟨h1, rm _ h2⟩, by rwa [r _ h2.1]⟩
  · have := hI g (Z m) (Z v) κ hm (a v).2 fun β => by
      have d1 : HasDerivAt (fun t : ℂ => m + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add m
      have d2 := (an' m hm).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp)
      rw [h] at d2
      simpa [Function.comp_def] using (hasDerivAt_pi.1 d2 β).deriv
    rw [← (a v).1, this, ← map_zero Z, (a 0).1]
  · obtain ⟨Q, h1, h2⟩ := hD g t
    refine ⟨MvPolynomial.map (algebraMap Qb ℂ) Q, fun h => h1 (MvPolynomial.map_injective _ (algebraMap Qb ℂ).injective (by rw [h, map_zero])), s1 ⟨_, h2, ?_⟩⟩
    exact MvPolynomial.map_rename _ _ _
  · have := h.2 _ (rm _ sieg_I)
    simp only [r _ sieg_I.1, map_prod, MvPolynomial.eval_X, Finset.prod_eq_zero_iff] at this
    obtain ⟨β, -, hb⟩ := this
    exact hδ β ((X0_zero _ _).trans hb)
  · dsimp only
    rw [eN]
    intro x hx
    obtain ⟨β, hb⟩ := (ends hK hE hx.1).resolve_left hx.2
    simp only [map_prod, MvPolynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ β) (hb _)

theorem irr (hK : Stk) (H : Zs (XC g) ⊆ closure (Nl g)) : Irr (XC g) := by
  obtain ⟨Z, R, c, a, r⟩ := exists_lin g
  have o := sieg_open fun τ => (a τ).2
  have nz : ∀ Ω : Mat ℂ g, Sieg Ω → nul Ω ≠ 0 := fun Ω s h => (exists_thetaNull_ne_zero hK s).elim fun b hb => hb (congrFun h b)
  refine ⟨⟨_, mem_zeroSet_of_mem_nullCone ⟨_, sieg_I, 1, (one_smul _ _).symm⟩ (nz _ sieg_I)⟩, fun f h H' => ?_⟩
  let T : Set (ℂ × (Fin (dm g) → ℂ)) := Set.univ ×ˢ {τ | Sieg (Z τ)}
  have oT : IsOpen T := isOpen_univ.prod o
  have cT : IsPreconnected T := (convex_univ.prod (sieg_convex fun τ => (a τ).2)).isPreconnected
  have an := analyticOnNhd_mvPolynomial_eval₂ (T := T) (y := fun w => w.1 • nul (Z w.2)) fun b =>
    analyticOnNhd_fst.mul ((analyticOnNhd_thetaNull₃ o (fun _ h => h) b).comp analyticOnNhd_snd fun _ h => h.2)
  have k := analyticOnNhd_eq_zero_of_mul_eq_zero oT cT analyticOnNhd_fst (an (f * h)) (fun w hw => by
    by_cases e : w.1 = 0
    · rw [e, zero_mul]
    · rw [H' _ (mem_zeroSet_of_mem_nullCone ⟨_, hw.2, _, rfl⟩ (smul_ne_zero e (nz _ hw.2))), mul_zero]) (z := (1, R (I • 1)))
    ⟨trivial, by simpa [r _ sieg_I.1] using sieg_I⟩ one_ne_zero
  have fin : ∀ f : MP _ ℂ, (∀ w ∈ T, MvPolynomial.eval (w.1 • nul (Z w.2)) f = 0) → Van (XC g) f := fun f hf x hx =>
    closure_minimal (t := {x | MvPolynomial.eval x f = 0}) (by
      rintro _ ⟨Ω, s, κ, rfl⟩
      simpa [r _ s.1] using hf (κ, R Ω) ⟨trivial, by simpa [r _ s.1] using s⟩) (isClosed_eq f.continuous_eval continuous_const) (H hx)
  by_cases e : ∀ w ∈ T, MvPolynomial.eval (w.1 • nul (Z w.2)) f = 0
  · exact .inl (fin f e)
  · push Not at e
    obtain ⟨w, hw, e⟩ := e
    exact .inr (fin h (analyticOnNhd_eq_zero_of_mul_eq_zero oT cT (an f) (an h) (fun w hw => by simpa using k w hw) hw e))
end Z
open Z
variable (hK : Stk) (hP : SupRow) (hH : ShtRow) (hI : ImmRow) (hN : ThetaNullRelationsSpannedByAlgebraic) (hD : DepRow) (hE : EndsRow)
include hK hP hH hI hN hD hE

theorem nullCone_smoothness_holds : ModStmt := by
  intro g x h1 h2
  have : x ∈ Zs (XC g) := ⟨fun h => by simp [h] at h2, by
    rintro _ ⟨F, ⟨⟨e, he⟩, h⟩, rfl⟩
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, h1 e F he h]⟩
  obtain ⟨Ω, s, a, h⟩ | ⟨β, h⟩ := ends hK hE ((sheet hK hP hH hI hN hD hE g).2.1 this)
  · exact ⟨Ω, a, s, h⟩
  · exact (h2 β).elim fun δ k => (k (h δ)).elim

theorem dimX_of : DimX := fun g => (sheet hK hP hH hI hN hD hE g).1

theorem smoRow_of (hO : OpnRow) : SmoRow := fun g Ω =>
  ⟨irr hK (sheet hK hP hH hI hN hD hE g).2.1, (sheet hK hP hH hI hN hD hE g).2.2 hO Ω⟩

end MumfordTateTateForms.LG.LevelRing
