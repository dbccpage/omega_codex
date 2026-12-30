import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part02
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
theorem t3 (l : BaseFacts) (ev : EVf) (rad : DiscComplementGroup) (arc2 : ArcsWithBaseTurns) : T3 := by
  intro K _ ι d f hd hm hi hn spl D y a typ x hF
  obtain ⟨Ka, hKa0, hKa⟩ := ev K ι d f hd hm hi hn spl D x
  set c0 : ℂ := ι x with hc0
  set R : ℂ[X] := (rr d x.1).map ι with hR
  have Rv : ∀ t, R.eval t = t ^ d - (t - c0) ^ d := fun t => by simp [hR, rr, hc0]
  have dg : ∀ g : D.Gr, (g.1.map ι).natDegree ≤ d := fun g => natDegree_map_le.trans (D.deg.1 _ g.2)
  have dR : R.natDegree ≤ d := dg ⟨_, hF.1⟩
  have mi : Function.Injective fun g : D.Gr => g.1.map ι := fun g g' h =>
    Subtype.ext (map_injective ι ι.injective h)
  let J := {g : D.Gr // (X - C c0) ^ d ∣ g.1.map ι - R}
  choose κ hκ using fun g : J => dv g.2 ((natDegree_sub_le_of_le (dg g.1) dR).trans (max_self d).le)
  have pn : (X - C c0) ^ d ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c0)
  have κi : Function.Injective κ := fun g g' h => Subtype.ext (mi (sub_left_injective
    ((hκ g).trans (h ▸ (hκ g').symm))))
  have κv : ∀ (g : J) t, g.1.1.eval₂ ι t = R.eval t + κ g * (t - c0) ^ d := fun g t => by
    have := congrArg (eval t) (hκ g)
    simp only [eval_sub, eval_map, eval_mul, eval_C, eval_pow, eval_X] at this
    linear_combination this
  have e1 : (X ^ d : K[X]).map ι - R = (X - C c0) ^ d := by simp [hR, rr, hc0]
  let j0 : J := ⟨⟨_, hF.1⟩, by simp [hR]⟩
  let j1 : J := ⟨⟨_, D.mem.2.2.1⟩, e1 ▸ dvd_rfl⟩
  have κ1 : κ j1 = 1 := by
    have := (e1.symm.trans (hκ j1))
    exact C_injective (by simpa using (mul_right_cancel₀ pn ((one_mul _).trans this)).symm)
  have κ0 : κ j0 = 0 := by simpa [j0, hR, pn] using (hκ j0).symm
  have : Nontrivial J := ⟨j0, j1, fun h => by rw [h, κ1] at κ0; exact one_ne_zero κ0⟩
  let S : Set ℂ := Ka ∪ Set.range κ
  have hS : S.Finite := Ka.finite_toSet.union (Set.finite_range κ)
  have : Finite S := hS
  have S0 : 0 ∈ S := Or.inr ⟨j0, κ0⟩
  have S1 : 1 ∈ S := Or.inr ⟨j1, κ1⟩
  let cS : PlaneConfiguration S := ⟨Subtype.val, Subtype.val_injective⟩
  let j : J ↪ S := ⟨fun g => ⟨κ g, Or.inr ⟨g, rfl⟩⟩, fun _ _ h => κi (congrArg Subtype.val h)⟩
  obtain ⟨Rb, hRb, hθ⟩ := gaps S hS
  obtain ⟨-, -, hρ⟩ := gaps (ι '' D.S) (D.S.finite_toSet.image _)
  have lw : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ g : {g : D.Gr // g ≠ j1.1}, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      θ * ‖w‖ ^ d < ‖(g.1.1.map ι - j1.1.1.map ι).eval (c0 + w)‖ := eventually_all.2 fun g =>
    low _ (sub_ne_zero.2 (mi.ne g.2)) c0 d ((natDegree_sub_le_of_le (dg _) (dg _)).trans (max_self d).le)
  filter_upwards [hθ, lw] with θ ⟨θ0, θ1, θ3⟩ lw
  let W := {z : PuncturedLine cS // ‖z.1‖ ≤ Rb ∧ ∀ i, θ ≤ ‖z.1 - cS.1 i‖}
  have far : ∀ k ∈ S, ∀ η : ℂ, ‖η‖ ≤ 2 * θ → ∀ k' ∈ S, k ≠ k' → θ ≤ ‖k + η - k'‖ := fun k hk η hη k' hk' ne => by
    have := norm_sub_le (k + η - k') η
    rw [show k + η - k' - η = k - k' by ring] at this
    linarith [θ3 k hk k' hk' ne]
  have nθ : ∀ s : ℝ, ‖θ * unitCirclePoint₂ s‖ = θ := fun s => by simp [norm_unitCirclePoint_eq_one₂, θ0.le]
  have inW : ∀ k ∈ S, ∀ s : ℝ, ∀ i : S, θ ≤ ‖k + θ * unitCirclePoint₂ s - i‖ := fun k hk s i => by
    by_cases h : k = i
    · rw [← h, add_sub_cancel_left, nθ]
    · exact far k hk _ (by rw [nθ]; linarith) _ i.2 h
  let cc : ∀ k ∈ S, C(unitInterval, W) := fun k hk => ⟨fun s => ⟨⟨k + θ * unitCirclePoint₂ s, fun ⟨i, h⟩ => by
      have := inW k hk s i; rw [← h] at this; simp [cS] at this; linarith⟩,
      (norm_add_le _ _).trans (by rw [nθ]; linarith [hRb k hk]), inW k hk s⟩, by fun_prop⟩
  have cl : ∀ k hk, cc k hk 1 = cc k hk 0 := fun k hk => by simp [cc, circle_param_zero₂, circle_param_one₂]
  let G : Option D.Gr → ℂ[X] := fun o => o.elim (R + C (1 + θ : ℂ) * (X - C c0) ^ d) fun g => g.1.map ι
  have Gn : ∀ g, G none ≠ G (some g) := fun g h => by
    have h' : g.1.map ι - R = C (1 + θ : ℂ) * (X - C c0) ^ d := by simp only [G, Option.elim] at h; rw [← h]; ring
    have := C_injective (mul_right_cancel₀ pn (h'.symm.trans (hκ ⟨g, h' ▸ dvd_mul_left _ _⟩)))
    exact (cc 1 S1 0).1.2 ⟨j _, this.symm.trans (by simp [cc, circle_param_zero₂])⟩
  have Gi : Function.Injective G := by
    rintro (_ | g) (_ | g') h
    exacts [rfl, (Gn _ h).elim, (Gn _ h.symm).elim, congrArg some (mi h)]
  have Gd : ∀ i, (G i).natDegree ≤ d := by
    rintro (_ | g)
    · exact (natDegree_add_le _ _).trans (max_le dR ((natDegree_C_mul_le _ _).trans (by simp)))
    · exact dg g
  obtain ⟨ε, ε0, arc⟩ := arc2 _ _ _ (asymptotic_rootMultiplicity G Gi c0)
  filter_upwards [hρ, ev_rad (hKa θ Rb θ0), ev_rad (eventually_all.2 lw), Ioo_mem_nhdsGT ε0]
    with ρ ⟨ρ0, _, ρ3⟩ ins lw ρε
  rintro _ _ ⟨_, _, ⟨γ, δ, hγ, π, hπ, rfl, rfl⟩, rfl, rfl⟩
  have ρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast ρ0.ne'
  have nρ : ∀ s : ℝ, ‖ρ * unitCirclePoint₂ s‖ = ρ := fun s => by simp [norm_unitCirclePoint_eq_one₂, ρ0.le]
  let F : C(unitInterval × W, FormSurface ι D.SurfaceFormSet) := ⟨fun z => ⟨(c0 + ρ * unitCirclePoint₂ z.1,
      R.eval (c0 + ρ * unitCirclePoint₂ z.1) + z.2.1.1 * (ρ * unitCirclePoint₂ z.1) ^ d), by
    rw [hR, eval_map]
    exact ins _ (mul_ne_zero ρn (unitCirclePoint_ne_zero₂ _)) (by rw [nρ]; linarith) _ (fun h => z.2.1.2 ⟨⟨0, S0⟩, h.symm⟩)
      z.2.2.1 fun k hk => z.2.2.2 ⟨k, Or.inl hk⟩⟩, by
    have := R.continuous
    have c2 : Continuous fun z : unitInterval × W => (z.2.1.1 : ℂ) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      (Continuous.add (by fun_prop) (c2.mul (by fun_prop)))) _⟩
  let ψ : C(W, FormSurface ι D.SurfaceFormSet) := F.comp ⟨fun w => (0, w), by fun_prop⟩
  have ψv : ∀ w, (ψ w).1 = (c0 + ρ, R.eval (c0 + ρ) + w.1.1 * ρ ^ d) := fun w => by simp [ψ, F, circle_param_zero₂]
  set w0 := cc 1 S1 0 with hw0
  have eγ : ∀ s, γ s = F (s, w0) := fun s => Subtype.ext (by
    rw [(hγ s).1]; simp [X.tor, F, hw0, cc, circle_param_zero₂, Rv, ← hc0]; ring)
  have eδ : δ = ψ.comp (cc 1 S1) := ContinuousMap.ext fun s => Subtype.ext (by
    rw [(hγ s).2, ContinuousMap.comp_apply, ψv]; simp [X.tor, cc, Rv, ← hc0]; ring)
  have F1' : ∀ w, F (1, w) = ψ w := fun w => Subtype.ext (by rw [ψv]; simp [F, circle_param_one₂])
  have g0 : γ 0 = ψ w0 := eγ 0
  have g1 : γ 1 = ψ w0 := (eγ 1).trans (F1' _)
  rw [g0] at hπ
  have cm : ∀ q ∈ ProfiniteFundamentalGroup w0, Commute (profinitePathMap ψ q) (curveClass₂ γ) := fun q hq =>
    hty l.ta.homotopy_holds F ψ (fun _ => rfl) F1' γ γ eγ eγ (mem_Pi.1 hq)
  have mγ := clc_mem_profiniteFundamentalGroup γ g0 g1
  have mδ := clc_mem_profiniteFundamentalGroup (cc 1 S1) rfl (cl 1 S1)
  have on := rad S cS (fun _ => θ) Rb (fun _ => θ0.le)
    (fun i k h => by linarith [θ3 _ i.2 _ k.2 (Subtype.val_injective.ne h)])
    (fun i => by linarith [hRb _ i.2])
  obtain ⟨F0, f0, v0⟩ := sd0 a
  obtain ⟨F1, f1, v1⟩ := sd1 a
  have gc : ∀ u : C(unitInterval, FormSurface ι D.SurfaceFormSet), profinitePathMap a.f1 (curveClass₂ u) = profinitePathMap mk (curveClass₂ (F1.comp u)) := fun u => by
    rw [profinitePathMap_clc_eq_clc_comp, profinitePathMap_clc_eq_clc_comp, f1]; rfl
  have tn : IsClusterTwist {none, some j1.1} (a.f1 (ψ w0)) (profinitePathMap a.f1 (curveClass₂ δ)) := by
    have := isT_in j1.1 (F1.comp δ) (fun g => g.1.eval₂ ι (c0 + ρ)) (θ * ρ ^ d)
      (fun s g => by simp [eδ, v1, ψv]) (fun s => by simp [eδ, v1, ψv, j1, Rv, cc]; ring) fun g hg => by
        simpa [eval_map, abs_of_pos θ0] using lw ρ ρn (by simp [abs_of_pos ρ0]; linarith) ⟨g, hg⟩
    rw [gc, f1]; rwa [eδ] at this ⊢
  have cn : Commute (curveClass₂ δ) (curveClass₂ γ) := by rw [eδ, ← profinitePathMap_clc_eq_clc_comp]; exact cm _ mδ
  refine ⟨⟨⟨Phi_conj_mem_H a hπ mγ, ?_, ?_, ?_⟩, fun i hi => ?_, ((commute_inv_conj cn π).map (profinitePathMap a.f1))⟩, fun t ht ct => ?_⟩
  · have := (l.b.cn S).2.2 cS
    obtain ⟨β, hβ, -⟩ := on w0 (cc 0 S0 0) (cls_mem (PathConnectedSpace.somePath _ _))
    refine ⟨_, ⟨c0 + ρ, θ * ρ ^ d, _, by positivity, ?_, ⟨ψ.comp (cc 0 S0), ψ.comp (cc 0 S0),
      fun s => ⟨?_, ?_⟩, profinitePathMap ψ β * π, P.mul (P.map ψ hβ) hπ, rfl, rfl⟩, rfl⟩, ?_⟩
    · have c1 : ∀ᶠ t in 𝓝 (c0 + ρ), ‖t - c0‖ < 2 * ρ := ContinuousAt.eventually_lt (by fun_prop)
        (by fun_prop) (by simp [abs_of_pos ρ0]; linarith)
      have c2 : ∀ᶠ t in 𝓝 (c0 + ρ), ρ ^ d < 2 * ‖t - c0‖ ^ d := ContinuousAt.eventually_lt (by fun_prop)
        (by fun_prop) (by simp [abs_of_pos ρ0]; linarith [pow_pos ρ0 d])
      filter_upwards [c1, c2] with t c1 c2 η η0 η1
      have p : 0 < ‖t - c0‖ ^ d := by linarith [pow_pos ρ0 d]
      have tn : t - c0 ≠ 0 := fun h => by simp [h, hd.ne'] at p
      have kn : ‖η / (t - c0) ^ d‖ ≤ 2 * θ := by
        rw [norm_div, norm_pow, div_le_iff₀ p]; nlinarith
      have := ins _ tn c1.le (η / (t - c0) ^ d) (div_ne_zero η0 (pow_ne_zero _ tn))
        (by have := hRb 0 S0; simp at this; linarith) fun k hk => by
          simpa using far 0 S0 _ kn k (Or.inl hk) (by rintro rfl; exact hKa0 hk)
      simpa [tb, pow_ne_zero _ tn] using this
    iterate 2 rw [ContinuousMap.comp_apply, ψv]; simp [tb, cc, hR, eval_map]; ring
    have := commute_inv_conj (cm _ (pi_mv' (clc_mem_profiniteFundamentalGroup (cc 0 S0) rfl (cl 0 S0)) hβ)) π
    refine Commute.map ?_ a.Φ
    simpa [← profinitePathMap_clc_eq_clc_comp, mul_assoc] using this
  · have := isT_in x (F0.comp γ) (fun i => ι i.1) ρ (fun s g => by simp [v0])
      (fun s => by simp [v0, eγ, F, hc0]) fun i hi => by
        have := ρ3 _ ⟨i.1, i.2, rfl⟩ _ ⟨x.1, x.2, rfl⟩ (ι.injective.ne (Subtype.val_injective.ne hi))
        simp [abs_of_pos ρ0]; linarith
    rw [T0, Φ0, map_mul, map_mul, map_inv]
    refine isT_mv' ?_ (P.map a.f0 hπ)
    rw [profinitePathMap_clc_eq_clc_comp] at this ⊢
    rw [← g0, f0]; exact this
  · intro i k hi hk w hw
    rw [Φ1, map_mul (profinitePathMap a.f1), map_mul (profinitePathMap a.f1), map_inv, profiniteInt_hom_conj l, gc]
    refine winding_clc_eq_zi hw _ (by simp [g0, g1]) ((1 + θ) * ρ ^ d) (mul_ne_zero ?_ (pow_ne_zero _ ρn)) d fun s => ?_
    · exact_mod_cast (by linarith : 1 + θ ≠ 0)
    · simp [v1, eγ, F, hi, hk, hR, eval_map, hw0, cc, circle_param_zero₂]; ring
  · obtain rfl : i = j1.1 := Subtype.ext hi
    rw [Φ1, map_mul, map_mul, map_inv]
    exact isT_mv' tn (P.map a.f1 hπ)
  · obtain ⟨o, L, g, tr, e, -, hL⟩ := arc ρ (F1 (ψ w0)) ⟨F1.comp γ, by simp [g0], by simp [g1]⟩ ρn
      (by simpa [abs_of_pos ρ0] using ρε.2) fun s => funext fun i => by
        cases i <;> simp [v1, eγ, F, G, eval_map, hw0, cc, circle_param_zero₂]
    rw [cls_eq _ (F1.comp γ) fun _ => rfl, ← gc] at e
    obtain ⟨rp, lf⟩ := flat hL {i | (X - C c0) ^ d ∣ G i - R} d (fun i hi k hk ne => by
        have n := sub_ne_zero.2 (Gi.ne ne)
        exact_mod_cast le_antisymm ((rootMultiplicity_le_natDegree_complex _ n c0).trans ((natDegree_sub_le_of_le (Gd _) (Gd _)).trans
          (max_self d).le)) ((le_rootMultiplicity_iff n).2 (by simpa using dvd_sub hi hk)))
      (fun i hi k hk => by
        have n : G i - G k ≠ 0 := sub_ne_zero.2 (Gi.ne (by rintro rfl; exact hk hi))
        exact_mod_cast not_le.1 fun h => hk (by simpa using dvd_sub hi ((le_rootMultiplicity_iff n).1 h)))
      ⟨none, by simp [G], some j0.1, j0.2, by simp⟩ (Function.Embedding.subtype _ : J ↪ D.Gr).optionMap (by
        ext (_ | i)
        · exact ⟨fun _ => by simp [G], fun _ => ⟨none, rfl⟩⟩
        · exact ⟨by rintro ⟨_ | k, h⟩; simp at h; cases h; exact k.2, fun h => ⟨some ⟨i, h⟩, rfl⟩⟩)
    rw [Φ1, map_mul, map_mul, map_inv] at ct
    obtain ⟨q, hq, eq⟩ := vw l (Function.Embedding.subtype _) j1 (a.f1.comp ψ) (forgetConfiguration j cS)
      ((fill j cS).comp ⟨Subtype.val, continuous_subtype_val⟩) w0 (by rw [f1]; exact tr) rp (fun i => lf i _)
      (fun z hz => by
        obtain ⟨z1, hz1, rfl⟩ := (l.b.fi S J j cS w0.1 w0.1).1 hz
        obtain ⟨z2, hz2, rfl⟩ := on w0 w0 hz1
        exact ⟨z2, hz2, profinitePathMap_comp _ _ _⟩)
      (fun w => by
        rw [f1]
        refine (mk_eq (ρ ^ d) (R.eval (c0 + ρ)) (pow_ne_zero _ ρn) ?_).symm
        rintro (_ | k)
        · change (F1 (ψ w)).1 none = _ * w.1.1 + _
          rw [(v1 _).1, ψv]; ring
        · change (F1 (ψ w)).1 (some k.1) = _ * κ k + _
          rw [(v1 _).2, ψv, κv]; ring)
      (fun w => by
        rw [f1]; exact congrArg mk (Subtype.ext (funext fun k => by
          change (F1 (ψ w)).1 (some k) = (F1 (ψ w0)).1 (some k)
          rw [(v1 _).2, (v1 _).2, ψv, ψv])))
      (fun q hq => by rw [← e, profinitePathMap_comp]; exact (cm q hq).map _)
      (isT_mv (ht j1.1 rfl) (P.map a.f1 hπ)) tn (e ▸ cm_cj' ct) (e ▸ cn.map _)
    refine ⟨_, Phi_conj_mem_H a hπ (pi_map ψ hq), (commute_inv_conj (cm q hq) π).map a.Φ, ?_⟩
    simp only [↓Φ1, map_mul, map_inv, ← eq, profinitePathMap_comp]; group
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
