import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part04
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
theorem ce1 (xc : DataClosure) (ef : EVf) (eo : EVo) : CuspPairsOneClass := by
  intro K _ ι d f hd hm hi hn spl D y a typ x
  have := ((xc K ι d f hd hm hi hn spl).2 D y typ).2.1
  have ins : TwoParameterCondition fun θ ρ => ∀ w η : ℂ, ‖w‖ = 1 → ‖η‖ = 1 → ∀ g ∈ D.SurfaceFormSet, fv ι g (X.tor d θ ρ (x.map ι) w η) ≠ 0 := by
    rcases x with _ | x
    · obtain ⟨e1, -, θ0, θp, e3⟩ := eo K ι d f hd hm hi hn spl D
      have e4 : ∀ᶠ t in Bornology.cobounded ℂ, ∀ x : D.S, ‖ι x.1‖ < ‖t‖ := eventually_all.2 fun x =>
        tendsto_norm_cobounded_atTop.eventually_gt_atTop _
      have e5 : ∀ᶠ t in Bornology.cobounded ℂ, 1 ≤ ‖t‖ := tendsto_norm_cobounded_atTop.eventually_ge_atTop _
      filter_upwards [Ioo_mem_nhdsGT θp, Ioo_mem_nhdsGT one_half_pos] with θ ⟨hθ, θ1⟩ ⟨_, θ2⟩
      filter_upwards [ev_far ((e1 _ one_half_pos).and (e3.and (e4.and e5))), self_mem_nhdsWithin]
        with ρ far (ρ0 : 0 < ρ) w η hw hη
      obtain ⟨⟨-, g2⟩, g4, g5, g6⟩ := far (ρ * w)⁻¹ (by
        simp [hw, abs_of_pos ρ0]; positivity)
      change ∀ g ∈ D.SurfaceFormSet, fv ι g (_, _) ≠ 0
      generalize (ρ * w : ℂ)⁻¹ = t at *
      have nθ : ‖θ * η‖ = θ := by simp [hη, hθ.le]
      refine (inS D ι _ _).2 ⟨fun x hx e => (g5 ⟨x, hx⟩).ne (by rw [e]), fun g hg e => ?_,
        fun l hl e => (g2 _ ?_ l hl).ne (by rw [e])⟩
      · by_cases h : g = X ^ d
        · rw [h, eval₂_X_pow, add_eq_left] at e; rw [e, norm_zero] at nθ; linarith
        · have := g4 g hg h
          rw [← e, add_sub_cancel_left] at this; linarith
      · have := norm_sub_le (t ^ d + θ * η) (θ * η)
        rw [add_sub_cancel_right, norm_pow] at this
        linarith [one_le_pow₀ (n := d) g6]
    · obtain ⟨Ka, -, hKa⟩ := ef K ι d f hd hm hi hn spl D x
      obtain ⟨-, -, hθ⟩ := gaps (insert 1 Ka) (Ka.finite_toSet.insert _)
      filter_upwards [hθ] with θ ⟨θ0, θ1, θ3⟩
      filter_upwards [ev_rad (hKa θ 2 θ0), self_mem_nhdsWithin] with ρ ins (ρ0 : 0 < ρ) w η hw hη
      have nθ : ‖θ * η‖ = θ := by simp [hη, θ0.le]
      have nρ : ‖ρ * w‖ = ρ := by simp [hw, ρ0.le]
      have := ins (ρ * w) (norm_pos_iff.1 (by rwa [nρ])) (by linarith) (1 + θ * η) (fun e => by
          rw [eq_neg_of_add_eq_zero_right e] at nθ; simp at nθ; linarith)
        ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) fun k hk => by
          by_cases h : 1 = k
          · rw [← h, add_sub_cancel_left, nθ]
          · have := norm_sub_le (1 + θ * η - k) (θ * η)
            rw [show 1 + θ * η - k - θ * η = 1 - k by ring] at this
            linarith [θ3 1 (Or.inl rfl) k (Or.inr hk) h]
      have e : X.tor d θ ρ (some (ι x)) w η = (ι x + ρ * w, (rr d x).eval₂ ι (ι x + ρ * w) +
          (1 + θ * η) * (ρ * w) ^ d) := by simp [X.tor, rr, eval₂_pow]; ring
      rw [← e] at this; exact this
  filter_upwards [ins] with θ ins
  filter_upwards [ins, self_mem_nhdsWithin] with ρ ins (ρ0 : 0 < ρ)
  have ρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast ρ0.ne'
  have ci : Continuous fun s : ℝ => (ρ * unitCirclePoint₂ s)⁻¹ := Continuous.inv₀ (by fun_prop) fun s => mul_ne_zero ρn (unitCirclePoint_ne_zero₂ s)
  have c1 : Continuous fun s : ℝ => X.tor d θ ρ (x.map ι) (unitCirclePoint₂ s) 1 := by
    cases x
    · exact ci.prodMk ((ci.pow d).add continuous_const)
    · simp only [X.tor, Option.map]; fun_prop
  have c2 : Continuous fun s : ℝ => X.tor d θ ρ (x.map ι) 1 (unitCirclePoint₂ s) := by
    cases x <;> simp only [X.tor, Option.map] <;> fun_prop
  let γ : C(unitInterval, FormSurface ι D.SurfaceFormSet) := ⟨fun s => ⟨_, ins _ 1 (norm_unitCirclePoint_eq_one₂ s) norm_one⟩,
    (c1.comp continuous_subtype_val).subtype_mk _⟩
  let δ : C(unitInterval, FormSurface ι D.SurfaceFormSet) := ⟨fun s => ⟨_, ins 1 _ norm_one (norm_unitCirclePoint_eq_one₂ s)⟩,
    (c2.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨π, hπ⟩ : ∃ π, π ∈ P a.b (γ 0) := ⟨_, cls_mem (PathConnectedSpace.somePath a.b (γ 0))⟩
  have v : ∀ s, (γ s).1 = X.tor d θ ρ (x.map ι) (unitCirclePoint₂ s) 1 ∧ (δ s).1 = X.tor d θ ρ (x.map ι) 1 (unitCirclePoint₂ s) :=
    fun _ => ⟨rfl, rfl⟩
  clear_value γ δ
  refine ⟨_, Phi_conj_mem_H a hπ (clc_mem_profiniteFundamentalGroup γ rfl (Subtype.ext (by simp [v, circle_param_zero₂, circle_param_one₂]))), _, Phi_conj_mem_H a hπ (clc_mem_profiniteFundamentalGroup δ
    (Subtype.ext (by simp [v, circle_param_zero₂])) (Subtype.ext (by simp [v, circle_param_zero₂, circle_param_one₂]))), fun c n => ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, ⟨γ', δ', h, π', hπ', rfl, rfl⟩, rfl, rfl⟩
    obtain rfl : γ' = γ := ContinuousMap.ext fun s => Subtype.ext ((h s).1.trans (v s).1.symm)
    obtain rfl : δ' = δ := ContinuousMap.ext fun s => Subtype.ext ((h s).2.trans (v s).2.symm)
    exact ⟨a.Φ (π'⁻¹ * π), ⟨_, mem_Pi.2 (P.mul (P.inv hπ') hπ), rfl⟩, by simp [mul_assoc], by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl, rfl⟩
    exact ⟨_, _, ⟨γ, δ, v, π * p⁻¹, P.mul hπ (P.inv (mem_Pi.1 hp)), rfl, rfl⟩, by simp [mul_assoc],
      by simp [mul_assoc]⟩
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D D1 : ClosedPlaneData K d f} {y : K × K}
def emb {α : Type} {A B : Finset α} (h : A ⊆ B) : Option A ↪ Option B :=
  Function.Embedding.optionMap ⟨fun x => ⟨x.1, h x.2⟩, fun _ _ e => Subtype.ext (congrArg Subtype.val e :)⟩
def InclusionInducedHom (le : D.IsDataLe D1) : D1.GG →ₜ* D.GG := (profinitePathMap (fg (emb le.1))).prodMap
  ((profinitePathMap (fg (emb le.2.1))).prodMap (profinitePathMap (fg (emb le.2.2))))
theorem push (le : D.IsDataLe D1) {ι : K →+* ℂ} (a : SurfaceSideData D ι y) (b : SurfaceSideData D1 ι y) :
    (∀ h ∈ b.H, InclusionInducedHom le h ∈ a.H) ∧ ∀ θ ρ x c n, b.IsCuspPair θ ρ x c n → a.IsCuspPair θ ρ x (InclusionInducedHom le c) (InclusionInducedHom le n) := by
  have hi : ∀ z : FormSurface ι D1.SurfaceFormSet, ∀ g ∈ D.SurfaceFormSet, fv ι g z.1 ≠ 0 := fun z => by
    have := (inS D1 ι z.1.1 z.1.2).1 z.2
    exact (inS D ι z.1.1 z.1.2).2 ⟨fun x h => this.1 x (le.1 h), fun x h => this.2.1 x (le.2.1 h),
      fun x h => this.2.2 x (le.2.2 h)⟩
  let i : C(FormSurface ι D1.SurfaceFormSet, FormSurface ι D.SurfaceFormSet) := ⟨fun z => ⟨z.1, hi z⟩, continuous_subtype_val.subtype_mk _⟩
  have ib : i b.b = a.b := Subtype.ext (b.hb.trans a.hb.symm)
  have k : ∀ {I J : Type} (j : J ↪ I) {g : J → SurfaceForm₂ K} {g' : I → SurfaceForm₂ K} {φ : C(FormSurface ι D.SurfaceFormSet, M J)} {φ' : C(FormSurface ι D1.SurfaceFormSet, M I)},
      Rep φ (fun (z : FormSurface ι D.SurfaceFormSet) x => fv ι (g x) z.1) → Rep φ' (fun (z : FormSurface ι D1.SurfaceFormSet) x => fv ι (g' x) z.1) →
      (∀ x, g' (j x) = g x) → ∀ p, profinitePathMap (fg j) (profinitePathMap φ' p) = profinitePathMap φ (profinitePathMap i p) := by
    intro I J j g g' φ φ' r r' e p
    rw [← profinitePathMap_comp, ← profinitePathMap_comp]; refine congrArg (fun F => profinitePathMap F p) (ContinuousMap.ext fun z => ?_)
    obtain ⟨c, hc, ec⟩ := r (i z)
    obtain ⟨c', hc', ec'⟩ := r' z
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ec, ec', fg_mk]
    exact congrArg mk (Subtype.ext (funext fun x => by
      change c'.1 (j x) = _
      rw [hc, hc']; simp only [e]; rfl))
  have e0 := k (emb le.1) a.rep.1 b.rep.1 (fun x => by cases x <;> rfl)
  have e1 := k (emb le.2.1) a.rep.2.1 b.rep.2.1 (fun x => by cases x <;> rfl)
  have e2 := k (emb le.2.2) a.rep.2.2 b.rep.2.2 (fun x => by cases x <;> rfl)
  have e : ∀ p, InclusionInducedHom le (b.Φ p) = a.Φ (profinitePathMap i p) := fun p => Prod.ext (e0 p) (Prod.ext (e1 p) (e2 p))
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨profinitePathMap i p, ib ▸ pi_map i hp, (e p).symm⟩
  · rintro θ ρ x _ _ ⟨_, _, ⟨γ, δ, h, π, hπ, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨_, _, ⟨i.comp γ, i.comp δ, h, profinitePathMap i π, ib ▸ P.map i hπ, rfl, rfl⟩, ?_, ?_⟩ <;>
      rw [e, map_mul (profinitePathMap i), map_mul (profinitePathMap i), map_inv, profinitePathMap_clc_eq_clc_comp]
end
theorem xp (l : BaseFacts) (hc : CuspPairsOneClass) (he : AssemblyAuxiliaryFirst) : PushDownToBase := by
  intro m B K L _ _ _ s D y a a' typ D1 b b' x le typ1 _ eH lk
  obtain ⟨-, r0, r1, r2⟩ := he m B K L s D1 y b b' typ1
  have Fe : ∀ h ∈ b.H, InclusionInducedHom le (ee s.E h) = ee s.E (InclusionInducedHom le h) := by
    rintro _ ⟨p, hp, rfl⟩
    exact Prod.ext (r0.forgetAux _ _ _ (pi_map _ hp)) (Prod.ext (r1.forgetAux _ _ _ (pi_map _ hp)) (r2.forgetAux _ _ _ (pi_map _ hp)))
  filter_upwards [lk, one hc s s.i D y a typ x, one hc s s.σ D y a' typ x, one hc s s.i D1 y b typ1 x,
    one hc s s.σ D1 y b' typ1 x] with θ h0 h1 h2 h3 h4
  filter_upwards [h0, h1, h2, h3, h4] with ρ lk ⟨c0, _, n0, _, h1⟩ ⟨c0', _, n0', _, h2⟩ ⟨c1, m1, n1, m2, h3⟩
    ⟨c1', _, n1', _, h4⟩ c n c' n' hc hc'
  have u := (h3 c1 n1).2 ⟨1, b.H.one_mem, by simp, by simp⟩
  have u' := (h4 c1' n1').2 ⟨1, b'.H.one_mem, by simp, by simp⟩
  obtain ⟨h, hh, e1, e2⟩ := lk _ _ _ _ u u'
  obtain ⟨k, hk, rfl, rfl⟩ := (h1 _ _).1 hc
  obtain ⟨k', hk', rfl, rfl⟩ := (h2 _ _).1 hc'
  obtain ⟨j, hj, f1, f2⟩ := (h1 _ _).1 ((push le a b).2 _ _ _ _ _ u)
  obtain ⟨j', hj', f1', f2'⟩ := (h2 _ _).1 ((push le a' b').2 _ _ _ _ _ u')
  have e1' := congrArg (InclusionInducedHom le) e1
  rw [map_mul, map_mul, map_inv, Fe _ m1, lp_map l, f1, f1', ee_conj₂, lp_conj₃ l] at e1'
  have e2' : (InclusionInducedHom le (h * ee s.E n1 * h⁻¹)).2.1 = lp (InclusionInducedHom le n1').2.1 m :=
    (congrArg (profinitePathMap (fg (emb le.2.1))) e2).trans (lp_map l _ _ _)
  rw [map_mul, map_mul, map_inv, Fe _ m2, f2, f2', ee_conj₂] at e2'
  simp only [Prod.snd_mul, Prod.fst_mul, Prod.snd_inv, Prod.fst_inv, lp_conj₃ l] at e2'
  refine ⟨k' * j'⁻¹ * InclusionInducedHom le h * ee s.E j * (ee s.E k)⁻¹, a'.H.mul_mem (a'.H.mul_mem (a'.H.mul_mem
    (a'.H.mul_mem hk' (a'.H.inv_mem hj')) ((push le a' b').1 h hh)) (eH.le ⟨j, hj, rfl⟩))
    (a'.H.inv_mem (eH.le ⟨k, hk, rfl⟩)), ?_, ?_⟩
  · rw [ee_conj₂, lp_conj₃ l, show lp c0' m = j'⁻¹ * (j' * lp c0' m * j'⁻¹) * j' by group, ← e1']; group
  · rw [ee_conj₂]
    simp only [Prod.snd_mul, Prod.fst_mul, Prod.snd_inv, Prod.fst_inv, lp_conj₃ l]
    rw [show lp n0'.2.1 m = j'.2.1⁻¹ * (j'.2.1 * lp n0'.2.1 m * j'.2.1⁻¹) * j'.2.1 by group, ← e2']; group
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
