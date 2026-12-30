import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.LocalFactors

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers
open GeneralLinearForms.Descent (auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
namespace Force

theorem ps_ind {v : Pl k} {T : Finset (Pl K)} (o : Over {v} T) (a : Sys K) {j : ℕ} (hj : 0 < j) : FunctorialLifts₂.ps j (ind K a v) =
    ∑ w ∈ T.filter (·.asIdeal.inertiaDeg (𝓞 k) ∣ j), w.asIdeal.inertiaDeg (𝓞 k) * FunctorialLifts₂.ps (j / w.asIdeal.inertiaDeg (𝓞 k)) (a w) := by
  rw [ind, show {w : Pl K | w.under (𝓞 k) = v} = T from Set.ext fun w => by simp [o w], finsum_mem_coe_finset, Finset.sum_filter,
    Finset.sum_eq_multiset_sum, show ∀ m : Multiset (Multiset ℂ), m.sum = m.join from fun _ => rfl, ← Multiset.bind, FunctorialLifts₂.ps_bind]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [FunctorialLifts₂.ps_bind]
  simp only [FunctorialLifts₂.ps, eisenstein_sums_aux_two _ _ _ ((numberFieldPlaces_aux_holds k K).2.2 w).1 hj]
  split_ifs <;> simp [Multiset.sum_map_mul_left]

theorem tr_ind {a b : Sys K} (h : ∀ᶠ w : Pl K in cofinite, w.asIdeal.inertiaDeg (𝓞 k) = 1 → tr a w = tr b w) :
    tr (ind K a : Sys k) =ᶠ[cofinite] tr (ind K b) := by
  refine ((eventually_cofinite.1 h).image (·.under (𝓞 k))).eventually_cofinite_notMem.mono fun v hv => ?_
  obtain ⟨T, o⟩ := (numberFieldPlaces_aux_holds k K).1 {v}
  have e : ∀ c : Multiset ℂ, c.sum = FunctorialLifts₂.ps 1 c := by simp [FunctorialLifts₂.ps]
  simp only [tr, e, ps_ind o _ one_pos] at hv ⊢
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hw, d⟩ := Finset.mem_filter.1 hw
  rw [Nat.dvd_one.1 d, Nat.div_one, of_not_not (fun c => hv ⟨w, c, by simpa [o w] using hw⟩) (Nat.dvd_one.1 d)]

theorem sep {α β : Sys k} {v : Pl k} {V κ} (o : Over {v.under (𝓞 ℚ)} V) (f : ComplexPlaces.Fre V (·.asIdeal.inertiaDeg (𝓞 ℚ)) κ) (h0 : 0 ∉ α v + β v)
    (h : ∀ N : ℕ, inductionToRat (tw α (κ ^ N)) = inductionToRat (tw β (κ ^ N))) : α v = β v := by
  refine vandermonde_moment_uniqueness.2 _ _ h0 fun j hj => ?_
  let d (w : Pl k) := w.asIdeal.inertiaDeg (𝓞 ℚ)
  have pos w : 0 < d w := ((numberFieldPlaces_aux_holds ℚ k).2.2 w).1
  have J := mul_pos (pos v) hj
  have := vandermonde_moment_uniqueness.1 _ (V.filter (d · ∣ d v * j)) (fun w => κ w ^ (d v * j / d w)) (fun w => d w * (FunctorialLifts₂.ps (d v * j / d w) (α w) - FunctorialLifts₂.ps (d v * j / d w) (β w)))
    (fun x hx y hy e => of_not_not fun ne => ?_) (fun N => ?_) v (by simp [o v])
  · simpa [Nat.mul_div_cancel_left _ (pos v), (pos v).ne', sub_eq_zero, FunctorialLifts₂.ps] using this
  · obtain ⟨hx, dx⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy, dy⟩ := Finset.mem_filter.1 hy
    refine f.2 x hx y hy ne (isOfFinOrder_iff_pow_eq_one.2 ⟨_, J, ?_⟩)
    have e := congrArg (· ^ (d x * d y)) e
    simp only [← pow_mul] at e
    rw [← mul_assoc, Nat.div_mul_cancel dx, mul_comm (d x), ← mul_assoc, Nat.div_mul_cancel dy] at e
    rw [div_pow, ← pow_mul', ← pow_mul', e]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.1 (by simp [f.1])))
  · have e := congrArg (fun c : Sys ℚ => FunctorialLifts₂.ps (d v * j) (c (v.under (𝓞 ℚ)))) (h N)
    simp only [ps_ind o _ J] at e
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    refine (Finset.sum_congr rfl fun w _ => ?_).trans e
    simp only [FunctorialLifts₂.ps, tw, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right, Pi.pow_apply, d]
    ring

theorem rk_tw {S m} {τ : Sys k} {e} (h : IsCuspidalSystemOfRank S m τ) (h' : IsCuspidalSystemOfRank S 1 (ch e)) : IsCuspidalSystemOfRank S m (tw τ e) :=
  have ⟨f, a, b⟩ := h
  have ⟨θ, c, d⟩ := h'
  have ⟨g, x, y, _⟩ := s_ExactTransfers_St_twI k f θ c
  ⟨g, x.trans a, fun v hv => y v _ _ (b v hv) (d v hv)⟩
theorem lr_ne {γ : Sys k} (h : IsWeaklyAutomorphic γ) (v) : 0 ∉ lr γ v := by
  obtain ⟨_, _, -, -, p⟩ := (s_lr k (unr k)).ex γ h v
  simpa using p 0

variable {S : Finset (Pl k)} {S' e m} {τ : Sys k} {δ : Sys K}
theorem off (η : EtaOff K S e) (h : IsCuspidalSystemOfRank S m τ) : ∀ v ∉ S, (∑ i ∈ Finset.range (finrank k K), lr (tw τ (e ^ i))) v = ind K (res K τ) v := fun v hv => by
  have := (s_InducedParameters_St_prj k K v (ch 1)).1 τ fun c => by simpa using (h.card v hv).2 0 c
  simp only [η.2 v hv, ch, Pi.one_apply, one_tensor, finsetSum_tensorMultiset] at this
  rw [this, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [(rk_tw h (η.1 i)).lr v hv, tw, ten, mul_comm]

theorem key [IsGalois k K] (s : StandardFunctionRules) (f : First) (g : St_stages) (hm : 2 ≤ m) (η : EtaOff K S e) (h : IsCuspidalSystemOfRank S m τ) (h' : IsCuspidalSystemOfRank S' m δ)
    (sp : ∀ᶠ w : Pl K in cofinite, Splits K (w.under (𝓞 k)) → δ w = τ (w.under (𝓞 k))) :
    inductionToRat (ind K (lr δ) : Sys k) = inductionToRat (∑ i ∈ Finset.range (finrank k K), lr (tw τ (e ^ i))) := by
  obtain ⟨L, a⟩ := s.2.2 K S' δ m hm h'
  have b (r : ℕ) : ∃ L, IsStandard (m * (finrank ℚ k * r)) (inductionToRat (∑ i ∈ Finset.range r, lr (tw τ (e ^ i)))) L := by
    induction r with
    | zero => exact ⟨1, by convert s.1; funext v; simp [ind]⟩
    | succ r ih =>
      obtain ⟨L, a⟩ := ih
      obtain ⟨L', b⟩ := s.2.2 k S _ m hm (rk_tw h (η.1 r))
      rw [Finset.sum_range_succ, Uniq.ind_add (degs k), Nat.mul_succ, mul_add]
      exact ⟨_, s.2.1 _ _ _ _ _ _ a b⟩
  obtain ⟨L', b⟩ := b (finrank k K)
  rw [Module.finrank_mul_finrank] at b
  rw [← g k K] at a
  refine f _ _ _ _ _ a b (tr_ind ?_)
  have G := separating_hecke_characters_galois_statement k K
  refine ((tr_ind (k := k) (a := lr δ) (b := res K τ) ?_).and (ev_notMem S)).mono fun v hv _ => by rw [hv.1, tr, tr, off η h v hv.2]
  filter_upwards [sp, ev_notMem S', Proofs₂.SelbergMembership_all.unr (k := k) places_over_level_properties] with w x y z d
  rw [tr, h'.lr w y, x fun u hu => ?_]
  · simp [tr, res, d]
  · obtain ⟨σ, rfl⟩ := G.trans w u hu.symm
    exact ⟨(G.under σ w).2.2.trans z, (G.under σ w).2.1.trans d⟩
end Force
open Force

theorem s_force (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (_ : (finrank k K).Prime) : St_force k K := by
  intro s f g _ S S' e τ δ m hm _ η h h' sp v hv
  obtain ⟨V, o⟩ := (numberFieldPlaces_aux_holds ℚ k).1 {v.under (𝓞 ℚ)}
  obtain ⟨κ, fr, hκ⟩ := s_WeakTransferTowers_St_hkL k K V (·.asIdeal.inertiaDeg (𝓞 ℚ)) fun u _ => ((numberFieldPlaces_aux_holds ℚ k).2.2 u).1
  have w i := (rk_tw h (η.1 i)).cuspCondition₂.wa
  rw [← off η h v hv]
  refine sep o fr (fun c => ?_) fun N => ?_
  · obtain ⟨T, t⟩ := (numberFieldPlaces_aux_holds k K).1 {v}
    rw [ind, show {w : Pl K | w.under (𝓞 k) = v} = T from Set.ext fun w => by simp [t w], finsum_mem_coe_finset, Finset.sum_apply] at c
    simp only [Multiset.mem_add, Multiset.mem_sum, Multiset.mem_bind, Polynomial.mem_nthRoots ((numberFieldPlaces_aux_holds k K).2.2 _).1,
      zero_pow ((numberFieldPlaces_aux_holds k K).2.2 _).1.ne'] at c
    obtain ⟨u, -, _, c, rfl⟩ | ⟨i, -, c⟩ := c
    exacts [lr_ne h'.cuspCondition₂.wa u c, lr_ne (w i) v c]
  obtain ⟨μ, μ', a, a'⟩ := hκ N
  obtain ⟨u, -⟩ := (numberFieldPlaces_aux_holds k K).2.1 v
  have := key s f g hm η (rk_tw (e := κ ^ N) h ⟨μ, (a v).1.symm, fun u _ => a u⟩) (rk_tw (e := characterBaseChange K κ ^ N) h' ⟨μ', (a' u).1.symm, fun u _ => a' u⟩)
    (sp.mono fun w x y => by simp [tw, characterBaseChange, x y, (y w rfl).2])
  rw [LocalRootsTwistInduction.twist (s_lr K (unr K)) _ (characterBaseChange K κ ^ N) h'.cuspCondition₂.wa ⟨μ', fun u _ => a' u⟩] at this
  convert this using 2 <;> funext y
  · have := (s_InducedParameters_St_prj k K y (lr δ)).1 (ch (κ ^ N)) (by simpa [ch] using (pow_ne_zero N (norm_ne_zero_iff.1 (by simp [fr.1]))).symm)
    convert this.symm using 2
    · simp [ten, tw, ch, Multiset.bind_singleton]
    · funext u; simp [ten, tw, ch, res, characterBaseChange, Multiset.bind_singleton, pow_right_comm]
  · rw [tw, Finset.sum_apply, Finset.sum_apply, ← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun i _ => (congrFun (LocalRootsTwistInduction.twist (s_lr k (unr k)) _ (κ ^ N) (w i) ⟨μ, fun u _ => a u⟩) y).symm.trans ?_
    congr 1
    funext u
    simp [tw, mul_right_comm]

end GeneralLinearForms.Cyclic
