import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.Defs
noncomputable section
namespace ArtinSoluble.R.Construct
variable {p : ℕ} [Fact p.Prime]

theorem exists_pow_smul_mem {V : Type} [AddCommGroup V] [Module ℤ_[p] V] [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    (H : Submodule ℤ_[p] V) (h : ∀ f : V →ₗ[ℤ_[p]] ℤ_[p], (∀ x ∈ H, f x = 0) → f = 0) :
    ∃ m : ℕ, ∀ x, (p : ℤ_[p]) ^ m • x ∈ H := by
  classical
  obtain ⟨m, bM, bN, f, a, snf⟩ := H.smithNormalForm (Module.finBasis ℤ_[p] V)
  have hf : ∀ i, ∃ k, f k = i := fun i => by
    by_contra! hc
    have : (bM.coord i).comp H.subtype = 0 := bN.ext fun k => by simp [snf, hc k]
    simpa using LinearMap.congr_fun (h (bM.coord i) fun x hx => LinearMap.congr_fun this ⟨x, hx⟩) (bM i)
  have ha : ∏ k, a k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ e => bN.ne_zero k (Subtype.ext (by simp [snf, e]))
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha PadicInt.irreducible_p
  refine ⟨n, fun x => ?_⟩
  rw [← bM.sum_repr x, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨k, rfl⟩ := hf i
  obtain ⟨r, hr⟩ := (Finset.dvd_prod_of_mem a (Finset.mem_univ k)).trans hn.dvd
  rw [smul_comm, hr, mul_comm, mul_smul, ← snf]
  exact H.smul_mem _ (H.smul_mem _ (bN k).2)

namespace Ground
variable (G : Ground p) {g h : GQ}

def t (j : ZMod p) : GQ := (G.onto j 1).choose
theorem t_K (j) : G.t j ∈ G.K := (G.onto j 1).choose_spec.1
theorem t_F (j) : G.t j ∈ G.F := G.K_le_F (G.t_K j)
theorem rot_t (j) : G.rot (G.t j) = j := (G.onto j 1).choose_spec.2.1

theorem t_conj (hg : g ∈ G.F) (j) : (G.t (G.act g j))⁻¹ * g * G.t j ∈ G.TotallyRealCompositum := by
  refine ⟨mul_mem (mul_mem (inv_mem (G.t_F _)) hg) (G.t_F _), ?_⟩
  rw [mul_assoc, G.rot_inv_mul (G.t_F _) (mul_mem hg (G.t_F _)), G.rot_mul _ hg _ (G.t_F _), rot_t, rot_t, act]

theorem t_conj_K1 (hg : g ∈ G.K1) (j) : (G.t j)⁻¹ * g * G.t j ∈ G.M :=
  G.K1_le_M (by simpa using G.conj_K1 (inv_mem (G.t_F j)) hg)

namespace Axis
variable {G} (X : G.Axis)

theorem le_d : 2 * p ≤ X.d := by
  obtain ⟨v, hv⟩ := X.nonempty
  have hp := X.char v hv
  obtain ⟨g, a, h1, h2, h3, h4, h5⟩ := G.exists_chars le_rfl hp (n := 2 * p) ((G.locDeg v hp).trans
    (congrArg Subgroup.index (Subgroup.ext (H := G.F.subgroupOf v.D) (K := G.TotallyRealCompositum.subgroupOf v.D)
      fun x => ⟨fun h => (G.K1_le_M (G.split v hp ⟨x.2, h⟩)).1, fun h => h.1⟩)).le)
  have : LinearIndependent ℤ_[p] fun j => X.a (g j) := Fintype.linearIndependent_iff.2 fun r hr i => by
    obtain ⟨ℓ, hℓ⟩ := X.largest (a i) ⟨h3 i, h4 i _ G.conjugation_mem_totallyRealCompositum G.η_c, fun w hw x hx _ =>
      h5 i w (fun s hs e => hw (e ▸ (X.smul_mem v hv s hs.1).2 hs.2)) x hx⟩
    have := congrArg ℓ hr
    simp only [map_sum, map_smul, map_zero, ← hℓ _ (h1 _)] at this
    rw [Fintype.sum_eq_single i fun j hj => by rw [(h2 i j).2 hj.symm, smul_zero]] at this
    exact (mul_eq_zero.1 this).resolve_right fun e => (h2 i i).1 e rfl
  simpa using this.fintype_card_le_finrank

def ext (g : GQ) : Fin X.d → ℤ_[p] := if G.η g = 1 then X.a g else X.a (g * G.c⁻¹)

theorem ext_mul (hg : g ∈ G.TotallyRealCompositum) (hh : h ∈ G.TotallyRealCompositum) : X.ext (g * h) = X.ext g + (G.η g : ℤ) • X.ext h := by
  have m : ∀ {g}, g ∈ G.TotallyRealCompositum → G.η g = -1 → g * G.c⁻¹ ∈ G.M := fun hg e =>
    G.mem_M.2 ⟨mul_mem hg (inv_mem G.conjugation_mem_totallyRealCompositum), by simp [e, G.η_c]⟩
  have k : G.η g = -1 → ∀ h ∈ G.M, X.a (g * h * G.c⁻¹) = X.a (g * G.c⁻¹) + -X.a h := fun e h hh => by
    obtain ⟨h1, h2⟩ := G.mem_M.1 hh
    rw [← X.small.anti h hh, ← X.small.mul _ (m hg e) _ (m (mul_mem G.conjugation_mem_totallyRealCompositum h1) (by simp [h2, G.η_c]))]
    simp [mul_assoc]
  have cc : G.c * G.c ∈ G.M := G.mem_M.2 ⟨mul_mem G.conjugation_mem_totallyRealCompositum G.conjugation_mem_totallyRealCompositum, by simp⟩
  have c0 : X.a (G.c * G.c) = 0 := by
    have : X.a (G.c * G.c) = -X.a (G.c * G.c) := by simpa only [mul_assoc, mul_inv_cancel, mul_one] using X.small.anti _ cc
    exact self_eq_neg.1 this
  rcases Int.units_eq_one_or (G.η g) with e | e <;> rcases Int.units_eq_one_or (G.η h) with f | f
  · simpa [ext, e, f] using X.small.mul g ⟨hg, e⟩ h ⟨hh, f⟩
  · simpa [ext, e, f, mul_assoc] using X.small.mul g ⟨hg, e⟩ _ (m hh f)
  · simpa [ext, e, f] using k e h ⟨hh, f⟩
  · have := k e _ (mul_mem (m hh f) cc)
    rw [X.small.mul _ (m hh f) _ cc, c0] at this
    simpa [ext, e, f, mul_assoc] using this

def raw (j : ZMod p) (g : GQ) : Fin X.d → ℤ_[p] := X.ext ((G.t (G.act g j))⁻¹ * g * G.t j)

theorem axisCochain_mul (hg : g ∈ G.F) (hh : h ∈ G.F) (j) :
    X.raw j (g * h) = X.raw (G.act h j) g + (G.η g : ℤ) • X.raw j h := by
  have := X.ext_mul (G.t_conj hg (G.act h j)) (G.t_conj hh j)
  simpa [raw, G.act_mul hg hh, G.η_K (G.t_K _), mul_assoc] using this

theorem inducedCocycle_apply_of_mem (hg : g ∈ G.K) (j) : X.raw j g = X.a ((G.t (G.act g j))⁻¹ * g * G.t j) := by
  simp [raw, ext, G.η_K hg, G.η_K (G.t_K _)]

theorem raw_eq_conj_of_mem_K1 (hg : g ∈ G.K1) (j) : X.raw j g = X.a ((G.t j)⁻¹ * g * G.t j) := by
  rw [X.inducedCocycle_apply_of_mem (G.K1_le_K hg), G.act_K1 hg]

theorem isChar_K1_raw (j) : IsChar G.K1 (X.raw j) :=
  ⟨fun x hx y hy => by simp [X.axisCochain_mul (G.K1_le_F hx) (G.K1_le_F hy), G.act_K1 hy, G.η_K (G.K1_le_K hx)],
    (X.small.cont.comp (f := fun g => (G.t j)⁻¹ * g * G.t j) (by fun_prop) fun _ hg => G.t_conj_K1 hg j).congr
      fun _ hg => X.raw_eq_conj_of_mem_K1 hg j⟩

theorem open_image : ∃ m : ℕ, ∀ y : ZMod p → Fin X.d → ℤ_[p],
    ∃ g ∈ G.K1, (∃ x ∈ G.K1, g = x * (Qb.conj * x * Qb.conj⁻¹)⁻¹) ∧ ∀ j, X.raw j g = p ^ m • y j := by
  have hc : IsChar G.K1 fun g j => X.raw j g :=
    ⟨fun x hx y hy => funext fun j => (X.isChar_K1_raw j).mul x hx y hy, continuousOn_pi.2 fun j => (X.isChar_K1_raw j).cont⟩
  let H₀ : AddSubgroup (ZMod p → Fin X.d → ℤ_[p]) :=
    { carrier := (fun g j => X.raw j g) '' G.K1
      zero_mem' := ⟨1, G.K1.one_mem, hc.one⟩
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, G.K1.mul_mem hx hy, hc.mul x hx y hy⟩
      neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, G.K1.inv_mem hx, hc.inv hx⟩ }
  have hcl := ((G.K1.isClosed_of_isOpen G.K1_open).isCompact.image_of_continuousOn hc.cont).isClosed
  obtain ⟨m, hm⟩ := exists_pow_smul_mem (p := p)
    { H₀ with smul_mem' := fun a x hx => TorusCoord.smul_mem_of_isClosed H₀ hcl a hx } fun f hf => by
      refine LinearMap.pi_ext fun j y => ?_
      obtain ⟨x, hx, rfl⟩ := X.onto y
      let ℓ := f.comp (LinearMap.single ℤ_[p] (fun _ => Fin X.d → ℤ_[p]) j)
      have hℓ : IsChar G.M fun x => ℓ (X.a x) :=
        ⟨fun x hx y hy => by rw [X.small.mul x hx y hy, map_add], ℓ.continuous_on_pi.comp_continuousOn X.small.cont⟩
      refine ClassicalResults.padicInt_character_trivial_of_unramified (Subgroup.isOpen_mono G.K1_le_M G.K1_open) hℓ.hom (fun w z hz => ?_) ⟨x, hx⟩
      change ℓ (X.a z) = 0
      by_cases hw : w ∈ X.Z
      swap
      · rw [X.small.unram w hw z hz z.2, map_zero]
      have h1 := G.conj_K1 (G.t_F j) (G.split w (X.char w hw) ⟨w.I_le_D hz, z.2.1.1⟩)
      refine hf (Pi.single j (X.a z)) ⟨_, h1, funext fun i => (X.raw_eq_conj_of_mem_K1 h1 i).trans ?_⟩
      by_cases e : i = j
      · simp [e, mul_assoc]
      rw [Pi.single_eq_of_ne e]
      refine X.small.unram (((G.t i)⁻¹ * G.t j) • w) ?_ _ (QPlace.mem_I_smul.2 (by simpa [mul_assoc] using hz))
        (G.t_conj_K1 h1 i)
      rw [X.smul_mem w hw _ (mul_mem (inv_mem (G.t_F i)) (G.t_F j)), G.rot_inv_mul (G.t_F i) (G.t_F j), rot_t, rot_t]
      exact Ne.symm e
  refine ⟨m, fun y => ?_⟩
  obtain ⟨u, hu⟩ := (TorusCoord.isUnit_two G.p_ne_two).exists_right_inv
  obtain ⟨x, hx : x ∈ G.K1, e⟩ := hm (u • y)
  obtain ⟨s1, -, s2, s3⟩ := G.cx _ Setting.Aux.isComplexConjugation_conj₇
  have s4 := (G.mem_FM_of_isComplexConjugation Setting.Aux.isComplexConjugation_conj₇).2
  have hx' := G.conj_K1 s1 hx
  refine ⟨_, mul_mem hx (inv_mem hx'), ⟨x, hx, rfl⟩, fun j => ?_⟩
  have e1 := X.axisCochain_mul (G.K1_le_F hx') s1 j
  rw [inv_mul_cancel_right, X.axisCochain_mul s1 (G.K1_le_F hx), G.act_K1 hx, G.η_K (G.K1_le_K hx'), s2,
    show G.act Qb.conj j = j by simp [act, s3, s4]] at e1
  have e2 : X.raw j (Qb.conj * x * Qb.conj⁻¹) = -X.raw j x := by simpa using e1.symm.trans (add_comm _ _)
  rw [(X.isChar_K1_raw j).mul _ hx _ (inv_mem hx'), (X.isChar_K1_raw j).inv hx', e2, show X.raw j x = _ from congrFun e j]
  ext i
  simp
  linear_combination (p : ℤ_[p]) ^ m * y j i * hu

def gauge (m : ZMod p → Fin X.d → ℤ_[p]) (j : ZMod p) (g : GQ) : Fin X.d → ℤ_[p] :=
  X.raw j g + (G.η g : ℤ) • m j - m (G.act g j)

theorem gauge_mul (m) (hg : g ∈ G.F) (hh : h ∈ G.F) (j) :
    X.gauge m j (g * h) = X.gauge m (G.act h j) g + (G.η g : ℤ) • X.gauge m j h := by
  simp only [gauge, X.axisCochain_mul hg hh, G.act_mul hg hh, map_mul, Units.val_mul]; module

theorem gauge_K1 (m) (hg : g ∈ G.K1) (j) : X.gauge m j g = X.raw j g := by
  simp [gauge, G.act_K1 hg, G.η_K (G.K1_le_K hg)]

theorem gauge_cont (m j) : ContinuousOn (X.gauge m j) G.K := fun g hg => by
  have h1 : ∀ᶠ x in nhds g, g⁻¹ * x ∈ G.K1 :=
    (G.K1_open.preimage (f := fun x => g⁻¹ * x) (by fun_prop)).mem_nhds (by simp)
  have h2 : ContinuousAt (fun x => X.gauge m j g + X.raw j (g⁻¹ * x)) g := continuousAt_const.add
    (ContinuousAt.comp (f := fun x => g⁻¹ * x) ((X.isChar_K1_raw j).cont.continuousAt (G.K1_open.mem_nhds (by simp))) (by fun_prop))
  refine (h2.congr (h1.mono fun x hx => ?_)).continuousWithinAt
  simpa [G.act_K1 hx, G.η_K hg, X.gauge_K1 m hx] using (X.gauge_mul m (G.K_le_F hg) (G.K1_le_F hx) j).symm

theorem exists_gauge {c σ : GQ} (hc : c ∈ G.F) (ηc : G.η c = -1) (hσ : σ ∈ G.K) (ac : ∀ j, G.act c j = -j)
    (aσ : ∀ j, G.act σ j = -j) (c2 : ∀ j, X.raw j (c * c) = 0) (σ2 : ∀ j, X.raw j (σ * σ) = 0) :
    ∃ m, (∀ j, X.gauge m j σ = 0) ∧ ∀ j, ∀ g ∈ G.K, X.gauge m j (c * g * c⁻¹) = -X.gauge m (-j) g := by
  obtain ⟨u, hu⟩ := (TorusCoord.isUnit_two G.p_ne_two).exists_right_inv
  have e1 : ∀ j, X.raw (-j) c = X.raw j c := fun j => by simpa [X.axisCochain_mul hc hc, ac, ηc, add_neg_eq_zero] using c2 j
  have e2 : ∀ j, X.raw (-j) σ = -X.raw j σ := fun j => by
    simpa [X.axisCochain_mul (G.K_le_F hσ) (G.K_le_F hσ), aσ, G.η_K hσ, add_eq_zero_iff_eq_neg] using σ2 j
  obtain ⟨m, h1, h2⟩ : ∃ m, (∀ j, X.gauge m j σ = 0) ∧ ∀ j, X.gauge m j c = 0 := by
    refine ⟨fun j => u • (X.raw j c - X.raw j σ), fun j => funext fun i => ?_, fun j => funext fun i => ?_⟩
    · simp [gauge, aσ, G.η_K hσ, e1, e2]; linear_combination -X.raw j σ i * hu
    · simp [gauge, ac, ηc, e1, e2]; linear_combination -X.raw j c i * hu
  refine ⟨m, h1, fun j g hg => ?_⟩
  have := X.gauge_mul m (G.K_le_F (G.conj_K hc hg)) hc (-j)
  simpa [X.gauge_mul m hc (G.K_le_F hg), h2, ac, ηc] using this.symm

end Axis
end Ground
end ArtinSoluble.R.Construct
