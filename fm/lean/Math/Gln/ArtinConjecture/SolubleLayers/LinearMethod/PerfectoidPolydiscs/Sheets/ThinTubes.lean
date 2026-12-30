import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Radical.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} (Λ : Legs F) (σ : Emb p K) {I I' : Set ℝ}
namespace SheetPushforward

def outer : ℝ := (1 + Λ.B1.D.rad (Λ.t σ)) / 2

theorem lt_outer : Λ.B1.D.rad (Λ.t σ) < outer Λ σ := by have := Λ.B1.D.rad_lt (Λ.t σ); unfold outer; linarith

theorem outer_mem : outer Λ σ ∈ Set.Ioo 0 1 :=
  ⟨(norm_nonneg _).trans_lt (lt_outer Λ σ), by have := Λ.B1.D.rad_lt (Λ.t σ); unfold outer; linarith⟩

def thin (I : Set ℝ) : Set (Pt p (Hol Λ.B1.D)) :=
  {x ∈ ball Λ.B1.D (outer Λ σ) | (∀ τ ≠ σ, x (lE Λ τ) = ‖Λ.l τ (Λ.t σ)‖) ∧ x (lE Λ σ) ∈ I}

theorem isCompact_thin (h : IsClosed I) : IsCompact (thin Λ σ I) := by
  refine (isCompact_ball _ (outer_mem Λ σ).2).inter_right (.and ?_ (h.preimage (Pt.continuous_val _)))
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (Pt.continuous_val _) continuous_const

theorem isZeros : Λ.B1.D.IsZeros (fun _ => Λ.l σ) fun k : K => k • Λ.t σ := by
  have := Λ.base 0 (Nat.zero_le _) (fun _ => σ) fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  rw [Λ.T.prod_zero] at this
  exact this.zeros

variable (F) in
include F in
theorem exists_other : ∃ τ, τ ≠ σ := have := F.emb.symm.nontrivial; exists_ne σ

theorem l_smul (k : K) (y) : Λ.l σ (k • y) = cEmb σ k * Λ.l σ y := Λ.B1.q_smul ..

theorem val_dilationPullback_ell (x : Pt p _) (k : K) : x (dilationPullback Λ k (lE Λ σ)) = ‖k‖ * x (lE Λ σ) := by
  rw [actE_lE_eq_smul, Pt.smul, C.Rec.norm_emb]

theorem cpt_coord (y) : cpt Λ.B1.D y (Hol.coord _ 0 1) = Λ.B1.D.rad y := by
  simp [cpt, Disc.rad, Pi.norm_def]

theorem val_eq_of_lt {R : Type} [CommRing R] [Algebra ℂ_[p] R] {x : Pt p R} {a b : R} (h : x (a - b) < x b) : x a = x b := by
  have h1 := x.add_le (a - b) b
  have h2 := x.add_le (b - a) a
  rw [sub_add_cancel] at h1 h2
  rw [map_sub_rev] at h2
  exact (h1.trans (max_le h.le le_rfl)).antisymm ((le_max_iff.1 h2).resolve_left h.not_ge)

theorem near_cpt (y) {δ : ℝ} (h : 0 < δ) : ∀ᶠ x in 𝓝 (cpt Λ.B1.D y), x (lE Λ σ - algebraMap ℂ_[p] _ (Λ.l σ y)) < δ :=
  (Pt.continuous_val _).continuousAt.eventually (gt_mem_nhds (by simpa [cpt] using h))

section
variable {Λ σ} {x : Pt p (Hol Λ.B1.D)} {k : K}
theorem thin_spec (h : x ∈ thin Λ σ I) : x ∈ spec _ := Set.mem_biUnion (outer_mem Λ σ) h.1
theorem thin_of (h : x ∈ thin Λ σ I) (m : x (lE Λ σ) ∈ I') : x ∈ thin Λ σ I' := ⟨h.1, h.2.1, m⟩
theorem thin_mono (h : I ⊆ I') : thin Λ σ I ⊆ thin Λ σ I' := fun _ m => thin_of m (h m.2.2)

theorem val_dilationPullback_coord (h : x ∈ spec _) (hk : ‖k‖ = 1) : x (dilationPullback Λ k (Hol.coord _ 0 1)) = x (Hol.coord _ 0 1) := by
  obtain ⟨ρ, hρ, h⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨ρ', a, b⟩ := exists_between hρ.2
  refine closure_minimal ?_ (isClosed_eq (Pt.continuous_val _) (Pt.continuous_val _)) (ball_subset_closure _ hρ.1 a b h)
  rintro _ ⟨y, -, rfl⟩
  rw [Set.mem_setOf, cpt_coord, ← Λ.T.rad_unit hk y, ← cpt_coord]
  simp [cpt]

theorem comap_dilationPullback_mem_thin (h : x ∈ thin Λ σ I) (hk : ‖k‖ = 1) : x.comap (dilationPullback Λ k) ∈ thin Λ σ I := by
  have ⟨s, b⟩ := (mem_ball_iff _ (outer_mem Λ σ)).1 h.1
  refine ⟨(mem_ball_iff _ (outer_mem Λ σ)).2 ⟨mapsTo_comap_actE k s, Fin.forall_fin_one.2 ((val_dilationPullback_coord s hk).trans_le (b 0))⟩, ?_⟩
  simpa only [Pt.comap_apply, val_dilationPullback_ell, hk, one_mul] using h.2

theorem norm_l_pos {τ} (h : τ ≠ σ) : 0 < ‖Λ.l τ (Λ.t σ)‖ := norm_pos_iff.2 (mt (Λ.l_t_eq_zero σ τ).1 h)

theorem unit_of_thin (h : x ∈ thin Λ σ I) (h' : x.comap (dilationPullback Λ k) ∈ thin Λ σ I') : ‖k‖ = 1 := by
  obtain ⟨τ, ne⟩ := exists_other F σ
  have := h'.2.1 τ ne
  rwa [Pt.comap_apply, val_dilationPullback_ell, h.2.1 τ ne, mul_eq_right₀ (norm_l_pos ne).ne'] at this

theorem exists_cpt (h : x ∈ spec _) (z : x (lE Λ σ) = 0) : ∃ k : K, cpt Λ.B1.D (k • Λ.t σ) = x :=
  (zeros_eq (isZeros Λ σ)).subset ⟨h, fun _ => z⟩

theorem unit_of_cpt (h : cpt Λ.B1.D (k • Λ.t σ) ∈ thin Λ σ I) : ‖k‖ = 1 := by
  obtain ⟨τ, ne⟩ := exists_other F σ
  have := h.2.1 τ ne
  rwa [cpt, Pt.of_apply, ev_lE, l_smul, norm_mul, mul_eq_right₀ (norm_l_pos ne).ne', C.Rec.norm_emb] at this

theorem thin_nhds (hk : ‖k‖ = 1) : ∀ᶠ x in 𝓝 (cpt Λ.B1.D (k • Λ.t σ)), x ∈ spec _ → x ∈ thin Λ σ .univ := by
  have a : ∀ᶠ x in 𝓝 (cpt Λ.B1.D (k • Λ.t σ)), x (Hol.coord _ 0 1) < outer Λ σ :=
    (Pt.continuous_val _).continuousAt.eventually (gt_mem_nhds (by simp only [cpt_coord, Λ.T.rad_unit hk]; exact lt_outer Λ σ))
  filter_upwards [a, eventually_all.2 fun τ : {τ // τ ≠ σ} => near_cpt Λ τ (k • Λ.t σ) (norm_l_pos (Λ := Λ) τ.2)] with x a b s
  refine ⟨(mem_ball_iff _ (outer_mem Λ σ)).2 ⟨s, Fin.forall_fin_one.2 a.le⟩, fun τ ne => ?_, trivial⟩
  have e : x (algebraMap ℂ_[p] _ (Λ.l τ (k • Λ.t σ))) = ‖Λ.l τ (Λ.t σ)‖ := by rw [x.const, l_smul, norm_mul, C.Rec.norm_emb, hk, one_mul]
  exact (val_eq_of_lt ((b ⟨τ, ne⟩).trans_eq e.symm)).trans e

theorem cpt_thin (hk : ‖k‖ = 1) (h : 0 ∈ I) : cpt Λ.B1.D (k • Λ.t σ) ∈ thin Λ σ I :=
  thin_of ((thin_nhds hk).self_of_nhds (cpt_mem ..)) (by simpa [cpt, (isZeros Λ σ).zero 0 k] using h)
end

theorem near_zeros {P : Pt p (Hol Λ.B1.D) → Prop} {C} (hC : C ⊆ spec Λ.B1.D) (c : IsCompact C)
    (h : ∀ k : K, cpt Λ.B1.D (k • Λ.t σ) ∈ C → ∀ᶠ x in 𝓝 (cpt Λ.B1.D (k • Λ.t σ)), P x) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ C, x (lE Λ σ) ≤ r → P x := c.eventually_forall_of_forall_eventually fun x m => by
  rcases (x.nonneg (lE Λ σ)).eq_or_lt with z | z
  · obtain ⟨k, rfl⟩ := exists_cpt (hC m) z.symm
    exact ((h k m).prod_inr_nhds _).mono fun _ h _ => h
  · exact (continuousAt_fst.eventually_lt (g := fun a : ℝ × Pt p _ => a.2 (lE Λ σ)) ((Pt.continuous_val _).comp continuous_snd).continuousAt z).mono
      fun _ h l => absurd l h.not_ge

theorem thin_shrink {P : Pt p (Hol Λ.B1.D) → Prop} (h : ∀ k : K, ‖k‖ = 1 → ∀ᶠ x in 𝓝 (cpt Λ.B1.D (k • Λ.t σ)), P x) :
    ∀ᶠ r in 𝓝 0, ∀ x ∈ thin Λ σ (.Iic r), P x :=
  (near_zeros Λ σ (fun _ => thin_spec) (isCompact_thin Λ σ isClosed_univ) fun k m => h k (unit_of_cpt m)).mono
    fun _ h x m => h x (thin_of m trivial) m.2.2

theorem openIn_thin : ∀ᶠ r in 𝓝 0, ∀ I ⊆ Set.Iic r, IsOpen I → OpenIn (thin Λ σ I) (spec _) := by
  filter_upwards [thin_shrink Λ σ fun k hk => (thin_nhds hk).eventually_nhds] with r h I le o
  exact ⟨_, (isOpen_setOf_eventually_nhds (p := fun x => x ∈ spec _ → x ∈ thin Λ σ .univ)).inter (o.preimage (Pt.continuous_val (lE Λ σ))),
    Set.ext fun x => ⟨fun m => ⟨thin_spec m, h x (thin_mono le m), m.2.2⟩, fun m => thin_of (Eventually.self_of_nhds m.2.1 m.1) m.2.2⟩⟩

theorem thin_sep : ∀ᶠ r in 𝓝 0, ∀ σ σ', ∀ x ∈ thin Λ σ (.Iic r), ∀ y ∈ thin Λ σ' (.Iic r), ∀ a : ℝ,
    (∀ τ, x (lE Λ τ) = a * y (lE Λ τ)) → σ = σ' ∧ a = 1 := eventually_all.2 fun σ => eventually_all.2 fun σ' => by
  rcases eq_or_ne σ σ' with rfl | ne
  · obtain ⟨τ, ne⟩ := exists_other F σ
    refine .of_forall fun r x hx y hy a h => ⟨rfl, ?_⟩
    have := (h τ).symm
    rwa [hx.2.1 τ ne, hy.2.1 τ ne, mul_eq_right₀ (norm_l_pos ne).ne'] at this
  · filter_upwards [gt_mem_nhds (norm_l_pos (Λ := Λ) ne), gt_mem_nhds (norm_l_pos (Λ := Λ) ne.symm)] with r b b' x hx y hy a h
    rw [← hy.2.1 _ ne] at b
    rw [← hx.2.1 _ ne.symm, h] at b'
    have c : _ ≤ r := hx.2.2
    have c' : _ ≤ r := hy.2.2
    rw [h] at c
    exfalso
    rcases le_total a 1 with l | l <;> nlinarith [y.nonneg (lE Λ σ), y.nonneg (lE Λ σ')]

def tubeFn (Ψ : Kˣ → ℂ_[p]) : Pt p (Hol Λ.B1.D) → ℂ_[p] :=
  Classical.epsilon (IsTube (spec Λ.B1.D) (fun _ : Fin 1 => lE Λ σ) (cpt Λ.B1.D ∘ fun k : K => k • Λ.t σ) (ext0 Ψ))

theorem gamma_eq (Ψ r) : AlexanderSpanierDeRhamCochain.gamma Λ σ Ψ r = AlexanderSpanierDeRhamCochain.step (tubeFn Λ σ Ψ) * AlexanderSpanierDeRhamCochain.radialCocycle r (lE Λ σ) := rfl

variable {ϑ : Kˣ →ₜ* ℂ_[p]ˣ}

theorem extendZero_unitFn_eq_zero {k : K} (h : ‖k‖ ≠ 1) : ext0 (unitFn ϑ) k = 0 := by
  rcases em (IsUnit k) with ⟨u, rfl⟩ | n
  exacts [(LocalModelProperties.extendByZeroFromUnits_val ..).trans (if_neg h), LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ n]

theorem isUnit_of {k : K} (h : ‖k‖ = 1) : IsUnit k := (norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)).isUnit

variable (hϑ : IsLocallyConstant ϑ)
include hϑ

theorem smooth_unitFn : IsLocallyConstant (unitFn ϑ) := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
  filter_upwards [hϑ.eventually_eq u, ((IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 u.ne_zero)).preimage
    Units.continuous_val).mem_nhds (mem_sphere_zero_iff_norm.2 rfl)] with v a b
  rw [unitFn, a, mem_sphere_zero_iff_norm.1 b, unitFn]

theorem isCc_unitFn : IsCc (ext0 (unitFn ϑ)) := by
  have := FiniteDimensional.proper ℚ_[p] K
  have e : Units.val '' (Units.val ⁻¹' Metric.sphere (0 : K) 1) = Metric.sphere 0 1 :=
    Set.image_preimage_eq_of_subset fun k h => isUnit_of (mem_sphere_zero_iff_norm.1 h)
  have c := isCompact_sphere (0 : K) 1
  rw [← e] at c
  refine LocalModelProperties.isCc_extend Units.isOpenEmbedding_val (smooth_unitFn hϑ) (fun u h => ?_) c.isClosed c
  exact if_neg fun k => h (mem_sphere_zero_iff_norm.2 k)

theorem isTube : IsTube (spec Λ.B1.D) (fun _ : Fin 1 => lE Λ σ) (cpt Λ.B1.D ∘ fun k : K => k • Λ.t σ) (ext0 (unitFn ϑ))
    (tubeFn Λ σ (unitFn ϑ)) := Classical.epsilon_spec (exists_isTube (isZeros Λ σ) (isCc_unitFn hϑ).1 (isCc_unitFn hϑ).2)

theorem tubeFn_near (k : K) : ∀ᶠ x in 𝓝 (cpt Λ.B1.D (k • Λ.t σ)), tubeFn Λ σ (unitFn ϑ) x = ext0 (unitFn ϑ) k :=
  ((isTube Λ σ hϑ).const _ (cpt_mem ..) fun _ => by simp [cpt, (isZeros Λ σ).zero 0 k]).mono fun _ h => h.trans ((isTube Λ σ hϑ).eq k)

theorem tubeFn_out : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ spec Λ.B1.D, x (lE Λ σ) ≤ r → x ∉ thin Λ σ .univ → ∀ᶠ y in 𝓝 x, tubeFn Λ σ (unitFn ϑ) y = 0 := by
  obtain ⟨C, hC, c, z⟩ := (isTube Λ σ hϑ).supp
  have := near_zeros Λ σ (P := fun x => x ∈ spec _ → x ∉ thin Λ σ .univ → ∀ᶠ y in 𝓝 x, tubeFn Λ σ (unitFn ϑ) y = 0) hC c fun k _ => by
    by_cases hk : ‖k‖ = 1
    · exact (thin_nhds hk).mono fun x h s n => absurd (h s) n
    · exact (tubeFn_near Λ σ hϑ k).eventually_nhds.mono fun x h _ _ => by rwa [extendZero_unitFn_eq_zero hk] at h
  exact this.mono fun r h x s l n => by_cases (fun m => h x m l s n) fun m => z x ⟨s, m⟩

theorem tubeFn_in : ∀ᶠ r in 𝓝 0, ∀ x ∈ thin Λ σ (.Iic r), ∃ v : Kˣ, ∀ u : Kˣ, ‖(u : K)‖ = 1 →
    ∀ᶠ y in 𝓝 (x.comap (dilationPullback Λ u)), tubeFn Λ σ (unitFn ϑ) y = (ϑ (u * v) : ℂ_[p])⁻¹ := by
  obtain ⟨τ, ne⟩ := exists_other F σ
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ ⦃u : Kˣ⦄, dist (u : K) 1 < δ → ϑ u = ϑ 1 :=
    (Metric.nhds_basis_ball.comap (Units.val : Kˣ → K)).eventually_iff.1 (Units.isEmbedding_val₀ (G₀ := K) |>.nhds_eq_comap 1 ▸ hϑ.eventually_eq 1)
  have := thin_shrink Λ σ (P := fun x => ∃ v : Kˣ, ‖(v : K)‖ = 1 ∧ x (lE Λ τ - algebraMap ℂ_[p] _ (Λ.l τ ((v : K) • Λ.t σ))) < δ * ‖Λ.l τ (Λ.t σ)‖ ∧
      ∀ᶠ y in 𝓝 x, tubeFn Λ σ (unitFn ϑ) y = (ϑ v : ℂ_[p])⁻¹) fun k hk => by
    obtain ⟨v, rfl⟩ := isUnit_of hk
    filter_upwards [near_cpt Λ τ _ (mul_pos δ0 (norm_l_pos (Λ := Λ) ne)), (tubeFn_near Λ σ hϑ v).eventually_nhds] with x a b
    exact ⟨v, hk, a, by rwa [LocalModelProperties.extendByZeroFromUnits_val, unitFn, if_pos hk] at b⟩
  filter_upwards [this] with r h x m
  obtain ⟨v, -, a, -⟩ := h x m
  refine ⟨v, fun u hu => ?_⟩
  obtain ⟨v', n, a', b⟩ := h _ (comap_dilationPullback_mem_thin m hu)
  suffices ϑ (u * v / v') = ϑ 1 by rw [map_div, map_one, div_eq_one] at this; rwa [this]
  apply hδ
  rw [dist_eq_norm, Units.val_div_eq_div_val, div_sub_one v'.ne_zero, norm_div, n, div_one, ← C.Rec.norm_emb (cEmb τ),
    ← mul_lt_mul_iff_left₀ (norm_l_pos (Λ := Λ) ne), ← norm_mul, ← x.const]
  rw [← one_mul (x _), ← hu, ← C.Rec.norm_emb (cEmb τ), ← x.smul, ← map_neg_eq_map] at a
  refine lt_of_eq_of_lt (congrArg x ?_) ((x.add_le _ _).trans_lt (max_lt a a'))
  simp only [map_sub, AlgHom.commutes, actE_lE_eq_smul, l_smul]
  simp only [Algebra.smul_def, map_mul, map_sub, Units.val_mul]; ring

end SheetPushforward
end ArtinSoluble.L.BerkovichSpaces
