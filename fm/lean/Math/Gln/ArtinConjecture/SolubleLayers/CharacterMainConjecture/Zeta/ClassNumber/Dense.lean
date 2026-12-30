import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.LocalUnits
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.StrongApproximation
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Z PadicHodge Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (B : Base p) (F : IntermediateField ℚ Qb) (g : GQ) {H : Subgroup (Γ p)}

def em : F →+* Qp p := (B.emb g).comp (algebraMap F Qb)

theorem mem_locGrp {s : Γ p} : s ∈ locGrp B F g ↔ ∀ x, s (em B F g x) = em B F g x :=
  forall_congr' fun x : F => (B.emb g).injective.eq_iff.symm.trans (Eq.congr_left (B.emb_loc g s x))

theorem mem_closure {y : Qp p} (h : ∀ s ∈ locGrp B F g, s y = y) : y ∈ closure (.range (em B F g)) := by
  let E := (em B F g).fieldRange.topologicalClosure
  let L : IntermediateField ℚ_[p] (Qp p) := E.toIntermediateField fun a =>
    (Padic.denseRange_ratCast p).induction_on a (isClosed_closure.preimage (continuous_algebraMap _ _)) fun q => by
      rw [map_ratCast]; exact SubfieldClass.ratCast_mem E q
  change y ∈ L
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact fun s => h s ((mem_locGrp B F g).2 fun x => s.2 ⟨_, subset_closure ⟨x, rfl⟩⟩)

theorem finite_fixed (ho : IsOpen (H : Set (Γ p))) : FiniteDimensional ℚ_[p] (IntermediateField.fixedField H) :=
  (InfiniteGalois.isOpen_iff_finite _).1 (Subgroup.isOpen_mono ((IntermediateField.le_iff_le _ _).1 le_rfl) ho)

theorem isCompact_units (ho : IsOpen (H : Set (Γ p))) : IsCompact (.range fun u : units H => u.1.1) := by
  have := finite_fixed ho
  have := FiniteDimensional.proper ℚ_[p] (IntermediateField.fixedField H)
  convert (isCompact_sphere (0 : IntermediateField.fixedField H) 1).image continuous_subtype_val
  ext y; constructor
  · rintro ⟨u, rfl⟩; exact ⟨⟨u.1, fun s => u.2.2 s s.2⟩, mem_sphere_zero_iff_norm.2 u.2.1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    exact ⟨⟨.mk0 u.1 (norm_pos_iff.1 (by simp [this])), this, fun s hs => u.2 ⟨s, hs⟩⟩, rfl⟩

theorem exists_root (ho : IsOpen (H : Set (Γ p))) {N : ℕ} (hN : N ≠ 0) :
    ∃ δ > 0, ∀ u : units H, ‖u.1.1 - 1‖ < δ → ∃ w, w ^ N = u := by
  have := finite_fixed ho
  let L := IntermediateField.fixedField H
  let _ : NontriviallyNormedField L := .ofNormNeOne ⟨p, by simp [hp.1.ne_zero], (P.Log.norm_p_lt (p := p)).ne⟩
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  have := (hasStrictDerivAt_pow N (1 : L)).map_nhds_eq (by simpa)
  rw [one_pow] at this
  obtain ⟨δ, δ0, h⟩ := Metric.mem_nhds_iff.1 (this.ge range_mem_map)
  refine ⟨δ, δ0, fun u hu => ?_⟩
  obtain ⟨w, e⟩ := @h ⟨u.1, fun s => u.2.2 s s.2⟩ (mem_ball_iff_norm.2 hu)
  have e : w.1 ^ N = u.1.1 := congrArg Subtype.val e
  have : ‖w.1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 (by rw [← norm_pow, e, u.2.1])
  exact ⟨⟨.mk0 w.1 (norm_pos_iff.1 (by simp [this])), this, fun s hs => w.2 ⟨s, hs⟩⟩, Subtype.ext (Units.ext e)⟩

variable {B F g}

theorem exists_unit (e : locGrp B F g = H) {x : Fˣ} (h : ‖em B F g x‖ = 1) : ∃ u : units H, u.1.1 = em B F g x :=
  ⟨⟨.map (em B F g).toMonoidHom x, h, fun _ hs => (mem_locGrp B F g).1 (e ▸ hs) x⟩, rfl⟩

variable [NumberField F]

theorem coe_em (x : F) : (em B F g x : ℂ_[p]) = B.ι (Zeta.emb F g x) := B.coe_emb g x

theorem norm_em_le {x y : F} : ‖em B F g x‖ ≤ ‖em B F g y‖ ↔ (pl F (B.inducedPlace g)).valuation F x ≤ (pl F (B.inducedPlace g)).valuation F y := by
  rw [← norm_emb_le_iff, ← coe_em, ← coe_em, PadicComplex.norm_extends, PadicComplex.norm_extends]

theorem norm_em_eq {x : Fˣ} : ‖em B F g x‖ = 1 ↔ ord (pl F (B.inducedPlace g)) x = 0 := by
  rw [HeckeSeries₂.ord_eq_zero _ x.ne_zero, show (1 : ℝ) = ‖em B F g 1‖ by simp, le_antisymm_iff, norm_em_le, norm_em_le, ← le_antisymm_iff, map_one]

theorem near_iff {x : F} {M : ℕ} : Near {pl F (B.inducedPlace g)} M x 1 ↔ ‖em B F g x - 1‖ ≤ ‖(M : Qp p)‖ := by simp [Near, ← norm_em_le]

variable {A : Type} [CommGroup A] [Finite A]

theorem exists_smooth (ho : IsOpen (H : Set (Γ p))) (e : locGrp B F g = H) (b : units H →* A) :
    ∃ r : Fˣ →* A, SmoothAt (pl F (B.inducedPlace g)) r ∧ ∀ (x : Fˣ) (u : units H), u.1.1 = em B F g x → r x = b u := by
  obtain ⟨r, hr⟩ : ∃ r : Fˣ →* A, ∀ (x : Fˣ) (u : units H), u.1.1 = em B F g x → r x = b u := by
    let o : Fˣ →* Multiplicative ℤ := .mk' (fun x => .ofAdd (ord (pl F (B.inducedPlace g)) x)) fun x y => HeckeSeries₂.ord_mul _ x.ne_zero y.ne_zero
    obtain ⟨π, hπ : (o π).toAdd = 1⟩ := HeckeSeries₂.ord_surj (pl F (B.inducedPlace g)) 1
    let φ : Fˣ →* Fˣ := .id _ / (zpowersHom _ π).comp o
    choose U hU using fun x => exists_unit e (norm_em_eq.2 (show (o (φ x)).toAdd = 0 by simp [φ, hπ]))
    refine ⟨b.comp (.mk' U fun x y => by ext; simp [hU]), fun x u k => congrArg b ?_⟩
    have : (o x).toAdd = 0 := norm_em_eq.1 (k ▸ u.2.1)
    ext; simp [hU, k, φ, this]
  obtain ⟨δ, δ0, h⟩ := exists_root ho (Nat.card_pos (α := A)).ne'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min δ0 one_pos) (P.Log.norm_p_lt (p := p))
  refine ⟨r, ⟨p ^ k, pow_pos hp.1.pos k, fun x hx => ?_⟩, hr⟩
  rw [near_iff, Nat.cast_pow, norm_pow] at hx
  have := lt_min_iff.1 (hx.trans_lt hk)
  obtain ⟨u, hu⟩ := exists_unit e (P.Log.norm_eq_one this.2)
  obtain ⟨w, hw⟩ := h u (hu ▸ this.1)
  rw [hr x u hu, ← hw, map_pow, pow_card_eq_one']

omit [Finite A] in
theorem smooth_pow (e : locGrp B F g = H) {r : Fˣ →* A} (h : SmoothAt (pl F (B.inducedPlace g)) r) {x : Fˣ} {w : units H}
    (k : w.1.1 ^ Nat.card A = em B F g x) : r x = 1 := by
  obtain ⟨M, M0, h⟩ := h
  have : ∀ᶠ y in 𝓝 w.1.1, ‖y ^ Nat.card A / em B F g x - 1‖ < ‖(M : Qp p)‖ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [k, M0.ne'])
  obtain ⟨_, ⟨a, b⟩, y, rfl⟩ := mem_closure_iff_nhds.1 (mem_closure B F g fun s hs => w.2.2 s (e ▸ hs)) _
    (this.and (eventually_ne_nhds w.1.ne_zero))
  simpa using h (Units.mk0 y (by simpa using b) ^ Nat.card A / x) (near_iff.2 (by simpa using a.le))

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
