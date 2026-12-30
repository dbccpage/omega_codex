import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.IntegralUnits
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Holomorphic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ η : Z.Twist K} {σ : Type} [Fintype σ] {γ : Z.Coords K σ} {N : Set (Place p)}
open Topology P.Disc

theorem exists_coords (h : Z.UnrOut T γ) : ∃ δ : Cl K.toSubgroup T →ₜ* Multiplicative (σ → ℤ_[p]), ∀ g, δ (toCl _ T g) = γ g := by
  refine Cl.exists_lift (fun a n => ?_) γ h
  have pos : 0 < ‖a.toAdd‖ := norm_pos_iff.2 n
  let U := IsUltrametricDist.ball_openAddSubgroup (σ → ℤ_[p]) pos
  refine ⟨⟨U.toAddSubgroup.toSubgroup, U.isOpen⟩, fun m => (mem_ball_zero_iff (a := a.toAdd).1 m).false,
    (PadicInt.exists_pow_neg_lt p pos).imp fun n lt b => mem_ball_zero_iff (a := p ^ n • b.toAdd).2 ((pi_norm_lt_iff pos).2 fun i => lt.trans_le' ?_)⟩
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem isPt_of (hT : IsLevel K T) (ν : Cl K.toSubgroup T →ₜ* (Qp p)ˣ) (h : ∀ g, ν (toCl _ T g) = χ g) : IsPt T χ :=
  (ContinuousMonoidHom.ext h : ν.comp (toCl _ T) = χ) ▸ SpreadingBranches.isPt_comp hT ν

theorem isPt_mul (hT : IsLevel K T) (a : IsPt T χ) (b : IsPt T η) : IsPt T (χ * η) ∧ IsPt T (χ / η) := by
  obtain ⟨f, a⟩ := PointsOnArcs.descend a
  obtain ⟨h, b⟩ := PointsOnArcs.descend b
  exact ⟨isPt_of hT (f * h) fun g => congr($(a g) * $(b g)), isPt_of hT (f / h) fun g => congrArg₂ (· / ·) (a g) (b g)⟩

theorem isPt_tw (hT : IsLevel K T) (a : IsPt T χ) (h : Z.UnrOut T γ) (ξ : P.Chars p σ) : IsPt T (χ * ξ.comp γ) :=
  (exists_coords h).elim fun δ e => (isPt_mul hT a (isPt_of (χ := ξ.comp γ) hT (ξ.comp δ) fun g => congrArg ξ (e g))).1

theorem locSub_open (g) : IsOpen (B.locSub g K : Set (Γ p)) := K.isOpen.preimage (B.dec g).continuous

theorem twist_weight_mul (g) : B.wt (χ * η) g = B.wt χ g + B.wt η g :=
  .trans (P.wt_congr (locSub_open (B := B) (K := K) g) (μ := B.locChar (χ * η) g) (ν := B.locChar χ g * B.locChar η g)
    fun s (m : B.dec g s ∈ K) => by simp [B.locChar_eq _ m])
    (P.wt_mul (locSub_open g) (B.isChar_locChar χ g) (B.isChar_locChar η g))

theorem weight_eq_zero_of_trivial_on_decomposition (h : ∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, ↑g ∈ w.D → χ g = 1) (g) : B.wt χ g = 0 :=
  P.wt_of_finOrder (locSub_open (B := B) (K := K) g) (μ := B.locChar χ g) fun s (m : B.dec g s ∈ K) => by
    rw [B.locChar_eq _ m, h _ (B.place_mem g) _ (B.dec_mem_D g s)]; exact .one

theorem wt_frame (fixed : IsFixedField K.toSubgroup) (fr : Frame t K) (i s) : P.wt (fr.loc χ i) s = B.wt χ (toAbsoluteGalois p (B.dec 1 s * fr.base i)) := by
  have : P.wt (fun x => fr.loc χ i (s⁻¹ * x * s)) 1 = P.wt (fr.loc χ i) s :=
    (P.wtHom_conj (l := fun g => P.padicLogarithm (fr.loc χ i g).1) s).trans (by rw [one_mul]; rfl)
  have e (x) : decAt B (fr.base i) (s⁻¹ * x * s) = decAt B (B.dec 1 s * fr.base i) x := by simp [decAt, mul_assoc]
  simp only [← this, Frame.loc, e, B.wt_def]
  generalize B.dec 1 s * fr.base i = b
  refine P.wt_congr (locSub_open (B := B) (K := K) (toAbsoluteGalois p b)) fun x (m : B.dec _ x ∈ K) => ?_
  let n : K.toSubgroup := ⟨b⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p b), fixed _ (by simp)⟩
  have e : decAt B b x = (n * ⟨_, m⟩ * n⁻¹).1 := by
    have := B.dec_mul_left 1 (toAbsoluteGalois p b) x
    rw [one_mul] at this
    simp [n, this, decAt, mul_assoc]
  have k (g : K.toSubgroup) : inK K.toSubgroup g = g := by simp [inK]
  simp only [B.locChar_eq _ m, e, k, map_mul, map_inv, mul_inv_cancel_comm]

theorem embeddings_mem_E_and_conj_notMem_E (ind : F.Induces τ) {g} : (g ∈ F.embeddingsOver₂ τ → g ∈ B.E) ∧ (g ∈ F.embeddingsOver₂ (Qb.conj * τ) → g ∉ B.E) := by
  have : τ ∈ B.E := by
    obtain ⟨h, m, e⟩ := ind
    have v := F.v_mem
    simp only [B.placesOf_eq, Set.image_singleton, Set.mem_singleton_iff] at e v
    refine (Zeta.Flip.Join.mem_P.1 ?_).2 rfl
    rw [← e, v, ← inv_inv h, ← B.inducedPlace_mul]
    exact Zeta.Flip.Join.mem_P.2 (iff_of_true (mul_mem F.τ₀_mem (inv_mem (F.le_E m))) rfl)
  exact ⟨fun h => by simpa using mul_mem this (F.le_E h), fun h m => B.imaginary (by simpa using mul_mem (mul_mem m (inv_mem (F.le_E h))) (inv_mem this))⟩

theorem mem_embeddings_of_mem_typ (fr : Frame (.flip F τ) K) (i s) :
    (fr.place i ∈ above p (B.P false) → s ∉ fr.typ i → toAbsoluteGalois p (B.dec 1 s * fr.base i) ∈ F.embeddingsOver₂ τ) ∧
    (fr.place i ∉ above p (B.P false) → s ∈ fr.typ i → toAbsoluteGalois p (B.dec 1 s * fr.base i) ∈ F.embeddingsOver₂ (Qb.conj * τ)) := by
  have : fr.place i ∈ above p (B.P false) ↔ toAbsoluteGalois p (B.dec 1 s * fr.base i) ∈ B.type false :=
    .trans (by rw [Zeta.Flip.Join.toAbsoluteGalois_dec_mul_base, Zeta.Flip.Join.inducedPlace_loc]; exact base_mem_above) Zeta.Flip.Join.mem_P
  rw [this]
  exact ⟨fun a b => by_contra fun n => b (.inl ⟨a, n⟩), fun a b => Or.resolve_left b fun h => a h.1⟩

variable (N T) in
def nice (X : Set (Z.Twist K)) : Subalgebra (𝕌 p) (Z.Twist K → 𝕌 p) where
  carrier := {y | Nice N T X y}
  algebraMap_mem' c := ⟨fun _ _ _ _ _ _ => (P.hol (𝕌 p) _).algebraMap_mem c, fun _ _ σ _ _ _ => (boundedSeriesFunctions p σ).algebraMap_mem c⟩
  add_mem' a b := ⟨fun χ h σ _ γ u => (P.hol (𝕌 p) _).add_mem (a.1 χ h σ γ u) (b.1 χ h σ γ u), fun χ h σ _ γ u => (boundedSeriesFunctions p σ).add_mem (a.2 χ h σ γ u) (b.2 χ h σ γ u)⟩
  mul_mem' a b := ⟨fun χ h σ _ γ u => (P.hol (𝕌 p) _).mul_mem (a.1 χ h σ γ u) (b.1 χ h σ γ u), fun χ h σ _ γ u => (boundedSeriesFunctions p σ).mul_mem (a.2 χ h σ γ u) (b.2 χ h σ γ u)⟩

theorem bounded_le_nice {X : Set (Z.Twist K)} (h : ∀ χ ∈ X, IsPt T χ) : boundedHolomorphicSubalgebra₂ K T ≤ nice T N X := fun _ b =>
  ⟨fun χ m σ _ γ u => (b χ (h χ m) σ γ u).elim fun _ k => k.1.holOn.congr fun ξ _ => (k.2 ξ).symm,
    fun χ m σ _ γ u => b χ (h χ m) σ γ (u.mono Set.diff_subset)⟩

theorem exists_pull (le : K ≤ L) (k : S ⊆ T) (ψ : Z.Twist K) {X : Set (Z.Twist K)} {Y : Set (Z.Twist L)} (h : ∀ χ ∈ Y, ψ * χ.comp (Z.incl le) ∈ X) :
    ∃ f : nice T N X →+* nice S N Y, ∀ χ, (atPt χ).comp f = atPt (ψ * χ.comp (Z.incl le)) := by
  have e (χ : Z.Twist L) {σ : Type} (γ : Z.Coords L σ) (ξ : P.Chars p σ) :
    ψ * (χ * ξ.comp γ).comp (Z.incl le) = ψ * χ.comp (Z.incl le) * ξ.comp (γ.comp (Z.incl le)) := (mul_assoc ψ (χ.comp _) (ξ.comp (γ.comp _))).symm
  suffices ∀ y : nice T N X, Nice N S Y fun χ => y.1 (ψ * χ.comp (Z.incl le)) from
    ⟨⟨⟨⟨fun y => ⟨_, this y⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  refine fun y => ⟨fun χ m σ _ γ u => ?_, fun χ m σ _ γ u => ?_⟩ <;> simp only [e]
  · exact (y.2.1 _ (h χ m) σ (γ.comp _) fun w n g => u w (mt (k ·) n) (Z.incl le g)).mono fun ξ m => (congrArg (· ∈ X) (e χ γ ξ)).mp (h _ m)
  · exact y.2.2 _ (h χ m) σ (γ.comp _) fun w n g => u w (fun m => n ⟨k m.1, m.2⟩) (Z.incl le g)

variable (F τ T) in
def hyper (χ : Z.Twist K) : Set (Z.Twist K) := {ψ | IsPt T ψ ∧ ∀ g ∈ both F τ, B.wt ψ g = B.wt χ g}

theorem conv_tsum {c : ℕ → 𝕌 p} (null : Tendsto c atTop (𝓝 0)) {s : ℕ → MvPowerSeries σ (𝕌 p)} {r M : ℝ} (r0 : 0 < r) (conv : ∀ i, P.ConvOn r (s i))
    (le : ∀ i m, ‖(s i).coeff m‖ * r ^ m.degree ≤ M) {a : MvPowerSeries σ (𝕌 p)} (ha : ∀ m, a.coeff m = ∑' i, (s i).coeff m * c i) :
    P.ConvOn r a ∧ ∀ ξ : P.Chars p σ, (∀ j, ‖P.coord ξ j‖ ≤ r) → ∑' i, P.ev (s i) ξ * c i = P.ev a ξ := by
  have fin (ε : ℝ) (h : 0 < ε) : {x : ℕ × (σ →₀ ℕ) | ε ≤ ‖(s x.1).coeff x.2 * c x.1‖ * r ^ x.2.degree}.Finite := by
    rw [← Nat.cofinite_eq_atTop] at null
    refine ((eventually_cofinite.1 ((null.norm.const_mul M).eventually_lt_const (u := ε) (by simpa))).biUnion fun i _ =>
      (eventually_cofinite.1 (((conv i).mul_const ‖c i‖).eventually_lt_const (u := ε) (by simpa))).image (Prod.mk i)).subset fun x k => ?_
    rw [Set.mem_setOf, norm_mul, mul_right_comm] at k
    exact Set.mem_biUnion (x := x.1) (k.trans (mul_le_mul_of_nonneg_right (le ..) (norm_nonneg _))).not_gt ⟨x.2, k.not_gt, rfl⟩
  refine ⟨NormedAddGroup.tendsto_nhds_zero.2 fun ε h => ((fin _ (half_pos h)).image Prod.snd).eventually_cofinite_notMem.mono fun m n => ?_, fun ξ h => ?_⟩
  · rw [Real.norm_of_nonneg (by positivity), ha]
    exact (half_lt_self h).trans_le' ((le_div_iff₀ (pow_pos r0 _)).1 (IsUltrametricDist.norm_tsum_le_of_forall_le fun i =>
      (le_div_iff₀ (pow_pos r0 _)).2 (le_of_not_ge fun k => n ⟨(i, m), k, rfl⟩)))
  simp only [ev_eq, ha, ← tsum_mul_right, mul_right_comm _ (mon _ ξ _)]
  refine (Summable.tsum_comm (f := fun i m => (s i).coeff m * c i * mon (𝕌 p) ξ m) (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (NormedAddGroup.tendsto_nhds_zero.2 fun ε e => (fin ε e).eventually_cofinite_notMem.mono fun x n => (not_le.1 n).trans_le' (norm_mul_le_of_le le_rfl ?_)))).symm
  simp only [mon, norm_prod, norm_pow, norm_algebraMap', Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr; exact h _

theorem ev_measure (μ : (Multiplicative (σ → ℤ_[p]) → Qp p) →ₗ[Qp p] 𝕌 p) {M : ℝ} (h : ∀ f, Continuous f → (∀ g, ‖f g‖ ≤ 1) → ‖μ f‖ ≤ M)
    {a : MvPowerSeries σ (𝕌 p)} (ha : ∀ m, a.coeff m = μ (D.BoundaryPointRing.mahler m)) {c : Qp p} (lt : M < ‖c‖) :
    (∀ m, ‖a.coeff m‖ ≤ ‖c‖) ∧ ∀ ξ : P.Chars p σ, P.ev a ξ = μ fun g => ξ g := by
  have c0 : 0 < ‖c‖ := ((norm_nonneg _).trans (h 0 continuous_const (by simp))).trans_lt lt
  have : D.BoundaryPointRing.IsMeasure (c⁻¹ • μ) := fun f co r le => by
    obtain ⟨g, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty co.norm.continuousOn
    replace m : ∀ x, ‖f x‖ ≤ ‖f g‖ := isMaxOn_univ_iff.1 m
    rw [show f = f g • fun x => f x / f g from funext fun x => (mul_div_cancel_of_imp' fun z => by simpa [z] using m x).symm, map_smul, norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (le g)
    rw [LinearMap.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ c0]
    exact (h _ (co.div_const _) fun x => by rw [norm_div]; exact div_le_one_of_le₀ (m x) (norm_nonneg _)).trans lt.le
  refine ⟨fun m => ?_, fun ξ => smul_right_injective _ (inv_ne_zero (norm_pos_iff.1 c0)) (.trans ?_ (this.ev_series ξ))⟩
  · rw [← inv_mul_le_one₀ c0, ← norm_inv, ← norm_smul, ha]; exact this.norm_coeff m
  · simp only [ev_eq, ← tsum_const_smul'', ← smul_mul_assoc, ha]; rfl

variable {𝒞 : Z.Coeffs B} {A : Type} [CommRing A] {X : Z.Family B K A} {k : GQ → Finset ℤ} {a : GQ → ℤ} (Θ : Z.Flipped X 𝒞 F k) {y : A →+* 𝒞.C}
  (hy : 𝒞.emb.comp y ∈ X.pts)
include hy

theorem isLin_of_pt : X.IsLin 𝒞 y := by
  have := X.isLocalRing; have := X.isNoetherianRing
  have : IsUltrametricDist 𝒞.C := .of_normedAlgebra (Qp p)
  have lt (a) (m : a ∈ IsLocalRing.maximalIdeal A) : ‖y a‖ < 1 := (𝒞.norm_emb _).symm.trans_lt (X.norm_lt _ hy a m)
  refine ⟨inferInstance, map_add y, fun a b c h => by rw [map_mul, 𝒞.emb.injective (h _ hy)]; rfl, fun r r0 => ?_⟩
  let I : Ideal A := ⟨⟨⟨{a | ∀ b, ‖y (b * a)‖ ≤ r}, fun h k b => by
    rw [mul_add, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h b) (k b))⟩, by simp [r0.le]⟩, fun c a h b => mul_assoc b c a ▸ h _⟩
  refine (Ideal.exists_pow_le_of_le_radical_of_fg (J := I) (fun a m => ?_) (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A))).imp
    fun n h a m => by simpa using h m 1
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one r0 (lt a m)
  refine ⟨n + 1, fun b => .trans ?_ h.le⟩
  rw [pow_succ', ← mul_assoc, map_mul, norm_mul, map_pow, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (lt _ (Ideal.mul_mem_left _ _ m)).le

theorem e_null : Tendsto (fun i => 𝒞.emb (y (Θ.e i))) atTop (𝓝 0) := by
  simpa only [NormedAddGroup.tendsto_nhds_zero, 𝒞.norm_emb] using (isLin_of_pt hy).null Θ

omit hy in
theorem emb_val (f) : 𝒞.emb (Θ.val y τ T χ f) = ∑' i, 𝒞.emb (Θ.θ i τ T fun g => χ g * f g) * 𝒞.emb (y (Θ.e i)) := by
  have := 𝒞.bd.complete
  simp only [← map_mul 𝒞.emb]
  exact (AddMonoidHomClass.isometry_of_norm _ 𝒞.norm_emb).isClosedEmbedding.map_tsum _

variable (hT : IsLevel K T) (h0 : X.S₀ ⊆ T)
include hT h0

theorem theta_series (hχ : F.InComp k τ T a χ) (u : Z.UnrOut (T \ F.mix) γ) : P.Bdd ((Θ.series y τ T χ γ).map 𝒞.emb) ∧
    ∀ ξ : P.Chars p σ, 𝒞.emb (Θ.val y τ T (χ * ξ.comp γ) 1) = P.ev ((Θ.series y τ T χ γ).map 𝒞.emb) ξ := by
  obtain ⟨M, h⟩ := Θ.hol τ T hT h0 Empty 1 χ a (fun _ _ _ _ => rfl) 2⁻¹ (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm (Qp p) M
  obtain ⟨δ, hδ⟩ := exists_coords u
  obtain ⟨s, hs⟩ : ∃ s : ℕ → MvPowerSeries σ (𝕌 p), ∀ i m, (s i).coeff m = 𝒞.emb (Θ.θ i τ T fun g => χ g * Z.binom γ m g) := ⟨fun _ _ => _, fun _ _ => rfl⟩
  have E (i : ℕ) := ev_measure (M := M) ((⟨𝒞.emb, 𝒞.emb_alg⟩ : 𝒞.C →ₐ[Qp p] 𝕌 p).toLinearMap ∘ₗ Θ.θ i τ T ∘ₗ .pi fun g => (χ g).1 • .proj (γ g)) (fun f co le => by
    obtain ⟨s, -, b, e⟩ := h i (f ∘ δ) (co.comp δ.continuous) fun _ => le _
    specialize e 1
    rw [show χ * (1 : P.Chars p Empty).comp (1 : Z.Coords K Empty) = χ from mul_one χ, P.ev, P.sumAt, tsum_eq_single 0 fun _ h => (h (Subsingleton.elim _ _)).elim] at e
    simp only [Function.comp, hδ] at e
    exact ((𝒞.norm_emb _).trans (congrArg norm (e hχ isEmptyElim))).trans_le (by simpa using b 0)) (hs i) hc
  have co (m) : ((Θ.series y τ T χ γ).map 𝒞.emb).coeff m = ∑' i, (s i).coeff m * 𝒞.emb (y (Θ.e i)) := by simp only [hs]; exact emb_val Θ _
  obtain ⟨d, hd⟩ := (e_null Θ hy).norm.bddAbove_range
  refine ⟨⟨‖c‖ * d, fun m => co m ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun i => norm_mul_le_of_le ((E i).1 m) (hd ⟨i, rfl⟩)⟩, fun ξ => ?_⟩
  obtain ⟨r, r0, r1, le, -⟩ := P.PolydiscHolomorphic.exists_radius ξ ξ
  rw [emb_val, ← (conv_tsum (e_null Θ hy) r0 (fun i => P.Bdd.convOn ⟨_, (E i).1⟩ r0 r1)
    (fun i m => (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r0.le r1.le)).trans ((E i).1 m)) co).2 ξ le]
  exact tsum_congr fun i => by simp only [(E i).2, Pi.one_apply, mul_one]; rfl

theorem theta_nice {Y : Set (Z.Twist K)} (hY : ∀ χ ∈ Y, F.InComp k τ T a χ) : (fun χ => 𝒞.emb (Θ.val y τ T χ 1)) ∈ nice T F.mix Y := by
  refine ⟨fun χ _ σ _ γ u r r0 r1 => ?_, fun χ m σ _ γ u => ⟨_, theta_series Θ hy hT h0 (hY χ m) u⟩⟩
  obtain ⟨M, h⟩ := Θ.hol τ T hT h0 σ γ χ a u r r0 r1
  choose s conv le e using fun i => h i 1 continuous_const (by simp)
  obtain ⟨c, v⟩ := conv_tsum (e_null Θ hy) (s := fun i => (s i).map 𝒞.emb) (M := M) r0 (by simpa [P.ConvOn, 𝒞.norm_emb] using conv)
    (by simpa [𝒞.norm_emb] using le) (a := fun _ => _) fun _ => rfl
  refine ⟨_, c, fun ξ m l => (emb_val Θ _).trans (.trans (tsum_congr fun i => congrArg (· * _) ?_) (v ξ l))⟩
  exact (congrArg _ (e i ξ (hY _ m) l)).trans (Spread.ev_map (⟨𝒞.emb, 𝒞.emb_alg⟩ : 𝒞.C →ₐ[Qp p] 𝕌 p) 𝒞.norm_emb (.inl 𝒞.bd.complete)).symm

end ArtinSoluble.C.Mix.HolomorphicIdentity
