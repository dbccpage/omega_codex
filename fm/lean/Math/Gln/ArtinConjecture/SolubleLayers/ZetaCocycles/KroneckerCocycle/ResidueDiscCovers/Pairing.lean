import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PairingBound
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}

namespace Pair
variable {Z : Set (n → Af k)} {hZ : X.IsFin Z} {T : Type} {ν : T → A hZ → (Fin (dim k n) → A hZ) → ℂ_[p]}

def cst (hZ : X.IsFin Z) {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : A hZ := ⟨fun _ => c, const_stalk hZ c, .of_forall fun _ => h⟩

theorem exists_graph (h : IsUnif X Y ev) (R : ∀ t, Res (ν t)) :
    ∃ Γ : Submodule ℂ_[p] (T → ℂ_[p]), ∀ q, q ∈ Γ ↔ ∃ c F a, Par a ∧ ∀ t, q t = c * ν t F a := by
  obtain ⟨b, Q, fl, -⟩ := exists_full hZ
  have key {a} (P : Par a) F : ∃ G a', Par a' ∧ (∀ t, ν t G a' = ν t F a) ∧ ∀ᶠ x in nb hZ, ∀ i, ‖(b i).1 x‖ = 1 → ‖(a' i).1 x‖ = 1 := by
    obtain ⟨N, M, e⟩ := null h P fl one_half_pos one_half_lt_one
    have P' := ((Q.pow N).near one_half_lt_one e).1
    exact ⟨_, _, P', fun t => (R t).det P P' rfl F, eventually_all.2 fun i => (e i).mono fun x l u =>
      (norm_eq_one_of_norm_sub_lt_one (l.trans_lt one_half_lt_one)).1 (by simp [u])⟩
  refine ⟨⟨⟨⟨{q | ∃ c F a, Par a ∧ ∀ t, q t = c * ν t F a}, ?_⟩, 0, 0, b, Q, by simp⟩,
    fun d q ⟨c, F, a, P, e⟩ => ⟨d * c, F, a, P, by simp [e, mul_assoc]⟩⟩, fun _ => .rfl⟩
  rintro q q' ⟨c, F, a, P, e⟩ ⟨c', F', a', P', e'⟩
  obtain ⟨F, a, P, k, u⟩ := key P F
  obtain ⟨F', a', P', k', u'⟩ := key P' F'
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm ℂ_[p] (max ‖c‖ ‖c'‖)
  have dv {c : ℂ_[p]} (h : ‖c‖ < ‖d‖) : ∃ e, ‖e‖ ≤ 1 ∧ d * e = c := ⟨c / d,
    by simpa using div_le_one_of_le₀ h.le (norm_nonneg _), mul_div_cancel₀ _ (norm_pos_iff.1 ((norm_nonneg _).trans_lt h))⟩
  obtain ⟨⟨c, l, rfl⟩, c', l', rfl⟩ := (max_lt_iff.1 hd).imp dv dv
  have S : Par (a * a') := (Q.and (u.and u')).mono fun x h hx => (h.1 hx).imp fun i e => by simp [h.2.1 i e, h.2.2 i e]
  refine ⟨d, cst hZ l * (F * ∏ i, a' i) + cst hZ l' * (F' * ∏ i, a i), _, S, fun t => ?_⟩
  rw [(R t).add S, (R t).smul (G := cst hZ l) (c := c) S rfl, (R t).smul (G := cst hZ l') (c := c') S rfl, (R t).mul P' S, mul_comm a,
    (R t).mul P (by rwa [mul_comm]), k, k', Pi.add_apply, e, e']
  ring

theorem mem_uniformClosure_of_witt_valued (h : IsUnif X Y ev) (R : ∀ t, Res (ν t)) {V : Submodule ℂ_[p] (T → ℂ_[p])}
    (hV : ∀ F a, Par a → (∀ t, ν t F a ∈ Witt p) → (ν · F a) ∈ V) {a} (P : Par a) (F) : (ν · F a) ∈ uniformClosure V := by
  intro δ hδ
  obtain ⟨ε, h0, l⟩ := exists_between (lt_min one_pos hδ)
  obtain ⟨h1, l⟩ := lt_min_iff.1 l
  obtain ⟨b, Q, fl, W⟩ := exists_full hZ
  obtain ⟨N, M, e⟩ := null h P fl h0 h1
  have Q := Q.pow N
  obtain ⟨F', eF⟩ : ∃ F', ∀ t, ν t F' (M *ᵥ a) = ν t F a := ⟨_, fun t => (R t).det P (Q.near h1 e).1 rfl F⟩
  obtain ⟨U, hU, le, lim, bd⟩ := pick (ev_lim F')
  obtain ⟨m, c, G, hG, ap⟩ := hU.exists_witt ⟨lim, fun _ _ => trivial⟩ bd h0
  have w i : G i ∈ X.stalk (Witt p) Z := ⟨U, hU, le, (hG i).2⟩
  let g i : A hZ := ⟨_, witt_mem (w i)⟩
  refine ⟨_, V.sum_mem (t := .univ) fun i _ => V.smul_mem (c i) (hV (g i) _ Q fun t => (R t).witt Q (fun j => ?_) (w i)), fun t => ?_⟩
  · obtain ⟨U, hU, le, lim, w⟩ := W j
    have pw (N : ℕ) : X.IsLimit (X.core U) ((b j).1 ^ N) := by
      induction N with
      | zero => rw [pow_zero]; exact (hU.const_mem (R := ⊤) (c := 1) trivial).1
      | succ N ih => rw [pow_succ]; exact ih.mul lim
    exact ⟨U, hU, le, pw N, fun x hx => pow_mem (w x hx) N⟩
  have := (R t).close (F := ∑ i, cst hZ (hG i).1 * g i) (G := F') Q h0.le h1 e
    ⟨U, hU, le, fun x hx => by simpa [cst, g, norm_sub_rev] using ap x hx⟩
  have s := map_sum (AddMonoidHom.mk' (ν t · (b ^ N)) ((R t).add Q)) (fun i => cst hZ (hG i).1 * g i) .univ
  simp only [AddMonoidHom.mk'_apply, fun i => (R t).smul (G := cst hZ (hG i).1) (c := c i) Q rfl] at s
  rw [s, eF, norm_sub_rev] at this
  simpa using this.trans l.le

theorem sym_smul (h : IsUnif X Y ev) (F : A hZ) (c : ℂ_[p]) (a) {y} (hy : y ∈ Z ∩ zeroAt X.conn) (m) :
    sym ev (c • F.1) a y m = c * sym ev F.1 a y m := by
  have l := IsEventuallyNormLE.loc (F := F) F.2.2 hy
  obtain ⟨U, hU, h0, -⟩ := l.germ
  have e := h.mul ⟨U, hU, h0, TowerCechCohomology.lim_mono (hU.const_mem (R := ⊤) (c := c) trivial).1 TowerCechCohomology.etale_subset⟩ l.germ
  rw [h.const] at e
  rw [sym, sym, show ev n (fun x => (c • F.1) (y + x)) = c • ev n fun x => F.1 (y + x) from e, Disc.mul]
  simp only [Disc.coeff_smul c (h.mem l.germ), Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left,
    (Disc.hasSum_mul (Disc.mem_int.2 ⟨h.mem l.germ, l.bound h⟩) _ _).tsum_eq]
  rw [C.Rec.M.ofFun_apply]
  rw [← mul_zero c]; exact (C.Rec.M.tendsto _).const_mul c

theorem totallyBounded {J : Type} {K : Set (C.Rec.M p J)} (h : IsCompact K) : TotallyBounded (⋃ α ∈ K, Set.range α) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨s, hs, k⟩ := Metric.totallyBounded_iff.1 h.totallyBounded ε hε
  obtain ⟨t, ht, l⟩ := Metric.totallyBounded_iff.1
    (hs.isCompact_biUnion fun α _ => (C.Rec.M.tendsto α).isCompact_insert_range_of_cofinite).totallyBounded ε hε
  refine ⟨t, ht, Set.iUnion₂_subset fun α hα => Set.range_subset_iff.2 fun m => ?_⟩
  obtain ⟨β, hβ, e⟩ := Set.mem_iUnion₂.1 (k hα)
  obtain ⟨c, hc, e'⟩ := Set.mem_iUnion₂.1 (l (Set.mem_iUnion₂.2 ⟨β, hβ, .inr ⟨m, rfl⟩⟩))
  refine Set.mem_iUnion₂.2 ⟨c, hc, (dist_triangle_max _ _ _).trans_lt (max_lt ?_ e')⟩
  rw [dist_eq_norm]; exact (C.Rec.M.norm_le_iff.1 le_rfl m).trans_lt (mem_ball_iff_norm.1 e)

end Pair

open Pair in
theorem IsUnif.exists_form [DecidableEq n] [Nonempty n] (h : IsUnif X Y ev) (hW : IsWitt X ev) {Z : Set (n → Af k)} (hZ : X.IsFin Z) {μ}
    (hμ : X.IsResidue Z μ) : ∃ Λ, IsForm (Z ∩ zeroAt X.conn) Λ ∧ ∀ a, X.IsParam Z a → ∀ F ∈ X.stalk ⊤ Z, μ F a = Λ (sym ev F a) := by
  let T := ↥(Z ∩ zeroAt X.conn) × C.Rec.Pole p (Fin (dim k n))
  let ν (t : Option T) (F : A hZ) (a : Fin (dim k n) → A hZ) : ℂ_[p] :=
    t.elim (μ F.1 fun i => (a i).1) fun t => sym ev F.1 (fun i => (a i).1) t.1.1 t.2
  have R : ∀ t, Res (ν t) := Option.rec (res_mu hZ hμ) fun t => res_sym h hW hZ t.1.2 t.2
  obtain ⟨Γ, hΓ⟩ := exists_graph h R
  obtain ⟨Λ, bd, W, E⟩ := exists_ext Γ fun q m r r0 l => by
    obtain ⟨c, F, a, P, e⟩ := (hΓ q).1 m
    obtain rfl | c0 := eq_zero_or_norm_pos c
    · simpa [e]
    simp only [e, norm_mul, ← le_div_iff₀' c0] at l ⊢
    exact (R none).le_sym h hW P (by positivity) fun y hy m => l (⟨y, hy⟩, m)
  let res : ((n → Af k) → C.Rec.M p (Fin (dim k n))) →ₗ[ℂ_[p]] T → ℂ_[p] := ⟨⟨fun f t => f t.1.1 t.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨Λ ∘ₗ res, ⟨compact_et hZ, fun f hf r r0 l => bd _ ?_ r r0 fun t => C.Rec.M.norm_le_iff.1 (l _ t.1.2) t.2,
    fun f _ w => W _ fun t => w _ t.1.2 t.2⟩, fun a P F hF => ?_⟩
  · exact (totallyBounded ((compact_et hZ).image_of_continuousOn hf)).subset
      (Set.range_subset_iff.2 fun t => Set.mem_iUnion₂.2 (by exact ⟨f t.1.1, Set.mem_image_of_mem f t.1.2, t.2, rfl⟩))
  obtain ⟨c, F, rfl⟩ : ∃ (c : ℂ_[p]) (G : A hZ), c • G.1 = F := by
    have ⟨U, hU, le, l, _⟩ := hF
    obtain ⟨r, hr⟩ := l.bounded
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℂ_[p] (max 0 r)
    rw [max_lt_iff] at hc
    exact ⟨c, ⟨c⁻¹ • F, mul_stalk hZ (const_stalk hZ _) hF, U, hU, le, fun x hx => by
      simpa using inv_mul_le_one_of_le₀ ((hr x hx).trans hc.2.le) hc.1.le⟩, smul_inv_smul₀ (norm_pos_iff.1 hc.1) F⟩
  have Q : ∀ᶠ x in nb hZ, _ := P.2
  rw [mu_smul hZ hμ P F.2.1, LinearMap.comp_apply,
    show res (sym ev (c • F.1) a) = c • res (sym ev F.1 a) from funext fun t => sym_smul h F c a t.1.2 t.2, Λ.map_smul]
  exact congrArg (c * ·) (E _ (mem_uniformClosure_of_witt_valued (a := fun i => ⟨a i, P.1 i, Q.mono fun _ h => h.1 i⟩) h R
    (fun F a P w => Submodule.subset_span (by exact ⟨(hΓ _).2 ⟨1, F, a, P, by simp⟩, w⟩)) (Q.mono fun _ h => h.2) F))

end ArtinSoluble.Z.K.ResidueDiscCover
