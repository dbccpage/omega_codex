import Gln.GaussianModel.AllRanks.Variety.Amalgam

namespace FormsAsCovers.Cover.Model
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable (K F E : Type) [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E]

theorem exists_characters : ∃ (I : Type) (U : Ultrafilter I) (_ : GaussianFoundations.Unbounded (U : Filter I)) (χ : I → E → ℚ), (∀ φ ψ, ∀ᶠ i in U, χ i (φ + ψ) = χ i φ * χ i ψ) ∧
    (∀ i, χ i 0 = 1) ∧ ∀ (S : Finset E) (c : S → ℚ), (∀ᶠ i in U, ∑ k, χ i k.1 * c k = 0) → c = 0 := by
  classical
  choose χ add zero ind using fun s : Finset E => exists_character (span ℚ (s : Set E))
  choose π inv using fun s : Finset E => (span ℚ (s : Set E)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨U, iff⟩ : ∃ U : Ultrafilter (Finset E × ℕ), ∀ p : Finset E × ℕ → Prop,
      (∀ᶠ i in U, p i) ↔ ∀ᶠ s in Ultrafilter.of (atTop : Filter (Finset E)), ∀ᶠ n in hyperfilter ℕ, p (s, n) :=
    ⟨(Ultrafilter.of atTop).bind fun s => (hyperfilter ℕ).map (s, ·), fun _ => .rfl⟩
  refine ⟨_, U, ⟨Prod.snd, fun S m => (iff (·.2 ∈ S)).2 (.of_forall fun _ => Nat.hyperfilter_le_atTop m)⟩, fun i φ => χ i.1 i.2 (π _ φ),
    fun φ ψ => (iff _).2 (.of_forall fun s => by simpa only [map_add] using add s (π s φ) (π s ψ)), by simp [zero], fun S c h => ?_⟩
  obtain ⟨s, h, le : S ⊆ s⟩ := (((iff _).1 h).and (Ultrafilter.of_le _ (eventually_ge_atTop S))).exists
  have back {φ} (m : φ ∈ S) : (π s φ).1 = φ := congrArg Subtype.val (LinearMap.congr_fun (inv s) ⟨φ, subset_span (le m)⟩)
  obtain ⟨c, rfl⟩ := Subtype.val_injective.surjective_comp_right c
  replace h := ind s (S.image (π s)) (c ·.1.1) <| h.mono fun i e => by
    rw [Finset.sum_coe_sort _ fun k => χ s i k * c k.1, Finset.sum_image fun _ a _ b e => by rw [← back a, e, back b], ← S.sum_coe_sort]
    simpa [back] using e
  exact funext fun k => by simpa [back] using congrFun h ⟨_, Finset.mem_image_of_mem _ k.2⟩

theorem exists_many [HasPoints K F] [Algebra ℚ F] : ∃ (G : Type) (_ : OpField G) (_ : Consts K G) (_ : Consts F G) (x : AddChar E G), HasPoints K G ∧
    (∀ a, emb F G (emb K F a) = emb K G a) ∧ (∀ (g : 𝔖) φ, g • x φ = x φ) ∧ ∀ (S : Finset E) (a : E → F) (y : G),
      .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S)) (ideal F y) + S.card * .ofReal ‖y‖ := by
  classical
  obtain ⟨I, U, _, χ, add, zero, ind⟩ := exists_characters E
  obtain ⟨G, _, _, i, _, pts, scalar, lift⟩ := exists_serves ((Power.diag U).comp (emb K F))
  obtain ⟨f, hf, cf⟩ := lift F (Power.diag _) fun _ => rfl
  let _ : Consts F G := ⟨f⟩
  have this φ : ∃ x : G, (∀ g : 𝔖, g • x = x) ∧ Rep (fun ω => algebraMap ℚ F (χ ω φ)) (i x) := by
    have e (g : 𝔖) q : g • algebraMap ℚ F q = algebraMap ℚ F q := (MulSemiringAction.toRingHom 𝔖 F g).map_rat_algebraMap q
    obtain ⟨s, r⟩ : ∃ s : Power F U, Rep (fun ω => algebraMap ℚ F (χ ω φ)) s := ⟨_, .of_fixed fun g => funext fun _ => e g _, rfl⟩
    have fix (g : 𝔖) := ((r.smul g).eq_iff r).2 (by simp [e])
    obtain ⟨x, rfl⟩ := scalar s fix
    exact ⟨x, fun g => i.injective (by simp [fix]), r⟩
  choose x fix rep using this
  refine ⟨G, _, _, ⟨f⟩, ⟨x, i.injective ((((rep 0).eq_iff .one).2 (by simp [zero])).trans (map_one i).symm), fun φ ψ => i.injective <|
    (((rep _).eq_iff ((rep φ).mul (rep ψ))).2 (tendsto_nhds_of_eventually_eq ((add φ ψ).mono fun _ e => by simp [e]))).trans (map_mul ..).symm⟩,
    .of_power i pts, cf, fun g φ => fix φ g, fun S a y => ?_⟩
  let L := comb F fun k : S => x k
  refine le_trans (by simp [Mx.Rk_pi_bot, ENNReal.ofReal_sum_of_nonneg, S.sum_attach fun k => ‖a k‖ₑ]) <|
    (Rk.triangle (.pi univ fun k : S => img (a k)) ((ideal F y).comap L) ⊥).trans (add_le_add ?_ (Rk.le_of_fg fun Z l g => ?_))
  · rw [← Rk.map_left, ← Submodule.iSup_map_single]
    exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.map_le_iff_le_comap.2
      (img_le.2 (Submodule.mem_comap.2 (Submodule.mem_comap.2 (subset_span ⟨k, k.2, by simp [L, Pi.single_apply, apply_ite]⟩))))))
  obtain ⟨m, c, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  refine ge_of_tendsto (x := 𝓝[>] ‖y‖) (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (by simp)) (eventually_mem_nhdsWithin.mono fun t lt => ?_)
  obtain ⟨T, large, h⟩ := (Rep.eventually_dvd (t := t) (fun b => .sum fun k : S => (rep k).mul (.const (c b k))) (exists_rep (i y)).choose_spec
    (fun b => by simpa [L, ← hf] using! map_dvd i (l (subset_span ⟨b, rfl⟩))) (by simpa)).exists_mem
  choose z small d using fun ω : T => h ω ω.2
  obtain ⟨β, ω, -, sp, li⟩ := exists_linearIndependent' ℚ fun (ω : T) (k : S) => χ ω k
  have := li.finite
  have := Fintype.ofFinite β
  have top : span ℚ (range fun (ω : T) (k : S) => χ ω k) = ⊤ := by_contra fun n => by
    obtain ⟨u, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have := ind S (fun k => u fun l => if k = l then 1 else 0) (mem_of_superset large fun ω m => (u.pi_apply_eq_sum_univ _).symm.trans (k (subset_span ⟨⟨ω, m⟩, rfl⟩)))
    exact n (LinearMap.ext fun v => by simp [u.pi_apply_eq_sum_univ v, congrFun this])
  let M : (S → F) →ₗ[Fᵐᵒᵖ] β → F := .pi fun b => comb F fun k => algebraMap ℚ F (χ (ω b) k)
  have inj : M.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v e => funext fun k => by
    simpa using (span_le (p := (Fintype.linearCombination ℚ v).ker)).2 (range_subset_iff.2 fun b => by
      simpa [M, Fintype.linearCombination_apply, Algebra.smul_def] using congrFun e b) ((sp.trans top).ge (x := Pi.single k 1) trivial)
  rw [← inj, ← Rk.map_bot]
  refine (Rk.mono_left (X' := .pi univ fun b => img (z (ω b))) ((Submodule.map_span_le ..).2 (forall_mem_range.2 fun j b _ => mem_img.2 (d _ j)))).trans ?_
  grw [Mx.Rk_pi_bot, Finset.sum_le_card_nsmul _ _ (.ofReal t) fun b _ => (Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (small _).le), nsmul_eq_mul]
  exact mul_le_mul' (by simpa using li.fintype_card_le_finrank) le_rfl

end FormsAsCovers.Cover.Model
