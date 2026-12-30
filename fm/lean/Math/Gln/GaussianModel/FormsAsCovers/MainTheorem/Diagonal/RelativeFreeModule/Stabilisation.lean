import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ZeroEstimate

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Seed

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Pairing
open MulOpposite (op)
open FormsAsCovers.Blur.True (Close)
open Submodule (span subset_span span_le mem_sup)
open scoped Pointwise ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) (S : B.Square) {D D₀ : P → ℝ} {ε δ θ η r : ℝ} {k : ℕ}

local notation "𝔽" => X.self.Fn

theorem exists_stable (c : IsConvex D) (p : 0 < ε) : ∃ θ > 0, ∀ l v w : UltraPower S.G tripleUltrafilter, ‖v‖ ≤ θ → ‖w‖ ≤ θ →
    ∀ ⦃Y W Y' W' : Submodule _ (Z.AmbientModule₂ S)⦄, Y' ≤ (Z.pairing S).gen D → W' ≤ (Z.pairing S).gen D → Y' ≤ l • Y ⊔ v • ⊤ → l • W ≤ W' ⊔ v • ⊤ →
      Rk Y' W' ≤ Rk Y (W ⊔ w • ⊤) + .ofReal ε := by
  obtain ⟨δ, z, h⟩ := Z.exists_modulus S c p
  refine ⟨_, half_pos z, fun l v w nv nw Y W Y' W' a b i j => ?_⟩
  obtain ⟨u, e, e', sum⟩ := exists_gcd v (l * w)
  have left : v • (⊤ : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S)) ≤ u • ⊤ := fun _ ⟨x, _, k⟩ => ⟨_, trivial, ((mul_smul ..).symm.trans (congrArg (· • x) e)).trans k⟩
  have right : l • w • (⊤ : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S)) ≤ u • ⊤ := by
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact ⟨_, trivial, ((mul_smul ..).symm.trans (congrArg (· • x) e')).trans (mul_smul ..)⟩
  refine (gauge_le_inside Rk a b (u • ⊤)).trans (add_le_add ?_ (h u (by grw [sum, rank_mul_le_right, nv, nw, add_halves])))
  refine (Rk.mono_left (i.trans (sup_le_sup_left (le_sup_of_le_right left) _))).trans ((Rk.sup_self ..).trans_le (le_trans (Rk.anti_right ?_) (Rk.map_le ..)))
  exact (Submodule.map_sup ..).trans_le (sup_le (j.trans (sup_le_sup_left left _)) (le_sup_of_le_right right))

theorem smul_le_of_dvd {A : Type} [Ring A] [Module A (Z.AmbientModule₂ S)] [SMulCommClass A (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S)] {f g v : A}
    (h : v ∣ f - g) (Y : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S)) : f • Y ≤ g • Y ⊔ v • ⊤ := fun _ ⟨x, m, k⟩ =>
  let ⟨w, e⟩ := h; mem_sup.2 ⟨_, ⟨x, m, rfl⟩, _, ⟨w • x, trivial, rfl⟩, by simpa [smul_smul, ← e, sub_smul] using k⟩

theorem raise_smul (f : S.E) (Y : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S)) : ev (raise f) • Y = f • Y := rfl

theorem eventually_frozen {z : ℕ × ℕ → S.G} {𝒵} (f : Set.Finite 𝒵) (c : IsConvex D) (h : Rk (mk₂ z • (Z.pairing S).gen D) (Z.images S 𝒵) < .ofReal r) (p : 0 < θ) (q : 0 < ε) :
    ∀ᶠ i in iteratedPairUltrafilter, ∃ w : UltraPower S.G tripleUltrafilter, ‖w‖ ≤ θ ∧
      Rk (S.embed (z i) • (Z.pairing S).gen D) ((⨆ f ∈ 𝒵, S.embed (f i) • span _ (Z.gens S)) ⊔ w • ⊤) ≤ .ofReal ε + .ofReal r := by
  obtain ⟨A, -, fA, m, near⟩ := Z.exists_images S (good := univ) (by simp) c (ENNReal.ofReal_pos.2 q)
  let good (i j) := ∀ᶠ n in late, Close X.F θ (Z.κ n * r) (tens ((fun a => z i * S.x (a j)) '' A) (S.x '' Z.A n)) (tens ((· i) '' 𝒵) (S.x '' Z.A n))
  choose j acc worst using fun i : ℕ × ℕ => ((tendsto_systems.1 (tendsto_terms c fA m) _ (Nat.one_div_pos_of_nat (n := i.1))).and
    (Ultrafilter.eventually_imp.2 fun h : ∀ᶠ j in iteratedPairUltrafilter, good i j => .of_forall fun _ => h)).exists
  have le : Z.images S ({z} * S.xs ((· ∘ j) '' A)) ≤ mk₂ z • (Z.pairing S).gen D := by
    rw [← image_images, image_singleton, Pairing.image, iSup_singleton]
    exact Submodule.map_mono (Z.images_le S (forall_mem_image.2 fun a m => (mk_mem_secs_iff_tendsto c).2 (tendsto_systems.2 fun ε p =>
      eventually_pair_iff_eventually_eventually.2 (((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).filter_mono Nat.hyperfilter_le_atTop).mono fun n l =>
        .of_forall fun i => ((acc (n, i)).subset (singleton_subset_iff.2 ⟨a, m, rfl⟩)).mono l))))
  filter_upwards [eventually_outer.1 (Z.eventually_close S ((finite_singleton z).mul ((fA.image _).image _)) f ((Rk.mono_left le).trans_lt h) p)] with i close
  obtain ⟨w, n, l⟩ := Z.exists_share S (N := Z.terms S ({fun _ => z i} * S.xs A)) (N' := Z.terms S ((fun f _ => f i) '' 𝒵)) (ENNReal.ofReal_pos.1 h.bot_lt).le
    (eventually_outer.2 (by simpa only [good, terms, singleton_mul, image_image] using! worst i (by simpa only [good, terms, singleton_mul, image_image] using! close)))
  rw [Z.of_terms S ((finite_singleton _).mul (fA.image _)), Z.of_terms S (f.image _), ← image_images, image_singleton, Pairing.image, iSup_singleton, images.eq_1 _ _ (_ '' 𝒵),
    iSup_image] at l
  exact ⟨w, n, (Rk.triangle ..).trans (add_le_add ((Rk.map_le ..).trans near.le) l)⟩

theorem exists_conj (γ : 𝔖) {A : Set S.E} (a : A.Countable) {T : Set Site} (c : T.Countable) (fix : ∀ t ∈ T, γ t = t) : ∃ θ : 𝔽, Lies Tᶜ θ ∧ ∀ f ∈ A,
    ∀ Y : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S), (∀ s, twice S.y s • Y ≤ Y) → (γ • f) • Y = twice S.y θ • f • Y := by
  obtain ⟨u, onto⟩ := countable_iff_exists_subset_range.1 a
  obtain ⟨_, ⟨θ, rfl⟩, off, h⟩ := Serves.out (K := 𝔽) γ T u c fix
  refine ⟨θ, off, fun f m Y k => ?_⟩
  obtain ⟨n, rfl⟩ := onto m
  rw [smul_smul, show twice S.y θ * u n = γ • u n * twice S.y θ from h n, mul_smul]
  exact congrArg _ (le_antisymm (fun v m => ⟨_, k θ⁻¹.1 ⟨v, m, rfl⟩, (mul_smul ..).symm.trans (by rw [← map_mul]; simp)⟩) (k θ))

structure IsFrozen (C : S.Slight) (δ η : ℝ) (k : ℕ) (D : P → ℝ) (q : (Z.pairing S).Rule) : Prop where
  slight : C.Exact δ q.B
  terms : ∃ (u : 𝔽ˣ) (b : Fin k → S.E), twice S.y ↑u⁻¹ * q.den ∈ (Z.pairing S).terms k η D D ∧ (∀ j, b j ∈ (Z.pairing S).terms k η D D) ∧ q.B = range (twice S.y u * b ·)

theorem exists_rule (C : S.Slight) {V : Set X.F} {σ τ : X.F} {a b : Fin k → Fin k → X.F} (h : X.IsSystem θ D V) (c : IsConvex D) (z : 0 ≤ D) (p : 0 < θ) (one : θ ≤ 1)
    (l : 5 * θ ≤ η) (k0 : 0 < k) (mσ : σ ∈ V) (mτ : τ ∈ V) (ma : ∀ j l, a j l ∈ V) (mb : ∀ j l, b j l ∈ V) (nσ : 1 - θ ≤ ‖σ‖) (nτ : 1 - θ ≤ ‖τ‖)
    (near : ∀ v ∈ V, X.self.IsNearly η D (X.self.embed v)) (slight : C.Is δ (range fun j => ∑ l, S.x (a j l) * S.y (b j l))) : letI E := X.first + (D + X.first)
    ∃ (q : (Z.pairing S).Rule) (Λ : S.E), Z.IsFrozen S C (δ + k * (k * (2 * θ + 2 * θ))) η k E q ∧ insert q.den.1 q.B ⊆ (Z.pairing S).poly E E ∧
      ‖Λ * S.embed (S.x σ * S.y τ) - q.den‖ ≤ 10 * θ ∧
      ∀ j, ∀ v ∈ V, ∃ f ∈ q.B, ∃ s ∈ secs X E, ‖Λ * S.embed ((∑ l, S.x (a j l) * S.y (b j l)) * S.x v) - f * twice S.x s‖ ≤ (4 * k + 2) * θ := by
  set E := X.first + (D + X.first)
  have big := X.isBig_first.smul p
  have narrow := smul_le_of_le_one_left X.first_nonneg one
  have wide : D + θ • X.first ≤ E := (add_le_add le_rfl narrow).trans (le_add_of_nonneg_left X.first_nonneg)
  have DE := (le_add_of_nonneg_right big.2).trans wide
  have count := (h.1.image X.self.embed).countable
  have clear {T} := h.2.exists_unit (T := T) big.1 big.2 (Divisors.add_mem c big.1) count
  obtain ⟨T, t, lies⟩ := exists_lies_all h.1.countable
  obtain ⟨s, ms, off, w, nw, hs⟩ := clear t
  choose! α mα dα using fun v m => hs _ ⟨v, m, rfl⟩
  replace dα {v} (m) := (norm_le_of_dvd (dα v m)).trans nw
  have unit {u : 𝔽ˣ} {v x} (n : 1 - θ ≤ ‖v‖) (m : x ∈ secs X E) (l : ‖u * X.self.embed v - x‖ ≤ 2 * θ) : ∃ y : 𝔽ˣ, y.1 ∈ secs X E ∧ ‖u * X.self.embed v - y‖ ≤ 5 * θ :=
    (exists_unit_sec m (z.trans DE)).imp fun y k => ⟨k.1, by
      linarith [norm_sub_le_norm_sub_add_norm_sub (u * X.self.embed v) x y, norm_sub_rev y.1 x, k.2,
        norm_sub_norm_le (u * X.self.embed v) x, rank_unit_mul u.isUnit (X.self.embed v), X.self.embed.rank_map v]⟩
  obtain ⟨σ', iσ, dσ⟩ := unit (u := s * s) nσ (sections_mono₂ (add_le_add narrow (add_le_add le_rfl narrow)) (mul_mem_sections₂ ms (mα σ mσ)))
    (by grw [Units.val_mul, mul_assoc, ← mul_sub, rank_mul_le_right, dα mσ])
  obtain ⟨T', t', lies'⟩ := exists_lies_all ((count.union ((h.1.image α).countable.union (countable_singleton s.1))).insert σ'.1)
  obtain ⟨u, mu, off', w', nw', hu⟩ := clear t'
  choose! β mβ dβ using fun v m => hu _ ⟨v, m, rfl⟩
  replace dβ {v} (m) := (norm_le_of_dvd (dβ v m)).trans nw'
  obtain ⟨τ', iτ, dτ⟩ := unit nτ (sections_mono₂ wide (mβ τ mτ)) (dβ mτ)
  have comm {x} (m) : Commute (twice S.y u) (twice S.x x) := (commute_of_lies ((twice S.x).lies_iff.2 (lies' x m)) ((twice S.y).lies_iff.2 off')).symm
  have slow {v x} (i : v ∈ V) (m : x ∈ secs X E) (n : ‖u * X.self.embed v - x‖ ≤ 5 * θ) : IsSlow X η E (↑u⁻¹ * x) :=
    ⟨⟨v, by grw [← rank_unit_mul u.isUnit, mul_sub, u.mul_inv_cancel_left, norm_sub_rev, n, l], (near v i).mono le_rfl DE⟩, u, sections_mono₂ (first_mono X (by linarith)) mu,
      u.isUnit, by rw [u.mul_inv_cancel_left]; exact sections_mono₂ (le_add_of_nonneg_right (smul_nonneg (by linarith) X.first_nonneg)) m⟩
  have spread (s : 𝔽) {v} (m : v ∈ V) (w) : twice S.x s * twice S.y u * S.embed (S.x v * S.y w) = twice S.x (s * X.self.embed v) * twice S.y (u * X.self.embed w) := by
    simp only [map_mul, S.embed_x, S.embed_y, mul_assoc, (comm (.inr (.inl ⟨v, m, rfl⟩))).left_comm]
  let f (j) := ∑ l, twice S.x (α (a j l)) * twice S.y (β (b j l))
  have poly : range f ⊆ (Z.pairing S).poly E E := range_subset_iff.2 fun j => sum_mem fun l _ =>
    AddSubmonoid.subset_closure ⟨_, sections_mono₂ wide (mα _ (ma j l)), _, sections_mono₂ wide (mβ _ (mb j l)), rfl⟩
  have on {T} (k : ∀ v ∈ V, Lies T v) (j) : Lies T (S.embed (∑ l, S.x (a j l) * S.y (b j l))) :=
    S.embed.lies_iff.2 ((lying S.G T).sum_mem fun l _ => mul_mem (S.x.lies_iff.2 (k _ (ma j l))) (S.y.lies_iff.2 (k _ (mb j l))))
  refine ⟨⟨σ', τ', range f, finite_range f, E, Divisors.add_mem X.isConvex_first (Divisors.add_mem c X.isConvex_first), iσ, iτ, poly⟩, twice S.x (s * s) * twice S.y u,
    ⟨?_, u, fun j => ∑ l, twice S.x (α (a j l)) * twice S.y (↑u⁻¹ * β (b j l)), ⟨Pi.single ⟨0, k0⟩ σ'.1, _, fun l => ⟨?_, slow mτ iτ dτ⟩, ?_⟩,
      fun j => ⟨_, _, fun l => ⟨sections_mono₂ wide (mα _ (ma j l)), slow (mb j l) (sections_mono₂ wide (mβ _ (mb j l))) (by linarith [dβ (mb j l)])⟩, rfl⟩,
      congrArg range (funext fun j => ?_)⟩, insert_subset (AddSubmonoid.subset_closure ⟨_, iσ, _, iτ, rfl⟩) poly, ?_,
    fun j v m => ⟨_, ⟨j, rfl⟩, _, sections_mono₂ wide (mα v m), ?_⟩⟩
  · refine (Square.Slight.Exact.congr (f := fun j => twice S.x s * twice S.y u * S.embed (∑ l, S.x (a j l) * S.y (b j l))) (δ := k * (2 * θ + 2 * θ))
      (((Square.Slight.Exact.embed slight (finite_range _)).mul s).of_span (finite_range _) (range_subset_iff.2 fun j => ?_)) fun j => ?_).mono (by simp)
    · rw [mul_assoc, ← (commute_of_lies (on (fun v m => X.self.embed.lies_iff.1 (lies' _ (.inr (.inl ⟨v, m, rfl⟩)))) j) ((twice S.y).lies_iff.2 off')).eq, ← mul_assoc]
      exact Submodule.smul_mem _ (op u.1) (subset_span ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩)
    · simpa only [f, map_sum, Finset.mul_sum, spread _ (ma ..), Finset.sum_sub_distrib, Finset.card_fin] using
        Square.Slight.Exact.sum (s := .univ) fun l _ => .near C (dα (ma j l)) (dβ (mb j l))
  · rw [Pi.single_apply]; split; exacts [iσ, zero_mem _]
  · rw [Fintype.sum_eq_single ⟨0, k0⟩ (by simp +contextual), Pi.single_eq_same, map_mul]
    exact (commute_of_lies ((twice S.x).lies_iff.2 (lies' _ (.inl rfl))) ((twice S.y).lies_iff.2 (lies_inv off'))).left_comm _
  · simp only [f, Finset.mul_sum, (comm (.inr (.inr (.inl ⟨_, ma .., rfl⟩)))).left_comm, ← map_mul, u.mul_inv_cancel_left]
  · rw [spread _ mσ]
    exact (rank_mul_sub_le _ _ (twice S.x σ') (twice S.y τ')).trans (by simp only [← map_sub, OpHom.rank_map]; exact (add_le_add dσ dτ).trans (by linarith))
  rw [map_mul S.embed, S.embed_x, map_mul, mul_assoc (twice S.x s), ← mul_assoc, mul_assoc (twice S.x s), Commute.eq (a := twice S.x s), mul_assoc _ (twice S.x s), ← map_mul]
  · grw [rank_mul_sub_le, ← map_sub, OpHom.rank_map, dα m, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, norm_sum_le,
      Finset.sum_le_card_nsmul _ _ (2 * θ + 2 * θ) fun l _ => by grw [spread _ (ma j l), rank_mul_sub_le]; simpa only [← map_sub, OpHom.rank_map] using add_le_add (dα (ma j l)) (dβ (mb j l))]
    simp; linarith
  · exact ((Commute.refl _).mul_right (comm (.inr (.inr (.inr rfl)))).symm).mul_right (commute_of_lies (on lies j) ((twice S.x).lies_iff.2 off)).symm

theorem exists_frozen (C : S.Slight) {D' ρ} {σ τ : ℕ × ℕ → X.F} {e : Fin k → Entry X D k} {M : Set (ℕ × ℕ → X.F)} (c₀ : IsConvex D₀) (c : IsConvex D) (c' : IsConvex D')
    (k0 : 0 < k) (dσ : mk₂ σ ∈ secs X D') (dτ : mk₂ τ ∈ secs X D') (uσ : IsUnit (mk₂ σ)) (uτ : IsUnit (mk₂ τ)) (fM : M.Finite) (mem : ∀ a ∈ M, mk₂ a ∈ secs X D) (ρ0 : 0 < ρ)
    (less : ε < δ) (slight : C.Exact ε (mk₂ '' range (S.value <| e ·)))
    (lt : Rk ((twice S.x (mk₂ σ) * twice S.y (mk₂ τ)) • (Z.pairing S).gen D₀) (Z.images S (range (S.value <| e ·) * S.xs M)) < .ofReal r) :
    ∃ D, IsConvex D ∧ ∀ η > 0, ∃ q, Z.IsFrozen S C δ η k D q ∧ Rk (q.den.1 • (Z.pairing S).gen D₀) (⨆ f ∈ q.B, f • (Z.pairing S).gen D) ≤ .ofReal r + .ofReal ρ := by
  obtain ⟨H, cH, z, l, l', l₀⟩ : ∃ H, IsConvex H ∧ 0 ≤ H ∧ D ≤ H ∧ D' ≤ H ∧ D₀ ≤ H :=
    ⟨_, Divisors.sup_mem convex_zero (Divisors.sup_mem c (Divisors.sup_mem c' c₀)), by simp only [← sup_le_iff]; rfl⟩
  have cE := Divisors.add_mem X.isConvex_first (Divisors.add_mem cH X.isConvex_first)
  refine ⟨_, cE, fun η η0 => ?_⟩
  obtain ⟨⟨ζ, ζ0, stable⟩, δ', δ1, δ2⟩ := And.intro (Z.exists_stable S (Divisors.add_mem cE cE) (half_pos ρ0)) (exists_between less)
  have := fM.fintype
  have small {c} (k : ℝ) (z : 0 < c) : ∀ᶠ θ : ℝ in 𝓝[>] 0, k * θ < c := nhdsWithin_le_nhds (((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).eventually_lt_const z)
  obtain ⟨θ, θ0 : 0 < θ, s₁, s₂, s₃, s₄⟩ := (eventually_mem_nhdsWithin.and <| (small 1 one_pos).and <| (small 5 η0).and <| (small (4 * k * k) (sub_pos.2 δ2)).and
    (small (10 + Fintype.card (Fin k × M) * (4 * k + 2)) ζ0)).exists
  obtain ⟨V, fV, deg, mσ, mτ, ma, mb, sub⟩ : ∃ V : Set (ℕ × ℕ → X.F), V.Finite ∧ (∀ v ∈ V, mk₂ v ∈ secs X H) ∧ σ ∈ V ∧ τ ∈ V ∧ (∀ j l, (e j).a l ∈ V) ∧ (∀ j l, (e j).b l ∈ V) ∧ M ⊆ V :=
    ⟨({σ, τ} ∪ (⋃ j, ⋃ l, {(e j).a l, (e j).b l}) ∪ M) ∩ mk₂ ⁻¹' secs X H, toFinite _, fun _ m => m.2, ⟨by simp, sections_mono₂ l' dσ⟩, ⟨by simp, sections_mono₂ l' dτ⟩,
      fun j i => ⟨.inl (.inr (mem_iUnion₂.2 ⟨j, i, .inl rfl⟩)), sections_mono₂ l ((e j).mem i).1⟩, fun j i => ⟨.inl (.inr (mem_iUnion₂.2 ⟨j, i, .inr rfl⟩)), sections_mono₂ l ((e j).mem i).2⟩,
      fun a m => ⟨.inr m, sections_mono₂ l (mem a m)⟩⟩
  have large {σ : ℕ × ℕ → X.F} (u : IsUnit (mk₂ σ)) := (tendsto_mk₂ σ).eventually_const_le ((sub_lt_self 1 θ0).trans_eq (isUnit_iff_rank.1 u).symm)
  rw [twice_mk, twice_mk, ← map_mul] at lt
  obtain ⟨i, ⟨w, nw, rank⟩, sys, nσ, nτ, near, slight⟩ := ((Z.eventually_frozen S ((finite_range _).mul (fM.image _)) c₀ lt ζ0 (half_pos ρ0)).and <|
    (tendsto_systems.1 (tendsto_terms cH fV deg) θ θ0).and <| (large uσ).and <| (large uτ).and <|
    (fV.eventually_all.2 fun v m => (Over.hasBasis_nearby H).tendsto_right_iff.1 ((mk_mem_secs' cH).1 (deg v m)) η η0).and
      (slight.eventually (finite_range _) (forall_mem_range.2 fun _ => S.isShort_value _) δ1)).exists
  rw [← range_comp'] at slight
  obtain ⟨q, Λ, frozen, poly, den, prod⟩ := Z.exists_rule S C (a := fun j l => (e j).a l i) (b := fun j l => (e j).b l i) sys cH z θ0 (by linarith) s₂.le k0 ⟨σ, mσ, rfl⟩
    ⟨τ, mτ, rfl⟩ (fun j l => ⟨_, ma j l, rfl⟩) (fun j l => ⟨_, mb j l, rfl⟩) nσ nτ (forall_mem_image.2 near) slight
  choose f mf s ms n using fun x : Fin k × M => prod x.1 _ ⟨_, sub x.2.2, rfl⟩
  obtain ⟨v₁, dvd, n₁⟩ := exists_dvd_all .univ fun x : Fin k × M => Λ * S.embed (S.value (e x.1) i * S.x (x.2.1 i)) - f x * twice S.x (s x)
  obtain ⟨v, d₁, d₂, n₂⟩ := exists_gcd v₁ (Λ * S.embed (S.x (σ i) * S.y (τ i)) - q.den)
  replace n₁ := n₁.trans (Finset.sum_le_card_nsmul _ _ _ fun x _ => n x)
  rw [nsmul_eq_mul, Finset.card_univ] at n₁
  refine ⟨q, ⟨frozen.1.mono (by linarith), frozen.2⟩, (stable (ev (raise Λ)) (ev (raise v)) w (by rw [norm_hom, OpHom.rank_map]; linarith) nw ?_ ?_ ?_ ?_).trans ((add_le_add rank le_rfl).trans_eq ?_)⟩
  · exact Submodule.map_le_iff_le_comap.2 fun _ m => (Z.isFree S).poly_gen (poly (.inl rfl))
      (gen_mono (l₀.trans ((le_add_of_nonneg_right X.first_nonneg).trans (le_add_of_nonneg_left X.first_nonneg))) m)
  · exact iSup₂_le fun _ i => Submodule.map_le_iff_le_comap.2 fun _ => (Z.isFree S).poly_gen (poly (.inr i))
  · rw [raise_smul, raise_smul, smul_smul]; exact Z.smul_le_of_dvd S (A := S.E) (dvd_sub_comm.1 (Dvd.intro _ d₂)) _
  · rw [raise_smul, raise_smul]
    simp only [Submodule.smul_iSup', smul_smul]
    refine iSup₂_le ?_
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨a, m, rfl⟩, rfl⟩
    refine (Z.smul_le_of_dvd S ((Dvd.intro _ d₁).trans (dvd (j, ⟨a, m⟩) (Finset.mem_univ _))) _).trans (sup_le_sup_right (le_iSup₂_of_le _ (mf (j, ⟨a, m⟩)) ?_) _)
    rw [mul_smul]
    exact Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (span_le.2 fun v i => lat_subset (S := Z.pairing S) ⟨_, ms _, v, (Z.isPlain S).subset_seed i, rfl⟩))
  · rw [add_right_comm, ← ENNReal.ofReal_add (half_pos ρ0).le (half_pos ρ0).le, add_halves, add_comm]

theorem stabilises_of_eq_exact (C : S.Slight) (T : (Z.pairing S).Contacts) (same : T.Slight = C.Exact) : T.Freezes := by
  intro p ε δ D₀ r c₀ slight less rank
  rw [same] at slight ⊢
  suffices ∃ k D, IsConvex D ∧ ∀ η > 0, ∃ q, Z.IsFrozen S C δ η k D q ∧ Rk (q.den.1 • (Z.pairing S).gen D₀) (⨆ f ∈ q.B, f • (Z.pairing S).gen D) < r by
    obtain ⟨k, D, c, h⟩ := this
    refine ⟨k, D, c, fun η z => ?_⟩
    obtain ⟨q, ⟨slight, u, b, den, mem, e⟩, lt⟩ := h η z
    obtain ⟨γ, on⟩ := q.exists_odd countable_empty
    obtain ⟨θ, -, conj⟩ := Z.exists_conj S γ (q.finite.insert q.den.1).countable countable_empty (by simp)
    have copy {f} : f ∈ (Z.pairing S).terms k η D D → γ • f ∈ (Z.pairing S).terms k η D D := fun ⟨a, b, m, e⟩ =>
      ⟨γ • a, γ • b, fun l => ⟨smul_mem_sections₃ γ (m l).1, (m l).2.copy γ⟩, by simp only [← e, Finset.smul_sum, smul_mul', Pi.smul_apply, map_smul]⟩
    have eq : (q.copy γ).den.1 = γ • q.den.1 := by rw [q.val_den, smul_mul', ← map_smul, ← map_smul]; rfl
    refine ⟨q.copy γ, .map (MulDistribMulAction.toMonoidHom _ γ) u, γ • b, on.mono sdiff_subset, slight.copy γ,
      mem_of_eq_of_mem (by rw [eq, smul_mul', ← map_smul]; rfl) (copy den), (copy <| mem ·), ?_, lt_of_le_of_lt ?_ ((Rk.map_le ((Z.pairing S).act (twice S.y θ)) ..).trans_lt lt)⟩
    · change (γ • ·) '' q.B = _
      simp only [e, ← range_comp', smul_mul', ← map_smul]; rfl
    · rw [eq]
      refine Rk.mono (conj _ (.inl rfl) _ ((Z.isFree S).y_mem · _)).le ?_
      simp only [Submodule.map_iSup]
      exact iSup₂_le fun f m => le_iSup₂_of_le (γ • f) ⟨f, m, rfl⟩ (conj f (.inr m) _ ((Z.isFree S).y_mem · _)).ge
  obtain ⟨r₁, r0, lt, up⟩ := ENNReal.lt_iff_exists_real_btwn.1 rank
  obtain ⟨ρ, ρ0, up⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 up
  obtain ⟨⟨D₁, c₁, -, poly, lt⟩, D₂, c₂, dσ, dτ, -⟩ := And.intro (p.exists_bottom (Z.finite_gen S c₀) lt) p.deg
  obtain ⟨n, g, onto⟩ := p.finite.fin_embedding
  obtain ⟨k, large, entry⟩ := ((eventually_gt_atTop n).and ((p.finite.insert 0).eventually_all.2 fun _ m => Z.eventually_entry S (insert_subset (zero_mem _) poly m))).exists
  choose e eq using fun j : Fin k => entry (if l : j < n then g ⟨j, l⟩ else 0) (by split; exacts [.inr (onto.le ⟨_, rfl⟩), .inl rfl])
  have sub : p.B ⊆ mk₂ '' range (S.value <| e ·) := onto.ge.trans (range_subset_iff.2 fun j => ⟨_, ⟨j.castLE large.le, rfl⟩, (eq _).trans (dite_eq_left j.2)⟩)
  obtain ⟨M, fM, -, mem, lt⟩ := Z.exists_multipliers S (finite_range _) c₁ countable_empty ((Rk.anti_right (Pairing.image_mono sub le_rfl)).trans_lt lt)
  obtain ⟨⟨σ, eσ⟩, τ, eτ⟩ := And.intro (mk₂_surjective p.σ.1) (mk₂_surjective p.τ.1)
  rw [p.val_den, ← eσ, ← eτ] at lt
  obtain ⟨D, c, h⟩ := Z.exists_frozen S C c₀ c₁ c₂ (by omega) (eσ ▸ dσ) (eτ ▸ dτ) (eσ ▸ p.σ.isUnit) (eτ ▸ p.τ.isUnit) fM mem (NNReal.coe_pos.2 ρ0) less
    (slight.of_span ((finite_range _).image _) (image_subset_iff.2 (range_subset_iff.2 fun j => mem_of_eq_of_mem (s := (span 𝔽ᵐᵒᵖ p.B : Set S.E)) (eq j)
      (by split; exacts [subset_span (onto.le ⟨_, rfl⟩), zero_mem _])))) lt
  exact ⟨k, D, c, fun η z => (h η z).imp fun _ h => ⟨h.1, h.2.trans_lt (by rwa [ENNReal.ofReal_coe_nnreal])⟩⟩

end FormsAsCovers.Summit.Diagonal.Fibration.Seed
