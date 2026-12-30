import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.MonotoneLimit

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

namespace Seeds

variable {K Ω F E : Type} [OpField K] [OpField F] [Consts K F] {A B C N P R T : Set F} {q g : F} {ε δ θ η r s ρ ℓ κ Λ : ℝ} {J : ℕ}

variable (F) in
theorem exists_left_comm : ∃ π : 𝔖, ∀ s : F, π • ev s = od (ev s) ∧ π • od (ev s) = ev s ∧ π • od (od s) = od (od s) := by
  let w : 𝔖 := TestsBoundedBy.halves.permCongr (.sumComm ..)
  have e (s : F) : w • ev s = od s ∧ w • od s = ev s := ⟨smul_move (by simp [w, even, odd]) s, smul_move (by simp [w, even, odd]) s⟩
  obtain ⟨⟨α, a⟩, β, b⟩ := And.intro exists_assoc (exists_halves (F := F) w 1)
  refine ⟨α * β * α⁻¹, fun s => ?_⟩
  simp only [mul_smul, inv_smul_eq_iff.2 (a s).1.symm, inv_smul_eq_iff.2 (a s).2.1.symm, inv_smul_eq_iff.2 (a s).2.2.symm, b, e, one_smul, a, and_self]

theorem ev_left_comm (a b c : F) : ev a * (od b * c) = od b * (ev a * c) := (commute_evenEmbedding_oddEmbedding a b).left_comm c

theorem norm_le_of_pair {x y z : F} (m : z ∈ span Kᵐᵒᵖ {x, y}) : ‖z‖ ≤ ‖x‖ + ‖y‖ :=
  let ⟨_, _, e⟩ := Submodule.mem_span_pair.1 m; e ▸ (norm_add_le ..).trans (add_le_add (rank_mul_le_left ..) (rank_mul_le_left ..))

variable [Algebra ℚ K] [Serves K F]

theorem exists_odd_cover (n : N.Finite) (fP : P.Finite) (fA : A.Finite) (fT : T.Finite) (κ0 : 0 < κ) (p : 0 < ε) (r0 : 0 ≤ r) {y w : F}
    (rank : Rk (span Kᵐᵒᵖ (tens N (tens P A))) (ideal K (od y) ⊔ ideal K w) ≤ .ofReal r) (sub : T ⊆ span Kᵐᵒᵖ (tens N A)) (low : ¬HasFewFunctions K (‖y‖ + ‖w‖) ℓ (tens P T))
    (rich : 3 / 4 ≤ excess K κ P ∅) (lt : 4 * (r - ℓ) ≤ s * κ) : ∃ t : Set F, t.Finite ∧ HasFewFunctions K 0 s t ∧ ∃ c : K, ∃ z ∈ span Kᵐᵒᵖ (P ∪ (emb K F c * ·) '' P), IsUnit z ∧
      ∀ l, l * y = 0 → l * (ev (emb K F c) * y) = 0 → Under K (2 * ‖w‖ + ε) (tens N ((l * ·) '' tens {z} A)) (tens (P ∪ (emb K F c * ·) '' P) (t ∪ T)) := by
  obtain ⟨π, e⟩ := exists_left_comm F
  obtain ⟨Y, i, eY⟩ := exists_join K (od y) w
  replace rank : Rk (span Kᵐᵒᵖ (tens P (tens N A))) (ideal K (π • Y)) ≤ _ := le_trans (Rk.mono_left (Submodule.span_mono (tens_subset.2 fun a i _ m => by
    obtain ⟨b, j, c, k, rfl⟩ := mem_tens.1 m
    exact ⟨_, mul_mem_tens j (mul_mem_tens i k), by simp [e, ev_left_comm]⟩)))
    ((Rk_hom (MulSemiringAction.toRingHom 𝔖 K π) (MulSemiringAction.toRingHom 𝔖 F π) (by simp [map_smul]) _ Y).trans (eY ▸ rank))
  obtain ⟨u, u0, eu⟩ := exists_real (finite_tens fP fT) (ideal K (π • Y))
  obtain ⟨x, x0, ex⟩ := exists_real (finite_tens fP (finite_tens n fA)) (span Kᵐᵒᵖ (tens P T) ⊔ ideal K (π • Y))
  rw [← sup_eq_right.2 (span_le.2 (tens_subset_span subset_span sub)), Rk.sup_left, eu, ex, ← ENNReal.ofReal_add u0 x0, ENNReal.ofReal_le_ofReal_iff r0] at rank
  replace low : ℓ < u := not_le.1 fun l => low (.weaken ⟨u0, π • Y, by simpa using norm_le_of_pair i, eu.le⟩ le_rfl l)
  obtain ⟨t, ft, -, small, c, z, mz, unit, v, nv, cover⟩ := exists_unit_cover (s := s) fP (finite_tens n fA) fT x0 ex.le κ0 rich (by linarith) p
  obtain ⟨w₁, l₁, l₂, n₁⟩ := exists_ideal_sup K (π • w) (ev (emb K F c) * π • w)
  obtain ⟨w₂, l₃, l₄, n₂⟩ := exists_ideal_sup K w₁ v
  refine ⟨t, ft, small, c, z, mz, unit, fun l a b => .left (B := (π • od l * ·) '' tens {z} (tens N A)) (.of 1 π⁻¹ ?_) ((Under.trans (δ := 0) (.of_share (y := π • od l * w₂) ?_)
    (.lmul (π • od l) _)).weaken (by grw [rank_mul_le_right, n₂, n₁, rank_mul_le_right, rank_smul]; linarith))⟩
  · refine tens_subset (A := {x | _}).2 fun x i => forall_mem_image.2 (tens_subset (A := {x | _}).2 fun z j a k => ?_)
    exact ⟨_, subset_span ⟨_, mul_mem_tens j (mul_mem_tens i k), rfl⟩, by
      rw [one_mul, inv_smul_eq_iff, map_mul od l, (commute_evenEmbedding_oddEmbedding x l).left_comm]; simp [e, ev_left_comm]⟩
  have kill (k : F) (h : π • od l * (k * π • od y) = 0) (d : w₂ ∣ k * π • w) : ideal K (π • od l * (k * π • Y)) ≤ ideal K (π • od l * w₂) := by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 i
    refine ideal_mono ?_
    simp only [← mul_assoc] at h
    simpa only [smul_add, smul_eq, smul_mul', mul_add, ← mul_assoc, h, zero_mul, zero_add] using (mul_dvd_mul_left (π • od l) d).mul_right _
  refine forall_mem_image.2 (tens_subset (A := {x | _}).2 fun _ (k : _ = z) x m => k ▸ ?_)
  have := Submodule.mem_map_of_mem (f := lmul K (π • od l)) (cover x m)
  simp only [Submodule.map_sup, map_ideal, ← span_lmul, sup_assoc] at this
  refine sup_le_sup_left (sup_le (one_mul (π • Y) ▸ kill 1 ?_ ((one_mul (π • w)).symm ▸ l₃ (l₁ dvd_rfl))) (sup_le (kill _ ?_ (l₃ (l₂ dvd_rfl)))
    (ideal_mono (mul_dvd_mul_left _ (l₄ dvd_rfl))))) _ this
  · simpa [e] using congr(π • od $b)
  · simpa using congr(π • od $a)

theorem exists_step (n : N.Finite) (fP : P.Finite) (fR : R.Finite) (fT : T.Finite) (ann : Ann q g) (Λ0 : 0 < Λ) (κ0 : 0 < κ) (J0 : 0 < J)
    (η0 : 0 < η) (one : θ + η < 1) (h : excess K Λ (tens (copies N J) (tens P ((q * ·) '' R))) ∅ < θ) (few : HasFewFunctions K η r (tens N (tens P ((q * ·) '' R))))
    (sub : T ⊆ span Kᵐᵒᵖ (tens N ((q * ·) '' R))) (size : HasFewFunctions K 0 ρ T) (low : ¬HasFewFunctions K (θ + η + (J : ℝ)⁻¹) ℓ (tens P T)) (rich : 3 / 4 ≤ excess K κ P ∅)
    (lt : 4 * (r + Λ * (η + η) - ℓ) ≤ s * κ) : ∃ c : K, ∃ z ∈ span Kᵐᵒᵖ (P ∪ (emb K F c * ·) '' P), ∃ j ≤ J, ∃ γ : 𝔖,
      (∀ a ∈ (γ • ·) '' copies N j, ∀ b ∈ tens P R, a ⫫ b) ∧ ∃ y ∈ span Kᵐᵒᵖ ((γ • ·) '' copies N j * tens P R), ∃ g' ∈ span Kᵐᵒᵖ {od g, y, ev (emb K F c) * y},
      ∃ q', Ann q' g' ∧ Under K 0 ((q' * ·) '' tens {z} R) ((q * ·) '' R) ∧ Under K (2 * (θ + η)) ((q * ·) '' R) ((q' * ·) '' tens {z} R) ∧
      ∃ t : Set F, t.Finite ∧ HasFewFunctions K 0 (s + ρ) t ∧ Under K (3 * (J : ℝ)⁻¹) (tens N ((q' * ·) '' tens {z} R)) (tens (P ∪ (emb K F c * ·) '' P) t) := by
  have fA := fR.image (q * ·)
  obtain ⟨j, lj, γ, ap, y₀, m, ny, w, nw, rank⟩ := exists_trim Λ0 n (finite_tens fP fA) ((finite_tens fP fR).insert (od q)) J0 η0 one h few
  obtain ⟨y, my, rfl : od q * y = y₀⟩ : y₀ ∈ (span Kᵐᵒᵖ ((γ • ·) '' copies N j * tens P R)).map (lmul K (od q)) := by
    refine span_le.2 ?_ m
    rw [lmul_tens]
    rintro _ ⟨_, ⟨a, i, rfl⟩, _, ⟨b, k, rfl⟩, rfl⟩
    exact ⟨_, subset_span (mul_mem_mul ⟨a, i, rfl⟩ k), ((ap a i _ (.inl rfl)).commute.left_comm b).symm⟩
  obtain ⟨t, ft, small, c, z, mz, unit, cover⟩ := exists_odd_cover (ε := (J : ℝ)⁻¹) n fP fA fT κ0 (by positivity) (by have := few.1; positivity) rank sub
    (mt (·.weaken (add_le_add ny nw) le_rfl) low) rich lt
  obtain ⟨g', mg, d⟩ := exists_sample K (toFinite {od g, y, ev (emb K F c) * y})
  obtain ⟨⟨q', new⟩, a, b, o⟩ := And.intro (exists_ann g') (ann.map od).one
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq, ← new.iff] at d
  have fac (x) : q' * a * (od q * x) = q' * x := by simpa [mul_add, ← mul_assoc, d.1] using congr(q' * $o * x)
  have same : (q' * ·) '' tens {z} R = (q' * a * ·) '' tens {z} ((q * ·) '' R) := by simp only [lmul_tens, image_image, fac]
  refine ⟨c, z, mz, j, lj, γ, forall_mem_image.2 fun a i b k => ap a i b (.inr k), y, my, g', mg, q', new,
    same ▸ (Under.lmul ..).left (single_tens z _ ▸ (Under.lmul ..).left (.move odd fA)), ?_, t ∪ T, ft.union fT, add_zero (0 : ℝ) ▸ small.union size,
    same ▸ (cover _ ((fac y).trans d.2.1) (by rw [ev_left_comm, fac, d.2.2])).weaken (by linarith)⟩
  obtain ⟨a', b', o⟩ := new.one
  refine ((Under.unit fA unit).left (.comm fA (finite_singleton z))).left ⟨od q * a', od q * g', 1, ?_, ?_⟩
  · have := mul_mem_span (od q) mg
    rw [image_insert_eq, (ann.map od).zero, Submodule.span_insert_zero, image_pair, ← (commute_evenEmbedding_oddEmbedding ..).left_comm] at this
    linarith [norm_le_of_pair this, rank_mul_le_right (ev (emb K F c)) (od q * y)]
  · rw [lmul_tens, forall_mem_image]
    exact fun x m => ⟨_, subset_span ⟨x, m, rfl⟩, b' * x, by rw [one_smul]; linear_combination (norm := noncomm_ring) -(od q * o * x)⟩

omit [Algebra ℚ K] [Serves K F]

theorem HasFewFunctions.of_long [OpField Ω] [Consts K Ω] [Consts Ω F] (tower : ∀ a, emb Ω F (emb K Ω a) = emb K F a) {P : Set Ω} (f : P.Finite) (fT : T.Finite) (p : 0 < κ)
    (rich : 1 - η ≤ excess K κ P ∅) (h : HasFewFunctions K δ (κ * r) (tens (emb Ω F '' P) T)) : HasFewFunctions Ω δ (r + T.ncard * η) T := by
  have η0 : 0 ≤ η := by linarith [rich.trans excess_le_one]
  rw [← excess_image_oddEmbedding f finite_empty, image_empty] at rich
  obtain ⟨pos, y, n, l⟩ := h.of (.comm fT (f.image _))
  have r0 := nonneg_of_mul_nonneg_right pos p
  have := HasMultiplicityAtLeast.le_Rk tower (Λ := κ) (η := κ * η) (A := od '' P) (e := 1) (fun q => by
    have := le_Rk_mul_image_of_excess p rich q 0
    rw [ideal_zero, span_lmul, Rk.map_bot] at this
    grw [ideal_one, inf_top_eq, ← this, ← ENNReal.ofReal_add_le]; simp [mul_sub]) (fT.image ev).toFinset y
  simp only [map_one, mul_one, image_id', Finite.coe_toFinset, ← ncard_eq_toFinset_card _ (fT.image ev)] at this
  refine HasFewFunctions.of ⟨by positivity, y, n, ?_⟩ (.under_move_image even fT)
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 p).ne' (by simp), ← ENNReal.ofReal_mul p.le, mul_add, ENNReal.ofReal_add pos (by positivity), mul_left_comm,
    ENNReal.ofReal_mul T.ncard.cast_nonneg, ENNReal.ofReal_natCast]
  exact this.trans (add_le_add (by simpa only [tens, image_image, map_oddEmbedding] using l) (by grw [ncard_image_le fT]))

theorem HasFewFunctions.of_relative (ann : Ann q g) (p : 0 ≤ Λ) (h : excess K Λ A (ideal K g) < ε) : HasFewFunctions K ε (Λ * ε) ((q * ·) '' A) :=
  let ⟨z, y, n, l⟩ := Blur.True.Close.of_excess p h
  ⟨z, q * y, (rank_mul_le_right ..).trans n, by rwa [ann.Rk_eq, sup_comm, ← Submodule.span_eq (ideal K g)]⟩

theorem HasFewFunctions.relative (ann : Ann q g) (p : 0 < Λ) : HasFewFunctions K δ (Λ * r) ((q * ·) '' A) → excess K Λ A (ideal K g) ≤ r + δ := fun ⟨z, y, n, l⟩ => by
  obtain ⟨w, m, le⟩ := exists_comap K q y
  rw [span_lmul, Rk.map_left] at l
  exact (Variety.excess_le (y := w) (nonneg_of_mul_nonneg_right z p) (by grw [← l, le, ann.ker, Submodule.span_eq, sup_comm])).trans (by linarith)

theorem eventually_const [AddCommGroup E] [Module ℚ E] (X : Pads K E) {D U} (m : U ∈ X.sections D) : ∀ᶠ N in X.sections D, ∀ c, N ∪ (emb K X.F c * ·) '' N ∈ U := by
  obtain ⟨t, t0, ε, p, h⟩ := X.exists_basis m
  filter_upwards [X.eventually_finite D, (X.tendsto_sections.1 tendsto_id).2 t t0 _ (half_pos p)] with N f k c
  refine h _ (f.union (f.image _)) (k.mono fun i k => ?_)
  rw [Pads.defect, tens, image_union, union_mul, ← tens, ← tens, tens_lmul, ← add_halves ε]
  exact (excess_union ..).trans (add_le_add k ((excess_le_of_span subset_span (image_subset_iff.2 (image_subset_iff.2 fun a m => by
    simpa [(commute_evenEmbedding_oddEmbedding _ a).eq] using Submodule.smul_mem (span Kᵐᵒᵖ _) (.op (ev c)) (subset_span (mem_image_of_mem od m))))).trans ((excess_lmul ..).trans k)))

end Seeds

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D D' : P → ℝ} {ε δ θ : ℝ} {N A : Set X.F}

theorem _root_.FormsAsCovers.Summit.Model.IsSystem.const (h : X.IsSystem ε D N) (c : X.k) : X.IsSystem ε D ((emb X.k X.F c * ·) '' N) := by
  obtain ⟨f, σ, m, y, a, b, h⟩ := h
  refine ⟨f.image _, σ, m, ev (X.self.embed (emb X.k X.F c)) * y, a, (rank_mul_le_right ..).trans b, forall_mem_image.2 (forall_mem_image.2 fun x i => ?_)⟩
  obtain ⟨β, k, d⟩ := mem_share.1 (h _ ⟨x, i, rfl⟩)
  have e : X.self.embed (emb X.k X.F c) ∈ X.self.secs 0 := mem_of_eq_of_mem (X.self.full.change.const c) (Over.emb_const_mem_sections _)
  exact mem_share.2 ⟨ev _ * β, zero_add (D + _) ▸ Over.mul_mem_sections_add (Over.move_mem_sections_of_mem _ e) k, by rw [map_mul, map_mul, mul_assoc, ← mul_sub]; exact mul_dvd_mul_left _ d⟩

theorem _root_.FormsAsCovers.Summit.Model.IsSystem.mul (h : X.IsSystem ε D N) (k : X.IsSystem δ D' A) (ap : ∀ a ∈ N, ∀ b ∈ A, a ⫫ b) : X.IsSystem (ε + δ) (D + D') (N * A) :=
  let ⟨γ, e, o⟩ := exists_standard h.1 k.1 ap
  ((h.tens k).copy γ⁻¹).subset (mul_subset_iff.2 fun a i b j => ⟨_, mul_mem_tens i j, by simp [← e a i, ← o b j]⟩)

theorem _root_.FormsAsCovers.Summit.Model.IsSystem.copies (h : X.IsSystem ε D N) : ∀ j : ℕ, X.IsSystem ((j + 1) * ε) D (copies N j)
  | 0 => by simpa using! h.subset (empty_subset _)
  | j + 1 => (((h.copies j).move odd).union (h.move even)).mono (by push_cast; linarith)

def Seeds.Shaped (ε : ℝ) (D : P → ℝ) (A : Set X.F) : Prop := ∃ R q g, Ann q g ∧ X.IsSystem ε D R ∧ X.IsSystem ε D {g} ∧ (q * ·) '' R = A

theorem Seeds.Shaped.mono (h : Shaped ε D A) (l : ε ≤ δ) (k : D ≤ D') : Shaped δ D' A := let ⟨R, q, g, a, b, c, e⟩ := h; ⟨R, q, g, a, b.mono l k, c.mono l k, e⟩

theorem Seeds.Shaped.finite : Shaped ε D A → A.Finite := fun ⟨_, _, _, _, h, _, e⟩ => e ▸ h.1.image _

namespace Fibration

variable (B : Fibration X)

theorem ground_le : range (emb X.k X.F) ⊆ range (emb B.L X.F) := range_subset_iff.2 fun a => B.le ⟨_, B.tower a⟩

def Bounded (W : Set (Set B.Ω)) (ε s : ℝ) (V : Set X.F) : Prop :=
  ∃ N ∈ W, ∃ t : Set X.F, t.Finite ∧ HasFewFunctions X.k 0 s t ∧ Under X.k ε V (tens (emb B.Ω X.F '' N) t)

theorem slopes_seed (c : IsConvex D) (z : 0 ≤ D) (p : 0 < ε) : ∃ δ > 0, ∃ b > 0, ∀ ⦃N A⦄, X.IsSystem δ D N → Shaped δ D A → ∀ r > 0, HasFewFunctions B.L δ r (tens N A) →
    ∀ᶠ i in late, HasFewFunctions X.k ε ((1 + ε) * r * B.count b i) (tens N (tens (B.pad b i) A)) := by
  obtain ⟨θ, θ0, l⟩ := exists_between (lt_min (by positivity : 0 < ε / 3) one_pos)
  rw [lt_min_iff] at l
  obtain ⟨δ, δ0, b, b0, h⟩ := B.slopes (Divisors.add_mem c c) θ0
  have pos : 0 < θ * δ / 6 := by positivity
  obtain ⟨η, η0, h⟩ := (hasBasis_systems _).eventually_iff.1 (h.and (B.descends (Divisors.add_mem c c) pos))
  refine ⟨min (η / 3) (θ * δ / 6), by positivity, b, b0, ?_⟩
  rintro N _ n ⟨R, q, g, ann, sR, sg, rfl⟩ r r0 few
  obtain ⟨h, down⟩ := h (((sg.move odd).mono le_rfl (le_add_of_nonneg_left z) |>.union (n.tens sR)).mono (by linarith [min_le_left (η / 3) (θ * δ / 6)]))
  have mem : od g ∈ move odd '' {g} ∪ tens N R := .inl ⟨g, rfl, rfl⟩
  have same : span B.Lᵐᵒᵖ ((od q * ·) '' (move odd '' {g} ∪ tens N R)) = span _ (tens N ((q * ·) '' R)) := by
    rw [image_singleton, singleton_union, image_insert_eq, show od q * move odd g = 0 from (ann.map od).zero, Submodule.span_insert_zero, lmul_tens]
  have Λ0 : 0 < 2 * r / δ := by positivity
  have := ((few.of (.of_span (subset_span.trans same.le))).weaken (r' := 2 * r / δ * (δ / 2)) (min_le_right ..) (le_of_eq (by field_simp))).relative (ann.map od) Λ0
  filter_upwards [h _ mem _ (ann.map od) ((1 + θ) * r) (by positivity) ((HasFewFunctions.of_relative (ε := δ / 2 * (1 + θ)) (ann.map od) Λ0.le
    ((down _ mem _ Λ0).trans_lt (by linarith))).weaken (by nlinarith) (le_of_eq (by field_simp)))] with i h
  have := B.count_pos b0 i
  refine (h.of ((((Under.comm (B.finite_pad b i) (sR.1.image _)).tens_left N).left (.assoc ..)).left (.of_subset (tens_mono ?_ le_rfl)))).weaken (by linarith) ?_
  · rw [lmul_tens]; exact image_mono subset_union_right
  · rw [← mul_assoc]; gcongr; nlinarith

theorem step (c : IsConvex D) (z : 0 ≤ D) (p : 0 < θ) (one : θ ≤ 1) : ∃ δ > 0, ∃ b : ℕ, ∀ ε > 0, ∃ J, ∃ η > 0, ∀ W ∈ B.chart.variety.sections ((b : ℝ) • B.cube),
    ∀ ⦃N A T : Set X.F⦄ ⦃μ r ρ ρ' : ℝ⦄, X.IsSystem η D N → Shaped η D A → 0 < r → r ≤ μ → HasFewFunctions B.L δ μ (tens (copies N J) A) → HasFewFunctions B.L δ r (tens N A) →
      T.Finite → T ⊆ span X.kᵐᵒᵖ (tens N A) → HasFewFunctions X.k 0 ρ T → ¬HasFewFunctions B.L θ ρ' T →
      ∃ A', Shaped ε (D + ((b : ℝ) • B.Z + D)) A' ∧ Under X.k 0 A' A ∧ Under X.k θ A A' ∧ B.Bounded W ε (4 * (r - ρ') + θ * μ + ρ) (tens N A') := by
  obtain ⟨τ, rfl⟩ : ∃ τ, θ = 20 * τ := ⟨θ / 20, by ring⟩
  have τ0 : 0 < τ := by linarith
  have sq : τ * τ ≤ τ / 20 := by nlinarith
  obtain ⟨δ, δ0, b, b0, slopes⟩ := B.slopes_seed c z (mul_pos τ0 τ0)
  refine ⟨δ, δ0, b, fun ε ε0 => ?_⟩
  obtain ⟨J, J0, inv⟩ := Real.exists_nat_pos_inv_lt (lt_min τ0 (by positivity : 0 < ε / 3))
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (lt_min δ0 ε0) (2 * J + 7 : ℝ)
  rw [lt_min_iff] at inv tiny
  have Jη : 0 < J * η := by positivity
  refine ⟨J, η, η0, fun W w N A T μ r ρ ρ' n a r0 le all few fT sub size low => ?_⟩
  have μ0 := r0.trans_le le
  have a' := a.mono (δ := δ) (by linarith) le_rfl
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt (mul_pos τ0 μ0) T.ncard
  have rich {c} (l : c < 1) : ∀ᶠ i in late, c ≤ excess X.k (B.count b i) (B.chart.variety.pad ((b : ℝ) • B.cube) i) ∅ :=
    Blur.True.stable_lower (B.chart.even _ (B.isPolytope_cube.natCast_smul b)) (by have := B.vol_box; positivity) (B.vol_cube b).ge l
  obtain ⟨i, all, few, sP, w, rich, isRich_field₂⟩ := ((slopes ((n.copies J).mono (by linarith)) a' μ μ0 all).and <| (slopes (n.mono (by linarith)) a' r r0 few).and <|
    (tendsto_systems.1 (B.tendsto_pad b) η η0).and <| ((B.chart.variety.tendsto_pad _).eventually (eventually_const _ w)).and <|
    (rich (c := 3 / 4) (by norm_num)).and (rich (sub_lt_self 1 ζ0))).exists
  obtain ⟨R, q, g, ann, sR, sg, rfl⟩ := a
  have κ0 := B.count_pos b0 i
  have fP := B.chart.variety.finite_pad ((b : ℝ) • B.cube) i
  obtain ⟨k, x, mx, j, lj, γ, ap, y, my, g', mg, q', new, down, up, t, ft, size, cover⟩ := exists_step (Λ := μ * B.count b i / τ) (θ := 4 * τ)
    (ℓ := B.count b i * (ρ' - τ * μ)) (s := 4 * (r - ρ') + 20 * τ * μ) n.1 (B.finite_pad b i) sR.1 fT ann (by positivity) κ0 J0 (mul_pos τ0 τ0) (by linarith)
    ((all.excess_le (by positivity)).trans_lt (by rw [show _ / _ = (1 + τ * τ) * τ by field_simp]; nlinarith)) few sub size
    (fun h => low (((h.of_long B.tower fP fT κ0 isRich_field₂).up B.le).weaken (by linarith) (by linarith)))
    (rich.trans ((Change.same _ B.tower).excess _ fP _ κ0).ge) (by
      rw [show μ * B.count b i / τ * (τ * τ + τ * τ) = 2 * τ * μ * B.count b i by field_simp; ring]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul (sq.trans (by linarith : _ ≤ τ)) le r0.le τ0.le) κ0.le, show 0 < τ * μ * B.count b i by positivity])
  have single {ε D N x} (h : X.IsSystem ε D N) (m : x ∈ span X.kᵐᵒᵖ N) := h.of_span (finite_singleton x) (singleton_subset_iff.2 m)
  have sy := single ((((n.copies j).mono (δ := (J + 1) * η) (by gcongr)).copy γ).mul (sP.tens sR) ap) my
  refine ⟨_, ⟨_, q', g', new, ((single (sP.union (sP.const k)) mx).tens sR).mono (by linarith) (le_add_of_nonneg_left z),
    (single (((sg.move odd).mono le_rfl ?_).union (sy.union (sy.const (ev k)))) (by simp only [image_singleton, map_ev]; exact mg)).mono (by linarith), rfl⟩,
    down, up.weaken (by linarith), _, w k, t, ft, size, ?_⟩
  · exact le_add_of_nonneg_right (add_nonneg (smul_nonneg b.cast_nonneg B.Z_nonneg) z)
  · simpa only [pad, image_union, image_image, map_mul, B.tower] using cover.weaken (δ := ε) (by linarith)

end Fibration

end FormsAsCovers.Summit.Diagonal
