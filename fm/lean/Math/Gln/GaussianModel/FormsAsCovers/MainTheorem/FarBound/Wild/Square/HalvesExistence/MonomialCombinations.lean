import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ApproximateInclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ThinSets

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Model
open Diagonal.True (Under mem_sup_ideal)
open Diagonal.Seeds (mul_mem_span)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise

section
variable {k F ι : Type} [OpField k] [OpField F] [Consts k F] {ε δ : ℝ} {A B C D : ι → Set F}

variable (k) in
def HasCommonDenominator (ε : ℝ) (A B : ι → Set F) : Prop := ∃ d w : F, IsUnit d ∧ ‖w‖ ≤ ε ∧ ∀ i, ∀ a ∈ A i, ∃ b ∈ span kᵐᵒᵖ (B i), w ∣ d * a - b

namespace HasCommonDenominator

theorem of {A B : Set F} : Under k ε A B → HasCommonDenominator k ε (fun _ : ι => A) fun _ => B | ⟨d, w, u, n, h⟩ => ⟨d, w, u, n, fun _ => h⟩

theorem refl (A : ι → Set F) : HasCommonDenominator k 0 A A := ⟨1, 0, isUnit_one, by simp, fun _ a m => ⟨a, subset_span m, by simp⟩⟩

theorem mono (l : ε ≤ δ) : HasCommonDenominator k ε A B → HasCommonDenominator k δ A B | ⟨d, w, u, n, h⟩ => ⟨d, w, u, n.trans l, h⟩

theorem trans : HasCommonDenominator k ε A B → HasCommonDenominator k δ B C → HasCommonDenominator k (ε + δ) A C := fun ⟨d, w, u, n, h⟩ ⟨e, y, v, m, l⟩ => by
  obtain ⟨z, p, q, r⟩ := exists_gcd (e * w) y
  refine ⟨e * d, z, v.mul u, by grw [r, rank_mul_le_right, n, m], fun j a i => ?_⟩
  obtain ⟨b, i, h⟩ := h j a i
  refine (mem_sup_ideal.1 ((span_le (p := (span kᵐᵒᵖ (C j) ⊔ ideal k y).comap (lmul k e))).2 (fun b i => mem_sup_ideal.2 (l j b i)) i)).imp fun c => .imp_right fun l => ?_
  simpa [mul_sub, mul_assoc] using ((Dvd.intro _ p).trans (mul_dvd_mul_left e h)).add ((Dvd.intro _ q).trans l)

protected theorem tens : HasCommonDenominator k ε A B → HasCommonDenominator k δ C D → HasCommonDenominator k (ε + δ) (fun i => tens (A i) (C i)) fun i => tens (B i) (D i) := fun ⟨d, w, u, n, h⟩ ⟨e, y, v, m, l⟩ =>
  trans (B := fun i => tens (B i) (C i)) ⟨ev d, ev w, u.map ev, by simpa, fun t => tens_subset.2 fun a i c j => let ⟨b, i, h⟩ := h t a i
    ⟨_, tens_subset_span le_rfl subset_span (mul_mem_tens i j), by simpa [sub_mul, mul_assoc] using (map_dvd ev h).mul_right (od c)⟩⟩
    ⟨od e, od y, v.map od, by simpa, fun t => tens_subset.2 fun a i c j => let ⟨b, j, z, h⟩ := l t c j
      ⟨_, tens_subset_span subset_span le_rfl (mul_mem_tens i j), ev a * od z, by
        rw [← (commute_evenEmbedding_oddEmbedding a e).left_comm, ← (commute_evenEmbedding_oddEmbedding a y).left_comm, ← mul_sub, ← map_mul, ← map_mul, ← map_sub, h]⟩⟩

theorem copy [Serves k F] [Finite ι] (c : ∀ i, (A i).Finite) (g : 𝔖) (h : ∀ i, ∀ a ∈ A i, g • a ∈ B i) : HasCommonDenominator k 0 A B := by
  obtain ⟨f, sub⟩ := countable_iff_exists_subset_range.1 (finite_iUnion c).countable
  obtain ⟨θ, u, -, e⟩ := Serves.out (K := k) g ∅ f countable_empty nofun
  refine ⟨_, 0, u.map (emb k F), by simp, fun j a m => ⟨_, Submodule.smul_mem _ (.op θ) (subset_span (h j a m)), ?_⟩⟩
  obtain ⟨i, rfl⟩ := sub (mem_iUnion_of_mem j m)
  exact zero_dvd_iff.2 (sub_eq_zero.2 (e i))

end HasCommonDenominator

theorem forall_tens {A B : Set F} {p : F → Prop} : (∀ s ∈ tens A B, p s) ↔ ∀ a ∈ A, ∀ b ∈ B, p (ev a * od b) :=
  ⟨fun h _ i _ j => h _ (mul_mem_tens i j), fun h _ m => let ⟨a, i, b, j, e⟩ := mem_tens.1 m; e ▸ h a i b j⟩

end

variable {P α ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {D : P → ℝ} {Q : ∀ n, Val (X.E n) → ℝ} {ε δ : ℝ} {N : Set X.F} {U : Set (Set X.F)}

theorem tendsto_singleton (c : IsConvex D) {l : Filter α} {z : α → X.F} :
    Tendsto (fun i => ({z i} : Set X.F)) l (X.systems D) ↔ Tendsto (X.self.embed <| z ·) l (X.self.nearby D) := by
  rw [tendsto_systems]
  refine ⟨fun h => (Over.hasBasis_nearby D).tendsto_right_iff.2 fun ε p => (h ε p).mono fun i h => ?_,
    fun h ε p => (h.eventually (Over.nearby_cleared c (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p)).mono fun i h => ⟨finite_singleton _, by rwa [image_singleton]⟩⟩
  obtain ⟨T, count, lies⟩ := exists_lies (X.self.embed (z i))
  obtain ⟨_, ⟨τ, m, rfl⟩, off, y, large, small, h⟩ := h.2.fresh (h.1.image _).countable count
  obtain ⟨_, ⟨β, k, rfl⟩, w, e⟩ := mem_sup_ideal.1 (h _ ⟨_, rfl, rfl⟩)
  rw [← (show X.self.embed (z i) * X.self.fn.toAddMonoidHom τ = _ from Apart.commute ⟨T, lies, off⟩)] at e
  exact ⟨τ, m, β, k, large, (congrArg _ e).trans_le ((rank_mul_le_left ..).trans small)⟩

variable (X) in
theorem exists_inverse (p : 0 < ε) : ∃ δ > 0, ∀ σ : X.Fˣ, X.IsSystem δ 0 {σ.1} → X.IsSystem ε 0 {σ⁻¹.1} :=
  ((hasBasis_systems (X := X) 0).comap fun σ : X.Fˣ => {σ.1}).eventually_iff.1 <| tendsto_systems.1 ((tendsto_singleton (Near.zero (X := X)).1).2
    (Over.nearby_inv (b := fun σ : X.Fˣ => X.self.embed σ⁻¹.1) ((tendsto_singleton (Near.zero (X := X)).1).1 tendsto_comap)
      (by simpa only [← map_mul, Units.mul_inv, map_one, sub_self, norm_zero] using tendsto_const_nhds))) ε p

variable (X ι) in
theorem exists_union [Finite ι] (p : 0 < ε) : ∃ δ > 0, ∀ N : ι → Set X.F, (∀ i, X.IsSystem δ 0 (N i)) → X.IsSystem ε 0 (⋃ i, N i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt p (Fintype.card ι + 1)
  refine ⟨δ, z, fun N h => .mono ?_ l.le⟩
  simpa using Finset.induction_on (motive := fun s => X.IsSystem ((s.card + 1) * δ) 0 (⋃ i ∈ s, N i)) .univ ((isSystem_one (by simpa)).subset (by simp))
    fun i s n k => by rw [Finset.set_biUnion_insert]; exact ((h i).union k).mono (by simp [n]; linarith)

theorem tendsto_range [Finite ι] {l : Filter α} {z : α → ι → X.F} (h : ∀ i, Tendsto (fun a => ({z a i} : Set X.F)) l (X.systems 0)) :
    Tendsto (range <| z ·) l (X.systems 0) := tendsto_systems.2 fun _ p => let ⟨δ, q, k⟩ := exists_union ι X p
  (eventually_all.2 fun i => tendsto_systems.1 (h i) δ q).mono fun a h => iUnion_singleton_eq_range (z a) ▸ k _ h

theorem isSystem_lmul {u} : X.IsSystem ε 0 {u} → X.IsSystem δ 0 N → X.IsSystem (ε + δ) 0 ((u * ·) '' N) := fun ⟨_, h⟩ ⟨f, k⟩ => by
  obtain ⟨σ, m, y, a, b, h⟩ := h.exists_moved even
  obtain ⟨τ, n, z, a', b', k⟩ := k.exists_moved odd
  obtain ⟨β, i, h⟩ := mem_sup_ideal.1 (h _ ⟨u, rfl, rfl⟩)
  obtain ⟨w, x₁, x₂, l⟩ := exists_gcd y (β * z)
  simp only [IsSystem, zero_add, add_smul] at i k ⊢
  refine ⟨f.image _, ev σ * od τ, Over.mul_mem_sections_add (Over.move_mem_sections_of_mem _ m) (Over.move_mem_sections_of_mem _ n), w, by linarith [rank_sylvester (ev σ) (od τ), norm_hom ev σ, norm_hom od τ],
    by linarith [rank_mul_le_right β z], forall_mem_image.2 (forall_mem_image.2 fun s m => ?_)⟩
  obtain ⟨γ, j, k⟩ := mem_sup_ideal.1 (k _ ⟨s, m, rfl⟩)
  refine mem_sup_ideal.2 ⟨_, Over.mul_mem_sections_add i j, ((((Dvd.intro _ x₁).trans h).mul_right (ev (X.self.embed s) * od (od τ))).add
    ((Dvd.intro _ x₂).trans (mul_dvd_mul_left β k))).trans (dvd_of_eq ?_)⟩
  rw [map_mul, map_mul, map_mul, (commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm, sub_mul, mul_sub]; exact sub_add_sub_cancel ..

variable (X) in
theorem eventually_fresh (p : 0 < ε) : ∀ᶠ N in X.systems 0, ∃ M, X.IsSystem ε 0 M ∧ ∃ σ y : X.F, IsUnit σ ∧ ‖y‖ ≤ ε ∧
    ∀ a ∈ N, ∃ b ∈ span X.kᵐᵒᵖ (od '' M), y ∣ ev a * od σ - b := by
  have z : 0 < ε / 4 := by positivity
  have big := X.isBig_first.smul z
  obtain ⟨T, t⟩ := X.exists_near big.1
  obtain ⟨m, pos, inv⟩ := Real.exists_nat_pos_inv_lt z
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt z (m + 1 : ℝ)
  obtain ⟨v, v0, l⟩ := exists_between (lt_min big.3 one_pos)
  filter_upwards [systems_defect .zero t big.3 (mul_pos v0 θ0), systems_finite 0] with N h f
  obtain ⟨i, h, rich, sys⟩ := (h.and ((t.eventually_le_excess_tailChartSectionSet v0 (lt_min_iff.1 l).1 z).and (tendsto_systems.1 t.tendsto_pad _ z))).exists
  rw [zero_add] at h
  have fin := sys.1.image od
  obtain ⟨σ, -, large, g, w, n, fix, k⟩ := Variety.exists_denominator (θ := θ) (f.image ev) fin fin
    (by rintro _ ⟨s, -, rfl⟩ _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> exact evenEmbedding_apart_oddEmbedding ..) (mul_pos (tailChartUnit_pos i) v0)
    ((excess_le_mul ((one_le_inv₀ v0).2 (lt_min_iff.1 l).2.le)).trans_lt (by rw [mul_inv_cancel_right₀ v0.ne', inv_mul_lt_iff₀ v0]; exact h)) pos
  rw [← image_empty od, excess_image_oddEmbedding sys.1 finite_empty] at large
  have := f.to_subtype; have := (fin.insert σ).to_subtype
  obtain ⟨γ, e : ∀ a ∈ _, od a = _⟩ := exists_move_on odd (fin.insert σ).countable
  obtain ⟨j, x, y⟩ := Apart.exists_glue (x := fun s : N => g • ev s.1) (y := fun s : ↥(insert σ (od '' X.tailChartSectionSet T i)) => s.1) (g := g⁻¹) (h := γ)
    (pi_apart.2 fun s => .symm <| pi_apart.2 fun ⟨a, o⟩ => .symm <| o.elim (fun e => e ▸ (k _ ⟨s, s.2, rfl⟩).1) fun o =>
      let ⟨b, _, e⟩ := o; by simpa only [e, fix a (.inl o)] using (evenEmbedding_apart_oddEmbedding s.1 b).smul g)
    (pi_apart.2 fun s => .symm <| pi_apart.2 fun a => by simpa [← e a a.2] using (evenEmbedding_apart_oddEmbedding s.1 a.1).symm)
  replace y (a m) : j • a = od a := (congrFun y ⟨a, m⟩).trans (e a m).symm
  obtain ⟨u, unit, near⟩ : ∃ u, IsUnit u ∧ ‖u - σ‖ ≤ 1 - ‖σ‖ := by
    obtain ⟨c, a, b⟩ := exists_isUnit_add X.k σ
    exact ⟨_, b, by simp; linarith⟩
  obtain ⟨r, x₁, x₂, le⟩ := exists_gcd (j • w) (od (u - σ))
  refine ⟨_, ((sys.narrow z.le).move odd).mono (by linarith), u, r, unit, by rw [rank_smul, norm_hom] at le; linarith, fun a m => ?_⟩
  obtain ⟨b, i, h⟩ := mem_sup_ideal.1 (k _ ⟨a, m, rfl⟩).2
  refine ⟨_, image_congr (fun a m => y a (.inr m)) ▸ copy_mem_span j i, (((Dvd.intro _ x₁).trans (map_dvd (MulSemiringAction.toRingHom 𝔖 _ j) h)).add
    ((Dvd.intro _ x₂).mul_right (ev a))).trans (dvd_of_eq ?_)⟩
  have x : j • g • ev a = ev a := by simpa using congrFun x ⟨a, m⟩
  rw [MulSemiringAction.toRingHom_apply, smul_sub, smul_mul', x, y σ (.inl rfl), ← (commute_evenEmbedding_oddEmbedding ..).eq, map_sub]; noncomm_ring

variable (X ι) in
theorem exists_insert [Finite ι] (p : 0 < ε) : ∃ δ > 0, ∀ u : ι → X.Fˣ, (∀ i, X.IsSystem δ 0 {(u i).1}) →
    ∃ M, X.IsSystem ε 0 M ∧ HasCommonDenominator X.k ε (fun _ => 1) fun i => tens {(u i).1} M := by
  have := Fintype.ofFinite ι
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt p (Fintype.card ι + 1)
  obtain ⟨a, a0, fresh⟩ := (hasBasis_systems 0).eventually_iff.1 (eventually_fresh X z)
  obtain ⟨b, b0, union⟩ := exists_union ι X a0
  refine (exists_inverse X b0).imp fun δ => .imp_right fun inv u h => ?_
  obtain ⟨M, sys, σ, y, unit, n, h⟩ := fresh (union _ fun i => inv _ (h i))
  obtain ⟨w, dvd, rank⟩ := exists_dvd_all .univ fun i => ev (u i).1 * y
  have : 0 ≤ Fintype.card ι * η := by positivity
  refine ⟨M, sys.mono (by linarith), od σ, w, unit.map od, rank.trans ((Finset.sum_le_card_nsmul _ _ η fun _ _ => (rank_mul_le_right ..).trans n).trans (by simp; linarith)), ?_⟩
  rintro i _ rfl
  obtain ⟨c, m, h⟩ := h _ (mem_iUnion_of_mem i rfl)
  refine ⟨_, Diagonal.Seeds.single_tens (u i).1 M ▸ mul_mem_span _ m, (dvd i (by simp)).trans ((mul_dvd_mul_left _ h).trans (dvd_of_eq ?_))⟩
  rw [mul_sub, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, mul_one]

theorem exists_scalars (c : IsConvex D) (p : 0 < ε) : ∃ δ > 0, ∀ n (Ψ : Set (X.E n)), Ψ.Finite → (∀ ψ ∈ Ψ, ∀ p, X.val n p ψ ≤ D p + δ * X.weak p) →
    X.IsSystem ε D ((X.chart n).x '' Ψ) := by
  refine (X.self.terms_cleared c (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p).imp fun δ => .imp_right fun h n Ψ f l => ?_
  lift Ψ to Finset (X.E n) using f
  obtain rfl | ne := Ψ.eq_empty_or_nonempty
  · exact (tendsto_systems.1 (X.exists_near c).choose_spec.tendsto_pad ε p).exists.choose_spec.subset (by simp)
  have := h n (Ψ.sup' ne ·) ⟨Ψ, ne, rfl⟩ fun p => Finset.sup'_le _ _ (l · · p)
  rw [self_sections] at this
  exact ⟨toFinite _, by simpa using ((Powers.tendsto_monomials (X := (X.chart n).variety.toPads) (D := (Ψ.sup' ne ·)) (show Tendsto (fun _ : ℕ => 1) late _ from
    fun _ m => mem_map.2 (univ_mem' fun _ => (X.chart n).variety.one_mem_sections m)) (fun _ => Ψ.finite_toSet) fun _ _ m G => Ψ.le_sup' G m).eventually this).exists.choose_spec⟩

theorem eventually_expands (q : X.Near D Q) (p : 0 < ε) : ∀ᶠ V in X.systems D, ∀ᶠ n in late, ∃ Ψ ⊆ Toric.points (Q n), Ψ.Finite ∧ ∃ N, X.IsSystem ε 0 N ∧
    ∀ a ∈ V, ∃ b ∈ span X.kᵐᵒᵖ ((X.chart n).x '' Ψ * N), ‖a - b‖ ≤ ε := by
  obtain ⟨δ, z, inv⟩ := exists_inverse X (half_pos p)
  obtain ⟨θ, θ0, l⟩ := exists_pos_mul_lt (lt_min z p) 4
  rw [lt_min_iff] at l
  have big := X.isBig_first.smul θ0
  obtain ⟨T, t⟩ := X.exists_near big.1
  filter_upwards [systems_fraction q t big.3 p, systems_finite D] with V h f
  filter_upwards [eventually_pair_iff_eventually_eventually.1 h, eventually_pair_iff_eventually_eventually.1 (tendsto_systems.1 t.tendsto_pad θ θ0), t.eventually_sections (eventually_isSystem _ θ0)] with n h pad sec
  choose! a ma b mb e using fun ψ (m : ψ ∈ Toric.points _) => Set.mem_add.1 ((Toric.points_add (q.2 n) (t.2 n)).le m)
  have fin (i) := (X.chart n).finite_grid i (Q n + T n)
  obtain ⟨i, ⟨_, m, ⟨σ, rfl⟩, γ, y, small, h⟩, pad, sys⟩ := (h.and (pad.and (Powers.tendsto_monomials (X := (X.chart n).variety.toPads) (D := T n) (X.chart n).axioms.narrow
    (fun i => (fin i).image b) (fun _ => forall_mem_image.2 fun _ m => mb _ m.2) sec))).exists
  obtain ⟨g, k : ∀ a ∈ V, ev a = _⟩ := exists_move_on even f.countable
  refine ⟨_, image_subset_iff.2 fun _ m => ma _ m.2, (fin i).image a, _, ((isSystem_lmul (u := od σ⁻¹.1) (image_singleton ▸ (inv σ ((((pad.narrow θ0.le).union
    (isSystem_one θ0)).of_span (finite_singleton _) (singleton_subset_iff.2 m)).mono (by linarith))).move odd) ((IsSystem.narrow sys θ0.le).copy γ)).copy g⁻¹).mono (by linarith), fun s m => ?_⟩
  obtain ⟨c, sp, w, h⟩ := mem_sup_ideal.1 (h s m)
  refine ⟨_, Submodule.span_mono ?_ (copy_mem_span g⁻¹ (mul_mem_span (od σ⁻¹.1) sp)), ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨ψ, i, rfl⟩, v, j, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨ψ, i, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨ψ, i, rfl⟩, rfl⟩, v, j, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    conv_rhs => rw [← e ψ i.2]
    simp only [AddChar.map_add_eq_mul, smul_mul', (X.chart n).smul_x, mul_assoc]
    exact (Apart.of_fixed ((X.chart n).smul_x · _)).commute.left_comm _
  rw [← rank_smul g, smul_sub, smul_inv_smul, ← k s m, ← rank_unit_mul (σ.isUnit.map od), mul_sub, ← mul_assoc, ← map_mul, σ.mul_inv, map_one, one_mul, ← (commute_evenEmbedding_oddEmbedding ..).eq, h]
  exact (rank_mul_le_left ..).trans small

end FormsAsCovers.Summit.Far.Halves
