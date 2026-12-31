import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.TwoPlaceConstantTerm

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic Cusp
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place Idele)
open KatoIdentity (step unip orb localRep)
open Norms (component_place_ne)
open scoped AdeleRing Pointwise ENNReal
variable {ι ι' n R E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [Field E] [NumberField E] {C : Cartan ι}
  {C' : Cartan ι'} (G : Chevalley C n) (σ : C'.Embedding C) {v u : Place E} (ℓ : Tame v) (ℓ' : Tame u) (χ η : ι → ℂˣ)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

variable (v) in
def parabolicProductLocus : Set (Horn E G σ) := {x | G.component v x.out ∈ SetLike.coe (first G v) * SetLike.coe (par K G (face σ))}

structure Mild (Ψ : ℕ → Horn E G σ → ℂ) (b : ℕ → Horn E G σ → ℝ≥0∞) : Prop where
  measurable (k) : Measurable (Ψ k)
  measurable' (k) : Measurable (b k)
  bounded : ∃ c ≠ ⊤, ∀ k, ∫⁻ x, b k x ^ 2 ∂horn E G σ ≤ c
  le (k x) : ‖Ψ k x‖ₑ ≤ b k x
  smooth : ∀ ε > 0, ∀ᶠ p : G.points 𝔸[E] × ℕ in 𝓝 1 ×ˢ atTop, ∀ x, ‖Ψ p.2 (p.1 • x) - Ψ p.2 x‖ₑ ≤ ε * b p.2 x
  inv (k g) : ∀ u ∈ rad 𝔸[E] G (face σ), Ψ k ↑(g * u) = Ψ k g

variable (u) in
structure Sliced (Ψ : ℕ → Horn E G σ → ℂ) : Prop where
  level {j} : j ∈ first G v → ∀ k g, Ψ k ↑(G.place v j * g) = Ψ k g
  levi {j} : j ∈ iwahori (G.levi σ) ℓ → ∀ k g, Ψ k ↑(G.place v (ofLevi G σ j) * g) = Ψ k g
  rel (ν) : (∀ j, 0 ≤ C.A (σ j) ⬝ᵥ ν) → ∃ (O : Finset (_ ⧸ iwahori G ℓ)) (x : _ → unip G v C.reg), (O.card : ℂ) ≠ 0 ∧ ∃ e, TendstoZeroL2 (horn E G σ) e ∧
    ∀ k g, G.component v g ∈ par K G (face σ) → ↑g ∈ parabolicProductLocus G σ u → ∀ j ∈ first G v,
      ‖∑ y ∈ O, Ψ k ↑((G.place v ((x y).1 * step G ℓ ν))⁻¹ * g) - O.card * (char ν χ / scale ℓ ν) * Ψ k g‖ₑ ≤ e k ↑(G.place v j * g)

theorem exists_centre' : ∃ Z, IsCompact Z ∧ ∀ g, ∃ z ∈ Z, ∃ c ∈ par _ G (face σ), ∃ q ∈ stem E G σ,
    (∀ v : Place E, G.component v c = 1) ∧ (∀ x, Commute c (ofLevi G σ x).1) ∧ z * c * q = g := by
  obtain ⟨T, cT, unit⟩ := GaussianFoundations.Ideles.exists_compact («K» := E)
  refine ⟨_, (isCompact_maximalCompact₂ G).mul ((isCompact_pi_infinite fun _ : ι => cT).image (f := toral G) (G.isClosedEmbedding_points.continuous_iff.2 (continuous_torus G))), fun g => ?_⟩
  obtain ⟨k, hk, y, u, hu, rfl⟩ := exists_iwasawa G g
  choose a ha using fun i => unit ((dilate E (height (y i)))⁻¹ * y i) (by rw [inorm_height]; simp)
  obtain ⟨s, e⟩ : ∃ s, toral G y = toral G (fun i => (dilate E (height (y i)))⁻¹ * y i * GaussianFoundations.Ideles.diag (a i)) * split G E s * (toral G (GaussianFoundations.Ideles.diag <| a ·))⁻¹ := by
    refine ⟨intMap ℝ C.A *ᵥ fun i => height (y i), ?_⟩
    rw [split_eq, mulVec_mulVec, nonsing_inv_mul _ (isUnit_cartan C), one_mulVec, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun i => by simp only [Pi.mul_apply, Pi.inv_apply]; rw [mul_right_comm, mul_inv_cancel_right, inv_mul_cancel_comm])
  have m := (ofLevi G σ (split _ E (s ∘ σ))).2
  refine ⟨_, Set.mul_mem_mul hk ⟨_, ha, rfl⟩, split G E s * (ofLevi G σ (split _ E (s ∘ σ))).1⁻¹, mul_mem (toral_mem _ _ _) (inv_mem (horo_le G σ m)), _,
    mul_mem (mul_mem (Subgroup.mem_sup_left m) (inv_mem (Subgroup.mem_sup_right (toral_mem_rationalParabolic G σ a)))) (Subgroup.mem_sup_left (mem_horo_of_U (u := u) hu)), fun v => ?_,
    commute_levi G σ (by simp [char_dilate, pair_simple]), by rw [e]; simp only [mul_assoc, inv_mul_cancel_left]⟩
  rw [map_mul, map_inv, component_split, one_mul, inv_eq_one]
  exact Subtype.ext congr($(component_split (G.levi σ) v (s ∘ σ)).1)

theorem dense_units (ne : v ≠ u) : DenseRange fun x => (Units.map (algebraMap E K : E →* K) x, Units.map (algebraMap E (u.adicCompletion E) : E →* u.adicCompletion E) x) := by
  have s : Function.Surjective fun a : 𝔸[E] => (GaussianFoundations.Ideles.ev v a, GaussianFoundations.Ideles.ev u a) := fun x => ⟨adeleAt v x.1 + adeleAt u x.2, by simp [ev_adeleAt_ne, ne, ne.symm]⟩
  refine (Dense.preimage (s.denseRange.comp Norms.denseRange_pair (by fun_prop)) (Units.isOpenMap_val.prodMap Units.isOpenMap_val)).mono ?_
  rintro ⟨a, b⟩ ⟨x, e⟩
  simp only [Function.comp_apply, Norms.ev_pair, Prod.map_apply, Prod.mk.injEq] at e
  exact ⟨.mk0 x.2 fun o => a.ne_zero (by simp [← e.1, o]), Prod.ext (Units.ext e.1) (Units.ext e.2)⟩

theorem exists_open {g} (m : g ∈ SetLike.coe (first G v) * SetLike.coe (par K G (face σ))) :
    ∃ ρ, G.place v ρ ∈ stem E G σ ∧ IsOpen {z | g * ρ * toral G z ∈ first G v} ∧ ∃ z, g * ρ * toral G z ∈ first G v := by
  obtain ⟨j, hj, p, hp, rfl⟩ := m
  obtain ⟨ρ, h, z, e⟩ := exists_horo_toral G σ (inv_mem hp)
  exact ⟨ρ, Subgroup.mem_sup_left ((isFactor G σ v).up ⟨ρ, h⟩),
    (isOpen_first G v).preimage (Continuous.const_mul (f := toral G) (G.isClosedEmbedding_points.continuous_iff.2 (continuous_torus G)) _), z, by simpa [mul_assoc, e] using hj⟩

theorem exists_stem₂ (ne : v ≠ u) {g} (p : G.component v g ∈ SetLike.coe (first G v) * SetLike.coe (par K G (face σ)))
    (q : G.component u g ∈ SetLike.coe (first G u) * SetLike.coe (par _ G (face σ))) :
    ∃ q ∈ stem E G σ, G.component v (g * q) ∈ first G v ∧ G.component u (g * q) ∈ first G u := by
  obtain ⟨⟨ρ, a, o, z, h⟩, ρ', a', o', z', h'⟩ := And.intro (exists_open G σ p) (exists_open G σ q)
  obtain ⟨x, r, s⟩ := (DenseRange.piMap fun _ : ι => dense_units ne).exists_mem_open
    ((o.preimage (f := fun (y : ι → _ × _) i => (y i).1) (by fun_prop)).inter (o'.preimage (f := fun (y : ι → _ × _) i => (y i).2) (by fun_prop))) ⟨fun i => (z i, z' i), h, h'⟩
  refine ⟨_, mul_mem (mul_mem a a') (Subgroup.mem_sup_right (toral_mem_rationalParabolic G σ x)), ?_⟩
  simp only [map_mul, component_place, component_place_ne G _ ne, component_place_ne G _ ne.symm, mul_one, one_mul, ← mul_assoc]
  have e (v : Place E) : G.component v (toral G (GaussianFoundations.Ideles.diag <| x ·)) = toral G fun i => Units.map (algebraMap E (v.adicCompletion E) : E →* _) (x i) := map_toral ..
  rw [e, e]; exact ⟨r, s⟩

theorem exists_reps₂ (ne : v ≠ u) : ∃ V, IsOpen V ∧ (∀ g ∈ V, G.component v g ∈ first G v ∧ G.component u g ∈ first G u) ∧
    (∀ U ∈ 𝓝 1, ∀ᶠ x in 𝓝 1, ∀ g ∈ V, g * (ofLevi G σ x).1 * g⁻¹ ∈ U) ∧ ∀ x ∈ parabolicProductLocus G σ v ∩ parabolicProductLocus G σ u, ∃ z ∈ V, ∃ ρ : horo 𝔸[E] G σ, ↑(z * ρ.1) = x := by
  obtain ⟨Z, cZ, h⟩ := exists_centre' (E := E) G σ
  have o := ((isOpen_first G v).preimage (G.continuous_component v)).inter ((isOpen_first G u).preimage (G.continuous_component u))
  have closed (v : Place E) := ((isClosed_par G (face σ)).mul_left_of_isCompact (isCompact_first G v)).preimage (G.continuous_component v)
  obtain ⟨s, sub, fin, cov⟩ := (cZ.inter_right ((closed v).inter (closed u))).elim_finite_subcover_image (b := (stem E G σ : Set (G.points 𝔸[E])))
    (fun q _ => o.preimage (continuous_mul_const q)) fun z m => let ⟨_, hq, m⟩ := exists_stem₂ G σ ne m.2.1 m.2.2; Set.mem_biUnion hq m
  obtain ⟨W, cW, int⟩ := exists_compact_superset (cZ.mul fin.isCompact)
  refine ⟨_, o.inter (isOpen_interior.mul_right (s := interior W) (t := {c | ∀ x, Commute c (ofLevi G σ x).1})), fun _ => And.left, fun U hU => ?_, fun x m => ?_⟩
  · filter_upwards [(continuous_subtype_val.comp' (continuous_ofLevi (G := G) (σ := σ))).tendsto' 1 1 (by simp) (eventually_conj cW hU)] with x h
    rintro _ ⟨-, z, hz, c, hc, rfl⟩
    simpa [mul_assoc, (hc x).left_comm] using h z (interior_subset hz)
  obtain ⟨z, hz, c, hc, q, hq, one, comm, eq⟩ := h x.out
  have le : stem E G σ ≤ par _ G (face σ) := sup_le (horo_le G σ) inf_le_right
  have cell {v} : x ∈ parabolicProductLocus G σ v → G.component v z ∈ SetLike.coe (first G v) * SetLike.coe (par _ G (face σ)) := fun ⟨j, hj, p, hp, e⟩ =>
    ⟨j, hj, p * G.component v q⁻¹, mul_mem hp (G.map_mem_P _ _ (le (inv_mem hq))), by simp [← mul_assoc, e, ← eq, one]⟩
  obtain ⟨r, hr, m⟩ := Set.mem_iUnion₂.1 (cov ⟨hz, cell m.1, cell m.2⟩)
  have mr := (stem E G σ).inv_mem (sub hr)
  obtain ⟨ρ, a, γ, b, e⟩ := exists_mul_of_conj (fun _ h _ => conj_mem_horo (Subgroup.mem_inf.1 h).2)
    (mul_mem (mul_mem (Subgroup.mem_sup_left (commutator_mem (inv_mem hc) (le mr))) mr) hq)
  exact ⟨z * r * c, ⟨by simpa [one] using m, Set.mul_mem_mul (int (Set.mul_mem_mul hz hr)) comm⟩, ⟨ρ, a⟩,
    (QuotientGroup.mk_mul_of_mem _ b).symm.trans (.trans (congrArg _ (by rw [← eq, mul_assoc _ ρ, e]; group)) x.out_eq')⟩

variable {G σ ℓ ℓ' χ η} {Ψ : ℕ → Horn E G σ → ℂ}

theorem mem_parabolicProductLocus {g : G.points 𝔸[E]} : ↑g ∈ parabolicProductLocus G σ v ↔ G.component v g ∈ SetLike.coe (first G v) * SetLike.coe (par K G (face σ)) := by
  obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (rationalParabolic E G σ) g
  refine exists_congr fun j => and_congr_right' ?_
  simp only [← eq_inv_mul_iff_mul_eq, exists_eq_right, e, map_mul, SetLike.mem_coe, ← mul_assoc]
  exact mul_mem_cancel_right (map_par G _ (Subgroup.mem_inf.1 γ.2).2)

theorem commonLevi_measurableSet_slab : MeasurableSet (parabolicProductLocus G σ v) :=
  ((isOpen_first G v).mul_right.preimage (G.continuous_component v)).measurableSet.congr (Set.ext fun _ => mem_parabolicProductLocus.symm)

theorem smul_mem_slab_iff_of_component_mem {a} (m : G.component v a ∈ first G v) : ∀ {x}, a • x ∈ parabolicProductLocus G σ v ↔ x ∈ parabolicProductLocus G σ v := @fun x => x.inductionOn' fun g => by
  refine mem_parabolicProductLocus.trans (Iff.trans ?_ mem_parabolicProductLocus.symm)
  exact ⟨fun ⟨j, h, p, k, e⟩ => ⟨_, mul_mem (inv_mem m) h, p, k, by simp [mul_assoc, e]⟩, fun ⟨j, h, p, k, e⟩ => ⟨_, mul_mem m h, p, k, by simp [mul_assoc, e]⟩⟩

theorem exists_sliced (W : Waves G ℓ χ (horn E G σ)) (inv : ∀ k g, ∀ u ∈ rad 𝔸[E] G (face σ), W.f k ↑(g * u) = W.f k g) (no : ¬TendstoZeroL2 (horn E G σ) (‖W.f · ·‖ₑ))
    (ne : u ≠ v) : ∃ (w : C.Weyl) (y : _), ¬Tendsto (fun k => ∫⁻ x in parabolicProductLocus G σ v, ‖W.f k (G.place v y • x)‖ₑ ^ 2 ∂horn E G σ) atTop (𝓝 0) ∧ ∀ (f : ℕ → Horn E G σ → ℂ) z,
      (∀ j ∈ iwahori G ℓ, ∀ k x, f k (G.place v j • x) = f k x) → (∀ k, ∀ x ∈ parabolicProductLocus G σ u, f k x = W.f k (G.place u z • x)) →
      Sliced G σ u ℓ (turn χ w) fun k x => f k (G.place v y • x) := by
  obtain ⟨w, pos, -, Y, -, cell, mass, rel⟩ := exists_slice σ W inv no
  refine ⟨w, weyl G w, fun t => mass (tendsto_nhds_bot_mono' t fun k => lintegral_mono_set (QuotientGroup.forall_mk.2 fun g m => mem_parabolicProductLocus.2 (cell g m))), fun f z fix eq => ?_⟩
  have level {j} (m : weyl G w * j * (weyl G w)⁻¹ ∈ iwahori G ℓ) (k g) : f k (G.place v (weyl G w) • ↑(G.place v j * g)) = f k (G.place v (weyl G w) • ↑g) := by
    simpa [mul_assoc] using fix _ m k ↑(G.place v (weyl G w) * g)
  refine ⟨fun m => level (KatoIdentity.radical_le G ℓ (conj_first G w m)), fun m => level (conj_levi_mem G σ ℓ pos m), fun ν d => ?_⟩
  obtain ⟨O, x, card, e, fades, le⟩ := rel ν d
  refine ⟨O, x, card, _, fades.smul (G.place u z), fun k g p q j m => ?_⟩
  have c (y g) := (commute_places G ne z y).left_comm g
  have this (y) : f k ↑(G.place v y * g) = W.f k ↑(G.place v y * (G.place u z * g)) :=
    c y g ▸ eq k _ ((smul_mem_slab_iff_of_component_mem (a := G.place v y) (by simp [component_place_ne, ne])).2 q)
  have le := le k (G.place u z * g) (by simpa [component_place_ne, ne.symm]) j m
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, c, Cusp.char_turn] at le ⊢
  simp only [← map_inv, ← mul_assoc _ _ g, ← map_mul (G.place v), this]
  simpa only [map_mul, map_inv, mul_assoc] using le

theorem exists_not_tendsto_lintegral_parabolicProductLocus_inter (W : Waves G ℓ χ (horn E G σ)) (W' : Waves G ℓ' η (horn E G σ)) (same : W'.f = W.f) (inv : ∀ k g, ∀ u ∈ rad 𝔸[E] G (face σ), W.f k ↑(g * u) = W.f k g)
    (no : ¬TendstoZeroL2 (horn E G σ) (‖W.f · ·‖ₑ)) (ne : v ≠ u) : ∃ w w' Ψ b, Mild G σ Ψ b ∧ Sliced G σ u ℓ (turn χ (w : C.Weyl)) Ψ ∧ Sliced G σ v ℓ' (turn η (w' : C.Weyl)) Ψ ∧
      ¬Tendsto (fun k => ∫⁻ x in parabolicProductLocus G σ v ∩ parabolicProductLocus G σ u, ‖Ψ k x‖ₑ ^ 2 ∂horn E G σ) atTop (𝓝 0) := by
  classical
  obtain ⟨w, y, mass, h⟩ := exists_sliced W inv no ne.symm
  have c (y z) (x : Horn E G σ) : G.place v y • G.place u z • x = G.place u z • G.place v y • x := by rw [smul_smul, commute_places G ne y z, mul_smul]
  have stay (z) {x} := smul_mem_slab_iff_of_component_mem (G := G) (σ := σ) (v := v) (a := G.place u z) (by simp [component_place_ne, ne]) (x := x)
  have mild (a : G.points 𝔸[E]) : Mild G σ (fun k x => W.f k (a • x)) fun k x => W'.b k (a • x) := by
    refine ⟨fun k => (W.measurable k).fun_comp (measurable_const_smul a), fun k => (W'.measurable' k).fun_comp (measurable_const_smul a), W'.bounded.imp fun c h => ⟨h.1, fun k =>
      ((measurePreserving_smul a _).lintegral_comp ((W'.measurable' k).pow_const 2)).trans_le (h.2 k)⟩, fun k _ => same ▸ W'.le k _, fun ε pos => ?_,
      fun k g => by simpa [mul_assoc] using inv k (a * g)⟩
    filter_upwards [(((IsTopologicalGroup.continuous_conj a).tendsto' 1 1 (by simp)).prodMap tendsto_id).eventually (W'.smooth ε pos)] with p h x
    simpa [mul_smul, same] using h (a • x)
  have level (j) (m : j ∈ iwahori G ℓ') (k x) : W.f k (G.place v y • G.place u j • x) = W.f k (G.place v y • x) := by rw [c, ← same, W'.level m]
  have M := mild (G.place v y)
  obtain ⟨V, e⟩ : ∃ V : Waves G ℓ' η (horn E G σ), ∀ k x, V.f k x = if x ∈ parabolicProductLocus G σ v then W.f k (G.place v y • x) else 0 := by
    refine ⟨⟨fun k x => if x ∈ parabolicProductLocus G σ v then W.f k (G.place v y • x) else 0, _,
      fun k => (M.measurable k).ite commonLevi_measurableSet_slab measurable_const, M.measurable', M.bounded, fun k x => ?_, fun m => ?_, fun ε pos => ?_,
      fun μ => ((W'.eigen μ).smul (G.place v y)).mono fun k x => ?_⟩, fun _ _ => rfl⟩
    · split_ifs <;> simp [M.le]
    · simp only [stay, level _ m, implies_true]
    · filter_upwards [M.smooth ε pos, (((isOpen_first G v).preimage (G.continuous_component v)).eventually_mem (x := 1) (by simp)).prod_inl _] with p h m x
      simp only [smul_mem_slab_iff_of_component_mem m]; split_ifs <;> simp [h]
    · simp only [defect, stay, c, same]; split_ifs <;> simp
  have cut (f : Horn E G σ → ℂ) (m) : ∫⁻ x, ‖if x ∈ parabolicProductLocus G σ v then f x else 0‖ₑ ^ 2 ∂m = ∫⁻ x in parabolicProductLocus G σ v, ‖f x‖ₑ ^ 2 ∂m :=
    .trans (lintegral_congr fun x => by split_ifs <;> simp [*]) (lintegral_indicator commonLevi_measurableSet_slab _)
  obtain ⟨w', z, mass, h'⟩ := exists_sliced V (fun k g r m => by
    rw [e, e]
    refine if_congr (mem_parabolicProductLocus.trans (.trans (exists_congr fun j => and_congr_right' ?_) mem_parabolicProductLocus.symm)) (M.inv k g r m) rfl
    simp only [← eq_inv_mul_iff_mul_eq, exists_eq_right, map_mul, SetLike.mem_coe, ← mul_assoc]
    exact mul_mem_cancel_right (map_par G _ (rad_le G _ m))) (fun f => mass (by simpa only [e, cut] using f.tendsto)) ne
  refine ⟨w, w', _, _, mild (G.place v y * G.place u z), ?_, ?_, ?_⟩ <;> simp only [mul_smul]
  · simpa only [c] using h (fun k x => W.f k (G.place u z • x)) z (fun j m k x => by rw [← c, W.level m]) fun _ _ _ => rfl
  · exact h' (fun k x => W.f k (G.place v y • x)) 1 level (by simp +contextual [e])
  · simpa only [e, stay, cut, Measure.restrict_restrict commonLevi_measurableSet_slab] using mass

theorem Sliced.exists_relations (h : Sliced G σ u ℓ χ Ψ) (ne : u ≠ v) {V : Set (G.points 𝔸[E])} (first' : ∀ g ∈ V, G.component v g ∈ first G v ∧ G.component u g ∈ first G u) :
    ∃ (J : Type) (O : Subtype (Contracts C') → Finset J) (h : _ → J → horo 𝔸[E] G σ) (z : _ → ℂ),
      (∀ i, ∃ e, TendstoZeroL2 (horn E G σ) e ∧ ∀ k, ∀ g ∈ V, ∀ ρ : horo 𝔸[E] G σ, ‖∑ y ∈ O i, Ψ k ↑(g * ((h i y)⁻¹ * ρ).1) - z i * Ψ k ↑(g * ρ.1)‖ₑ ≤ e k ↑(g * ρ.1)) ∧
      ∀ φ : ℕ → _, (∀ t, ‖φ t‖ = 1) → (∀ x : horo 𝔸[E] G σ, (∀ k, ∀ g ∈ V, ∀ ρ : horo 𝔸[E] G σ, Ψ k ↑(g * (x⁻¹ * ρ).1) = Ψ k ↑(g * ρ.1)) → ∀ t, automorphic _ E (toLevi _ G σ x) (φ t) = φ t) →
        (∀ i, Tendsto (fun t => ∑ y ∈ O i, automorphic _ E (toLevi _ G σ (h i y)) (φ t) - z i • φ t) atTop (𝓝 0)) → IsEigen (G.levi σ) ℓ (localRep _ v) (χ <| σ ·) φ := by
  choose O x card e fades rel using fun μ : Subtype (Contracts C') => h.rel (Function.extend σ μ.1 0) fun j => dot_levi σ j _ ▸ (μ.2 j).le
  choose first' other using first'
  have move {g} (m : g ∈ V) (k x ρ) : Ψ k ↑(g * ((G.place v x)⁻¹ * ρ)) = Ψ k ↑((G.place v x)⁻¹ * (G.place v (G.component v g)⁻¹ * (g * ρ))) := by
    rw [← h.level (inv_mem (first' g m)), ← mul_assoc, (G.commute_place v (by simp) x).inv_right.left_comm, mul_assoc]
  obtain ⟨up, val, pr⟩ : ∃ up : horo K G σ → horo 𝔸[E] G σ, (∀ ρ, (up ρ).1 = G.place v ρ) ∧ ∀ ρ, toLevi _ G σ (up ρ) = (G.levi σ).place v (toLevi K G σ ρ) :=
    ⟨fun ρ => ⟨_, (isFactor G σ v).up ρ⟩, fun _ => rfl, fun ρ => Subtype.ext (Units.ext (block_place G σ v ρ))⟩
  refine ⟨_, O, fun μ y => up (⟨x μ y, mem_horo_of_U (x μ y).2.1⟩ * ofLevi G σ (step _ ℓ μ)),
    fun μ => (O μ).card * (char (Function.extend σ μ.1 0) χ / scale ℓ (Function.extend σ μ.1 0)), fun μ => ⟨_, fades μ, fun k g m ρ => ?_⟩, fun φ unit fix lim => ⟨unit, fun μ d => ?_⟩⟩
  · have := rel μ k (G.place v (G.component v g)⁻¹ * (g * ρ.1)) (by simpa using horo_le G σ ((isFactor G σ v).down ρ))
      (mem_parabolicProductLocus.2 ⟨_, other g m, _, horo_le G σ ((isFactor G σ u).down ρ), by simp [component_place_ne, ne]⟩) _ (first' g m)
    rw [h.level (inv_mem (first' g m))] at this
    simpa only [Subgroup.coe_mul (horo _ G σ), Subgroup.coe_inv (horo _ G σ), val, ofLevi_step, move m, map_inv, mul_inv_cancel_left] using this
  refine tendsto_shift (fun t j m => ?_) (card ⟨μ, d⟩) (fun y => KatoIdentity.radical_le _ ℓ (toLevi_mem_radical G σ (u := ⟨_, mem_horo_of_U (x ⟨μ, d⟩ y).2.1⟩) (x _ y).2)) ?_
  · simpa only [pr, toLevi_ofLevi] using! fix (up (ofLevi G σ j)) (fun k g p ρ => by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, val, move p, ← h.levi m, mul_inv_cancel_left, h.level (inv_mem (first' g p))]) t
  have : scale ℓ (Function.extend σ μ 0) = scale ℓ μ := by rw [scale, scale, ← one_dotProduct, ← dot_extend, ← one_dotProduct μ]; rfl
  simpa only [pr, map_mul (toLevi K G σ), toLevi_ofLevi, this, char_extend, MonoidHom.comp_apply] using lim ⟨μ, d⟩

theorem Mild.joint {b} (M : Mild G σ Ψ b) (p : Sliced G σ u ℓ χ Ψ) (q : Sliced G σ v ℓ' η Ψ) (ne : v ≠ u)
    (mass : ¬Tendsto (fun k => ∫⁻ x in parabolicProductLocus G σ v ∩ parabolicProductLocus G σ u, ‖Ψ k x‖ₑ ^ 2 ∂horn E G σ) atTop (𝓝 0)) : ∃ φ, Joint (G.levi σ) ℓ ℓ' (χ <| σ ·) (η <| σ ·) φ := by
  obtain ⟨V, hV, first', conj, reps⟩ := exists_reps₂ G σ ne
  obtain ⟨J, O, h, z, rel, eigen⟩ := p.exists_relations ne.symm first'
  obtain ⟨J', O', h', z', rel', eigen'⟩ := q.exists_relations ne fun g m => (first' g m).symm
  have split := isSplit E G σ
  rw [show (G.rational E).subgroupOf (horo _ G σ) = (rationalParabolic E G σ).subgroupOf _ from Subgroup.ext fun ρ => (and_iff_left (horo_le G σ ρ.2)).symm] at split
  obtain ⟨φ, smooth, unit, fix, lim⟩ := exists_vectors ((G.levi σ).measure E) split isClosed_horo (fun _ h _ => conj_mem_horo (Subgroup.mem_inf.1 h).2) hV
    (commonLevi_measurableSet_slab.inter commonLevi_measurableSet_slab) reps M.measurable M.measurable' (fun k g ρ e => M.inv k g _ (toLevi_eq_one.1 e)) M.le M.bounded M.smooth
    (fun U h => (conj U h).mono fun x h => ⟨_, toLevi_ofLevi x, h⟩) mass (Sum.elim (fun μ => (O μ).map .inl) fun μ => (O' μ).map .inr)
    (Sum.elim (fun μ => Sum.elim (h μ) 1) fun μ => Sum.elim 1 (h' μ)) (Sum.elim z z') (by
      rintro (μ | μ) <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_map]
      exacts [rel μ, rel' μ])
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Finset.sum_map] at lim
  exact ⟨φ, smooth, eigen φ unit fix lim.1, eigen' φ unit fix lim.2⟩

end ArthurParameters.Change.Steinberg
