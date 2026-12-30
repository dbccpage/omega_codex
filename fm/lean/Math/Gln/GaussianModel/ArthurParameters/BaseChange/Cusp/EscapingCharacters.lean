import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.LeviOrbit
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.Levi
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ConstantTerm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
open KatoIdentity (step unip orb)
variable {G} (σ : C'.Embedding C) {v : Place E} {ℓ : Tame v} {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

theorem char_turn (μ) (w : C.Weyl) : char μ (turn χ w) = char (w.co μ) χ := char_eq μ ((charHom χ).comp w.co.toAddMonoidHom)

theorem char_extend (μ) : char (Function.extend σ μ 0) χ = char μ (χ <| σ ·) :=
  (Fintype.prod_of_injective σ σ.injective _ _ (fun i no => by simp [Function.extend_apply' _ _ i no]) fun j => by rw [σ.injective.extend_apply]).symm

theorem exists_coeff {i} (e : ‖(char (face (node C i)) χ).1‖ = 1) : ∃ c : {j // j ≠ i} → ℝ, ∀ k, Real.log ‖(χ k).1‖ = ∑ j, c j * C.A j k := by
  obtain ⟨c, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_cartan C)) (exponent χ)
  rw [norm_char, Real.exp_eq_one_iff, ← h] at e
  have : ∑ j, c j * (C.A j ⬝ᵥ face (node C i) : ℤ) = 0 :=
    .trans (by simp [dotProduct, mulVec]) ((dotProduct_mulVec c (intMap ℝ C.A) (face (node C i) ·)).trans ((dotProduct_comm _ _).trans e))
  rw [Fintype.sum_eq_single i fun j ne => by simp [show C.A j ⬝ᵥ _ = 0 from face_zero (node C i) ⟨j, ne⟩]] at this
  refine ⟨(c ·), fun k => (congrFun h k).symm.trans ((Fintype.sum_eq_add_sum_subtype_ne _ i).trans ?_)⟩
  simp [show c i = 0 by simpa [(face_pos C i).ne'] using this]

theorem tendsto_shift {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : G.points K →* H ≃ₗᵢ[ℂ] H} {φ : ℕ → H}
    (fix : ∀ t, φ t ∈ fixed π (iwahori G ℓ)) {O : Finset J} (ne : (O.card : ℂ) ≠ 0) {u : J → _} (m : ∀ y, u y ∈ iwahori G ℓ) {μ z}
    (h : Tendsto (fun t => ∑ y ∈ O, π (u y * step G ℓ μ) (φ t) - (O.card * (z / scale ℓ μ)) • φ t) atTop (𝓝 0)) :
    Tendsto (fun t => shift G ℓ π μ (φ t) - z • φ t) atTop (𝓝 0) := by
  refine ((((scale ℓ μ / O.card) • proj π (iwahori G ℓ)).continuous.tendsto' 0 0 (map_zero _)).comp h).congr fun t => ?_
  change _ = scale ℓ μ • coset π _ (step G ℓ μ) (φ t) - _
  simp [coset_apply, proj_rep (m _), proj_eq_self.2 (fix t), ← Nat.cast_smul_eq_nsmul ℂ]
  match_scalars <;> field [scale_ne]

variable (G) in
theorem place_mem_rad {ν u} (m : u ∈ rad K G ν) : G.place v u ∈ rad _ G ν := (G.mem_U ν).2 ⟨G.points_le_scheme (G.place v u).2, fun a b lt => by
  have := ((G.mem_U ν).1 m).2 a b lt
  simp_all [coe_place, matrixAt_apply, one_apply]⟩

theorem mul_place (g x) : g * G.place v x = G.place v (G.component v g * x * (G.component v g)⁻¹) * g := by
  simpa [mul_assoc] using congr(G.place v (G.component v g) * $((G.commute_place v (g := (G.place v (G.component v g))⁻¹ * g) (by simp) x).eq))

theorem exists_slice (W : Waves G ℓ χ (horn E G σ)) (inv : ∀ k g, ∀ u ∈ rad 𝔸[E] G (face σ), W.f k ↑(g * u) = W.f k g) (no : ¬TendstoZeroL2 (horn E G σ) (‖W.f · ·‖ₑ)) :
    ∃ w, (∀ j, (w • C.simple (σ j)).Pos) ∧ ‖(char (w.co (face σ)) χ).1‖ = 1 ∧ ∃ Y : Set (Horn E G σ), MeasurableSet Y ∧
      (∀ g : G.points 𝔸[E], ↑g ∈ Y → G.component v g ∈ SetLike.coe (first G v) * SetLike.coe (par K G (face σ))) ∧
      ¬Tendsto (fun k => ∫⁻ x in Y, ‖W.f k (G.place v (weyl G w) • x)‖ₑ ^ 2 ∂horn E G σ) atTop (𝓝 0) ∧
      ∀ ν, (∀ j, 0 ≤ C.A (σ j) ⬝ᵥ ν) → ∃ (O : Finset (_ ⧸ iwahori G ℓ)) (u : _ → unip G v C.reg), (O.card : ℂ) ≠ 0 ∧ ∃ e, TendstoZeroL2 (horn E G σ) e ∧
        ∀ k g, G.component v g ∈ par K G (face σ) → ∀ j ∈ first G v,
          ‖∑ y ∈ O, W.f k (G.place v (weyl G w) • ↑((G.place v ((u y).1 * step G ℓ ν))⁻¹ * g)) -
            O.card * (char (w.co ν) χ / scale ℓ ν) * W.f k (G.place v (weyl G w) • ↑g)‖ₑ ≤ e k ↑(G.place v j * g) := by
  let act : MulAction (G.points K) (Horn E G σ) := .compHom _ (G.place v)
  have sm (x : G.points K) (y : Horn E G σ) : x • y = G.place v x • y := rfl
  have mk (x : G.points K) (g : G.points 𝔸[E]) : x • (g : Horn E G σ) = ↑(G.place v x * g) := rfl
  have : MeasurableConstSMul (G.points K) (Horn E G σ) := ⟨fun x => measurable_const_smul (G.place v x)⟩
  have : SMulInvariantMeasure (G.points K) _ (horn E G σ) := ⟨fun x => SMulInvariantMeasure.measure_preimage_smul (G.place v x)⟩
  clear_value act
  obtain ⟨T, mem⟩ : ∃ T : Set (Horn E G σ), ∀ g : G.points 𝔸[E], ↑g ∈ T ↔ G.component v g ∈ par K G (face σ) := ⟨{x | G.component v x.out ∈ par K G (face σ)}, fun g => by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (rationalParabolic E G σ) g
    rw [Set.mem_ofPred, e, map_mul, mul_mem_cancel_right (x := G.component v γ) (map_par G _ (Subgroup.mem_inf.1 γ.2).2)]⟩
  have cell (g : G.points 𝔸[E]) : ↑g ∈ SetLike.coe (first G v) • T ↔ G.component v g ∈ SetLike.coe (first G v) * SetLike.coe (par K G (face σ)) :=
    exists_congr fun j => and_congr_right' (by simp only [← eq_inv_smul_iff, ← eq_inv_mul_iff_mul_eq, exists_eq_right, mk, mem, map_mul, component_place, SetLike.mem_coe])
  have meas : MeasurableSet (SetLike.coe (first G v) • T) :=
    ((isOpen_first G v).mul_right.preimage (G.continuous_component v)).measurableSet.congr (Set.ext fun g => (cell g).symm)
  have level (j) (m : j ∈ iwahori G ℓ) (k x) : W.f k (j • x) = W.f k x := sm j x ▸ W.level m k x
  refine (exists_extreme (m := horn E G σ) (σ := σ) (χ := χ) (QuotientGroup.forall_mk.2 fun g m x => ?_) meas W.measurable (fun k => ?_)
    (QuotientGroup.forall_mk.2 fun g => ⟨G.component v g, _, ?_, smul_inv_smul ..⟩) level (fun u m => QuotientGroup.forall_mk.2 fun g h x k => ?_) no fun μ d => ?_).imp
    fun w ⟨pos, one, mass, h⟩ => ⟨pos, one, _, meas, (cell · |>.1), by simpa only [sm] using mass, fun ν d => ?_⟩
  · rw [mk, mem, map_mul, component_place, mul_mem_cancel_right ((mem g).1 m)]
  · obtain ⟨c, fin, le⟩ := W.bounded
    exact ((lintegral_mono fun x => pow_le_pow_left' (W.le k x) 2).trans (le k)).trans_lt fin.lt_top
  · rw [mk, mem]; simp
  · rw [mk, mk, mk, ← inv k (_ * g) _ (place_mem_rad G (conj_mem_rad G (inv_mem ((mem g).1 h)) m)), mul_assoc _ g, mul_place]; simp only [mul_assoc, inv_inv, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · simpa only [sm] using! W.eigen ⟨μ, d⟩
  obtain ⟨e, fades, le⟩ := faint_compact (Submodule.smul_mem _ ((orb (kept G w v) (↑(step G ℓ ν * (weyl G w : G.points K)⁻¹) : _ ⧸ iwahori G ℓ)).card : ℂ) (h ν d)) (isCompact_first G v)
  rw [KatoIdentity.mean_apply, smul_sub, smul_inv_smul₀ KatoIdentity.card_orb_ne, smul_smul] at le
  have this (y) (m : y ∈ orb (kept G w v) (↑(step G ℓ ν * (weyl G w : G.points K)⁻¹) : _ ⧸ iwahori G ℓ)) :
      ∃ u : unip G v C.reg, ∀ k p, W.f k (y.out⁻¹ • p) = W.f k ((weyl G w : G.points K) • (u.1 * step G ℓ ν)⁻¹ • p) := by
    obtain ⟨u, hu, rfl⟩ := KatoIdentity.mem_orb.1 m
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (iwahori G ℓ) (u * (step G ℓ ν * (weyl G w)⁻¹))
    exact ⟨⟨u, kept_le_unip hu⟩, by simp [e, mul_smul, level]⟩
  choose! u hu using this
  refine ⟨orb (kept G w v) (↑(step G ℓ ν * (weyl G w : G.points K)⁻¹) : _ ⧸ iwahori G ℓ), u, KatoIdentity.card_orb_ne, e, fades, fun k g m j hj => ?_⟩
  have := le j hj k g ((mem g).2 m)
  rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_congr rfl fun y m => hu y m k _] at this
  simpa only [sm, map_inv] using! this

theorem occurs_levi (W : Waves G ℓ χ (horn E G σ)) (inv : ∀ k g, ∀ u ∈ rad 𝔸[E] G (face σ), W.f k ↑(g * u) = W.f k g) (no : ¬TendstoZeroL2 (horn E G σ) (‖W.f · ·‖ₑ)) :
    ∃ w : C.Weyl, (∀ j, (w • C.simple (σ j)).Pos) ∧ ‖(char (w.co (face σ)) χ).1‖ = 1 ∧ Occurs (G.levi σ) ℓ (turn χ w <| σ ·) := by
  obtain ⟨w, pos, one, Y, mY, cell, mass, rel⟩ := exists_slice σ W inv no
  choose O u ne e fades rel using fun μ : Subtype (Contracts C') => rel (Function.extend σ μ.1 0) fun j => dot_levi σ j _ ▸ (μ.2 j).le
  obtain ⟨V, hV, first', conj, reps⟩ := exists_reps G σ v
  generalize ha : G.place v (weyl G w) = a at *
  have level {j} (m : weyl G w * j * (weyl G w)⁻¹ ∈ iwahori G ℓ) (k g) : W.f k (a • ↑(G.place v j * g)) = W.f k (a • ↑g) := by
    simpa [ha, mul_assoc] using W.level m k ↑(a * g)
  have level' {j} (m : j ∈ first G v) := level (KatoIdentity.radical_le G ℓ (conj_first G w m))
  have move {g} (m : g ∈ V) (k x ρ) : W.f k (a • ↑(g * ((G.place v x)⁻¹ * ρ))) = W.f k (a • ↑((G.place v x)⁻¹ * (G.place v (G.component v g)⁻¹ * (g * ρ)))) := by
    rw [← level' (inv_mem (first' g m)), ← mul_assoc, (G.commute_place v (by simp) x).inv_right.left_comm, mul_assoc]
  obtain ⟨up, val, pr⟩ : ∃ up : horo K G σ → horo 𝔸[E] G σ, (∀ ρ, (up ρ).1 = G.place v ρ) ∧ ∀ ρ, toLevi _ G σ (up ρ) = (G.levi σ).place v (toLevi K G σ ρ) :=
    ⟨fun ρ => ⟨_, (isFactor G σ v).up ρ⟩, fun _ => rfl, fun ρ => Subtype.ext (Units.ext (block_place G σ v ρ))⟩
  have split := isSplit E G σ
  rw [show (G.rational E).subgroupOf (horo _ G σ) = (rationalParabolic E G σ).subgroupOf _ from Subgroup.ext fun ρ => (and_iff_left (horo_le G σ ρ.2)).symm] at split
  refine ⟨w, pos, one, (exists_vectors ((G.levi σ).measure E) split isClosed_horo (fun _ h _ => conj_mem_horo (Subgroup.mem_inf.1 h).2) hV mY
    (QuotientGroup.forall_mk.2 fun g m => ?_) (Ψ := fun k x => W.f k (a • x)) (b := fun k x => W.b k (a • x)) (fun k => (W.measurable k).fun_comp (measurable_const_smul a))
    (fun k => (W.measurable' k).fun_comp (measurable_const_smul a)) (fun k g ρ e => ?_) (fun k _ => W.le k _) (W.bounded.imp fun c h => ⟨h.1, fun k => ?_⟩) (fun ε pos => ?_)
    (fun U h => (conj U h).mono fun x h => ⟨_, toLevi_ofLevi x, h⟩) mass O (fun μ y => up (⟨u μ y, mem_horo_of_U (u μ y).2.1⟩ * ofLevi G σ (step _ ℓ μ)))
    (fun μ => (O μ).card * (char (w.co (Function.extend σ μ.1 0)) χ / scale ℓ (Function.extend σ μ.1 0)))
    fun μ => ⟨_, fades μ, fun k g m ρ => ?_⟩).imp fun φ ⟨smooth, unit, fix, lim⟩ => ⟨smooth, unit, fun μ d => ?_⟩⟩
  · obtain ⟨z, hz, ρ, p, γ, q, rfl⟩ := reps g (cell g m)
    exact ⟨z, hz, ⟨ρ, p⟩, by rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ q]⟩
  · simpa [mul_assoc] using inv k (a * g) _ (toLevi_eq_one.1 e)
  · exact ((measurePreserving_smul a _).lintegral_comp ((W.measurable' k).pow_const 2)).trans_le (h.2 k)
  · filter_upwards [(((IsTopologicalGroup.continuous_conj a).tendsto' 1 1 (by simp)).prodMap tendsto_id).eventually (W.smooth ε pos)] with p h x
    simpa [mul_smul] using h (a • x)
  · have := rel μ k (G.place v (G.component v g)⁻¹ * (g * ρ.1)) (by simpa using horo_le G σ ((isFactor G σ v).down ρ)) _ (first' g m)
    rw [level' (inv_mem (first' g m))] at this
    simpa only [Subgroup.coe_mul (horo _ G σ), Subgroup.coe_inv (horo _ G σ), val, ofLevi_step, move m, map_inv, mul_inv_cancel_left] using this
  refine tendsto_shift (fun t j m => ?_) (ne ⟨μ, d⟩) (fun y => KatoIdentity.radical_le _ ℓ (toLevi_mem_radical G σ (u := ⟨_, mem_horo_of_U (u ⟨μ, d⟩ y).2.1⟩) (u _ y).2)) ?_
  · simpa only [pr, toLevi_ofLevi] using! fix (up (ofLevi G σ j)) (fun k g h ρ => by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, val, move h, ← map_inv, level (by simpa using conj_levi_mem G σ ℓ pos (inv_mem m)), level' (inv_mem (first' g h))]) t
  have : scale ℓ (Function.extend σ μ 0) = scale ℓ μ := by rw [scale, scale, ← one_dotProduct, ← dot_extend, ← one_dotProduct μ]; rfl
  simpa only [pr, map_mul (toLevi K G σ), toLevi_ofLevi, this, ← char_turn, char_extend, MonoidHom.comp_apply] using lim ⟨μ, d⟩

end ArthurParameters.Change.Cusp
