import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.IntertwinerSupport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {l : Q → ℂ_[p]}
theorem exists_isFormalCocycle_eq_X_smul {d : Q → ℂ_[p]⟦X⟧} (F : IsFormalCocycle l d) (z : ∀ y, coeff 0 (d y) = 0) : ∃ c, IsFormalCocycle l c ∧ d = (X : ℂ_[p]⟦X⟧) • c ∧ ∀ y, coeff 0 (c y) = coeff 1 (d y) := by
  let c := fun u => mk fun n => coeff (n + 1) (d u)
  have q : ∀ u, d u = X * c u := fun u => by
    rw [eq_X_mul_shift_add_const (d u), ← coeff_zero_eq_constantCoeff_apply, z, map_zero, add_zero]
  exact ⟨c, ⟨fun n => by simpa [c] using F.1 (n + 1), fun u v => mul_left_cancel₀ X_ne_zero (by rw [← q, F.2, q, q]; ring)⟩, funext q, fun y => coeff_mk _ _⟩
theorem rank_eq_zero_of_map_zero_on_classes {m : P → ℂ_[p]} (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (m0 : m ≠ 0) {r a : ℕ} {R : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧} {R₀ : (P → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin a → ℂ_[p]⟦X⟧} (co : IsCohomologyCoordinates l R) (co₀ : IsCohomologyCoordinates m R₀)
    (β : (Q → ℂ_[p]⟦X⟧) → P → ℂ_[p]⟦X⟧) (b1 : ∀ c, IsFormalCocycle l c → IsFormalCocycle m (β c)) (b4 : ∀ c (t : ℂ_[p]), IsFormalCocycle l c → (fun a => coeff 0 (β c a)) = t • m → (fun a => coeff 0 (c a)) = t • l)
    (z : ∀ d, IsFormalCocycle l d → R₀ (β d) = 0) : r = 0 := by
  obtain ⟨e, e1, e2, e3⟩ := exists_isFormalCocycle_eq_X_smul (exp_sub_one_mem_formalCocycleModule hl) fun y => by simpa using (coeff_exp_sub_one_mul (l y) 1).1
  have e4 : R e = 0 := by
    have := isCohomologyCoordinates_exp_sub_one hl co
    rwa [e2, map_smul, smul_eq_zero, or_iff_right X_ne_zero] at this
  have e5 : ∀ y, coeff 0 (e y) = l y := fun y => (e3 y).trans (by simpa using (coeff_exp_sub_one_mul (l y) 1).2)
  obtain ⟨x, x1⟩ := Function.ne_iff.1 m0
  have st : ∀ d, IsFormalCocycle l d → ∃ c, IsFormalCocycle l c ∧ R d = (X : ℂ_[p]⟦X⟧) • R c := fun d F => by
    obtain ⟨s, s0, b, q⟩ := (co₀.1 _ (b1 d F)).1 (z d F)
    have t := b4 d (coeff 0 (β d x) / m x) F (funext fun u => by
      have q1 : s * β d u = b * (ex (m u) - 1) := congrFun q u
      have q2 : s * β d x = b * (ex (m x) - 1) := congrFun q x
      have := congrArg (coeff 1) (mul_left_cancel₀ s0 (show s * ((ex (m x) - 1) * β d u) = s * ((ex (m u) - 1) * β d x) by linear_combination (ex (m x) - 1) * q1 - (ex (m u) - 1) * q2))
      rw [(coeff_exp_sub_one_mul _ _).2, (coeff_exp_sub_one_mul _ _).2] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff x1]
      linear_combination this)
    obtain ⟨c, c1, c2, -⟩ := exists_isFormalCocycle_eq_X_smul (sub_mem F ((formalCocycleModule l).smul_mem (C (coeff 0 (β d x) / m x)) e1) : _ ∈ formalCocycleModule l) fun y => by
      rw [Pi.sub_apply, map_sub, Pi.smul_apply, smul_eq_mul, coeff_C_mul, e5, sub_eq_zero]
      exact congrFun t y
    exact ⟨c, c1, by rw [← map_smul, ← c2, map_sub, map_smul, e4, smul_zero, sub_zero]⟩
  have : ∀ n d j, IsFormalCocycle l d → coeff n (R d j) = 0 := fun n => by
    induction n with
    | zero => exact fun d j F => (st d F).elim fun c o => by rw [o.2]; exact coeff_zero_X_mul _
    | succ n i => exact fun d j F => (st d F).elim fun c o => by rw [o.2, ← i c j o.1]; exact coeff_succ_X_mul _ _
  obtain ⟨b, b1, b2⟩ := co.2
  by_contra o
  exact b2 (Matrix.det_eq_zero_of_row_eq_zero ⟨0, Nat.pos_of_ne_zero o⟩ fun k => PowerSeries.ext fun n => this n _ _ (b1 k))
theorem pair_relation_of_conj_places {X : ClosedCurveField p} {A₀ : Cu X P} {A : Cu X Q} {u} (ga : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ (⊤ : Subgroup Q)) (w : A.HasWeight₂ ⊤ 1 l) {z : Fin 2 → A₀.P} {V W : Fin 2 → A.P}
    (c : ∀ j, A.AreConjugatePlaces₂ ⊤ (V j) (W j)) (h : Q2' A₀ A u l z W) : Q2' A₀ A u l z V := by
  choose t m e using c
  obtain ⟨a, b, h⟩ := h
  refine ⟨a * A.π (t 0) * (A.π (t 1))⁻¹, b, nearOne_mono (nearOne_and h (nearOne_and ga w.2)) fun s ⟨q, ⟨κ, k, _⟩, y⟩ g g' o => ?_⟩
  have c := fun j => mul_mem (k.2 _ (m j).1).1 (o j).2.2.1
  have := q g (fun j => s * t j * s⁻¹ * g' j * (t j)⁻¹) fun j => ⟨(o j).1, (o j).2.1, mul_mem (c j) (inv_mem (m j).1), by simp only [← e, mul_smul, inv_smul_smul, ← (o j).2.2.2]⟩
  have v : ∀ j, l (A.π (s * t j * s⁻¹ * g' j * (t j)⁻¹)) = l (κ (A.π (t j))) + l (A.π (g' j)) - l (A.π (t j)) := fun j => by
    rw [A.mp.mul _ (c j) _ (inv_mem (m j).1), A.mp.mul _ (k.2 _ (m j).1).1 _ (o j).2.2.1, (k.2 _ (m j).1).2.2, co_inv A.mp (m j).1, map_mul_of_trivial_cocycle w.1, map_mul_of_trivial_cocycle w.1, additive_cocycle_inv w.1 trivial, sub_eq_add_neg]
  have sa : ∀ x y : ℂ_[p], X.res s • (x + y) = X.res s • x + X.res s • y := smul_add _
  have sn : ∀ x : ℂ_[p], X.res s • (-x) = -(X.res s • x) := smul_neg _
  simp only [v, y κ k _ trivial, pow_one, map_mul_of_trivial_cocycle w.1, additive_cocycle_inv w.1 trivial, sa, sn] at this ⊢
  linear_combination this
end
theorem threeMatchedPointsOfLift_of_rowsOfRankTwo (ro : RowsOfRankTwo) (y8 : Y8) : ThreeMatchedPointsOfLift := by
  rintro p _ X hp Q _ _ _ _ _ _ A ⟨tg, -, rk⟩ P _ _ _ _ _ _ A₀ tg₀ u uq Γ gq₀ gq ⟨S, fS, ub⟩ ai R ⟨l, m, V, G, G', lf, ⟨gd, vi, ze⟩, bz', fo, hb₀, lw, rg, bz, rel⟩
  obtain ⟨hl, wv, -⟩ := lf.hb
  obtain ⟨n, e, g, g₀, n6, li, -, he, -, li₀, -, he₀, -⟩ := u5_b hp tg tg₀ uq rk
  have l0 : l ≠ 0 := by
    rintro rfl
    have b0 : A.bz 1 0 = 0 := by simpa using (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ ∅ (fun i => (he i).1.1) 0).2
    have := coefficient_eq_zero_of_values_sum_eq_zero hp A li (fun i => (he i).2.1.2.1) 1 fun V => Finset.sum_eq_zero fun i _ => by
      rw [← (he i).2.2, show e i = 0 from funext fun a => ((fo.2 a).1 rfl).2 _ (he i).1 (he i).1.1, b0]; simp
    exact one_ne_zero (this ⟨0, by omega⟩)
  have u0 := mt (uq.1 l hl.1).2.1 l0
  have rk₀ : A₀.HasRank₂ ⊤ 2 := ⟨fun i => u (e (i.castLE (by omega))), fun i => (he₀ _).1.1, (Fintype.linearIndependent_iff.2 fun a o => (coefficient_eq_zero_of_values_sum_eq_zero hp A₀ li₀ (fun i => (he₀ i).2.1.2.1) a fun V => by
    simpa [(he₀ _).2.2] using congrFun o V) : LinearIndependent ℂ_[p] fun i => A₀.bz 1 (u (e i))).comp _ (Fin.castLE_injective (by omega))⟩
  obtain ⟨c, c1, c2⟩ := rk
  obtain ⟨r, R₁, W, T, f, a1, a2, a3, a4, -⟩ := ro p X hp Q A tg ⟨fun i => c (i.castLE (by omega)), fun _ => c1 _, c2.comp _ (Fin.castLE_injective (by omega))⟩ l G' hl wv l0 gd.1 gd.2.1 bz'
  obtain ⟨a, R₀, W₀, T₀, f₀, d1, d2, d3, d4, -⟩ := ro p X hp P A₀ tg₀ rk₀ _ G hb₀ (weight_map_of_isInjectiveLinearOnHoms hp tg uq wv) u0 lw rg bz
  have hT : ∀ j, j ∈ T := fun j => (a3 j).2.2.2.1.2 (gd.2.2 _ (a3 j).2.2.1)
  obtain ⟨β, b1, b2, b3⟩ := ub l fo
  obtain ⟨r3, key⟩ := intertwiner_support_subset_matched_relation y8 hp tg₀ tg uq gq₀ gq ai fo wv ⟨d1, d2, fun j => ⟨(d3 j).1, (d3 j).2.1⟩, d4⟩ ⟨a1, a2, fun j => ⟨(a3 j).1, (a3 j).2.1⟩, a4⟩ hT fS β (fun c o => (b1 c o).1) b2 b3
  have ul : ∀ (t : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → u m = t • u l → m = t • l := fun t m z o => neg_add_eq_zero.1 (neg_smul t l ▸ (uq.1 _ (d1_lin (-t) hl.1 z)).2.1 (by
    rw [(uq.1 l hl.1).2.2 _ _ z, o, neg_smul, neg_add_cancel])) |>.symm
  obtain ⟨z, hz⟩ : ∃ z : Fin r → Fin a, ∀ j n, Q2' A₀ A u l ![W₀ (z j), W₀ (z n)] ![W j, W n] := by_contra fun o => by
    have := rank_eq_zero_of_map_zero_on_classes hl.1 u0 a1 d1 β (fun c o => (b1 c o).1) (fun c t o q => ul t _ (cocycle_lowest_coeff_of_mem_formalCocycleModule o 0 (by simp)) ((b1 c o).2.symm.trans q))
      fun d F => funext fun i => key (fun _ _ => False) (fun _ _ => False.elim) (fun z q _ => o ⟨z, q⟩) i d F fun _ => False.elim
    omega
  choose k hk using fun j => (ze _).1 (a3 j).2.2.1
  have ki : k.Injective := fun j n q => ((a3 j).2.2.2.2 (hT j)).1 n (by
    obtain ⟨s, s1, s2⟩ := hk j
    obtain ⟨s', s3, s4⟩ := hk n
    exact ⟨s' * s⁻¹, ⟨mul_mem s3.1 (inv_mem s1.1), trivial⟩, by rw [← s2, ← s4, mul_smul, inv_smul_smul, q]⟩)
  let t := Fin.castLE r3
  refine ⟨fun j => W₀ (z (t j)), fun j => V (k (t j)), fun j n jn => ?_⟩
  have ne : k (t j) ≠ k (t n) := (ki.comp (Fin.castLE_injective _)).ne jn
  exact ⟨fun q => ne (vi _ _ q), (show V ∘ ![k (t j), k (t n)] = ![V (k (t j)), V (k (t n))] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) ▸ rel ![W₀ (z (t j)), W₀ (z (t n))] ![k (t j), k (t n)] ne
    (Fin.forall_fin_two.2 ⟨(d3 _).2.2.1, (d3 _).2.2.1⟩) (pair_relation_of_conj_places (W := ![W (t j), W (t n)]) (eventually_exists_galois_action hp tg) wv (Fin.forall_fin_two.2 ⟨hk (t j), hk (t n)⟩) (hz (t j) (t n)))⟩
end ProPGrothendieck.HyperbolicCurves
