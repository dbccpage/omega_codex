import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.NumeratorPolynomial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.PointAlgebraic

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem dep_th_ne (G : GaussField₂ p (d + 1)) (j : Fin (d + 1)) : G.θ j ≠ 0 := by
  intro h
  have h1 := W71.Ch.norm_le_norm_sum_gaussVariable_mul G (Pi.single j (1 : ℂ_[p]) : Fin (d + 1) → ℂ_[p]) j
  have e : ∑ l, G.θ l * G.io ((Pi.single j (1 : ℂ_[p]) : Fin (d + 1) → ℂ_[p]) l) = G.θ j := by
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, mul_zero]) (by simp),
      Pi.single_eq_same, map_one, mul_one]
  rw [e, h, norm_zero, Pi.single_eq_same, norm_one] at h1
  exact absurd h1 (by norm_num)

theorem dep_sum_ne (G : GaussField₂ p (d + 1)) : ∑ j, G.θ j ≠ 0 := by
  intro h
  have h1 := W71.Ch.norm_le_norm_sum_gaussVariable_mul G (fun _ => 1) 0
  simp only [map_one, mul_one, h, norm_zero, norm_one] at h1
  exact absurd h1 (by norm_num)

theorem eval_numerator_ne_zero_of_mem_constants (G : GaussField₂ p (d + 1)) {α : Fin (d + 1) → G.CC} (hα : Function.Injective α)
    (hαC : ∀ i, α i ∈ G.C') {y : G.CC} (hy : y ∈ G.C') : eval y (dep_f α G.θ) ≠ 0 := by
  intro h0
  have hg : ∀ j, eval y (dep_g α j) ∈ G.C' := fun j => by
    rw [dep_g, eval_prod]
    exact G.C'.prod_mem fun i _ => by
      simp only [eval_sub, eval_X, eval_C]
      exact G.C'.sub_mem hy (hαC i)
  choose c hc using fun j => (G.memIffMemRangeEmbedding _).mp (hg j)
  have hz : ∀ j, eval y (dep_g α j) = 0 := fun j => by
    have h1 := W71.Ch.norm_le_norm_sum_gaussVariable_mul G c j
    have h2 : ∑ l, G.θ l * G.io (c l) = 0 := by
      rw [← h0, dep_f_eval]
      simp only [hc]
    rw [h2, norm_zero] at h1
    rw [← hc, norm_le_zero_iff.mp h1, map_zero]
  have h00 := hz 0
  rw [dep_g, eval_prod, Finset.prod_eq_zero_iff] at h00
  obtain ⟨i, -, hyi⟩ := h00
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hyi
  have h3 := hz i
  rw [hyi] at h3
  exact dep_g_eval_self hα i h3

theorem dep_sep (G : GaussField₂ p (d + 1)) {α : Fin (d + 1) → G.CC} (hα : Function.Injective α)
    (hαC : ∀ i, α i ∈ G.C') (hd : 1 ≤ d) (y : G.CC) (h0 : eval y (dep_f α G.θ) = 0)
    (h1 : eval y (derivative (dep_f α G.θ)) = 0) : False := by
  classical
  have hind : AlgebraicIndependent G.C' G.θ := TowerFormsPoints.KY.algebraicIndependent_theta_over_constants G (k := G.C') fun c => c.2
  set K1 := IntermediateField.adjoin G.C' (G.θ '' {0}ᶜ) with hK1
  have hT : Transcendental K1 (G.θ 0) :=
    IntermediateField.transcendental_adjoin_iff.mpr (hind.transcendental_adjoin (by simp))
  let L : Subfield G.CC := K1.toSubfield
  have hαL : ∀ i, α i ∈ L := fun i => K1.algebraMap_mem ⟨α i, hαC i⟩
  have hθL : ∀ j, j ≠ 0 → G.θ j ∈ L := fun j hj =>
    IntermediateField.subset_adjoin _ _ ⟨j, Set.mem_compl_singleton_iff.mpr hj, rfl⟩
  let α' : Fin (d + 1) → L := fun i => ⟨α i, hαL i⟩
  let θ' : Fin (d + 1) → L := fun j => if h : j = 0 then 0 else ⟨G.θ j, hθL j h⟩
  have hθ' : ∀ j, j ≠ 0 → (L.subtype ∘ θ') j = G.θ j := fun j hj => by simp [θ', hj]
  have hW : (dep_W α' θ').map L.subtype = dep_W α G.θ := by
    rw [dep_W_map]
    exact dep_W_congr α _ _ hθ'
  have hk : (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 := fun h => by simp [Fin.ext_iff] at h
  have hWne := dep_W_ne hα G.θ hk (dep_th_ne G _)
  have hyA : isAlgebraicOverSubfield L y := ⟨dep_W α G.θ, hWne, fun n => by
    rw [← hW, coeff_map]
    exact ((dep_W α' θ').coeff n).2, dep_W_root α G.θ y h0 h1⟩
  set M := Subfield.closure ((L : Set G.CC) ∪ {y}) with hM
  have hLM : ∀ a ∈ L, a ∈ M := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hyM : y ∈ M := Subfield.subset_closure (Or.inr rfl)
  have hev : ∀ q : Polynomial L, eval y (q.map L.subtype) ∈ M := fun q => by
    rw [eval_map, eval₂_eq_sum_range]
    exact M.sum_mem fun i _ => M.mul_mem (hLM _ (q.coeff i).2) (M.pow_mem hyM _)
  have hA : eval y (dep_g α 0) ∈ M := by
    have h2 := hev (dep_g α' 0)
    rwa [dep_g_map] at h2
  have hR : eval y (dep_r α G.θ) ∈ M := by
    have h2 := hev (dep_r α' θ')
    rwa [dep_r_map, show dep_r (⇑L.subtype ∘ α') (⇑L.subtype ∘ θ') = dep_r α G.θ from dep_r_congr α _ _ hθ'] at h2
  have hA0 : eval y (dep_g α 0) ≠ 0 := by
    intro hA0
    rw [dep_g, eval_prod, Finset.prod_eq_zero_iff] at hA0
    obtain ⟨i, -, hyi⟩ := hA0
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hyi
    exact eval_numerator_ne_zero_of_mem_constants G hα hαC (hyi ▸ hαC i) h0
  have hq : ((C (⟨_, hA⟩ : M) * X + C ⟨_, hR⟩ : Polynomial M)).map M.subtype =
      C (eval y (dep_g α 0)) * X + C (eval y (dep_r α G.θ)) := by
    simp [Polynomial.map_add]
  have hθA : isAlgebraicOverSubfield M (G.θ 0) := by
    refine ⟨C (eval y (dep_g α 0)) * X + C (eval y (dep_r α G.θ)), ?_, fun n => ?_, ?_⟩
    · intro h
      have e0 := congrArg (eval 0) h
      have e1 := congrArg (eval 1) h
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, mul_one, eval_zero] at e0 e1
      rw [e0, add_zero] at e1
      exact hA0 e1
    · rw [← hq, coeff_map]
      exact ((C (⟨_, hA⟩ : M) * X + C ⟨_, hR⟩ : Polynomial M).coeff n).2
    · have h2 := h0
      rw [dep_f_split] at h2
      simp only [eval_add, eval_mul, eval_C, eval_X] at h2 ⊢
      rw [← h2]
      ring
  have h3 := TowerFormsPoints.PT.pt_alg_trans L {y} (by rintro _ rfl; exact hyA) hθA
  exact hT (isAlgebraicOverSubfield_iff_isIntegral.mp h3).isAlgebraic

theorem dep_roots (G : GaussField₂ p (d + 1)) {α : Fin (d + 1) → G.CC} (hα : Function.Injective α)
    (hαC : ∀ i, α i ∈ G.C') (hd : 1 ≤ d) :
    ∃ y : Fin d → G.CC, Function.Injective y ∧ ∀ k, eval (y k) (dep_f α G.θ) = 0 ∧ y k ∉ G.C' := by
  classical
  have hf0 : dep_f α G.θ ≠ 0 := fun h => by
    have h2 := dep_f_coeff α G.θ
    rw [h, coeff_zero] at h2
    exact dep_sum_ne G h2.symm
  have hnd : (dep_f α G.θ).roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun y => by
    rw [count_roots]
    by_contra hc
    rw [not_le] at hc
    obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot hf0).mp hc
    exact dep_sep G hα hαC hd y h0 h1
  have hcard : (dep_f α G.θ).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree,
      dep_f_deg α G.θ (dep_sum_ne G)]
  let e := (dep_f α G.θ).roots.toFinset.equivFinOfCardEq hcard
  refine ⟨fun k => (e.symm k).1, fun a b h => e.symm.injective (Subtype.ext h), fun k => ?_⟩
  have hm := (e.symm k).2
  rw [Multiset.mem_toFinset, mem_roots hf0] at hm
  exact ⟨hm, fun hC => eval_numerator_ne_zero_of_mem_constants G hα hαC hC hm⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
