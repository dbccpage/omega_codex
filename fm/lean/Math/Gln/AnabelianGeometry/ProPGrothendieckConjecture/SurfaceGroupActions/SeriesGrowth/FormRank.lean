import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonzeroRowStatements

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries
def symplecticRightLinear {R : Type} [CommRing R] {h : ℕ} (u : Ix h → R) : (Ix h → R) →ₗ[R] R where
  toFun v := sy u v
  map_add' v w := by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c v := by simp only [sy, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
theorem symplectic_swap {R : Type} [CommRing R] {h : ℕ} (u v : Ix h → R) : sy u v = - sy v u := by
  simp only [sy, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_linearIndependent_cons_subfamily {R : Type} [CommRing R] [IsDomain R] {h n : ℕ} (d : Ix h → R) (g : Fin n → Ix h → R) (hd : d ≠ 0)
    (H : ∀ v w, sy d v = 0 → (∀ l, sy (g l) v = 0) → sy d w = 0 → (∀ l, sy (g l) w = 0) → AreParallel v w) (m : ℕ) (hm : m ≤ 2 * h - 2) :
    ∃ s : Fin m → Fin n, LinearIndependent R (Fin.cons d fun l => g (s l) : Fin (m + 1) → Ix h → R) := by
  induction m with
  | zero => exact ⟨Fin.elim0, (linearIndependent_unique_iff (ι := Fin 1)).2 hd⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    set f : Fin (m + 1) → Ix h → R := Fin.cons d fun l => g (s l) with hf
    by_cases hc : ∃ l, ∀ (c : R), ∀ y ∈ Submodule.span R (Set.range f), c • g l + y = 0 → c = 0
    · obtain ⟨l, hl⟩ := hc
      have h1 := (hs.finCons' (g l) f hl).comp _ (Equiv.swap (0 : Fin (m + 2)) 1).injective
      suffices e : (Fin.cons d fun l' => g ((Fin.cons l s : Fin (m + 1) → Fin n) l') : Fin (m + 1 + 1) → Ix h → R) = Fin.cons (g l) f ∘ Equiv.swap 0 1 from ⟨Fin.cons l s, e ▸ h1⟩
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · simp [hf]
      · simp
      · have : Equiv.swap (0 : Fin (m + 2)) 1 j.succ.succ = j.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)
        simp [this, hf]
    · exfalso
      push Not at hc
      let T : (Ix h → R) →ₗ[R] (Fin (m + 1) → R) := LinearMap.pi fun j => symplecticRightLinear (f j)
      have h1 := (LinearMap.ker T).finrank_quotient_add_finrank
      rw [T.quotKerEquivRange.finrank_eq] at h1
      have h2 := Submodule.finrank_le (LinearMap.range T)
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1 h2
      obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := LinearMap.ker T) (n := 2) (by omega)
      have h3 : ∀ v : LinearMap.ker T, sy d v = 0 ∧ ∀ l, sy (g l) v = 0 := by
        intro v
        have h4 : ∀ j, sy (f j) v = 0 := fun j => congrFun (LinearMap.mem_ker.1 v.2) j
        refine ⟨h4 0, fun l => ?_⟩
        obtain ⟨c, y, hy, h5, h6⟩ := hc l
        have h7 : y ∈ LinearMap.ker (symplecticRightLinear (v : Ix h → R)) := by
          refine (Submodule.span_le.2 ?_) hy
          rintro _ ⟨j, rfl⟩
          show sy _ _ = 0
          rw [symplectic_swap, h4, neg_zero]
        have h8 := congrArg (symplecticRightLinear (v : Ix h → R)) h5
        rw [map_add, map_smul, map_zero, LinearMap.mem_ker.1 h7, add_zero, smul_eq_mul, mul_eq_zero] at h8
        rw [symplectic_swap, show sy (v : Ix h → R) (g l) = 0 from h8.resolve_left h6, neg_zero]
      have h9 := H _ _ (h3 (v 0)).1 (h3 (v 0)).2 (h3 (v 1)).1 (h3 (v 1)).2
      apply hv.ne_zero 0
      ext i
      have := Fintype.linearIndependent_iff.1 hv ![-(v 1).1 i, (v 0).1 i] (by
        ext j
        simp [Fin.sum_univ_two]
        linear_combination h9 i j) 1
      simpa using this

theorem areParallel_of_saturated {C : Type} [Field C] {h : ℕ} (K : Submodule C⟦X⟧ (Ix h → C⟦X⟧)) (i : Ix h)
    (hs : ∀ v, (X : C⟦X⟧) • v ∈ K → v ∈ K) (h0 : ∀ v ∈ K, coeff 0 (v i) = 0 → ∀ j, coeff 0 (v j) = 0) :
    ∀ v ∈ K, ∀ w ∈ K, AreParallel v w := by
  have hd : ∀ v ∈ K, coeff 0 (v i) = 0 → ∃ v' ∈ K, v = (X : C⟦X⟧) • v' := by
    intro v hv hi
    have : ∀ j, ∃ x, v j = X * x := fun j => X_dvd_iff.2 (by simpa using h0 v hv hi j)
    choose v' hv' using this
    have e : v = (X : C⟦X⟧) • v' := funext hv'
    exact ⟨v', hs _ (e ▸ hv), e⟩
  have key : ∀ N, ∀ v ∈ K, ∀ w ∈ K, ∀ a b, (X : C⟦X⟧) ^ N ∣ v a * w b - v b * w a := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro v hv w hw a b
      by_cases hi : coeff 0 (v i) = 0
      · obtain ⟨v', hv', rfl⟩ := hd v hv hi
        obtain ⟨x, hx⟩ := ih v' hv' w hw a b
        exact ⟨x, by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination X * hx⟩
      · obtain ⟨w', hw', e⟩ := hd (w - (PowerSeries.C (coeff 0 (w i) / coeff 0 (v i)) : C⟦X⟧) • v) (K.sub_mem hw (K.smul_mem _ hv)) (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, coeff_C_mul]
          rw [div_mul_cancel₀ _ hi, sub_self])
        obtain ⟨x, hx⟩ := ih v hv w' hw' a b
        have ea := congrFun e a
        have eb := congrFun e b
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ea eb
        exact ⟨x, by linear_combination X * hx + v a * eb - v b * ea⟩
  intro v hv w hw a b
  rw [← sub_eq_zero]
  ext k
  exact X_pow_dvd_iff.1 (key (k + 1) v hv w hw a b) k (Nat.lt_succ_self k)

theorem rowsFullRank_holds : RowsFullRank := by
  intro p h C _ _ _ _ _ _ α Φ θ c B n y F i hi hF hB
  have hd : dd α 1 i ≠ 0 := by
    intro e
    have := congrArg (coeff 1) e
    simp [dd, ex, coeff_one] at this
    exact hi this
  refine exists_linearIndependent_cons_subfamily (dd α 1) (fun l j => F l i j 1) (fun e => hd (congrFun e i)) ?_ _ le_rfl
  let K : Submodule C⟦X⟧ (Ix h → C⟦X⟧) := LinearMap.ker (symplecticRightLinear (dd α 1)) ⊓ ⨅ l, LinearMap.ker (symplecticRightLinear fun j => F l i j 1)
  have hK : ∀ v, v ∈ K ↔ symplecticRightLinear (dd α 1) v = 0 ∧ ∀ l, symplecticRightLinear (fun j => F l i j 1) v = 0 := by simp [K]
  intro v w h1 h2 h3 h4
  refine areParallel_of_saturated K i ?_ ?_ v ((hK v).2 ⟨h1, h2⟩) w ((hK w).2 ⟨h3, h4⟩)
  · intro v
    simp [hK]
  · intro v hv h0 j
    obtain ⟨h1, h2⟩ := (hK v).1 hv
    have h3 : ∀ l a, sy (F l a · 1) v = 0 := by
      intro l a
      have e : dd α 1 i • (F l a · 1) = dd α 1 a • (F l i · 1) - F l i a 1 • dd α 1 := by
        funext k
        have e1 := (hF l).kos i a k
        have e2 := (hF l).alt 0 1 (by simp [PrimePowerTorsionTuples]) k i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination e1 - dd α 1 a * e2
      have e3 := congrArg (symplecticRightLinear v) e
      have e4 : symplecticRightLinear v (dd α 1) = 0 := by show sy _ _ = 0; rw [symplectic_swap]; exact neg_eq_zero.2 h1
      have e5 : symplecticRightLinear v (F l i · 1) = 0 := (symplectic_swap v fun j => F l i j 1).trans (neg_eq_zero.2 (h2 l))
      rw [map_sub, map_smul, map_smul, map_smul, e4, e5, smul_zero, smul_zero, sub_zero, smul_eq_mul, mul_eq_zero] at e3
      rw [symplectic_swap]; exact neg_eq_zero.2 (e3.resolve_left hd)
    have := hB v 0 le_rfl h1 (fun l a k _ => by simp [h3]) i j
    rw [h0, mul_zero, mul_zero, sub_zero, norm_le_zero_iff, mul_eq_zero] at this
    exact this.resolve_left hi
end ProPGrothendieck.SeriesGrowthTranscendence
