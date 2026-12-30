import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Norms

open Filter Matrix
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Finset Function
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) {a b : ℝ} {σ : Type} [Fintype σ]
  {E : σ → NameSampleSpace → ZMod (p ^ w)}

abbrev Sh {σ R : Type} [CommRing R] (E : σ → NameSampleSpace → R) (α γ : σ) (c : R) : σ → NameSampleSpace → R := update E α fun ω => E α ω + c * E γ ω
theorem unif_sh {R : Type} [CommRing R] [Fintype R] {E : σ → NameSampleSpace → R} (u : JetTheory.Unif fun ω α => E α ω) {α γ : σ} (n : γ ≠ α) (c : R) :
    JetTheory.Unif fun ω x => Sh E α γ c x ω := by
  have k : ∀ c (x : σ → R), update (update x α (x α + c * x γ)) α (update x α (x α + c * x γ) α + -c * update x α (x α + c * x γ) γ) = x :=
    fun c x => by simp [n]
  convert unif_equiv u ⟨fun x => update x α (x α + c * x γ), fun x => update x α (x α + -c * x γ), k c, fun x => by simpa using k (-c) x⟩ using 3 with ω x
  by_cases h : x = α <;> simp [h]
theorem sh_one (u : JetTheory.Unif fun ω α => E α ω) {d : σ → ℕ} (hd : ∀ α, d α ≤ w) {α γ : σ} (n : γ ≠ α) (i : Fin 2) (l : d α ≤ d γ + i) (χ) :
    zt 𝒥 a b d (Sh E α γ (p ^ (i : ℕ) * χ)) = zt 𝒥 a b d E := by
  have := 𝒥.shear E (cf p w a b d) α γ 1 χ i n.symm u fun x m => ?_
  · simp only [Units.val_one, one_mul] at this; exact this
  by_cases k : ∃ j : Fin w, m + i ≤ j ∧ a ≤ x.1 ∧ x.1 < b ∧ j + 1 = d α
  · obtain ⟨j, k₀, k₁, k₂, k₃⟩ := k
    have := hd γ
    refine ((sum_le_sum fun j _ => by split_ifs <;> simp).trans (sum_jetCoeff_le_one (a := a) (b := b) d α x)).trans (le_trans ?_
      (single_le_sum (fun _ _ => zero_le) (mem_univ (⟨d γ - 1, by omega⟩ : Fin w))))
    rw [if_pos (by simp only; omega), cf, if_pos ⟨k₁, k₂, by simp only; omega⟩]
  · refine (sum_eq_zero fun j _ => ?_).trans_le zero_le
    split_ifs with h
    exacts [if_neg fun h' => k ⟨j, h, h'⟩, rfl]
theorem sh_pow (k : ℕ) : ∀ {σ : Type} [Fintype σ] {E : σ → NameSampleSpace → ZMod (p ^ w)} (_ : JetTheory.Unif fun ω α => E α ω) {d : σ → ℕ} (_ : ∀ α, d α ≤ w)
    {α γ : σ} (_ : γ ≠ α) (_ : d α ≤ d γ + k) (χ), zt 𝒥 a b d (Sh E α γ (p ^ k * χ)) = zt 𝒥 a b d E := by
  induction k with
  | zero => exact fun u _ hd _ _ n l => sh_one 𝒥 u hd n 0 l
  | succ k ih =>
    intro σ _ E u d hd α γ n l χ
    by_cases l' : d α ≤ d γ + k
    · rw [pow_succ, mul_assoc]; exact ih u hd n l' _
    obtain ⟨F, uF, iF⟩ := exists_indep (ZMod (p ^ w)) u.1
    have := hd α
    let d' : Option σ → ℕ := fun o => o.elim (d γ + 1) d
    have hd' : ∀ o, d' o ≤ w := by rintro (_ | o); exacts [by simp only [d', Option.elim]; omega, hd o]
    have sp : ∀ E' : σ → NameSampleSpace → ZMod (p ^ w), JetTheory.Unif (fun ω α => E' α ω) → FunOf (fun ω α => E' α ω) (fun ω α => E α ω) →
        (@JetTheory.Unif _ (@Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _) fun ω (o : Option σ) => o.elim F E' ω) ∧
        zt 𝒥 a b d' (fun o => o.elim F E') = z1 𝒥 a b (d γ + 1) F ⊞₂ zt 𝒥 a b d E' ∧ FixX W (fun ω α => E α ω) (zt 𝒥 a b d E') := fun E' u' f => by
      have U : @JetTheory.Unif _ (@Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _) fun ω (o : Option σ) => o.elim F E' ω := by
        convert unif_equiv (unif_pair_iff.2 ⟨uF, u', iF.mono (funOf_refl _) f⟩) (Equiv.piOptionEquivProd (β := fun _ : Option σ => ZMod (p ^ w))).symm using 3 with ω o
        cases o <;> rfl
      refine ⟨U, ?_, (jetSum_fixed 𝒥 u' d).imp_right fun h => h.mono f⟩
      refine (depthJetSum_eq_boxAdd_ite 𝒥 U (· ≠ none) d').trans (congrArg₂ _ (Eq.trans (congrArg (zt 𝒥 a b · _) (funext ?_)) (z1_eq 𝒥 U (d γ + 1) none))
        ((jetSum_comp_embedding 𝒥 U .some ?_).trans (congrArg (zt 𝒥 a b · E') (funext fun o => by simp [d']))))
      · rintro (_ | o) <;> simp [d']
      · rintro (_ | o) h
        exacts [by simp at h, ⟨o, rfl⟩]
    obtain ⟨u₀, e₀, f₀⟩ := sp E u (funOf_refl _)
    obtain ⟨-, e₁, f₁⟩ := sp _ (unif_sh u n (p ^ (k + 1) * χ)) fun ω ω' e => funext fun x => by
      have e := congrFun e
      by_cases h : x = α <;> simp_all
    have n₁ : (none : Option σ) ≠ some α := by simp
    have n₂ : some γ ≠ none := by simp
    have l₁ : d' (some α) ≤ d' none + k := by simp only [d', Option.elim]; omega
    have u₁ := unif_sh u₀ n₁ (p ^ k * -χ)
    have u₂ := unif_sh u₁ n₂ (p ^ ((1 : Fin 2) : ℕ) * 1)
    have u₃ := unif_sh u₂ n₁ (p ^ k * χ)
    have e := (sh_one 𝒥 (a := a) (b := b) u₃ hd' n₂ 1 le_rfl (-1)).trans ((ih u₂ hd' n₁ l₁ χ).trans ((sh_one 𝒥 u₁ hd' n₂ 1 le_rfl 1).trans (ih u₀ hd' n₁ l₁ (-χ))))
    have e' := e₁.symm.trans (Eq.trans (congrArg _ (funext fun o => funext fun ω => ?_)) (e.trans e₀))
    · have := 𝒥.prod (fun _ : Unit => F) _ (cf p w a b fun _ => d γ + 1) (cf p w a b fun _ => d γ + 1) _ _ (unif_unit uF) (iF.mono (fun _ _ e => funext fun _ => e) (funOf_refl _)) f₁ f₀
      change dist (z1 𝒥 a b (d γ + 1) F ⊞₂ _) (z1 𝒥 a b (d γ + 1) F ⊞₂ _) ^ 2 = _ at this
      rw [e', dist_self, dist_self] at this
      exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    · rcases o with _ | o
      · simp [n]
      · by_cases h : o = α <;> simp [h, n]; ring
variable (u : JetTheory.Unif fun ω α => E α ω) {d : σ → ℕ} (hd : ∀ α, d α ≤ w)
include u hd
theorem depthJetSum_row_operation {α : σ} (c : σ → ZMod (p ^ w)) (h : ∀ γ, c γ ≠ 0 → γ ≠ α ∧ (p : ZMod (p ^ w)) ^ (d α - d γ) ∣ c γ) (s : Finset σ) :
    JetTheory.Unif (fun ω x => update E α (fun ω => E α ω + ∑ γ ∈ s, c γ * E γ ω) x ω) ∧
      zt 𝒥 a b d (update E α fun ω => E α ω + ∑ γ ∈ s, c γ * E γ ω) = zt 𝒥 a b d E := by
  induction s using Finset.induction with
  | empty => simpa using u
  | insert γ s n ih =>
    by_cases z : c γ = 0
    · simpa only [sum_insert n, z, zero_mul, zero_add] using ih
    obtain ⟨n', χ, e⟩ := h γ z
    have := And.intro (unif_sh ih.1 n' (c γ)) (e ▸ (sh_pow 𝒥 _ ih.1 hd n' (by omega) χ).trans ih.2)
    simpa only [Sh, update_idem, update_self, update_of_ne n', sum_insert n, add_assoc, add_comm (c γ * _)] using this
theorem depthJetSum_triangular_change (o : σ → ℕ) (v : σ → (ZMod (p ^ w))ˣ) (c : Matrix σ σ (ZMod (p ^ w))) (h : ∀ α γ, c α γ ≠ 0 → o γ < o α ∧ (p : ZMod (p ^ w)) ^ (d α - d γ) ∣ c α γ) :
    JetTheory.Unif (fun ω α => v α * E α ω + ∑ γ, c α γ * E γ ω) ∧ zt 𝒥 a b d (fun α ω => v α * E α ω + ∑ γ, c α γ * E γ ω) = zt 𝒥 a b d E := by
  let F : Finset σ → σ → NameSampleSpace → ZMod (p ^ w) := fun s α => if α ∈ s then fun ω => E α ω + ∑ γ, (v α)⁻¹.1 * c α γ * E γ ω else E α
  have k : ∀ s, JetTheory.Unif (fun ω α => F s α ω) ∧ zt 𝒥 a b d (F s) = zt 𝒥 a b d E := fun s => by
    induction s using Finset.induction_on_min_value o with
    | empty => simpa [F] using u
    | insert α s n l ih =>
      have := depthJetSum_row_operation 𝒥 (a := a) (b := b) ih.1 hd (α := α) (fun γ => (v α)⁻¹.1 * c α γ)
        (fun γ z => (h α γ (right_ne_zero_of_mul z)).imp (fun k e => by rw [e] at k; exact k.false) (Dvd.dvd.mul_left · _)) univ
      have e : F (insert α s) = update (F s) α fun ω => F s α ω + ∑ γ, (v α)⁻¹.1 * c α γ * F s γ ω := funext fun x => by
        by_cases q : x = α
        · subst q
          simp only [F, mem_insert_self, if_true, update_self, if_neg n]
          refine funext fun ω => congrArg _ (sum_congr rfl fun γ _ => ?_)
          by_cases z : c x γ = 0
          · simp [z]
          · rw [if_neg fun m => (h x γ z).1.not_ge (l γ m)]
        · simp [F, q]
      rw [e]; exact ⟨this.1, this.2.trans ih.2⟩
  have e : ∀ α ω, v α * E α ω + ∑ γ, c α γ * E γ ω = v α * F univ α ω := fun α ω => by simp [F, mul_add, mul_sum, ← mul_assoc]
  simp only [e]
  exact ⟨unif_equiv (k univ).1 (.piCongrRight fun α => (v α).mulLeft), (𝒥.unit _ _ v (k univ).1).trans (k univ).2⟩
omit u hd

section
variable {τ R : Type} [Fintype τ] [CommRing R] {𝓜 : Finset (τ → ℕ)}
theorem binom_add (s s' : R) (i m : ℕ) : ∑ k ∈ range (m + 1), (k.choose i : R) * s ^ (k - i) * ((m.choose k : R) * s' ^ (m - k)) =
    m.choose i * (s + s') ^ (m - i) := by
  by_cases h : m < i
  · rw [Nat.choose_eq_zero_of_lt h, sum_eq_zero fun k l => by rw [Nat.choose_eq_zero_of_lt ((Nat.le_of_lt_succ (mem_range.1 l)).trans_lt h)]; simp]; simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
  rw [add_assoc, sum_range_add, sum_eq_zero fun k l => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 l)]; simp, zero_add, Nat.add_sub_cancel_left,
    add_pow, mul_sum]
  refine sum_congr rfl fun k l => ?_
  have := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := i + n) (k := i + k) (s := i) (by omega))
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_add_left, Nat.cast_mul] at this ⊢
  linear_combination s ^ k * s' ^ (n - k) * this
theorem tay_add (h : IsLowerSet (𝓜 : Set (τ → ℕ))) (G : 𝓜 → R) (s s' : τ → ℤ) : tay G (s + s') = tay (tay G s') s := funext fun α => by
  simp only [tay, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_mul]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, ← binom_add, ← prod_mul_distrib]
  rw [prod_univ_sum, sum_coe_sort 𝓜 fun k => ∏ v, ((k v).choose (α.1 v) : R) * (s v : R) ^ (k v - α.1 v) * (((m.1 v).choose (k v) : R) * (s' v : R) ^ (m.1 v - k v))]
  refine sum_subset (fun k l => h (fun v => Nat.le_of_lt_succ (mem_range.1 (Fintype.mem_piFinset.1 l v))) m.2) fun k _ n => ?_
  obtain ⟨v, l⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 n)
  exact prod_eq_zero (mem_univ v) (by rw [Nat.choose_eq_zero_of_lt (n := m.1 v) (by simpa using l)]; simp)
end
theorem polyJetSum_eq_depthJetSum_taylor {τ : Type} [Fintype τ] {𝓜 : Finset (τ → ℕ)} {G : NameSampleSpace → 𝓜 → ZMod (p ^ w)} (u : JetTheory.Unif G) {j : ℕ} (hj : j ≤ w) (s : τ → ℤ)
    (h : j = 0 ∨ ∀ v, (p : ℤ) ∣ s v) : JetTheory.Unif (fun ω => tay (G ω) s) ∧
      zj 𝒥 a b j G s = zt 𝒥 a b (fun α : 𝓜 => j - ∑ v, α.1 v) fun α ω => G ω α := by
  have := depthJetSum_triangular_change 𝒥 (a := a) (b := b) (E := fun α ω => G ω α) (unif_inst u) (d := fun α => j - ∑ v, α.1 v) (fun _ => by omega)
    (fun m => 𝓜.sup (∑ v, · v) - ∑ v, m.1 v) 1 (fun α m => if m = α then 0 else ∏ v, ((m.1 v).choose (α.1 v) : ZMod (p ^ w)) * (s v : ZMod _) ^ (m.1 v - α.1 v))
    fun α m z => ?_
  · have e : ∀ α ω, _ = tay (G ω) s α := fun α ω => show ((1 : (ZMod (p ^ w))ˣ) : ZMod (p ^ w)) * G ω α + ∑ m, (if m = α then 0 else
        ∏ v, ((m.1 v).choose (α.1 v) : ZMod (p ^ w)) * (s v : ZMod _) ^ (m.1 v - α.1 v)) * G ω m = _ by
      rw [tay, ← add_sum_erase _ _ (mem_univ α), ← add_sum_erase _ _ (mem_univ α), sum_congr rfl fun m l => by rw [if_neg (ne_of_mem_erase l)]]
      simp
    simp only [Pi.one_apply, e] at this
    exact ⟨unif_inst this.1, this.2⟩
  split_ifs at z ⊢ with n
  · exact absurd rfl z
  have l : ∀ v, α.1 v ≤ m.1 v := fun v => by
    by_contra! k
    exact z (prod_eq_zero (mem_univ v) (by rw [Nat.choose_eq_zero_of_lt k]; simp))
  have l' : ∑ v, α.1 v < ∑ v, m.1 v := sum_lt_sum (fun v _ => l v) (by
    by_contra! k
    exact n (Subtype.ext (funext fun v => le_antisymm (k v (mem_univ v)) (l v))))
  have : ∑ v, m.1 v ≤ _ := le_sup (f := (∑ v, · v)) m.2
  refine ⟨by omega, ?_⟩
  rcases h with rfl | h
  · simp
  refine (pow_dvd_pow _ (show _ ≤ ∑ v, (m.1 v - α.1 v) by rw [sum_tsub_distrib _ fun v _ => l v]; omega)).trans ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun v _ => (pow_dvd_pow_of_dvd (by simpa using map_dvd (Int.castRingHom (ZMod (p ^ w))) (h v)) _).mul_left _

end JetModuleSystems.U
