import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part14
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}

theorem r2_fix (σ : Qb p ≃ₐ[K] Qb p) {a : Qb p} (h : a ∈ K) : σ a = a := σ.commutes ⟨a, h⟩
theorem r2_gal : IsGalois K (Qb p) := IsGalois.tower_top_of_isGalois ℚ_[p] K _

theorem rootOfUnity_mem_of_not_dvd_order (hT : ∀ a, PadicElementCondition a → a ∈ K) {ζ : Qb p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) : ζ ∈ K := by
  refine hT ζ ⟨N.totient, (Nat.totient_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hN))).ne', ?_⟩
  have := Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hN)
  rw [pow_eq_pow_mod _ h, this, ← pow_eq_pow_mod _ h, pow_one]

theorem norm_galois_sub_lt_one_of_Te_mem (hT : ∀ a, PadicElementCondition a → a ∈ K) (σ : Qb p ≃ₐ[K] Qb p) {y : Qb p} (h : ‖y‖ ≤ 1) : ‖σ y - y‖ < 1 := by
  rcases h.lt_or_eq with h | h
  · exact norm_sub_lt_of_lt_of_lt₂ (by rwa [norm_algEquiv_apply_padicAlgCl]) h
  obtain ⟨N, ζ, hN, e, l⟩ := exists_teichmuller_rootOfUnity_near h
  have := norm_sub_lt_of_lt_of_lt₂ ((norm_algEquiv_apply_padicAlgCl σ _).trans_lt l) l
  rwa [map_sub, r2_fix σ (rootOfUnity_mem_of_not_dvd_order hT hN e), sub_sub_sub_cancel_right] at this

theorem eigenvalue_eq_of_norm_eq_of_pow_eq_one (hT : ∀ a, PadicElementCondition a → a ∈ K) (σ : Qb p ≃ₐ[K] Qb p) {x y a c : Qb p} {N : ℕ} (hN : ¬ p ∣ N) (y0 : y ≠ 0) (e : ‖x‖ = ‖y‖)
    (hx : σ x = a * x) (hy : σ y = c * y) (ha : a ^ N = 1) (hc : c ^ N = 1) : a = c := by
  have c0 : c ≠ 0 := by rintro rfl; simp [y0] at hy
  have n : ‖x / y‖ = 1 := by rw [norm_div, e, div_self (norm_ne_zero_iff.2 y0)]
  have l := norm_galois_sub_lt_one_of_Te_mem hT σ n.le
  have : σ (x / y) - x / y = (a / c - 1) * (x / y) := by rw [map_div₀, hx, hy]; field_simp
  rw [this, norm_mul, n, mul_one] at l
  exact (div_eq_one_iff_eq c0).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ hN (by rw [div_pow, ha, hc, div_one]) l)

theorem apply_div_self_pow_eq_one_of_pow_fixed (σ : Qb p ≃ₐ[K] Qb p) {x : Qb p} {N : ℕ} (x0 : x ≠ 0) (h : σ (x ^ N) = x ^ N) : (σ x / x) ^ N = 1 := by
  rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ x0)]

theorem r2_char {E : ℕ} {ϖ β δ : Qb p} (hB : Ba K E ϖ) {Z : Subgroup (Qb p ≃ₐ[K] Qb p)} (hZ : GaloisSubgroupCondition K Z) (βK : β ∈ K) {n d M : ℕ} (hβ : HasValuationEq β (n / E))
    (hd : d * n.gcd M = M) (hM : ¬ p ∣ M) (hδ : δ ^ M = β) :
    ∃ l : (Qb p ≃ₐ[K] Qb p) →* (Qb p)ˣ, (∀ σ, σ δ = l σ * δ) ∧ (∀ σ, l σ ^ d = 1) ∧ ∃ τ ∈ Z, IsPrimitiveRoot (l τ) d := by
  obtain ⟨-, E0, hT, ϖK, hϖ, hK⟩ := hB
  have := r2_gal (K := K)
  have M0 : M ≠ 0 := by rintro rfl; simp at hM
  have δ0 : δ ≠ 0 := by rintro rfl; exact ne_zero_of_hasValuationEq hβ (by rw [← hδ, zero_pow M0])
  have rt : ∀ σ : Qb p ≃ₐ[K] Qb p, (σ δ / δ) ^ M = 1 := fun σ => apply_div_self_pow_eq_one_of_pow_fixed σ δ0 (by rw [hδ, r2_fix σ βK])
  let l0 : (Qb p ≃ₐ[K] Qb p) →* Qb p :=
    { toFun := fun σ => σ δ / δ
      map_one' := by simp [δ0]
      map_mul' := fun σ τ => by
        have := r2_fix σ (rootOfUnity_mem_of_not_dvd_order hT hM (rt τ))
        rw [map_div₀, div_eq_iff (by simpa using δ0)] at this
        rw [AlgEquiv.mul_apply, this]; ring }
  let l := l0.toHomUnits
  have hl : ∀ σ, σ δ = l σ * δ := fun σ => (div_mul_cancel₀ _ δ0).symm
  have rt : ∀ σ, (l σ).1 ^ M = 1 := rt
  clear_value l
  have g0 : n.gcd M ≠ 0 := Nat.gcd_ne_zero_right M0
  have d0 : d ≠ 0 := by rintro rfl; simp at hd; omega
  have ld : ∀ σ, l σ ^ d = 1 := fun σ => by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n M
    apply Units.ext
    refine eigenvalue_eq_of_norm_eq_of_pow_eq_one hT σ hM (x := δ ^ d) (y := ϖ ^ k) (pow_ne_zero _ (ne_zero_of_hasValuationEq hϖ)) ?_ (by simp [hl σ, mul_pow]) (by simp [r2_fix σ ϖK])
      (by rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, rt, one_pow]) (by simp)
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) g0).1 ?_
    rw [← norm_pow, ← norm_pow, ← pow_mul, ← pow_mul, hd, hδ, mul_comm k, ← hk, hβ, hasValuationEq_pow hϖ n]; congr 1; ring
  refine ⟨l, hl, ld, ?_⟩
  have : NeZero d := ⟨d0⟩
  have : Finite l.range := Finite.of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity d (Qb p)) (by rintro _ ⟨σ, rfl⟩; exact ld σ))
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := l.range)
  have pr : IsPrimitiveRoot (l g) d := by
    refine ⟨ld g, fun m hm => ?_⟩
    have a : ∀ σ, l σ ^ m = 1 := fun σ => by
      obtain ⟨k, hk⟩ := hg ⟨_, σ, rfl⟩
      have : l g ^ k = l σ := congrArg Subtype.val hk
      rw [← this, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hm, one_zpow]
    obtain ⟨⟨c, hc⟩, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (δ ^ m)).2 fun σ => by
      rw [map_pow, hl, mul_pow, ← Units.val_pow_eq_pow_val, a]; simp
    obtain rfl : c = δ ^ m := e
    obtain ⟨k, hk⟩ := hK _ hc (pow_ne_zero _ δ0)
    have := eq_of_hasValuationEq_of_norm_eq (hasValuationEq_pow hk M) (hasValuationEq_pow hβ m) (by rw [← hδ, ← pow_mul, ← pow_mul, mul_comm])
    have e : (M * k : ℤ) = m * n := by
      have E1 : (E : ℝ) ≠ 0 := by positivity
      field_simp at this
      exact_mod_cast this
    have h1 : M ∣ m * n := by exact_mod_cast Dvd.intro _ e
    have h2 := Nat.dvd_gcd h1 (Dvd.intro_left m rfl)
    rw [Nat.gcd_mul_left] at h2
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero g0) (hd.symm ▸ h2)
  have op : IsOpen (l.ker : Set (Qb p ≃ₐ[K] Qb p)) := Subgroup.isOpen_mono (fun σ h => by
    have h : σ δ = δ := h
    rw [hl] at h
    exact Units.ext (mul_right_cancel₀ δ0 (by simpa using h))) (stabilizer_isOpen_of_isIntegral (K := K) δ)
  obtain ⟨e, he⟩ := hZ.2 ⟨⟨l.ker, op⟩, inferInstanceAs l.ker.Normal⟩
  have := hZ.1
  have mem := (Z ⊔ l.ker).pow_index_mem g
  rw [show (Z ⊔ l.ker).index = p ^ e from he, Subgroup.mem_sup_of_normal_right] at mem
  obtain ⟨τ, hτ, u, hu, e⟩ := mem
  refine ⟨τ, hτ, ?_⟩
  have := congrArg l e
  rw [map_mul, hu, mul_one, map_pow] at this
  rw [this]
  exact pr.pow_of_coprime _ (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun h => hM (h.trans (Dvd.intro _ hd))))

theorem r2_adj (R : Set (Qb p)) (σ : Qb p ≃ₐ[K] Qb p) : σ ∈ (adjoin K R).fixingSubgroup ↔ ∀ z ∈ R, σ z = z := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h z hz => h z (subset_adjoin K R hz), fun h z hz => ?_⟩
  induction hz using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem r2_ev (σ : Qb p ≃ₐ[K] Qb p) {P : (Qb p)[X]} (h : ∀ i, P.coeff i ∈ K) (w : Qb p) : σ (P.eval w) = P.eval (σ w) := by
  simp [eval_eq_sum_range, r2_fix σ (h _)]

theorem r2_of : R1 → R2 := by
  intro h1 p _ K E ϖ Z b n d β S Ψ R hB hZ hM w hw
  obtain ⟨card, hv, -⟩ := h1 p K E ϖ Z b n d β S Ψ R hB hZ hM
  obtain ⟨hb, co, -, S1, -, Ψ1, βK, hβ, nE, qn, hd, hq, hR⟩ := hM
  have := r2_gal (K := K)
  have p1 := r2_p1 (p := p)
  have q1 : 1 < p ^ b := Nat.one_lt_pow hb (Fact.out : p.Prime).one_lt
  have m0 : p ^ b - 1 ≠ 0 := by omega
  have hM : ¬ p ∣ p ^ b - 1 := fun h => (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (by
    simpa [Nat.sub_sub_self q1.le] using Nat.dvd_sub (dvd_pow_self p hb) h))
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq β (Nat.pos_of_ne_zero m0)
  obtain ⟨l, hl, ld, τ₀, τZ, pr⟩ := r2_char hB hZ βK hβ hd hM hδ
  obtain ⟨-, E0, hT, -, -, hK⟩ := hB
  have β0 := ne_zero_of_hasValuationEq hβ
  have δ0 : δ ≠ 0 := by rintro rfl; exact β0 (by rw [← hδ, zero_pow m0])
  have lM : ∀ σ, (l σ).1 ^ (p ^ b - 1) = 1 := fun σ => by rw [← hd, pow_mul, ← Units.val_pow_eq_pow_val, ld]; simp
  have ln : ∀ σ, ‖(l σ).1‖ = 1 := fun σ => r2_n1 m0 (lM σ)
  have Q1 : (1 : ℝ) < p ^ b := by exact_mod_cast q1
  have Q0 : (p : ℝ) ^ b - 1 ≠ 0 := by linarith
  have E1 : (0 : ℝ) < E := by positivity
  have df : ∀ z ∈ R, ∀ z' ∈ R, z' ≠ z → ‖z' - z‖ ^ (p ^ b - 1) = ‖β‖ := fun z hz z' hz' ne => by
    rw [← norm_pow, hasValuationEq_pow ((hv z hz).2.2 z' hz' ne), hβ, Nat.cast_sub q1.le]; congr 1; push_cast; field_simp
  have dd : ∀ z ∈ R, ∀ z' ∈ R, z' ≠ z → ‖z' - z‖ = ‖δ‖ := fun z hz z' hz' ne =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) m0).1 (by rw [df z hz z' hz' ne, ← norm_pow, hδ])
  have d1 : ∀ z ∈ R, ∀ z' ∈ R, ‖(z' - z) / δ‖ ≤ 1 := fun z hz z' hz' => by
    by_cases e : z' = z
    · simp [e]
    rw [norm_div, dd z hz z' hz' e, div_self (norm_ne_zero_iff.2 δ0)]
  have inv : ∀ σ : Qb p ≃ₐ[K] Qb p, ∀ z ∈ R, σ z ∈ R := fun σ z hz => by
    rw [hR] at hz ⊢
    refine ⟨?_, (norm_algEquiv_apply_padicAlgCl σ z).trans_lt hz.2⟩
    simpa [r2_ev σ fun i => (co i).1, r2_ev σ fun i => (co i).2.1, r2_fix σ βK] using congrArg σ hz.1
  obtain ⟨κ, _, ρ, hκ, ρ1, ρm, ρ0⟩ := r2_red (p := p)
  have ρs : ∀ z ∈ R, ∀ z' ∈ R, ρ ((z - w) / δ) - ρ ((z' - w) / δ) = ρ ((z - z') / δ) := fun z hz z' hz' => by
    rw [← (ρm _ _ (d1 w hw z hz) (d1 w hw z' hz')).1]; congr 1; ring
  have inj : R.InjOn fun z => ρ ((z - w) / δ) := fun z hz z' hz' e => by
    by_contra ne
    have := (ρ0 _ (d1 z' hz' z hz)).1 (by rw [← ρs z hz z' hz']; exact sub_eq_zero.2 e)
    rw [norm_div, dd z' hz' z hz ne, div_self (norm_ne_zero_iff.2 δ0)] at this
    exact this.false
  let L : (Qb p ≃ₐ[K] Qb p) →* κ := ⟨⟨fun σ => ρ (l σ), by simpa using ρ1⟩, fun σ τ => by simpa using (ρm _ _ (ln σ).le (ln τ).le).2⟩
  have L1 : ∀ σ, L σ = 1 ↔ l σ = 1 := fun σ => ⟨fun h => Units.ext (eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ hM (lM σ) ((ρ0 _ (r2_sub (ln σ).le (by simp))).1 (by
    rw [(ρm _ _ (ln σ).le (by simp)).1, ρ1]; exact sub_eq_zero.2 h))), fun h => by change ρ _ = 1; rw [h]; exact ρ1⟩
  have aff : ∀ g : Qb p ≃ₐ[K] Qb p, ∀ z ∈ R, ∀ z' ∈ R, ρ ((g z - w) / δ) - ρ ((g z' - w) / δ) = L g * (ρ ((z - w) / δ) - ρ ((z' - w) / δ)) := fun g z hz z' hz' => by
    rw [ρs _ (inv g z hz) _ (inv g z' hz'), ρs z hz z' hz']
    have n := d1 z' hz' z hz
    have n' := (norm_algEquiv_apply_padicAlgCl g _).trans_le n
    have : (g z - g z') / δ = l g * g ((z - z') / δ) := by rw [map_div₀, map_sub, hl]; field_simp
    have e := (ρ0 _ (r2_sub n' n)).2 (norm_galois_sub_lt_one_of_Te_mem hT g n)
    rw [(ρm _ _ n' n).1, sub_eq_zero] at e
    rw [this, (ρm _ _ (ln g).le n').2, e]; rfl
  have tr := r2_aff hκ R card _ inj L inv aff Z hZ.1 τ₀ τZ ⟨by rw [← map_pow, L1, map_pow, ld], fun m h => pr.2 m (by rwa [← map_pow, ← L1, map_pow])⟩
    (Dvd.intro _ hd) hb hq fun z hz => by
      by_contra! h
      obtain ⟨⟨c, hc⟩, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) z).2 h
      obtain rfl : c = z := e
      obtain ⟨k, hk⟩ := hK _ hc (ne_zero_of_hasValuationEq (hv c hz).1)
      have := eq_of_hasValuationEq_of_norm_eq hk (hv c hz).1 rfl
      field_simp at this
      have e : (k * p ^ b : ℤ) = n := by exact_mod_cast this
      exact qn (by exact_mod_cast Dvd.intro_left _ e)
  have st : K⟮w⟯.fixingSubgroup = MulAction.stabilizer (Qb p ≃ₐ[K] Qb p) w := by
    ext σ; rw [r2_adj]; simp
  have ix : (MulAction.stabilizer (Qb p ≃ₐ[K] Qb p) w).index = p ^ b := by
    rw [MulAction.index_stabilizer, ← card]; congr 1; ext z
    exact ⟨by rintro ⟨σ, rfl⟩; exact inv σ w hw, fun hz => by obtain ⟨σ, -, -, e⟩ := tr w hw z hz; exact ⟨σ, e⟩⟩
  have fr : Module.finrank K K⟮w⟯ = p ^ b := by rw [finrank_eq_fixingSubgroup_index, st, ix]
  obtain ⟨σ₀, σZ, σ1, σw⟩ := tr _ (inv τ₀ w hw) w hw
  rw [L1] at σ1
  have lτ : l (σ₀ * τ₀) = l τ₀ := by rw [map_mul, σ1, one_mul]
  have ker : ∀ σ : Qb p ≃ₐ[K] Qb p, (∀ z ∈ R, σ z = z) → l σ = 1 := fun σ h => by
    obtain ⟨z, hz, ne⟩ := Set.exists_ne_of_one_lt_ncard (card ▸ q1) w
    exact Units.ext (eigenvalue_eq_of_norm_eq_of_pow_eq_one hT σ hM δ0 (dd w hw z hz ne) (by rw [map_sub, h z hz, h w hw, one_mul]) (hl σ) (one_pow _) (lM σ)).symm
  have fd : FiniteDimensional K K⟮w⟯ := Module.finite_of_finrank_pos (by omega)
  refine ⟨fun w' hw' => by obtain ⟨σ, a, -, e⟩ := tr w hw w' hw'; exact ⟨σ, a, e⟩, fr, ⟨fd, fun z hz => ?_⟩, ?_,
    σ₀ * τ₀, mul_mem σZ τZ, σw, l τ₀, IsPrimitiveRoot.coe_units_iff.2 pr, fun w' hw' ne => ?_⟩
  · classical
    rw [finprod_cond_eq_prod_of_cond_iff _ (t := Finset.univ.erase K⟮w⟯.val) (by simp)]
    refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (f := fun _ => (p : ℝ) ^ (n / E / p ^ b - n / E / (p ^ b - 1) : ℝ)) (fun _ _ => by positivity) fun σ hσ => ?_)
    · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AlgHom.card, fr, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub q1.le]
      congr 1; push_cast; field_simp; ring
    let g := AlgEquiv.ofBijective (σ.liftNormal (Qb p)) (Algebra.IsAlgebraic.algHom_bijective _)
    have hg : ∀ x : K⟮w⟯, g x = σ x := fun x => σ.liftNormal_commutes (Qb p) x
    have ne : g w ≠ w := fun e => (Finset.mem_erase.1 hσ).1 (AlgHom.ext fun x => by
      rw [← hg]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (st.ge e) x x.2)
    have := r2_df E0 hK _ z hz g ⟨w, mem_adjoin_simple_self K w⟩
    rw [hg z, (hv w hw).2.2 _ (inv g w hw) ne, (hv w hw).1] at this
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this) (by positivity)
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  · have : (adjoin K R).fixingSubgroup = l.ker ⊓ MulAction.stabilizer (Qb p ≃ₐ[K] Qb p) w := by
      ext σ; rw [r2_adj]
      refine ⟨fun h => ⟨ker σ h, h w hw⟩, fun h z hz => inj (inv σ z hz) hz ?_⟩
      have := aff σ z hz w hw
      rw [(L1 σ).2 h.1, show σ w = w from h.2, one_mul] at this
      exact sub_left_injective this
    rw [finrank_eq_fixingSubgroup_index, this, ← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker, ix, mul_comm]
    have : NeZero d := ⟨by rintro rfl; simp at hq⟩
    rw [pr.eq_orderOf, ← Nat.card_zpowers]
    congr 3
    refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨σ₀ * τ₀, σw, lτ⟩)
    rw [pr.zpowers_eq]
    rintro _ ⟨σ, -, rfl⟩; exact ld σ
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at qn)
  have cK : ∀ a ∈ K, a ∈ K⟮w⟯ := fun a h => K⟮w⟯.algebraMap_mem ⟨a, h⟩
  rw [hR] at hw hw'
  obtain ⟨D, hD, u1, A, hA, lA⟩ := r2_exp (T := K⟮w⟯.toSubfield.toSubring ⊓ (algebraicIntegerValuationSubring p).toSubring) (fun x h => r2_O.1 h.2) (fun x h e => ⟨K⟮w⟯.inv_mem h.1, r2_O.2 (by simp [e])⟩)
    (fun i => ⟨cK _ (co i).1, r2_O.2 (co i).2.2.1⟩) (fun i => ⟨cK _ (co i).2.1, r2_O.2 (co i).2.2.2⟩) S1 Ψ1 ⟨mem_adjoin_simple_self K w, r2_O.2 hw.2.le⟩ hw.2 hb β0
    (by rw [hβ]; exact Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (by positivity))) (ε := (p : ℝ) ^ (-(1 / 4) : ℝ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg p1 (by norm_num)) (by
      have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
      rw [map_natCast] at h
      rw [h, Padic.norm_p, hβ, ← Real.rpow_add (by positivity), ← Real.rpow_neg_one]
      have : (n : ℝ) / E ≤ 1 / 2 := by rw [div_le_iff₀ E1]; have : (2 * n : ℝ) < E := by exact_mod_cast nE
                                       linarith
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by linarith)) hw.1 hw'.1 (df w (hR ▸ hw) w' (hR ▸ hw') ne)
  have s0 : (derivative S).eval w ≠ 0 := by rw [← norm_pos_iff, norm_derivative_eval_eq_one (fun i => (co i).2.2.1) S1 hw.2]; exact one_pos
  rw [← hR] at hw hw'
  have D0 : D ≠ 0 := by rintro rfl; simp at u1
  have nD : ‖D‖ = ‖δ‖ := by
    have := norm_eq_one_of_norm_sub_one_lt_one₆ u1
    rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 D0), dd w hw w' hw' ne, eq_comm] at this
  have dK : ∀ P : (Qb p)[X], (∀ i, P.coeff i ∈ K) → ∀ i, (derivative P).coeff i ∈ K := fun P h i => by
    rw [coeff_derivative]; exact mul_mem (h _) (add_mem (_root_.natCast_mem _ _) (one_mem _))
  have act : ∀ σ : Qb p ≃ₐ[K] Qb p, σ w = w → σ D = l σ * D := fun σ h => by
    rw [← eigenvalue_eq_of_norm_eq_of_pow_eq_one hT σ hM δ0 nD (div_mul_cancel₀ _ D0).symm (hl σ) (apply_div_self_pow_eq_one_of_pow_fixed σ D0 ?_) (lM σ), div_mul_cancel₀ _ D0]
    rw [eq_div_of_mul_eq (pow_ne_zero _ s0) hD]
    simp [r2_ev σ (dK _ fun i => (co i).1), r2_ev σ (dK _ fun i => (co i).2.1), r2_fix σ βK, h]
  refine ⟨D, ?_, by rw [act _ σw, lτ], hD, A, fun i => ⟨(hA i).1, r2_O.1 (hA i).2⟩, lA⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin K R), mem_fixedField_iff]
  intro σ h
  rw [r2_adj] at h
  rw [act σ (h w hw), ker σ h]; simp
end ProPGrothendieck.CurveTowers.R
