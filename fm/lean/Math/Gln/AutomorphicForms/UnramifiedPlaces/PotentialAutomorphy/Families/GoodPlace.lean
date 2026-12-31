import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.GenericMap
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.GoodPlacePolynomial
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.GoodPlaceGramMatrices

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace GoodPlace
open Width

variable {n : ℕ} {F : ℕ → Fam n} {𝒰 : Ultrafilter ℕ} {D : Based n} {𝒬 : Set D.Point}

theorem lin_sum {W : Type} [AddCommGroup W] (f : D.A →+ W) (r : D.A) {S : Finset D.O} (h : (D.b.repr r).support ⊆ S) :
    f r = ∑ o ∈ S, D.b.repr r o • f (D.b o) := by
  conv_lhs => rw [expand r]
  rw [map_sum]
  simp only [map_zsmul]
  exact Finset.sum_subset h fun o _ ho => by rw [Finsupp.notMem_support_iff.1 ho, zero_smul]

theorem lin_ind (p : D.A → Prop) (hb : ∀ o, p (D.b o)) (h0 : p 0) (ha : ∀ r r', p r → p r' → p (r + r'))
    (hs : ∀ (k : ℤ) r, p r → p (k • r)) (r : D.A) : p r := by
  rw [expand r]
  exact Finset.sum_induction _ p ha h0 fun o _ => hs _ _ (hb o)

variable (L : Limit F 𝒰 D 𝒬)

def trc (i : ℕ) (v : (F i).P) : D.A →+ ℂ := (D.b.constr ℤ fun o => (L.z o i v).sum).toAddMonoidHom

theorem trace_basis_eq_sum (i : ℕ) (v : (F i).P) (o : D.O) : trc L i v (D.b o) = (L.z o i v).sum := D.b.constr_basis ℤ _ o

theorem trace_eq_sum_repr (i : ℕ) (v : (F i).P) (r : D.A) : trc L i v r = ∑ o ∈ (D.b.repr r).support, (D.b.repr r o : ℂ) * (L.z o i v).sum := by
  rw [lin_sum (trc L i v) r subset_rfl]
  simp only [trace_basis_eq_sum, zsmul_eq_mul]

theorem eventually_trc_basis_mul_basis (o o' : D.O) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, trc L i v (D.b o * D.b o') = trc L i v (D.b o) * trc L i v (D.b o') := by
  filter_upwards [L.mul o o'] with i hi v
  rw [trace_basis_eq_sum, trace_basis_eq_sum, ← tens_sum, hi, trace_eq_sum_repr, Finsupp.sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_nsmul, nsmul_eq_mul, ← Int.cast_natCast, Int.toNat_of_nonneg (D.nonneg _ _ _)]

theorem eventually_trace_mul (r r' : D.A) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, trc L i v (r * r') = trc L i v r * trc L i v r' := by
  have step : ∀ t : D.A, (∀ o, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, trc L i v (D.b o * t) = trc L i v (D.b o) * trc L i v t) →
      ∀ s, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, trc L i v (s * t) = trc L i v s * trc L i v t := fun t ht => by
    refine lin_ind _ ht (by simp) (fun a b ha hb => ?_) fun k a ha => ?_
    · filter_upwards [ha, hb] with i h1 h2 v
      rw [add_mul, map_add, map_add, h1, h2, add_mul]
    · filter_upwards [ha] with i h1 v
      rw [smul_mul_assoc, map_zsmul, map_zsmul, h1, smul_mul_assoc]
  refine step r' (fun o => ?_) r
  filter_upwards [step (D.b o) (fun o' => eventually_trc_basis_mul_basis L o' o) r'] with i hi v
  rw [mul_comm, hi, mul_comm]

theorem eventually_trace_pow (r : D.A) (j : ℕ) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, trc L i v (r ^ j) = trc L i v r ^ j := by
  induction j with
  | zero =>
    filter_upwards [L.one] with i hi v
    rw [pow_zero, pow_zero, ← D.b_one, trace_basis_eq_sum, hi, Multiset.sum_singleton]
  | succ j ih =>
    filter_upwards [ih, eventually_trace_mul L (r ^ j) r] with i h1 h2 v
    rw [pow_succ, h2, h1, pow_succ]

theorem eventually_trc_basis_mul_basis_du (o o' : D.O) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, trc L i v (D.b o * D.b (D.du o')) = (L.z o i v).sum * conj (L.z o' i v).sum := by
  filter_upwards [eventually_trc_basis_mul_basis L o (D.du o'), L.dual o'] with i h1 h2 v
  rw [h1, trace_basis_eq_sum, trace_basis_eq_sum, h2, map_multiset_sum]

theorem eventually_mean_trace_mul_conj (r : D.A) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ u ∈ (F i).C, (F i).M (fun v => trc L i v r * conj (u v).sum) =
    ∑ o ∈ (D.b.repr r).support, (D.b.repr r o : ℂ) * if L.z o i = u then 1 else 0 := by
  filter_upwards [((D.b.repr r).support.eventually_all).2 fun o _ => L.mem o] with i hi u hu
  have b : ∀ o ∈ (D.b.repr r).support, Bdd fun v => (L.z o i v).sum * conj (u v).sum := fun o ho =>
    bdd_mul_star (bdd_tr ((F i).unit _ (hi o ho).1)) (bdd_tr ((F i).unit _ hu))
  simp only [trace_eq_sum_repr, Finset.sum_mul, mul_assoc]
  rw [m_sum (F i).mean _ fun o ho => bdd_mul (bdd_const _) (b o ho)]
  exact Finset.sum_congr rfl fun o ho => by rw [m_mul (F i).mean _ (b o ho), (F i).orth _ (hi o ho).1 _ hu]

theorem mean_coef (r : D.A) (o : D.O) (h : ∀ y, D.b.repr r y ≠ 0 → L.deg y = L.deg o) :
    ∀ᶠ i in (𝒰 : Filter ℕ), (F i).M (fun v => trc L i v r * conj (L.z o i v).sum) = D.b.repr r o := by
  have e : ∀ y ∈ (D.b.repr r).support, ∀ᶠ i in (𝒰 : Filter ℕ), L.z y i = L.z o i → y = o := fun y hy =>
    Ultrafilter.eventually_imp.2 fun c => Eventually.of_forall fun _ => L.inj y o (h y (Finsupp.mem_support_iff.1 hy)) c
  filter_upwards [eventually_mean_trace_mul_conj L r, L.mem o, ((D.b.repr r).support.eventually_all).2 e] with i h1 h2 h3
  rw [h1 _ h2.1, Finset.sum_eq_single o]
  · simp
  · intro y hy ne
    rw [if_neg fun c => ne (h3 y hy c), mul_zero]
  · intro ho
    simp [Finsupp.notMem_support_iff.1 ho]

theorem eq_zero (r : D.A) (e : ℤ) (h : ∀ y, D.b.repr r y ≠ 0 → L.deg y = e) (z : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, trc L i v r = 0) : r = 0 := by
  refine D.b.repr.map_eq_zero_iff.1 (Finsupp.ext fun o => ?_)
  by_contra c
  obtain ⟨i, h1, h2⟩ := ((mean_coef L r o fun y hy => (h y hy).trans (h o c).symm).and z).exists
  simp only [h2, zero_mul] at h1
  rw [m_const (F i).mean] at h1
  exact c (by exact_mod_cast h1.symm)

theorem deg_one : L.deg D.one = 0 := by
  simpa using L.occ D.one 0 0 (by rw [pow_zero, pow_zero, mul_one, ← D.b_one, D.b.repr_self]; simp)

theorem deg_x : L.deg D.x = 1 := by
  simpa using L.occ D.x 1 0 (by rw [pow_zero, pow_one, mul_one, D.b.repr_self]; simp)

theorem deg_wt {Ψ : D.Map (Fin n → ℤ)} (hΨ : Ψ.Generic) (o : D.O) : ∀ κ ∈ Ψ.wt o, ∑ l, κ l = L.deg o := by
  have hx : ∀ κ ∈ Ψ.wt D.x, ∑ l, κ l = L.deg D.x := fun κ hκ => by
    rw [hΨ] at hκ
    obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hκ
    rw [deg_x]; simp
  refine GenericMap.ind D (fun o => ∀ κ ∈ Ψ.wt o, ∑ l, κ l = L.deg o) (fun κ hκ => ?_) hx (fun κ hκ => ?_) (fun a b y ha hb hy κ hκ => ?_) o
  · have h := (coeff_b_ne Ψ _ κ).2 hκ
    rw [D.b_one, map_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at h
    rw [(Finsupp.single_apply_ne_zero.1 h).1, deg_one]; simp
  · rw [Ψ.dual] at hκ
    obtain ⟨κ', h, rfl⟩ := Multiset.mem_map.1 hκ
    rw [L.deg_dual, ← hx κ' h]; simp
  · obtain ⟨p, hp, q, hq, rfl⟩ := wt_mul Ψ hy hκ
    rw [L.deg_mul a b y hy, ← ha p hp, ← hb q hq, ← Finset.sum_add_distrib]; rfl

include L in
theorem moment (j : ℕ) : ∀ᶠ i in (𝒰 : Filter ℕ), (F i).M (fun v => (((F i).c v).sum * conj ((F i).c v).sum) ^ j)
    = D.b.repr ((D.b D.x * D.b (D.du D.x)) ^ j) D.one := by
  filter_upwards [mean_coef L ((D.b D.x * D.b (D.du D.x)) ^ j) D.one fun y hy => by
      rw [mul_pow] at hy
      rw [L.occ y j j hy, deg_one, sub_self],
    eventually_trace_pow L (D.b D.x * D.b (D.du D.x)) j, eventually_trc_basis_mul_basis_du L D.x D.x, L.one, L.x] with i h1 h2 h3 h4 h5
  simpa only [h2, h3, h4, h5, Multiset.sum_singleton, map_one, mul_one] using h1

theorem twist (hn : 1 ≤ n) {Ψ : D.Map (Fin n → ℤ)} (hΨ : Ψ.Generic) (hw : ∀ u κ, Ψ.wt u = {κ} → ∀ i j, κ i = κ j) {o o' : D.O}
    (hd : L.deg o = L.deg o') (h : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ u ∈ (F i).C, (∀ v, (u v).card = 1) ∧ ∀ v, tens (L.z o i v) (u v) = L.z o' i v)
    (ne : ∀ i, Nonempty (F i).P) : Ψ.φ (D.b o) = Ψ.φ (D.b o') := by
  have e : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ y ∈ ((D.b.repr (D.b o' * D.b (D.du o))).support : Set D.O),
      (∀ v, (L.z y i v).card = 1) ∧ ∀ v, tens (L.z o i v) (L.z y i v) = L.z o' i v := by
    filter_upwards [h, eventually_mean_trace_mul_conj L (D.b o' * D.b (D.du o)), eventually_trc_basis_mul_basis_du L o' o, L.mem o'] with i ⟨u, u1, u2, u3⟩ h1 h2 h3
    have h4 := h1 u u1
    simp only [h2, mul_assoc, ← map_mul, ← tens_sum, u3] at h4
    rw [(F i).orth _ h3.1 _ h3.1, if_pos rfl] at h4
    obtain ⟨y, y1, y2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h4.symm.trans_ne one_ne_zero)
    have y3 : L.z y i = u := by
      by_contra c
      exact y2 (by rw [if_neg c, mul_zero])
    exact ⟨y, y1, by rw [y3]; exact u2, by rw [y3]; exact u3⟩
  obtain ⟨y, y1, y2⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 e
  have dy : L.deg y = 0 := by rw [L.deg_mul _ _ y (Finsupp.mem_support_iff.1 y1), L.deg_dual, hd, add_neg_cancel]
  obtain ⟨κ, hκ⟩ : ∃ κ, Ψ.wt y = {κ} := by
    obtain ⟨i, h1, h2⟩ := (y2.and (L.mem y)).exists
    obtain ⟨v⟩ := ne i
    have h3 := (Ψ.card y).trans (h2.2 v).symm
    rw [h1.1 v] at h3
    exact Multiset.card_eq_one.1 (by exact_mod_cast h3)
  have k0 : κ = 0 := funext fun l => by
    have h1 := deg_wt L hΨ y κ (hκ ▸ Multiset.mem_singleton_self κ)
    rw [dy, Finset.sum_congr rfl fun k _ => hw y κ hκ k l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by omega)
  have p1 : Ψ.φ (D.b y) = 1 := by
    rw [Ψ.φ_b, hκ, k0, Multiset.map_singleton, Multiset.sum_singleton, AddMonoidAlgebra.one_def]
  have z : D.b o * D.b y - D.b o' = 0 := by
    refine eq_zero L _ (L.deg o') (fun t ht => ?_) ?_
    · by_cases c : t = o'
      · rw [c]
      · rw [map_sub, Finsupp.sub_apply, D.b.repr_self, Finsupp.single_eq_of_ne c, sub_zero] at ht
        rw [L.deg_mul _ _ t ht, dy, add_zero, hd]
    · filter_upwards [y2, eventually_trc_basis_mul_basis L o y] with i h1 h2 v
      rw [map_sub, h2, trace_basis_eq_sum, trace_basis_eq_sum, trace_basis_eq_sum, ← tens_sum, h1.2, sub_self]
  rw [← sub_eq_zero.1 z, map_mul, p1, mul_one]

theorem tends {K m : ℕ} {s : ℕ → D.A} (hs : ∀ (Q : D.Point) (ζ : ℂ),
      (∀ α : Fin n → UnitAddCircle, Q.wt D.x = Finset.univ.val.map α → Van K (fun i => circlePoint₂ (α i)) ζ) →
      ∑ c ∈ Finset.range m, Q.tr (s c) * ζ ^ c = 0) {S : Finset D.O} (hS : ∀ c ∈ Finset.range m, (D.b.repr (s c)).support ⊆ S)
    (v : ∀ i, (F i).P) (χ : ℕ → ℂ) (hχ : ∀ i, ‖χ i‖ = 1)
    (hv : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ (d : ℕ) (α : Fin d → ℂ), Finset.univ.val.map α = (F i).c (v i) → Van K α (χ i)) (e : ℤ) :
    Tendsto (fun i => ∑ p ∈ Finset.range m ×ˢ S with L.deg p.2 = e, (D.b.repr (s p.1) p.2 : ℂ) * ((L.z p.2 i (v i)).sum * χ i ^ p.1))
      𝒰 (𝓝 0) := by
  obtain ⟨ζ, -, hζ⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' (𝒰.map χ)
    (Ultrafilter.mem_map.2 (univ_mem' fun i => mem_sphere_zero_iff_norm.2 (hχ i)))
  replace hζ : Tendsto χ 𝒰 (𝓝 ζ) := hζ
  have pt : ∀ u : UnitAddCircle, ∃ Q : D.Point, ∑ c ∈ Finset.range m, Q.tr (s c) * ζ ^ c = 0 ∧ ∀ o, ∃ t,
      Tendsto (fun i => (L.z o i (v i)).sum) 𝒰 (𝓝 t) ∧ Ch_cir_holds.hom (Q.φ (D.b o)) = t * circlePoint₂ (L.deg o • u) := fun u => by
    obtain ⟨Q, -, hQ⟩ := L.point v u
    refine ⟨Q, hs Q ζ fun a ha => ?_, fun o => ?_⟩
    · obtain ⟨d, α, β, h1, h2, h3⟩ := hQ D.x
      have v1 : Van K (fun l => circlePoint₂ (β l)) ζ := Van.lim (fun l => circlePoint_ne_zero₂ _) h2 hζ (by
        filter_upwards [h1, hv, L.x] with i i1 i2 i3
        exact i2 d _ (by rw [i1, i3]))
      refine Van.perm ?_ (v1.scale (circlePoint_ne_zero₂ (L.deg D.x • u)))
      have h4 := congrArg (Multiset.map circlePoint₂) (ha.symm.trans h3)
      simpa only [Multiset.map_map, Function.comp_def, Ch_cir_holds.add] using h4
    · obtain ⟨d, α, β, h1, h2, h3⟩ := hQ o
      refine ⟨∑ l, circlePoint₂ (β l), (tendsto_finset_sum _ fun l _ => h2 l).congr' (h1.mono fun i hi => congrArg Multiset.sum hi), ?_⟩
      rw [Ch_cir_holds.hom_b, h3, Multiset.map_map, Finset.sum_mul]
      simp only [Function.comp_def, Ch_cir_holds.add]
      rfl
  obtain ⟨Q₀, -, h0⟩ := pt 0
  choose t ht _ using h0
  have z := split (Finset.range m ×ˢ S) (fun p => L.deg p.2) (fun p => (D.b.repr (s p.1) p.2 : ℂ) * (t p.2 * ζ ^ p.1)) (fun u => by
    obtain ⟨Q, q1, q2⟩ := pt u
    rw [← q1, Finset.sum_product]
    refine Finset.sum_congr rfl fun c hc => ?_
    have e1 := lin_sum (Ch_cir_holds.hom.toRingHom.comp Q.φ).toAddMonoidHom (s c) (hS c hc)
    have e2 : ∀ r, (Ch_cir_holds.hom.toRingHom.comp Q.φ).toAddMonoidHom r = Ch_cir_holds.hom (Q.φ r) := fun _ => rfl
    simp only [e2] at e1
    rw [Based.Map.tr, ← Ch_cir_holds.hom_apply, e1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    obtain ⟨t', t1, t2⟩ := q2 o
    rw [t2, tendsto_nhds_unique t1 (ht o), zsmul_eq_mul]
    ring) e
  rw [← z]
  exact tendsto_finset_sum _ fun p _ => ((ht p.2).mul (hζ.pow _)).const_mul _

theorem small {P : ℕ → Type} (ne : ∀ i, Nonempty (P i)) (Ω : ∀ i, Set (P i)) (R : ∀ i, P i → ℂ)
    (h : ∀ v : ∀ i, P i, (∀ᶠ i in (𝒰 : Filter ℕ), v i ∈ Ω i) → Tendsto (fun i => R i (v i)) 𝒰 (𝓝 0)) :
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v ∈ Ω i, ‖R i v‖ < 1 / 2 := by
  refine (𝒰.em _).resolve_right fun c => ?_
  have ex : ∀ i, ∃ w : P i, (¬∀ v ∈ Ω i, ‖R i v‖ < 1 / 2) → w ∈ Ω i ∧ ¬‖R i w‖ < 1 / 2 := fun i => by
    by_cases k : ∀ v ∈ Ω i, ‖R i v‖ < 1 / 2
    · exact ⟨(ne i).some, fun k' => absurd k k'⟩
    · by_contra k'
      exact k fun v hv => by
        by_contra k2
        exact k' ⟨v, fun _ => ⟨hv, k2⟩⟩
  choose w hw using ex
  have t := (h w (c.mono fun i hi => (hw i hi).1)).norm
  rw [norm_zero] at t
  obtain ⟨i, i1, i2⟩ := (c.and (t.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  exact (hw i i1).2 i2

theorem mul_pow_mul_conj_mul_pow_of_norm_eq_one {χ : ℂ} (h : ‖χ‖ = 1) (a b : ℂ) (c c' : ℕ) : a * χ ^ c * conj (b * χ ^ c') = a * χ ^ ((c : ℤ) - c') * conj b := by
  have nz : χ ≠ 0 := fun e => by simp [e] at h
  rw [map_mul, map_pow, ← Complex.inv_eq_conj h, zpow_sub₀ nz, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  ring

end GoodPlace
open GoodPlace

theorem s_good : St_good := by
  intro lat wid mom lim gen n hn N h'
  by_contra con
  have ex : ∀ i : ℕ, ∃ (F : Fam n) (Ω : Set F.P) (ρ : F.P → Multiset ℂ), F.Inside N Ω ρ ∧ (∃ v, Gen i (F.c v)) ∧
      ∀ v ∈ Ω, ¬(Gen h' (F.c v) ∧ F.c v ⊆ ρ v) := fun i => by
    by_contra c
    refine con ⟨i, fun F Ω ρ I g => ?_⟩
    by_contra c2
    exact c ⟨F, Ω, ρ, I, g, fun v hv k => c2 ⟨v, hv, k⟩⟩
  choose F Ω ρ I hg bad using ex
  have n1 : 1 ≤ n := by omega
  have ne : ∀ i, Nonempty (F i).P := fun i => (hg i).nonempty
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop := ⟨_, Nat.hyperfilter_le_atTop⟩
  obtain ⟨D, 𝒬, pts, ⟨L⟩⟩ := lim n n1 F 𝒰
  obtain ⟨Ψ, Γ, H, g, W⟩ := lat n hn D 𝒬 pts (gen n F 𝒰 D 𝒬 L hU hg)
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, (ρ i v).card ≤ B := by
    obtain ⟨j, hj⟩ := mom n n1 D 𝒬 Ψ Γ H g W
    exact ⟨_, (moment L j).mono fun i hi => dim_le (j := j) hn (I i) (by rw [hi, Complex.intCast_re]; exact hj)⟩
  obtain ⟨m, s, s1, s2⟩ := exists_s W (h' + n * B)
  obtain ⟨S, hS⟩ : ∃ S : Finset D.O, ∀ c ∈ Finset.range m, (D.b.repr (s c)).support ⊆ S :=
    ⟨_, fun c hc => Finset.subset_biUnion_of_mem (fun c => (D.b.repr (s c)).support) hc⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ∀ i, (F i).P → ℂ, ∀ i v, χ i v = (ρ i v).prod ^ n / ((F i).c v).prod ^ (ρ i v).card := ⟨_, fun _ _ => rfl⟩
  have χ1 : ∀ i v, ‖χ i v‖ = 1 := fun i v => by
    rw [hχ, norm_div, norm_pow, norm_pow, norm_prod_one ((I i).unit.2 v), norm_prod_one (((F i).unit _ (F i).mem).2 v)]
    simp
  have part : ∀ e : ℤ, ∑ p ∈ Finset.range m ×ˢ S with L.deg p.2 = e, D.b.repr (s p.1) p.2 • Ψ.φ (D.b p.2) = 0 := fun e => by
    have sm := small (𝒰 := 𝒰) ne Ω (fun i v => ∑ p ∈ Finset.range m ×ˢ S with L.deg p.2 = e,
        (D.b.repr (s p.1) p.2 : ℂ) * ((L.z p.2 i v).sum * χ i v ^ p.1)) fun v hv =>
      tends L s2 hS v (fun i => χ i (v i)) (fun i => χ1 i _) (by
        filter_upwards [hv, hB] with i i1 i2 d α hα
        obtain ⟨k, k0, hk⟩ := (I i).unit.1
        rw [hχ]
        exact van_bad n1 (Nat.le_add_right _ _) (Nat.le_add_left _ _) ((F i).card _) (((F i).unit _ (F i).mem).2 _) ((I i).sub _ i1)
          (by rw [hk]; exact k0) (i2 _) (bad i _ i1) α hα) e
    have hT : ∀ p ∈ (Finset.range m ×ˢ S).filter fun p => L.deg p.2 = e, L.deg p.2 = e := fun p hp => (Finset.mem_filter.1 hp).2
    generalize ((Finset.range m ×ˢ S).filter fun p => L.deg p.2 = e) = T at sm hT ⊢
    have tw : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ p ∈ T, ∀ q ∈ T, (∃ u ∈ (F i).C, (∀ v, (u v).card = 1) ∧ ∀ v, tens (L.z p.2 i v) (u v) = L.z q.2 i v) →
        Ψ.φ (D.b p.2) = Ψ.φ (D.b q.2) :=
      T.eventually_all.2 fun p hp => T.eventually_all.2 fun q hq => Ultrafilter.eventually_imp.2 fun c => Eventually.of_forall fun _ =>
        twist L n1 W.generic (wid n D 𝒬 Ψ Γ H g W) ((hT p hp).trans (hT q hq).symm) c ne
    obtain ⟨i, i1, i2, i3⟩ := (sm.and (tw.and (T.eventually_all.2 fun p _ => L.mem p.2))).exists
    have hb : ∀ p ∈ T, Bdd fun v => (L.z p.2 i v).sum * χ i v ^ p.1 := fun p hp =>
      bdd_mul (bdd_tr ((F i).unit _ (i3 p hp).1)) (bdd_pow ⟨1, fun v => (χ1 i v).le⟩ _)
    refine gram (F i).mean T (fun p v => (L.z p.2 i v).sum * χ i v ^ p.1) _ _ hb (fun p hp => ?_) (fun p hp q hq => ?_) ?_
    · simp only [mul_pow_mul_conj_mul_pow_of_norm_eq_one (χ1 i _), sub_self, zpow_zero, mul_one]
      rw [(F i).orth _ (i3 p hp).1 _ (i3 p hp).1, if_pos rfl]
    · have c := (I i).char _ (i3 p hp).1 _ (i3 q hq).1 ((p.1 : ℤ) - q.1)
      simp only [← hχ] at c
      simp only [mul_pow_mul_conj_mul_pow_of_norm_eq_one (χ1 i _)]
      exact c.imp_right fun c => ⟨c.1, i2 p hp q hq c.2⟩
    · have bR := bdd_sum T fun p hp => bdd_mul (bdd_const (D.b.repr (s p.1) p.2 : ℂ)) (hb p hp)
      have l := m_mono (F i).mean (I i).full (bdd_mul_star bR bR) (bdd_const (((1 / 2) ^ 2 : ℝ) : ℂ)) fun v hv => by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
        exact pow_le_pow_left₀ (norm_nonneg _) (i1 v hv).le 2
      rw [m_const (F i).mean, Complex.ofReal_re] at l
      exact l.trans_lt (by norm_num)
  refine s1 ?_
  have e1 : ∀ c ∈ Finset.range m, Ψ.φ (s c) = ∑ o ∈ S, D.b.repr (s c) o • Ψ.φ (D.b o) := fun c hc =>
    lin_sum Ψ.φ.toAddMonoidHom (s c) (hS c hc)
  rw [Finset.sum_congr rfl e1, ← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × D.O => L.deg p.2)
    fun p hp => Finset.mem_image_of_mem (fun p : ℕ × D.O => L.deg p.2) hp]
  exact Finset.sum_eq_zero fun e _ => part e

end UnramifiedPlaces.PotentialAutomorphy
