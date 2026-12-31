import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
open scoped TensorProduct Matrix Classical
open Finset PadicHodge
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.S
variable {p : ℕ} [Fact p.Prime]

theorem mr {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ_[p] V] (y : ι → V) (H : Subgroup (Γ p))
    (S : Γ p → V →+ V) (hS : ∀ g ∈ H, ∀ c v, S g (c • v) = σC g c • S g v) (lam : Γ p → ι → ℂ_[p])
    (h0 : ∀ g a, lam g a ≠ 0) (hy : ∀ g ∈ H, ∀ a, S g (y a) = lam g a • y a) (Q : Submodule ℂ_[p] (ι → ℂ_[p]))
    (hQ : ∀ c a₀, c a₀ = 1 → ∑ a, c a • y a = 0 → (∀ g ∈ H, ∀ a, σC g (c a) * lam g a = c a * lam g a₀) → c ∈ Q)
    (c : ι → ℂ_[p]) (hc : ∑ a, c a • y a = 0) : c ∈ Q := by
  induction hn : (univ.filter fun a => c a ≠ 0).card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hz : c = 0
    · exact hz ▸ Q.zero_mem
    obtain ⟨a₀, ha⟩ := Function.ne_iff.1 hz
    replace ha : c a₀ ≠ 0 := ha
    have lt : ∀ (d : ι → ℂ_[p]) a, c a ≠ 0 → d a = 0 → (∀ b, c b = 0 → d b = 0) → ∑ a, d a • y a = 0 → d ∈ Q :=
      fun d a h1 h2 h3 h4 => ih _ (hn ▸ card_lt_card ⟨fun b hb => by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact mt (h3 b) hb,
        fun h => by simpa [h2] using h (x := a) (by simpa using h1)⟩) d h4 rfl
    have hc' : ∑ a, ((c a₀)⁻¹ • c) a • y a = 0 := by
      simp only [Pi.smul_apply, smul_assoc, ← smul_sum, hc, smul_zero]
    rw [← Q.smul_mem_iff (inv_ne_zero ha)]
    set e := (c a₀)⁻¹ • c with he
    have e1 : e a₀ = 1 := inv_mul_cancel₀ ha
    have ez : ∀ b, c b = 0 → e b = 0 := fun b h => by simp [he, h]
    by_cases h : ∀ g ∈ H, ∀ a, σC g (e a) * lam g a = e a * lam g a₀
    · exact hQ e a₀ e1 hc' h
    push Not at h
    obtain ⟨g, hg, a₁, h1⟩ := h
    let d : ι → ℂ_[p] := fun a => σC g (e a) * lam g a - e a * lam g a₀
    have hd : ∑ a, d a • y a = 0 := by
      have := congrArg (S g) hc'
      simp only [map_sum, hS g hg, hy g hg, map_zero, smul_smul] at this
      simp only [d, sub_smul, sum_sub_distrib, this, mul_comm (e _), mul_smul (lam g a₀), ← smul_sum, hc',
        smul_zero, sub_zero]
    have dz : ∀ b, c b = 0 → d b = 0 := fun b h => by simp [d, ez b h]
    have d1 : d a₁ ≠ 0 := sub_ne_zero.2 h1
    have q1 := lt d a₀ ha (by simp [d, e1]) dz hd
    have q2 := lt (e - (e a₁ / d a₁) • d) a₁ (mt (dz _) d1) (by simp [d1]) (fun b h => by simp [ez b h, dz b h]) (by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, sum_sub_distrib, smul_assoc, ← smul_sum, hc', hd, smul_zero,
        sub_zero])
    simpa using Q.add_mem q2 (Q.smul_mem (e a₁ / d a₁) q1)

abbrev io : Qp p →+* ℂ_[p] := algebraMap _ _
theorem galois_action_embedding_comm (g : Γ p) (a : Qp p) : σC g (io a) = io (g a) := σC_coe g a
def nu (γ : Γ p) : Qp p ⊗[ℚ_[p]] ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom _ _ _).comp γ.toAlgHom) (AlgHom.id _ _) fun _ _ => mul_comm _ _
theorem nu_tmul (γ : Γ p) (a c) : nu γ (a ⊗ₜ c) = io (γ a) * c := rfl
theorem nu_smul (γ : Γ p) (a : Qp p) (x) : nu γ (a • x) = io (γ a) * nu γ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => rw [TensorProduct.smul_tmul', nu_tmul, nu_tmul, smul_eq_mul, map_mul, map_mul, mul_assoc]
  | add x y h h' => rw [smul_add, map_add, map_add, h, h', mul_add]
theorem nu_σ (g γ : Γ p) (x) : nu (g * γ) (algClosureTensorMap (σCa g) x) = σC g (nu γ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, nu_tmul, map_mul, galois_action_embedding_comm]; rfl
  | add x y a b => simp only [map_add, a, b]
theorem open_stab (a : Qp p) : IsOpen (MulAction.stabilizer (Γ p) a : Set (Γ p)) :=
  stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) a
theorem nu_loc (δ : Γ p) (x : Qp p ⊗[ℚ_[p]] ℂ_[p]) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, nu (g * δ) x = nu δ x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊤, isOpen_univ, by simp⟩
  | tmul a c => exact ⟨_, open_stab (δ a), fun g hg => by rw [nu_tmul, nu_tmul, show (g * δ) a = δ a from hg]⟩
  | add x y a b =>
    obtain ⟨U, a1, a2⟩ := a
    obtain ⟨U', b1, b2⟩ := b
    exact ⟨U ⊓ U', a1.inter b1, fun g hg => by rw [map_add, map_add, a2 g hg.1, b2 g hg.2]⟩
variable (hT : T.Tate p)
include hT
theorem nu_inj {x : Qp p ⊗[ℚ_[p]] ℂ_[p]} (h : ∀ γ, nu γ x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis ℚ_[p] (Qp p)
  obtain ⟨f, rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft b).symm.surjective x
  have := mr (ι := f.support) (V := Γ p → ℂ_[p]) (fun k γ => io (γ (b k))) ⊤
    (fun g => AddMonoidHom.mk' (fun F γ => σC g (F (g⁻¹ * γ))) fun _ _ => by ext; simp)
    (fun g _ c v => by ext; simp) (fun _ _ => 1) (by simp) (fun g _ a => by ext; simp [galois_action_embedding_comm]) ⊥
    (fun c a₀ h1 h2 h3 => by
      choose e e1 e2 using fun a => (hT ⊤ isOpen_univ (c a)).1 fun g hg => by simpa using h3 g hg a
      choose z hz using fun a => IntermediateField.mem_bot.1
        ((InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[p]) (e a)).2 fun g => e1 a g trivial)
      have h4 : ∑ a, z a • b a = 0 := (io (p := p)).injective (by
        rw [map_zero, ← show _ = (0 : ℂ_[p]) from congrFun h2 1, map_sum, Finset.sum_apply]
        exact sum_congr rfl fun a _ => by rw [Algebra.smul_def, map_mul, hz, e2]; rfl)
      have := Fintype.linearIndependent_iff.1 (b.linearIndependent.comp _ Subtype.val_injective) z h4 a₀
      rw [e2, ← hz, this] at h1
      simp at h1) (fun k => f k) (by
    funext γ
    have := h γ
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum, ← sum_coe_sort] at this
    simpa [Finset.sum_apply, nu_tmul, mul_comm] using this)
  rw [show f = 0 from Finsupp.ext fun k => by_contra fun hk =>
    hk (congrFun this ⟨k, Finsupp.mem_support_iff.2 hk⟩), map_zero]
omit hT in
theorem nu_act {n} {H : Subgroup (Γ p)} {ρ : LRep p n} {δ i} {x} (hx : x ∈ HodgeTateSpace H ρ δ i) {g} (hg : g ∈ H) (γ l) :
    nu γ (x l) = io (γ ((epsL g ^ i : (Qp p)ˣ) : Qp p)) *
      ∑ m, io (γ ((ρ g).val l m)) * σC g (nu (g⁻¹ * γ) (x m)) := by
  conv_lhs => rw [← hx.1 g hg]
  rw [Pi.smul_apply, nu_smul, Matrix.mulVec, dotProduct, map_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [Matrix.map_apply, ← Algebra.smul_def, nu_smul, ← nu_σ, mul_inv_cancel_left]
omit hT in
theorem nu_off {n} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p n} {δ i} {x}
    (hx : x ∈ HodgeTateSpace H ρ δ i) {γ} (hγ : γ * δ ∉ H) (l) : nu γ (x l) = 0 := by
    have := InfiniteGalois.fixingSubgroup_fixedField (k := ℚ_[p]) ⟨H, H.isClosed_of_isOpen ho⟩
    obtain ⟨a, h1, h2⟩ : ∃ a, (∀ g ∈ H, g a = a) ∧ (γ * δ) a ≠ a := by
      by_contra hc
      push Not at hc
      exact hγ (this.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha =>
        hc a fun g hg => ha ⟨g, hg⟩))
    have e := congrArg (nu γ) (hx.2 a h1 l)
    rw [nu_smul, map_mul, nu_tmul, map_one, map_one, one_mul] at e
    exact (mul_eq_mul_right_iff.1 e).resolve_left fun h => h2 ((io (p := p)).injective h)
theorem mu_inj {n} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p n} {δ i} {x}
    (hx : x ∈ HodgeTateSpace H ρ δ i) (h : ∀ l, nu δ⁻¹ (x l) = 0) : x = 0 := funext fun l => nu_inj hT fun γ => by
  by_cases hγ : γ * δ ∈ H
  · simp [nu_act hx hγ γ l, h]
  · exact nu_off ho hx hγ l
omit hT in
theorem fix_eps (δ g : Γ p) (i : ℤ) : δ ((epsL g ^ i : (Qp p)ˣ) : Qp p) = (epsL g ^ i : (Qp p)ˣ) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
  congr 1
  exact δ.commutes (((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
omit hT in
theorem nu_eig {n} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p n} {δ} {J : Type} [Finite J]
    (a : J → ℤ) (x : J → Fin n → Qp p ⊗[ℚ_[p]] ℂ_[p]) (hx : ∀ j, x j ∈ HodgeTateSpace H ρ δ (a j)) :
    ∃ H' : Subgroup (Γ p), IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ ∀ g ∈ H', ∀ j, io ((epsL g ^ a j : (Qp p)ˣ) : Qp p) •
      ((ρ g).val.map (fun z => io (δ⁻¹ z)) *ᵥ fun l => σC g (nu δ⁻¹ (x j l))) = fun l => nu δ⁻¹ (x j l) := by
  choose U u1 u2 using fun z : J × Fin n => nu_loc δ⁻¹ (x z.1 z.2)
  refine ⟨H ⊓ ⨅ z, U z, ?_, inf_le_left, fun g hg j => funext fun l => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact ho.inter (isOpen_iInter_of_finite u1)
  · refine Eq.trans ?_ (nu_act (hx j) hg.1 δ⁻¹ l).symm
    simp only [fun m => u2 (j, m) g⁻¹ (inv_mem (Subgroup.mem_iInf.1 hg.2 _)), fix_eps]
    rfl
theorem pure {J : Type} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (a : J → ℤ) (c : J → ℂ_[p]) (i : ℤ)
    (h : ∀ g ∈ H, ∀ j, σC g (c j) * (io ((epsL g ^ a j : (Qp p)ˣ) : Qp p))⁻¹ =
      c j * (io ((epsL g ^ i : (Qp p)ˣ) : Qp p))⁻¹) : ∃ e : J → Qp p, ∀ j, c j = io (e j) ∧ (a j ≠ i → e j = 0) := by
  have e0 : ∀ (g : Γ p) (i : ℤ), io ((epsL g ^ i : (Qp p)ˣ) : Qp p) ≠ 0 := fun g i =>
    (map_ne_zero _).2 (Units.ne_zero _)
  refine (Classical.skolem (p := fun j e => c j = io e ∧ (a j ≠ i → e = 0))).1 fun j => ?_
  by_cases hj : a j = i
  · obtain ⟨e, -, e2⟩ := (hT H ho (c j)).1 fun g hg => mul_right_cancel₀ (inv_ne_zero (e0 _ _)) (hj ▸ h g hg j)
    exact ⟨e, e2, fun h => (h hj).elim⟩
  · refine ⟨0, (hT H ho _).2 (a j - i) (sub_ne_zero.2 hj) (fun g hg => ?_) |>.trans (map_zero _).symm, fun _ => rfl⟩
    have := h g hg j
    rw [mul_inv_eq_iff_eq_mul₀ (e0 _ _)] at this
    rw [this, zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val]
    change _ = io (_ * _) * _
    rw [map_mul, map_inv₀]; ring
theorem ht_core {n} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p n} {δ} {M : Multiset ℤ}
    (h : HasHT H ρ δ M) (hM : M.card = n) : ∃ (a : Fin n → ℤ) (x : Fin n → Fin n → Qp p ⊗[ℚ_[p]] ℂ_[p]),
    univ.val.map a = M ∧ (∀ j, x j ∈ HodgeTateSpace H ρ δ (a j)) ∧ LinearIndependent ℂ_[p] fun j l => nu δ⁻¹ (x j l) := by
  have fr : ∀ i : M.toFinset, Module.Free (Qp p) (HodgeTateSpace H ρ δ i) := fun i => Module.Free.of_divisionRing _ _
  have fd : ∀ i : M.toFinset, Module.Finite (Qp p) (HodgeTateSpace H ρ δ i) := fun i => Module.finite_of_finrank_pos (by
    rw [← h]; exact Multiset.count_pos.2 (Multiset.mem_toFinset.1 i.2))
  let b := fun i : M.toFinset => Module.finBasisOfFinrankEq (Qp p) (HodgeTateSpace H ρ δ i) (h i).symm
  let J := Σ i : M.toFinset, Fin (M.count i.1)
  have hJ : Fintype.card J = n := by
    rw [Fintype.card_sigma, ← hM]
    simp only [Fintype.card_fin]
    rw [sum_coe_sort M.toFinset (fun i => M.count i), Multiset.toFinset_sum_count_eq]
  let y : J → Fin n → ℂ_[p] := fun j l => nu δ⁻¹ ((b j.1 j.2).1 l)
  obtain ⟨H', o', -, ey⟩ := nu_eig ho (fun j : J => j.1.1) (fun j => (b j.1 j.2).1) fun j => (b j.1 j.2).2
  have e0 : ∀ (g : Γ p) (i : ℤ), io ((epsL g ^ i : (Qp p)ˣ) : Qp p) ≠ 0 := fun g i =>
    (map_ne_zero _).2 (Units.ne_zero _)
  have li : LinearIndependent ℂ_[p] y := Fintype.linearIndependent_iff.2 fun c hc => congrFun (mr y H'
    (fun g => AddMonoidHom.mk' (fun v => (ρ g).val.map (fun z => io (δ⁻¹ z)) *ᵥ fun l => σC g (v l)) fun v w => by
      rw [← Matrix.mulVec_add]; congr 1; ext; simp)
    (fun g _ c v => by
      simp only [AddMonoidHom.mk'_apply, ← Matrix.mulVec_smul]; congr 1; ext; simp)
    (fun g j => (io ((epsL g ^ j.1.1 : (Qp p)ˣ) : Qp p))⁻¹) (fun g j => inv_ne_zero (e0 _ _))
    (fun g hg j => (eq_inv_smul_iff₀ (e0 _ _)).2 (ey g hg j)) ⊥ (fun c ⟨i₀, k₀⟩ h1 h2 h3 => by
      obtain ⟨e, he⟩ := pure hT o' (fun j : J => j.1.1) c i₀ h3
      have := mu_inj hT ho (∑ k, δ (e ⟨i₀, k⟩) • b i₀ k).2 fun l => by
        have := congrFun h2 l
        rw [Fintype.sum_sigma, sum_eq_single i₀ (fun i _ hi => sum_eq_zero fun k _ => by
          rw [(he _).1, (he ⟨i, k⟩).2 fun e => hi (Subtype.ext e), map_zero, zero_smul]) (by simp)] at this
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, map_sum, nu_smul,
          AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
        simp only [Finset.sum_apply, Pi.smul_apply, fun j => (he j).1] at this
        exact this
      have := Fintype.linearIndependent_iff.1 (b i₀).linearIndependent _ (Subtype.ext this) k₀
      rw [(he _).1, (map_eq_zero _).1 this] at h1
      simp at h1) c hc)
  let e := (Fintype.equivFinOfCardEq hJ).symm
  refine ⟨fun j => (e j).1, fun j => (b (e j).1 (e j).2).1, ?_, fun j => (b (e j).1 (e j).2).2, li.comp e e.injective⟩
  rw [show (fun j => ((e j).1 : ℤ)) = (fun j : J => (j.1 : ℤ)) ∘ e from rfl, ← Multiset.map_map,
    Multiset.map_univ_val_equiv]
  ext i
  rw [Multiset.count_map, ← filter_val, card_val, card_filter, Fintype.sum_sigma]
  by_cases hi : i ∈ M.toFinset
  · rw [sum_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [show i ≠ j from fun e => hj (Subtype.ext e.symm)]) (by simp)]
    simp
  · rw [sum_eq_zero fun j _ => by simp [show i ≠ j from fun e => hi (e ▸ j.2)],
      Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hi)]
theorem ht_basis {n} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p n} {M : Multiset ℤ}
    (h : HasHT H ρ 1 M) (hM : M.card = n) : ∃ (a : Fin n → ℤ) (A : GL (Fin n) ℂ_[p]) (H' : Subgroup (Γ p)),
    IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ univ.val.map a = M ∧ ∀ g ∈ H', (ρ g).val.map io * A.val.map (σC g) *
      Matrix.diagonal (fun i => io ((epsL g ^ a i : (Qp p)ˣ) : Qp p)) = A.val := by
  obtain ⟨a, x, h1, h2, li⟩ := ht_core hT ho h hM
  obtain ⟨H', o', le, ey⟩ := nu_eig ho a x h2
  obtain ⟨A, hA⟩ : IsUnit (Matrix.of fun l j => nu 1⁻¹ (x j l)) := Matrix.linearIndependent_cols_iff_isUnit.1 li
  refine ⟨a, A, H', o', le, h1, fun g hg => ?_⟩
  ext l j
  rw [Matrix.mul_diagonal, hA, mul_comm]
  exact congrFun (ey g hg j) l
end WeilDeligneTheory.S
