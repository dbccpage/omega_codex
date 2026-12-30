import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Descent
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.UnramifiedOrbitMaps
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {t : BdRPlus p} {r r' : ℝ} {m : ℕ} {γ : Γ p}
open PhiModuleTheory.T.CyclotomicGenerator (IsTowerGenerator)
attribute [local irreducible] Bd

theorem norm_epsL_eq_one (g : Γ p) : ‖(epsL g).1‖ = 1 := (norm_algebraMap_padicInt₆ _).trans (PadicInt.norm_units _)

theorem norm_lε (h : IsTowerGenerator ⊤ m γ) : ‖lε γ‖ = ((p : ℝ) ^ m)⁻¹ := by
  have e : ‖(epsL γ).1 - 1‖ = ‖chi γ - 1‖ := by rw [← norm_algebraMap_padicInt₆, map_sub, map_one]; rfl
  refine (P.norm_padicLogarithm (e.trans_lt ?_)).trans (by simp [e, h.nrm])
  simpa only [← norm_algebraMap_padicInt₆ (p : ℤ_[p]), map_natCast] using h.lt

theorem ev_pow_fix (γ : Γ p) (x : Qp p) : ∀ᶠ q in atTop, (γ ^ q !) x = x := by
  obtain ⟨n, n0, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (PhiModuleTheory.T.CyclotomicFixedFieldTower.fidx _ (stab_open x)).1 γ
  filter_upwards [ev_dvd n0] with q ⟨k, e⟩
  rw [e, pow_mul]; exact pow_fix h k

def tensorSum₂ {Q : Type} [Fintype Q] (e : Q → Qp p) (k : Γ p) : (Q → BdRPlus p) →+ BdRPlus p :=
  .mk' (fun u => ∑ l, fD p (e l) * σDp k (u l)) fun _ _ => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem tensorSum_apply_eq_sum {Q : Type} [Fintype Q] (e : Q → Qp p) (k u) : tensorSum₂ e k u = ∑ l, fD p (e l) * σDp k (u l) := rfl

attribute [irreducible] tensorSum₂

set_option maxHeartbeats 800000 in
theorem core (T : IsFontaineElement t) (ξ : Qp p) (j c : ℕ) (r0 : 0 < r) (l : r < r') : ∀ᶠ n in atTop, ∀ θ, IsPure n θ →
    ∀ (ι : Type) [Fintype ι] (b : ι → BdRPlus p) (f : Γ p → ι → Qp p) (U : Γ p → BdRPlus p) (a : Qp p), (∀ i, BoundedWithLeadingTerm j c r (b i)) →
    (∀ g ∈ stab ξ, ∀ i, ‖f g i‖ ≤ 1) → (∀ᶠ γ : Γ p in 𝓝 1, ∀ g ∈ stab ξ, σDp γ (U g) = U (γ * g) ∧ ∀ i, γ (f g i) = f g i) →
    (∀ g ∈ stab ξ, ∀ k ∈ stab ξ, fD p (θ g / (epsL g).1 ^ j) * U (k * g) - U k + fD p (lε g * a / θ k * (epsL k).1 ^ j) * t ^ j = tensorSum₂ (f g) k b) →
    ‖a‖ ≤ r' * bound p n j := by
  obtain ⟨M, M1, lt⟩ := ((show Continuous fun M : ℝ => M * (M * (M * r)) by fun_prop).tendsto 1 |>.eventually_lt_const (u := r') (by simpa)).exists_gt
  have M0 := one_pos.trans M1
  have l1 : M * r < M * (M * r) := lt_mul_left (by positivity) M1
  have l2 := mul_le_mul_of_nonneg_left l1.le M0.le
  obtain ⟨d, hd⟩ := bd_field (j + 1) ξ M
  have bn {ι : Type} [Fintype ι] {κ : ι → Qp p} {b : ι → BdRPlus p} {c r} (g) (r0 : 0 < r) (hκ : ∀ i, κ i ∈ FixedSubfield (stab ξ) ∧ ‖κ i‖ ≤ M) (hb : ∀ i, BoundedWithLeadingTerm j c r (b i)) :
      BoundedWithLeadingTerm j (d + c) (M * r) (tensorSum₂ κ g b) := by
    rw [tensorSum_apply_eq_sum]
    refine ⟨sum_mem fun i _ => bd_mul (hd _ (hκ i).1 (hκ i).2) (bd_σ g (hb i).1), ?_⟩
    simp only [map_sum, map_mul, theta_fD_eq_toCp, thetaBdR_galois]
    exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => norm_mul_le_of_le ((P.norm_toCp_eq _).trans_le (hκ i).2) ((norm_σC ..).trans_le (hb i).2)
  obtain ⟨c', desc⟩ := descend T (inf_le_left (b := stab ξ)) j (d + c) (mul_pos M0 r0) l1
  obtain ⟨ξ', h⟩ := exists_stab ((near_fix ξ).and (small_coeff T ξ j (d + c + c') (by positivity) lt))
  obtain ⟨m, γ, gen⟩ := PhiModuleTheory.T.CyclotomicGenerator.exists_gen (stab_open ξ')
  obtain ⟨hγ, sm⟩ := h γ gen.mem
  replace hγ : γ ∈ stab ξ := hγ
  replace gen := gen.mono le_top
  filter_upwards [sm m gen] with n sm θ hθ ι _ b f U a hb hf near eq
  obtain ⟨ξ', near⟩ := exists_stab (near.and (hθ.fix.and (near_fix a)))
  obtain ⟨Q, _, _, s, e, B, fr⟩ := exists_frame (stab ξ) ξ' M1
  have rep {ι : Type} [Fintype ι] (a : ι → Qp p) (fx : ∀ i, a i ∈ FixedSubfield (stab ξ ⊓ stab ξ')) (le : ∀ i, ‖a i‖ ≤ 1) :
      ∃ κ : Q → ι → Qp p, (∀ l i, κ l i ∈ FixedSubfield (stab ξ) ∧ ‖κ l i‖ ≤ M) ∧ ∀ k ∈ stab ξ, ∀ g b, tensorSum₂ e k (fun l => tensorSum₂ (κ l) g b) = tensorSum₂ a (k * g) b := by
    choose κ h1 h2 using fun i => fr 1 (one_mem _) one_ne_zero _ (fx i) (by simpa using le i)
    refine ⟨fun l i => κ i l, fun l i => by simpa using h1 i l, fun k hk g b => ?_⟩
    simp only [tensorSum_apply_eq_sum, h2, map_sum, RingHom.map_mul, galois_algClosureToBdRPlus, (h1 _ _).1 k hk, Finset.mul_sum, Finset.sum_mul, mul_assoc, σDp_mul]
    exact Finset.sum_comm
  have act : IsAct (fD p) σDp := ⟨σDp_one, fun _ _ _ => (σDp_mul ..).symm, galois_algClosureToBdRPlus⟩
  have uniq {u w} (h : ∀ k ∈ stab ξ, tensorSum₂ e k u = tensorSum₂ e k w) : u = w := B.unique act (by simpa only [tensorSum_apply_eq_sum] using h)
  obtain ⟨u, hu⟩ := B.exists_sum act U fun g hg k hk => ((near g hg.2).1 k hk).1
  simp only [← tensorSum_apply_eq_sum] at hu
  have D (g) (hg : g ∈ stab ξ) : ∃ D : Q → BdRPlus p, (∀ l, BoundedWithLeadingTerm j (d + c) (M * r) (D l)) ∧ ∀ k ∈ stab ξ,
      tensorSum₂ e k D = fD p (θ g / (epsL g).1 ^ j) * tensorSum₂ e (k * g) u - tensorSum₂ e k u + fD p (lε g * a / θ k * (epsL k).1 ^ j) * t ^ j := by
    obtain ⟨κ, h1, h2⟩ := rep (f g) (fun i γ m => ((near γ m.2).1 g hg).2 i) (hf g hg)
    exact ⟨_, fun l => bn 1 r0 (h1 l) hb, fun k hk => by rw [h2 k hk, mul_one, ← hu k hk, ← hu _ (mul_mem hk hg), eq g hg k hk]⟩
  have θ1 {g} (h : chi g = 1) : θ g = 1 := hθ.ker g (PhiModuleTheory.T.CyclotomicGenerator.mem_cyclotomicLevelSubgroup.2 (by simp [h]))
  have ω : θ γ ^ p ^ (n - m) = 1 := by rw [← map_pow]; exact hθ.ker _ (PhiModuleTheory.T.CyclotomicGenerator.cyclotomicLevelSubgroup_anti (by omega) (gen.pow_mem (n - m)).2)
  choose w A hw hA using fun l => desc (u l) fun g hg => by
    obtain ⟨D, h1, h2⟩ := D g hg.2
    have e1 : (epsL g).1 = 1 := by rw [cyclotomicCharacter_val_eq_algebraMap, show chi g = 1 from hg.1, map_one]
    have e0 : lε g = 0 := (P.padicLogarithm_eq_zero_iff (norm_epsL_eq_one g)).2 (e1 ▸ .one)
    rw [uniq (u := D) (w := (fun l => σDp g (u l)) - u) fun k hk => by
      rw [h2 k hk, map_sub, e0, e1, θ1 hg.1]; simp [tensorSum_apply_eq_sum, σDp_mul]] at h1
    exact h1 l
  obtain ⟨α, hα, eα⟩ := B.exists_fixed (inf_le_right (a := kerEps p)) (fun k => lε γ * a / θ k)
    (fun g hg k _ => by simp [(near g hg.2).2]) fun k _ g hg => by simp [θ1 hg.1]
  obtain ⟨κ, hκ, eκ⟩ := rep (fun l => θ γ / (epsL γ).1 ^ j * e l) (fun l g hg => by simp [(near g hg.2).2, B.fix l g hg])
    fun l => by simpa [root_norm ω, norm_epsL_eq_one] using B.le l
  have cob (u) (k) (hk : k ∈ stab ξ) : tensorSum₂ e k ((fun l => tensorSum₂ (κ l) γ u) - u + fun l => fD p (α l) * t ^ j) =
      fD p (θ γ / (epsL γ).1 ^ j) * tensorSum₂ e (k * γ) u - tensorSum₂ e k u + fD p (lε γ * a / θ k * (epsL k).1 ^ j) * t ^ j := by
    rw [map_add, map_sub, eκ k hk, eα k hk]
    simp only [tensorSum_apply_eq_sum, RingHom.map_mul, RingHom.map_pow, map_sum, galois_algClosureToBdRPlus, T.σ, mul_pow, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  obtain ⟨D, hD, eD⟩ := D γ hγ
  have eD := uniq fun k hk => (eD k hk).trans (cob u k hk).symm
  specialize cob (u - w)
  generalize hy : ((fun l => tensorSum₂ (κ l) γ (u - w)) - (u - w) + fun l => fD p (α l) * t ^ j) = y at cob
  have bd (l) : BoundedWithLeadingTerm j (d + c + c') (M * (M * (M * r))) (y l) := by
    have h := bn γ (by positivity) (hκ l) hw
    rw [show y l = D l + w l + -tensorSum₂ (κ l) γ w by simp only [← hy, eD, Pi.add_apply, Pi.sub_apply, map_sub]; ring]
    refine ⟨add_mem (add_mem (bd_mono (hD l).1) (bd_mono (hw l).1)) (neg_mem (bd_mono h.1)), ?_⟩
    rw [map_add, map_add, map_neg]
    exact (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans ((max_le ((hD l).2.trans l1.le) (hw l).2).trans l2)) ((norm_neg _).trans_le h.2))
  have co (l) : ∃ Y, HasTruncatedCoefficient t (FixedSubfield (kerEps p ⊓ stab ξ)) j (y l) Y := by
    simp only [← hy, Pi.add_apply, tensorSum_apply_eq_sum, Pi.sub_apply]
    refine ⟨_, ((HasTruncatedCoefficient.sum _ fun i => ((hA i).gal T γ (F' := FixedSubfield (kerEps p ⊓ stab ξ)) (fun x hx g hg => ?_) fun g _ => gal_ε g γ).smul (F := FixedSubfield (kerEps p ⊓ stab ξ)) fun g m => (hκ l i).1 g m.2).sub (hA l)).add (co_pow.smul (hα l))⟩
    exact γ.symm_apply_eq.1 (hx (γ⁻¹ * g * γ) (Subgroup.mem_inf.2 ⟨(MonoidHom.normal_ker _).conj_mem' g hg.1 γ, mul_mem (mul_mem (inv_mem hγ) hg.2) hγ⟩))
  choose Y hY using co
  have cf {F} {u : Q → BdRPlus p} {A : Q → Qp p} (h : ∀ l, HasTruncatedCoefficient t F j (u l) (A l)) (k) : HasTruncatedCoefficient t ⊤ j (tensorSum₂ e k u) ((epsL k).1 ^ j * ∑ l, e l * k (A l)) := by
    simp only [tensorSum_apply_eq_sum, Finset.mul_sum, mul_left_comm _ (e _)]
    exact HasTruncatedCoefficient.sum _ fun l => ((h l).gal T k (F' := ⊤) (fun _ _ => trivial) trivial).smul (Subfield.mem_top _)
  have key (k) (hk : k ∈ stab ξ) : θ k * ∑ l, e l * k (Y l) = θ (k * γ) * ∑ l, e l * (k * γ) (A l) - θ k * ∑ l, e l * k (A l) + lε γ * a := by
    have h := cf hY k
    rw [cob k hk] at h
    have := h.unique T ((((cf (u := u - w) hA (k * γ)).smul (Subfield.mem_top _)).sub (cf (u := u - w) hA k)).add (co_pow.smul (Subfield.mem_top _)))
    apply mul_left_cancel₀ (pow_ne_zero j (epsL k).ne_zero)
    rw [mul_left_comm, this, cyclotomicCharacter_map_mul, Units.val_mul, mul_pow, map_mul]
    have := (epsL γ).ne_zero; have := ((Group.isUnit k).map θ).ne_zero
    field_simp
  obtain ⟨q, dv, hq⟩ := ((ev_dvd (NeZero.pos (p ^ (n - m)))).and (eventually_all.2 fun l => (ev_pow_fix γ (A l)).and (sm _ ω _ ⟨_, bd l, hY l⟩))).exists
  have mean := Finset.sum_congr (s₁ := .range q !) rfl fun i _ => key _ (pow_mem hγ i)
  simp only [← pow_succ, Finset.sum_add_distrib, Finset.sum_range_sub fun i => θ (γ ^ i) * ∑ l, e l * (γ ^ i) (A l), (hq _).1] at mean
  simp only [map_pow, root_dvd ω dv, pow_zero, map_one, AlgEquiv.one_apply, sub_self, zero_add, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at mean
  rw [Finset.sum_comm] at mean
  simp only [mul_left_comm _ (e _), ← Finset.mul_sum] at mean
  have pos := div_pos (fac_pos (p := p) q) (p_pos (p := p) m)
  have := (congrArg norm mean).ge.trans (norm_sum_le_of_forall_le_of_nonneg (mul_pos (mul_pos (r0.trans l) (bound_pos (p := p) n j)) pos).le
    fun l _ => (norm_mul_le_of_le (B.le l) (hq l).2).trans_eq (one_mul _))
  rw [norm_mul, norm_mul, norm_lε gen] at this
  exact le_of_mul_le_mul_right (by linear_combination this) pos

end ArtinSoluble.C.Deep
