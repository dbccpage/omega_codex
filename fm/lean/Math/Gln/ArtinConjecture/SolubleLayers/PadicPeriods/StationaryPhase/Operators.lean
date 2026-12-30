import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.ShnirelmanIntegral
import Gln.ForMathlib.Compatibility.ShortNames

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  {F : (d → L.X) → R} {ρ ρ' : d → T} {g g' : Matrix d d (WittVector p κ)} {b b' : d → WittVector p κ}
  {m m' : (d → L.X) → T} {t : Idx p d → R}

theorem aff_one (x : d → L.X) : L.aff 1 b x = x + L.cen b := by
  ext i; simp [aff, cen, Matrix.one_apply]

@[simp] theorem aff_id (x : d → L.X) : L.aff 1 0 x = x := by ext i; simp [aff_one, cen]

theorem aff_aff (x : d → L.X) : L.aff g b (L.aff g' b' x) = L.aff (g * g') (g *ᵥ b' + b) x := by
  ext i
  simp only [aff, smul_add, Finset.smul_sum, Finset.sum_add_distrib, Matrix.mul_apply, Finset.sum_smul, mul_smul,
    Pi.add_apply, add_smul, Matrix.mulVec, dotProduct, add_assoc]
  rw [Finset.sum_comm]

theorem Adm.rad (h : L.Adm ρ g b) : Rad ρ := ⟨fun i => norm_pos_iff.1 ((norm_nonneg _).trans_lt (h.cen i)), h.lt⟩

theorem Adm.one (h1 : ∀ i, ‖ρ i‖ < 1) (h2 : ∀ i, ‖b i • L.ξ‖ < ‖ρ i‖) (h3 : ∀ i j, ‖ρ j‖ ^ p ^ f < ‖ρ i‖) : L.Adm ρ 1 b :=
  ⟨h1, h2, by simp, fun i j h => .inr ⟨by simp [h.symm], h3 i j⟩⟩

theorem Adm.near (h : L.Adm ρ g b) : L.Near (L.torus ρ) g b := fun i => by
  have h0 := norm_pos_iff.2 (h.rad.1 i)
  have ev {a : ℝ} (h : a < ‖ρ i‖) : ∀ᶠ r in 𝓝[<] ‖ρ i‖, a ≤ r := (le_mem_nhds h).filter_mono nhdsWithin_le_nhds
  have e1 : ∀ᶠ r in 𝓝[<] ‖ρ i‖, ∀ j ∈ Finset.univ.erase i, ∀ x ∈ L.torus ρ, ‖g i j • x j‖ ≤ r := by
    refine (eventually_all_finset _).2 fun j hj => ?_
    rcases h.off i j (by simpa using hj) with k | ⟨e, k⟩ <;> refine (ev k).mono fun r hr x hx => le_trans ?_ hr
    · exact hx j ▸ L.norm_smul _ _
    · simpa [hx j] using L.norm_dvd (k := 1) (by simpa using e) (x j)
  have e2 := ev (pow_lt_self_of_lt_one₀ h0 (h.lt i) (Nat.one_lt_pow (n := f) (by have := L.two_le; omega) hp.1.one_lt))
  obtain ⟨r, a1, a2, a3, a4⟩ := (e1.and (e2.and ((ev (h.cen i)).and self_mem_nhdsWithin))).exists
  refine ⟨h.diag i, r / ‖ρ i‖, (div_lt_one h0).2 a4, fun x hx => ?_⟩
  rw [hx i, div_mul_cancel₀ _ h0.ne']
  refine norm_sub_le_trans_ultrametric₂ ?_ ((L.c_smul _ _).trans (hx i ▸ a2))
  rw [L.norm_sub, aff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc, add_sub_cancel_left]
  exact norm_add_le_of_le_ultrametric₄ (norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans a3) fun j hj => a1 j hj x hx) a3

theorem Adm.mapsTo (h : L.Adm ρ g b) : Set.MapsTo (L.aff g b) (L.torus ρ) (L.torus ρ) :=
  fun _ hx i => (h.near.norm h.rad.dom hx i).trans (hx i)

variable (L) in
def IsMul (m : (d → L.X) → T) : Prop := (∀ U, L.Dom U → L.IsLaurentAnalyticOn (.id p T) ∅ U m) ∧ ∀ x, ‖m x‖ ≤ 1

theorem IsMul.one : L.IsMul (1 : (d → L.X) → T) := ⟨fun _ _ => .const 1, by simp⟩
theorem IsMul.E (a : d → WittVector p κ) (z : L.X) : L.IsMul fun x => L.E (∑ j, a j • x j + z) :=
  ⟨fun _ h => (Hol.lin h a z).E h, by simp⟩

theorem weight_anti (h0 : ∀ i, ρ i ≠ 0) (h : ∀ i, ‖ρ i‖ ≤ ‖ρ' i‖) (β : Idx p d) :
    ‖τ.tm (mon ρ' (-β.1))‖ ≤ ‖τ.tm (mon ρ (-β.1))‖ := by
  refine τ.le ?_
  rw [norm_mon, norm_mon]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
    Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 (h0 i)) (h i) (by simpa using show (0 : ℚ) ≤ β.1 i from (β.2 i).le)

theorem _root_.ArtinSoluble.P.Phase.Teich.Conv.mono {V : Type} [SeminormedAddCommGroup V] {t : Idx p d → V} (ht : τ.Conv ρ t)
    (h0 : ∀ i, ρ i ≠ 0) (h : ∀ i, ‖ρ i‖ ≤ ‖ρ' i‖) : τ.Conv ρ' t :=
  squeeze_zero (fun _ => by positivity) (fun β => mul_le_mul_of_nonneg_left (weight_anti h0 h β) (norm_nonneg _)) ht

theorem _root_.ArtinSoluble.P.Phase.Teich.Decay.mono (ht : τ.Decay f ρ t) (h0 : ∀ i, ρ i ≠ 0) (h : ∀ i, ‖ρ i‖ ≤ ‖ρ' i‖) :
    τ.Decay f ρ' t :=
  Exists.imp (fun _ H k β hk => (mul_le_mul_of_nonneg_left (weight_anti h0 h β) (norm_nonneg _)).trans (H k β hk)) ht

theorem sum_weight {ι : Type} (s : Finset ι) (c t : ι → R) {w : ℝ} (hw : 0 ≤ w) :
    ‖∑ i ∈ s, c i * t i‖ * w ≤ ∑ i ∈ s, ‖c i‖ * (‖t i‖ * w) := by
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le_of_le _ fun _ _ => norm_mul_le _ _) hw

theorem _root_.ArtinSoluble.P.Phase.Teich.Conv.sum {ι : Type} (s : Finset ι) (c : ι → R) {t : ι → Idx p d → R}
    (h : ∀ i ∈ s, τ.Conv ρ (t i)) : τ.Conv ρ fun α => ∑ i ∈ s, c i * t i α :=
  squeeze_zero (fun _ => by positivity) (fun _ => sum_weight _ _ _ (norm_nonneg _))
    (by simpa using tendsto_finsetSum s fun i hi => Tendsto.const_mul ‖c i‖ (h i hi))

theorem _root_.ArtinSoluble.P.Phase.Teich.Decay.sum {ι : Type} (s : Finset ι) (c : ι → R) {t : ι → Idx p d → R}
    (h : ∀ i ∈ s, τ.Decay f ρ (t i)) : τ.Decay f ρ fun α => ∑ i ∈ s, c i * t i α := by
  choose! M h using h
  refine ⟨∑ i ∈ s, ‖c i‖ * M i, fun k β hk => (sum_weight _ _ _ (norm_nonneg _)).trans ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi k β hk) (norm_nonneg _)

variable [CompleteSpace R] (h : L.Adm ρ g b) (hm : L.IsMul m)
include h hm

theorem isLaurentAnalyticOn_mul_comp_affine {S : Set d} (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) : L.IsLaurentAnalyticOn τ S (L.torus ρ) fun x => τ.tm (m x) * F (L.aff g b x) :=
  ((hm.1 _ h.rad.dom).any.tm h.rad.dom).mul h.rad.dom (hF.comp h.rad.dom h.near h.mapsTo)

theorem isLaurentAnalyticOn_kernel (β : d → IntAwayPrime p) : L.IsLaurentAnalyticOn τ .univ (L.torus ρ) fun x => τ.tm (m x * L.mono (L.aff g b x) β) :=
  (isLaurentAnalyticOn_mul_comp_affine h hm (.monomial β (by simp))).congr (by simp)

theorem ker_le (α β : Idx p d) : ‖L.ker τ.tm ρ (L.aff g b) m α β‖ ≤ ‖τ.tm (mon ρ α.1)‖ * ‖τ.tm (mon ρ (-β.1))‖ :=
  norm_principalPart_le₃ h.rad (isLaurentAnalyticOn_kernel h hm _) (fun x hx => by rw [map_mul]; exact nmul (τ.le_one (hm.2 x)) (norm_mono (h.mapsTo hx) _).le) α

theorem ker_indep (h' : L.Adm ρ' g b) : L.ker τ.tm ρ (L.aff g b) m = L.ker τ.tm ρ' (L.aff g b) m := by
  ext α β
  have hU : L.Dom (L.torus ρ ∪ L.torus ρ') := h.rad.dom.union h'.rad.dom
  exact congrFun (principalPart_indep_radius h.rad h'.rad (((hm.1 _ hU).univ.mul hU ((h.near.union h'.near).an hU _ (by simp))).tm hU)) α

theorem op_indep (h' : L.Adm ρ' g b) : L.op τ.tm ρ (L.aff g b) m = L.op τ.tm ρ' (L.aff g b) m := by
  unfold op; rw [ker_indep h hm h']

theorem ker_map {R' : Type} [NormedCommRing R'] (φ : R →+* R') (hφ : Continuous φ) (α β : Idx p d) :
    φ (L.ker τ.tm ρ (L.aff g b) m α β) = L.ker (fun x => φ (τ.tm x)) ρ (L.aff g b) m α β :=
  (Tendsto.limUnder_eq (((hφ.tendsto _).comp ((isLaurentAnalyticOn_kernel h hm _).tendsto_avg_principalPart₂ h.rad α)).congr (by simp [avg]))).symm

theorem ker_mul_le (α β : Idx p d) (r : R) :
    ‖L.ker τ.tm ρ (L.aff g b) m α β * r‖ ≤ ‖τ.tm (mon ρ α.1)‖ * (‖r‖ * ‖τ.tm (mon ρ (-β.1))‖) :=
  (norm_mul_le_of_le (ker_le h hm α β) le_rfl).trans_eq (by ring)

theorem hasSum_op (ht : τ.Conv ρ t) (α : Idx p d) :
    HasSum (fun β => L.ker τ.tm ρ (L.aff g b) m α β * t β) (L.op τ.tm ρ (L.aff g b) m t α) :=
  (summable_of_le (by simpa using Tendsto.const_mul ‖τ.tm (mon ρ α.1)‖ ht) fun β => ker_mul_le (τ := τ) h hm α β (t β)).hasSum

theorem op_sum {ι : Type} (s : Finset ι) (c : ι → R) {t : ι → Idx p d → R} (ht : ∀ i ∈ s, τ.Conv ρ (t i)) (α : Idx p d) :
    L.op τ.tm ρ (L.aff g b) m (fun β => ∑ i ∈ s, c i * t i β) α = ∑ i ∈ s, c i * L.op τ.tm ρ (L.aff g b) m (t i) α := by
  rw [← (hasSum_sum fun i hi => (hasSum_op h hm (ht i hi) α).mul_left (c i)).tsum_eq]
  exact tsum_congr fun β => by simp only [Finset.mul_sum, mul_left_comm]

theorem op_principalPart₂ {S : Set d} (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) :
    L.op τ.tm ρ (L.aff g b) m (L.pp τ.tm ρ F) = L.pp τ.tm ρ fun x => τ.tm (m x) * F (L.aff g b x) := by
  ext α
  have hρ := h.rad
  refine sub_eq_zero.1 (hF.ext hρ.dom (fun F => L.op τ.tm ρ (L.aff g b) m (L.pp τ.tm ρ F) α -
    L.pp τ.tm ρ (fun x => τ.tm (m x) * F (L.aff g b x)) α) ‖τ.tm (mon ρ α.1)‖ (fun F G a c => ?_) (fun F δ _ a c => ?_) fun r β _ => ?_)
  · simp only [op, principalPart_add₂ hρ a c, mul_add]
    rw [principalPart_add₂ hρ (isLaurentAnalyticOn_mul_comp_affine h hm a) (isLaurentAnalyticOn_mul_comp_affine h hm c),
      (hasSum_op h hm (principalPart_converges hρ a) α).summable.tsum_add (hasSum_op h hm (principalPart_converges hρ c) α).summable]
    ring
  · exact norm_sub_le_of_le_ultrametric₂ (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β =>
      (ker_mul_le h hm α β _).trans (mul_le_mul_of_nonneg_left (norm_principalPart_mul_le₂ hρ a c β) (norm_nonneg _)))
      (norm_principalPart_le₃ hρ (isLaurentAnalyticOn_mul_comp_affine h hm a) (fun x hx => nmul (τ.le_one (hm.2 x)) (c _ (h.mapsTo hx))) α)
  simp only [op, principalPart_monomial hρ, sub_eq_zero]
  by_cases k : ∀ i, 0 < (-β) i
  · rw [tsum_eq_single ⟨-β, k⟩ fun γ e => by rw [if_neg fun c => e (Subtype.ext c), mul_zero], if_pos rfl, mul_comm]
    have := principalPart_sum₂ (τ := τ) hρ {()} (fun _ => r) (fun _ _ => isLaurentAnalyticOn_kernel h hm β) α
    simpa only [ker, Finset.sum_singleton, neg_neg, map_mul, mul_left_comm r] using this.symm
  · obtain ⟨i, hi⟩ := not_forall.1 k
    rw [principalPart_eq_zero_of_holomorphic hρ (isLaurentAnalyticOn_mul_comp_affine h hm (.term (S := {i}ᶜ) r β (by simpa using hi))) (i := i) (by simp)]
    have (γ : Idx p d) : γ.1 ≠ -β := fun e => k (e ▸ γ.2)
    simp [this]

theorem op_fn (ht : τ.Conv ρ t) :
    L.op τ.tm ρ (L.aff g b) m t = L.pp τ.tm ρ fun x => τ.tm (m x) * L.fn τ t (L.aff g b x) := by
  rw [← op_principalPart₂ h hm (isLaurentAnalyticOn_fn_of_converges ht), principalPart_fn_eq_self h.rad ht]

theorem op_conv (ht : τ.Conv ρ t) : τ.Conv ρ (L.op τ.tm ρ (L.aff g b) m t) := by
  rw [op_fn h hm ht]; exact principalPart_converges h.rad (isLaurentAnalyticOn_mul_comp_affine h hm (isLaurentAnalyticOn_fn_of_converges ht))

theorem op_op (h' : L.Adm ρ g' b') (hm' : L.IsMul m') (ht : τ.Conv ρ t) :
    L.op τ.tm ρ (L.aff g b) m (L.op τ.tm ρ (L.aff g' b') m' t) =
      L.pp τ.tm ρ fun x => τ.tm (m x * m' (L.aff g b x)) * L.fn τ t (L.aff g' b' (L.aff g b x)) := by
  rw [op_fn h' hm' ht, op_principalPart₂ h hm (isLaurentAnalyticOn_mul_comp_affine h' hm' (isLaurentAnalyticOn_fn_of_converges ht))]; simp only [map_mul, mul_assoc]

end
end ArtinSoluble.P.Phase.LT
