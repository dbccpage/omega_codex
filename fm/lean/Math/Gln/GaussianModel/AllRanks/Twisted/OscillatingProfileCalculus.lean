import Gln.GaussianModel.AllRanks.Twisted.OscillatingProfiles
import Gln.GaussianModel.AllRanks.Twisted.ThinDiagonalZeros

noncomputable section

namespace Grand.Twisted
open Maass MeasureTheory Filter Topology Function ComplexConjugate

variable {G : HaarGroup} {ρ t δ : ℝ}

variable (G) in
def Turn : HaarGroup :=
  { carrier := G × Circle
    measure := ⟨volume.prod phases⟩
    haar := inferInstanceAs ((volume : Measure G).prod phases).IsHaarMeasure
    right := inferInstanceAs ((volume : Measure G).prod phases).IsMulRightInvariant }

namespace PhaseProfile
variable (χ : PhaseProfile G)

theorem exists_board : ∃ B : Profile G, ∀ u z, 0 < χ u z → 1 ≤ B u := by
  obtain ⟨A, h⟩ := χ.bounded
  exact A.exists_cutoff.imp fun B e u z p => (e u (p.trans_le (h u z))).ge

def profile : Profile (Turn G) := .ofFun (fun p => χ p.1 p.2) (by simp) χ.continuous' (χ.bounded.elim fun B h =>
  .intro (B.hasCompactSupport.isCompact.prod isCompact_univ) fun p n =>
    le_antisymm ((h ..).trans (image_eq_zero_of_notMem_tsupport fun m => n ⟨m, trivial⟩).le) (by simp))

def ofProfile (A : Profile (Turn G)) : PhaseProfile G := ⟨fun u z => A (u, z), fun _ _ => A.nonneg _, A.continuous, by
  obtain ⟨c, h⟩ := A.exists_apply_le
  obtain ⟨B, e, -⟩ := exists_profile (A.hasCompactSupport.isCompact.image continuous_fst) isOpen_univ (Set.subset_univ _)
  refine ⟨c • B, fun u z => ?_⟩
  obtain n | n := eq_or_ne (A (u, z)) 0
  · exact n ▸ Divisor.nonneg ..
  · simp [e u ⟨_, subset_tsupport A n, rfl⟩, h (u, z)]⟩

@[simp] theorem profile_apply (p) : χ.profile p = χ p.1 p.2 := rfl
@[simp] theorem ofProfile_apply (A : Profile (Turn G)) (u z) : ofProfile A u z = A (u, z) := rfl

@[simp] theorem mass_profile : χ.profile.mass = χ.mass := χ.profile.mass_eq_integral.trans (integral_prod _ χ.profile.integrable)

@[simp] theorem mass_ofProfile (A : Profile (Turn G)) : (ofProfile A).mass = A.mass := (mass_profile _).symm

@[simp] theorem mass_turn (θ) : (χ.turn θ).mass = χ.mass := integral_congr_ae (.of_forall fun u => integral_mul_right_eq_self (χ u) θ)

@[simp] theorem mass_flat (ψ : Profile G) : (flat ψ).mass = ψ.mass := by simp [mass, ψ.mass_eq_integral]

@[simp] theorem mass_ripple (ψ : Profile G) (κ h) : (ripple ψ κ h).mass = ψ.mass := by
  have : (ripple ψ κ h).profile + ((ripple ψ κ h).turn (Circle.exp Real.pi)).profile = (flat ψ).profile + (flat ψ).profile := by
    ext ⟨u, z⟩
    change ripple ψ κ h u z + ripple ψ κ h u (z * _) = ψ u + ψ u
    simp [ripple_apply]; ring
  have := congrArg Divisor.mass this; simp at this; linarith

@[simp] theorem turn_one : χ.turn 1 = χ := by ext; simp

theorem uniform (p : 0 < δ) : ∀ᶠ g : G × Circle in 𝓝 1, ∀ u z, |χ (g.1 * u) (g.2 * z) - χ u z| ≤ δ := by
  have : ∀ᶠ g : G × Circle in 𝓝 1, ∀ x : G × Circle, χ x.1 x.2 ≤ χ (g * x).1 (g * x).2 + δ := χ.profile.eventually_le_add p
  filter_upwards [this, (continuous_inv.tendsto' (1 : G × Circle) 1 inv_one).eventually this] with g a b u z
  have a := a (u, z); have b := b (g * (u, z)); simp at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [Waves G]

theorem tendsto_mass : Tendsto (fun ξ => (χ.profileAtFrequency ξ).mass) (cocompact G) (𝓝 χ.mass) := by
  simpa only [Divisor.mass_eq_integral, frequency_apply] using Waves.tendsto χ

@[simp] theorem frequency_flat (ψ : Profile G) (ξ) : (flat ψ).profileAtFrequency ξ = ψ := rfl
@[simp] theorem frequency_smul (t : ℝ) (ξ) : (t • χ).profileAtFrequency ξ = t • χ.profileAtFrequency ξ := rfl

end PhaseProfile

variable [Waves G] {N : Set (ℝ × G × Circle)} {ξ : G} {θ : Circle} {α E : Profile G} {V : Set G}

def Within (N : Set (ℝ × G × Circle)) (ξ : G) (θ : Circle) (α : Profile G) : Prop := ∀ v, 0 < α v → (α v, v, wave ξ v * θ) ∈ N

variable (G) in
abbrev tiny : Filter (Set (ℝ × G × Circle)) := (𝓝 (0, 1)).smallSets

theorem PhaseProfile.eventually_slides (χ : PhaseProfile G) (p : 0 < ρ) : ∀ᶠ N in tiny G, ∀ ⦃ξ θ α⦄, Within N ξ θ α →
    ∀ θ', Slides α ρ ((χ.turn (θ' * θ)).profileAtFrequency ξ) ((χ.turn θ').profileAtFrequency ξ) := by
  obtain ⟨B, b⟩ := χ.exists_board
  obtain ⟨h, z, l⟩ := exists_pos_mul_lt p B.mass
  filter_upwards [((eventually_le_nhds z).prod_nhds (χ.uniform z)).smallSets] with N n ξ θ α w θ'
  refine ⟨h, B, by linarith, fun x o => o.elim (b _ _) (b _ _), fun v k => ⟨(n _ (w v k)).1, fun x => ?_⟩⟩
  convert (n _ (w v k)).2 x (wave ξ x * θ') using 3
  all_goals simp only [frequency_apply, turn_apply, circleCharacterMul]
  congr 1; ac_rfl

theorem eventually_narrow (h : V ∈ 𝓝 1) : ∀ᶠ N in tiny G, ∀ ⦃ξ θ α⦄, Within N ξ θ α → Narrow V α := by
  obtain ⟨U, u, e⟩ := exists_nhds_split_inv h
  filter_upwards [(Eventually.prod_inr_nhds (Eventually.prod_inl_nhds (p := (· ∈ U)) u (1 : Circle)) (0 : ℝ)).smallSets] with N n ξ θ α w u v a b
  rw [Waves.comm, ← div_eq_mul_inv]; exact e _ (n _ (w v b)) _ (n _ (w u a))

theorem eventually_light (p : 0 < ρ) : ∀ᶠ N in tiny G, ∀ ⦃ξ θ α⦄, Within N ξ θ α → α.mass ≤ ρ := by
  obtain ⟨U, u, h, z, e⟩ := eventually_thin.1 ((tendsto_mass_thin (G := G)).eventually_le_const p)
  filter_upwards [((eventually_le_nhds z).prod_nhds (Eventually.prod_inl_nhds (p := (· ∈ U)) u (1 : Circle))).smallSets] with N n ξ θ α w
  obtain rfl | k := eq_or_ne α 0; · simpa using p.le
  exact e α k (fun v a => (n _ (w v (Divisor.apply_pos.2 a))).2) fun v => (α.nonneg v).eq_or_lt.elim (· ▸ z.le) fun a => (n _ (w v a)).1

theorem Slides.translate (s : Slides α ρ E E) (g : G) (p : 0 ≤ t) (l : t ≤ 1) : Slides α ρ (t • g • E) (t • g • E) := by
  obtain ⟨h, B, a, b, c⟩ := s
  refine ⟨h, g • B, by simpa using a, fun x o => b _ (o.imp (pos_of_smul (A := g • E)) (pos_of_smul (A := g • E))), fun v z => ⟨(c v z).1, fun x => ?_⟩⟩
  simp only [Divisor.smul_apply, Divisor.translate_apply, max_eq_left p, ← mul_sub, abs_mul, abs_of_nonneg p, smul_eq_mul]
  rw [← mul_assoc, Waves.comm _ v, mul_assoc]; exact (mul_le_of_le_one_left (abs_nonneg _) l).trans ((c v z).2 _)

theorem exists_within {q : Set (ℝ × G × Circle) → Prop} (h : ∀ᶠ N in tiny G, q N) :
    ∃ (N : _) (α : PhaseProfile G), q N ∧ 0 < α.mass ∧ ∀ ξ, Within N ξ 1 (α.profileAtFrequency ξ) := by
  have t : Tendsto (fun α : Profile (Turn G) => (fun g => (g, α g)) '' support α) (thin _) (𝓝 ((1 : Turn G), (0 : ℝ))).smallSets := tendsto_comap.mono_left inf_le_left
  obtain ⟨α, a, b⟩ := ((((continuous_swap.tendsto ((1 : Turn G), (0 : ℝ))).image_smallSets.comp t).eventually h).and thin_mass_pos).exists
  exact ⟨_, .ofProfile α, a, by simpa, fun ξ v z => ⟨_, ⟨(v, wave ξ v), z.ne', rfl⟩, by rw [mul_one]; rfl⟩⟩

theorem exists_parts (α : Profile G) {J : Type} [Fintype J] {O : J → Set Circle} (o : ∀ j, IsOpen (O j)) (c : ∀ z, ∃ j, z ∈ O j) (p : 0 < δ) :
    ∃ A : J → PhaseProfile G, (∀ j u z, A j u z ≤ α u ∧ (0 < A j u z → z ∈ O j)) ∧ (∀ ξ, Pairwise (Disjoint on fun j => (A j).profileAtFrequency ξ)) ∧
      α.mass - δ < ∑ j, (A j).mass := by
  let _ : LinearOrder J := .lift' _ (Fintype.equivFin J).injective
  obtain ⟨f, s⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O o fun z _ => Set.mem_iUnion.2 (c z)
  let cl (x : ℝ) := max 0 (min x 1)
  have c₀ (x) : 0 ≤ cl x := le_max_left ..
  have c₁ (x) : cl x ≤ 1 := by simp [cl]
  have cz {x} (h : x ≤ 0) : cl x = 0 := by simp [cl, h]
  let g (M : ℕ) (j z) := cl (M * f j z - 1) * ∏ i with i < j, cl (1 - M * f i z)
  have g₀ (M j z) : 0 ≤ g M j z := mul_nonneg (c₀ _) (Finset.prod_nonneg fun _ _ => c₀ _)
  have le (M j u z) : α u * g M j z ≤ α u := mul_le_of_le_one_right (by simp)
    ((mul_le_of_le_one_right (c₀ _) (Finset.prod_le_one₀ (fun _ _ => c₀ _) fun _ _ => c₁ _)).trans (c₁ _))
  let A (M j) : PhaseProfile G := ⟨fun u z => α u * g M j z, fun _ _ => mul_nonneg (by simp) (g₀ ..), by simp only [g, cl]; fun_prop, α, le M j⟩
  have lim (z) : ∀ᶠ M in atTop, ∑ j, g M j z = 1 := by
    obtain ⟨j, a, b⟩ := wellFounded_lt.has_min {j | 0 < f j z} (f.exists_pos (Set.mem_univ z))
    have b (i) (l : i < j) : f i z = 0 := le_antisymm (not_lt.1 fun h => b i h l) (f.nonneg ..)
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < f j z from a)).eventually_ge_atTop 2] with M h
    rw [Finset.sum_eq_single_of_mem j (by simp) fun i _ n => n.lt_or_gt.elim (fun l => mul_eq_zero_of_left (cz (by simp [b i l])) _) fun l =>
      mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j) (by simpa) (cz (by linarith)))]
    rw [Finset.prod_eq_one fun i l => by simp [b i (by simpa using l), cl]]
    simp [cl, min_eq_right (show 1 ≤ M * f j z - 1 by linarith)]
  have : Tendsto (fun M => (∑ j, (A M j).profile).mass) atTop (𝓝 (PhaseProfile.flat α).profile.mass) := by
    refine Tendsto.congr (fun _ => (Divisor.mass_eq_integral _).symm) ?_
    rw [Divisor.mass_eq_integral]
    refine tendsto_integral_of_dominated_convergence _ (fun _ => (Divisor.integrable _).1) (∑ _ : J, (PhaseProfile.flat α).profile).integrable
      (fun M => .of_forall fun x => ?_) (.of_forall fun x => tendsto_const_nhds.congr' ((lim x.2).mono fun M h => ?_))
    · rw [Real.norm_of_nonneg (Divisor.nonneg ..), Divisor.sum_apply, Divisor.sum_apply]; exact Finset.sum_le_sum fun j _ => le ..
    · simp [A, ← Finset.mul_sum, h]
  simp only [Divisor.mass_sum, PhaseProfile.mass_profile, PhaseProfile.mass_flat] at this
  obtain ⟨M, h⟩ := (this.eventually_const_lt (sub_lt_self _ p)).exists
  refine ⟨A M, fun j u z => ⟨le .., fun k => s j (subset_tsupport _ fun e => ?_)⟩, fun ξ => (pairwise_disjoint_on _).2 fun i j l =>
    Divisor.disjoint_def.2 fun u => (le_total (M * f i (wave ξ u)) 1).imp (fun k => ?_) fun k => ?_, h⟩
  · exact k.ne' (mul_eq_zero_of_right _ (mul_eq_zero_of_left (cz (by simp [e])) _))
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (cz (by linarith)) _)
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := i) (by simpa) (cz (by linarith))))

end Grand.Twisted
