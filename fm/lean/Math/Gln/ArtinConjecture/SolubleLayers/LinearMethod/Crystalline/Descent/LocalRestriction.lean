import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.Desc
open Blk
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S S' : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X}

def inc : S'.H S'.v →ₜ* S.H S.v :=
  ⟨Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone E.below.le), continuous_subtype_val.subtype_mk _⟩

def weilInclusion : weil (S'.K S'.v) →ₜ* weil (S.K S.v) :=
  ⟨Subgroup.inclusion (Subgroup.comap_mono (IntermediateField.fixingSubgroup_antitone E.below.le)), continuous_subtype_val.subtype_mk _⟩

theorem dec_inc (g) : (X.dec _ (inc E g)).1 = X'.dec _ g := E.dec_v _ _ rfl

theorem χ_inc (χ : S.X) (g) : χ.comp E.φ (S'.π _ g) = χ (S.π _ (inc E g)) := by
  refine congrArg χ (show E.φ _ = _ from ?_)
  rw [← X'.tor_dec, ← X.tor_dec, E.φ_tor]; exact congrArg _ (Subtype.ext (dec_inc E g).symm)

theorem ψ_inc (j) (g : S'.H S'.v) : S'.ψ (S'.v, j) g = S.ψ (S.v, j) (inc E g) := E.below.ψ _ _ _ rfl

theorem ω_inc (g) : E.ω (X.dec _ (inc E g)) = 1 := (E.ker _).2 (dec_inc E g ▸ (X'.dec _ g).2)

theorem inc_base : inc E (S'.base _) = S.base _ ^ p := Subtype.ext E.base_v

theorem exists_inc {g} (h : E.ω (X.dec _ g) = 1) : ∃ g', inc E g' = g := by
  obtain ⟨s, e⟩ := (X'.dec_range S'.v ⟨_, (E.ker _).1 h⟩).1 (E.place_v ▸ (X.dec_range _ _).2 ⟨g, rfl⟩)
  exact ⟨s, X.dec_injective _ (Subtype.ext (by rw [dec_inc, e]))⟩

theorem exists_inc_eq_conj (s : S.H S.v) (g) : ∃ g', inc E g' = s⁻¹ * inc E g * s := exists_inc E (by simp [ω_inc])

def cj (s : S.H S.v) (g : S'.H S'.v) : S'.H S'.v := (exists_inc_eq_conj E s g).choose
theorem inc_cj_eq_inv_mul_mul (s g) : inc E (cj E s g) = s⁻¹ * inc E g * s := (exists_inc_eq_conj E s g).choose_spec

theorem zero_base {M : Type} [Zero M] {c : S.H S.v → M} (z : c (S.base _) = 0) (h : ∀ g, c (g * S.base _) = c g) :
    c (inc E (S'.base _)) = 0 := by
  have : ∀ n : ℕ, c (S.base _ ^ (n + 1)) = 0 := fun n => by
    induction n with
    | zero => simpa
    | succ n ih => rwa [pow_succ, h]
  have := this (p - 1)
  rwa [Nat.sub_add_cancel (Fact.out : p.Prime).pos, ← inc_base E] at this

theorem cocycle_inc_base_eq_zero {R : Type} [NormedCommRing R] {ψ c : S.H S.v → R} (h : c ∈ coc (S.base _) ψ) : c (inc E (S'.base _)) = 0 :=
  zero_base E h.2.1 fun g => by simp [h.2.2, h.2.1]

theorem res_mem {j w} (h : w ∈ S.Z (S.v, j) χ) : (fun g => w (inc E g)) ∈ S'.Z (S'.v, j) (χ.comp E.φ) :=
  ⟨h.1.comp (inc E).continuous, cocycle_inc_base_eq_zero E h, fun g k => by
    dsimp only; rw [χ_inc, ψ_inc E, map_mul]; exact h.2.2 _ _⟩

open Classical in
theorem prod_gap {M : Type} [CommMonoid M] (f : Emb p (S'.K S'.v) → M) (j : ν) :
    ∏ σ : Emb p (S.K S.v), (∏ τ : Emb p (S'.K S'.v) with τ.comp (IntermediateField.inclusion E.below.le) = σ, f τ) ^ S.gap (S.v, j) σ =
      ∏ τ, f τ ^ S'.gap (S'.v, j) τ := by
  rw [← Finset.prod_fiberwise .univ fun τ : Emb p (S'.K S'.v) => τ.comp (IntermediateField.inclusion E.below.le)]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun τ h => ?_
  obtain rfl := (Finset.mem_filter.1 h).2
  obtain ⟨w, hw⟩ := exists_weil_emb τ
  have : side (τ.comp (IntermediateField.inclusion E.below.le)) = side τ :=
    (Blk.side_eq (w := w) fun x => by exact hw (IntermediateField.inclusion E.below.le x)).trans (Blk.side_eq hw).symm
  simp only [Site.gap, this, E.below.wt, E.below.top]

theorem δ_recip (u j) (w : weil (S.K u)) : (S.δ (u, j) (recip w) : A) =
    S.ψ (u, j) (weilToGalois w) * algebraMap _ A (∏ σ : Emb p (S.K u), σ (recip w) ^ S.gap (u, j) σ) := by
  simpa [Site.gal, onUnits_recip, -onUnits_apply] using S.shift (u, j) 1 (recip w)

theorem δ_inc (j) (w : weil (S'.K S'.v)) : S'.δ (S'.v, j) (recip w) = S.δ (S.v, j) (recip (weilInclusion E w)) := by
  ext
  rw [δ_recip, δ_recip, ψ_inc E, ← prod_gap E]
  refine congrArg₂ _ rfl (congrArg _ (Finset.prod_congr rfl fun σ _ => ?_))
  have := Pull.emb_recip (s := 1) (j := IntermediateField.inclusion E.below.le) (fun _ => rfl) σ w
  simp only [inv_one, one_mul, mul_one] at this
  rw [← this]; rfl

theorem maps_inc {L : Lift p A ν} {ξ w c} (h : L.Maps S ξ w c) :
    L.Maps S' (fun g => ξ (inc E g)) (fun j g => w j (inc E g)) fun j g => c j (inc E g) := by
  obtain ⟨x, s, t, hx, h⟩ := h
  refine ⟨fun g => x (weilInclusion E g), s, t, hx.comp (weilInclusion E).continuous, fun g i => ?_⟩
  obtain ⟨a, b, c⟩ := h (weilInclusion E g) i
  rw [δ_inc E, ψ_inc E]
  exact ⟨fun k => a (weilInclusion E k), b, c⟩

theorem seq_comp (χ : S.X) (n) : (S.seq χ n).comp E.φ = S'.seq (χ.comp E.φ) n := by
  refine Chars.ext_val fun g => ?_
  obtain ⟨g, rfl⟩ := X'.onto g
  simp [Site.seq, X'.eps_eq, E.φ_tor, X.eps_eq]

theorem base_ne (h : χ ∈ S.clean) (b : S.β) : (χ (S.π b.1 (S.base b.1)) : C) * S.ψ₀ b (S.base b.1) ≠ 1 := fun e =>
  S.base_ne χ h b (by rw [← Site.ψ₀, e]; exact .one)

theorem tw_dec (χ : S.X) {u g'} {g : X.K.toSubgroup} (e : (X'.dec u g').1 = g.1) :
    X.tw X.ι₀ χ g = .diagonal fun j => χ (E.φ (S'.π u g')) * S'.ψ₀ (u, j) g' := by
  obtain rfl : g = ⟨_, E.le (X'.dec u g').2⟩ := Subtype.ext e.symm
  ext i j
  change (χ _ : C) * IsJet.r (C := C) (X.ρ.map X.ι _ i j) = _
  rw [← E.φ_tor, ← E.ρ_eq, X'.tor_dec]
  exact (congrArg _ (X'.ρ_dec u g' i j)).trans (by simp [Matrix.diagonal_apply])

theorem res_v (c : χ.comp E.φ ∈ S'.clean) {y y'} (r : E.Res X.ι₀ χ 0 y y') {j} (h : y (S.v, j) ∈ S.Z₀ _ χ)
    (z : y' (S'.v, j) (S'.base _) = 0) (g) : y' (S'.v, j) g = y (S.v, j) (inc E g) := by
  obtain ⟨t, ht⟩ := r S.v S'.v 1 (by simp [E.place_v])
  have k (g) : y' (S'.v, j) g = y (S.v, j) (inc E g) + (χ (E.φ (S'.π _ g)) * S'.ψ₀ (S'.v, j) g - 1) * t j := by
    have := congrFun (ht (inc E g) g (by simp [dec_inc])) j
    rw [inv_one, mul_one, one_mul, tw_dec E χ (dec_inc E g).symm] at this
    simpa [Geo.tw, Matrix.mulVec_diagonal, sub_mul] using this
  have := k (S'.base _)
  rw [z, cocycle_inc_base_eq_zero E h, zero_add] at this
  rw [k, (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 (base_ne c (S'.v, j)))]; simp

theorem exists_res (b : S'.β) : ∃ R : S.X → S.V C → S'.H b.1 → C,
    (∀ (χ : S.X) y y', χ.comp E.φ ∈ S'.clean → E.Res X.ι₀ χ 0 y y' → y' b (S'.base _) = 0 → y' b = R χ y) ∧
    ∀ (χ : S.X) (k : ℕ → S.V C), χ.comp E.φ ∈ S'.clean → (∀ b g, Crys.Bd (k · b g)) → ∀ g, Crys.Bd fun n => R (S.seq χ n) (k n) g := by
  obtain ⟨u', j⟩ := b
  obtain ⟨u, a, ha, e⟩ := X.reps.surj _ (X'.reps.mem u')
  obtain ⟨a, rfl⟩ : ∃ b : X.K.toSubgroup, b.1 = a := ⟨⟨a, ha⟩, rfl⟩
  have (g' : S'.H u') : ∃ g : S.H u, (X'.dec u' g').1 = (a * X.dec u g * a⁻¹).1 := by
    obtain ⟨g, h⟩ := (X.dec_range u (a⁻¹ * ⟨_, E.le (X'.dec u' g').2⟩ * a)).1
      (Place.mem_D_smul.1 (e ▸ (X'.dec_range _ _).2 ⟨g', rfl⟩))
    exact ⟨g, by simp [h, mul_assoc]⟩
  choose γ hγ using this
  let F (χ : S.X) (y : S.V C) (g) : C := ∑ l, χ (X.tor a) * X.ρ.map X.ι₀ a j l * y (u, l) (γ g)
  let d (χ : S.X) (g) : C := χ (E.φ (S'.π u' g)) * S'.ψ₀ (u', j) g - 1
  have ne {χ : S.X} (c : χ.comp E.φ ∈ S'.clean) : d χ (S'.base _) ≠ 0 := sub_ne_zero.2 (base_ne c (u', j))
  refine ⟨fun χ y g => F χ y g - d χ g / d χ (S'.base _) * F χ y (S'.base _), fun χ y y' c r z => ?_, fun χ k c hk g => ?_⟩
  · obtain ⟨t, ht⟩ := r u u' a e
    have k (g) : y' (u', j) g = F χ y g + d χ g * t j := by
      have := congrFun (ht _ g (hγ g)) j
      rw [tw_dec E χ (hγ g), pow_zero, one_smul] at this
      rw [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, ← sub_one_mul] at this
      exact this
    ext g
    rw [k] at z ⊢
    have := ne c
    dsimp only
    rw [eq_neg_of_add_eq_zero_left z]; field_simp; ring
  · have bF (g) : Crys.Bd fun n => F (S.seq χ n) (k n) g := Asymptotics.IsBigO.fun_sum fun l _ => by
      simpa only [mul_one] using (((Site.tendsto_apply χ (X.tor a)).mul_const (X.ρ.map X.ι₀ a j l)).isBigO_one C).mul (hk (u, l) (γ g))
    have td (g) : Tendsto (fun n => d (S.seq χ n) g) atTop (𝓝 (d χ g)) := ((Site.tendsto_apply χ _).mul_const _).sub_const _
    exact (bF g).sub (by simpa only [mul_one, Pi.div_apply] using (((td g).div (td _) (ne c)).isBigO_one C).mul (bF (S'.base _)))

end ArtinSoluble.L.Crys.Desc
