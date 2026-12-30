import Gln.ForMathlib.LinearAlgebra.OrderedProduct
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Constants
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Levels
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Splitting
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet ValuedModule RankModule CatZeroCone RealFiltration Splitting Set
open scoped NNReal Pointwise

noncomputable section

namespace LocalComparison

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {dep : ι → ℕ} {K : Type} [Field K]
  [IsPrimeFieldClosure K p] {M : RankModule K} {S : Margins}

local notation "𝕎" => WittVector p K

variable (p dep M S) in
structure DistributionModel where
  isAdmissible : S.IsAdmissible p
  card_le : Fintype.card (WittIndex dep) ≤ S.b
  depth_le : ∀ β, blockDepth dep β ≤ S.n
  x : WittIndex dep → 𝕎 → M.Filtration
  y : WittIndex dep → M.Filtration
  splitting : WittIndex dep → ℕ → Splitting (M.Sub Unit)
  up_eq : ∀ β z, (splitting β z).up = y β
  splits_y : ∀ β z γ, (splitting β z).Splits (y γ)
  splits_x : ∀ β (z : ℕ) γ (χ : 𝕎), (γ = β → χ = z) → (splitting β z).Splits (x γ χ)
  coneAdd_eq : ∀ β (z : ℕ), x β z ∔ y β = x β 0 ∔ y β
  periodic : ∀ β {χ χ'}, (p : 𝕎) ^ blockDepth dep β ∣ χ - χ' → x β χ = x β χ'
  orbitMap_eq : ∀ β (z : ℕ) (t : Kˣ) χ,
    (splitting β z).orbitMap (t ^ p ^ (dep β.1 - 1)) ((p ^ S.a : ℝ≥0)⁻¹ • x β χ) =
      (p ^ S.a : ℝ≥0)⁻¹ • x β (z + .teichmuller p (t : K) * (χ - z))

namespace DistributionModel

variable (X : DistributionModel p dep M S) {v : M.Carrier} {T : Finset (WittIndex dep)}
  {β γ : WittIndex dep} {ξ : ι → WittVector p K} {χ χ' : WittVector p K} {c θ θ' s : ℝ} {z z' : ℕ}
  {k : Fin (p ^ (S.a + 1) + 1)} {u u' : Module.End K M.Carrier} {I J : WittIndex dep →₀ ℕ}

@[simps x y]
def translate (a b : WittIndex dep → ℝ) : DistributionModel p dep M S where
  __ := X
  x β χ := (X.x β χ).translate (a β)
  y β := (X.y β).translate (b β)
  splitting β z := (X.splitting β z).translate (b β)
  up_eq β z := X.up_eq β z ▸ rfl
  splits_y β z γ := translate_splits_iff.2 ((X.splits_y β z γ).translate _)
  splits_x β z γ χ fixed := translate_splits_iff.2 ((X.splits_x β z γ χ fixed).translate _)
  coneAdd_eq β z := by simp only [translate_coneAdd_translate, X.coneAdd_eq]
  periodic β _ _ dvd := X.periodic β dvd ▸ rfl
  orbitMap_eq := by simp [smul_translate, orbitMap_translate, X.orbitMap_eq]

include X in
theorem Δ_pos : 0 < S.Δ := zero_lt_one.trans_le X.isAdmissible.one_le_Δ

include X in
theorem card_mul_le (s : Finset (WittIndex dep)) : s.card * (10 * S.Δ) ≤ S.margin := by
  have Δ_pos := X.Δ_pos
  grw [s.card_le_univ, X.card_le]

include X in
theorem ten_mul_delta_le_margin : 10 * S.Δ ≤ S.margin :=
  le_mul_of_one_le_left (by positivity [X.Δ_pos]) X.isAdmissible.one_le_b

theorem x_ofPadicInt (w : ℤ_[p]) : X.x β (.ofPadicInt p K w) = X.x β (w.appr S.n) :=
  X.periodic β <| (pow_dvd_pow _ (X.depth_le β)).trans <| by
    simpa using map_dvd (WittVector.ofPadicInt p K) (Ideal.mem_span_singleton.1 (w.appr_spec _))

local notation "wt" => Finsupp.weight (R := ℕ) (normalizedWeight p (dep := dep))
local notation "R" => p ^ (S.a + 1)

def window : M.Sub Unit := ⨅ β, (X.y β).step 0

variable (T ξ θ) in
def distributionsAt : M.Sub Unit := X.window ⊓ T.inf fun β => (X.x β (ξ β.1)).step (-θ)

variable (β χ θ) in
def distributionsUpTo : M.Sub Unit :=
  (X.y β).step 0 ⊓ ((X.x β χ).step (-θ) ⊔ (X.y β).step (R : ℕ))

theorem distributionsAt_le (hβ : β ∈ T) :
    X.distributionsAt T ξ θ ≤ X.distributionsUpTo β (ξ β.1) θ :=
  inf_le_inf (iInf_le _ β) (le_sup_of_le_left (Finset.inf_le hβ))

theorem distributionsUpTo_mono (le : θ ≤ θ') :
    X.distributionsUpTo β χ θ ≤ X.distributionsUpTo β χ θ' :=
  inf_le_inf_left _ (sup_le_sup_right ((X.x β χ).antitone_step (neg_le_neg le)) _)

abbrev total (β : WittIndex dep) : M.Filtration := X.x β 0 ∔ X.y β

theorem splits_total (β z γ) : (X.splitting β z).Splits (X.total γ) := by
  rw [total, ← X.coneAdd_eq γ z]
  exact (X.splits_x β z γ z fun _ => rfl).coneAdd (isOpposite _) (X.splits_y ..)

variable (β z k) in
abbrev level : Module.End K M.Carrier := (X.splitting β z).level R k

theorem sum_level : ∑ k, X.level β z k = 1 := (completeOrthogonalIdempotents_level ..).complete

theorem up_eq_up : (X.splitting β z).up = (X.splitting β z').up := by simp [X.up_eq]

theorem level_mem_step_y (hv : k = 0 → v ∈ ((X.y β).step 0).toSubmodule) :
    X.level β z k v ∈ ((X.y β).step k).toSubmodule :=
  X.up_eq β z ▸ level_apply_mem_step (X.up_eq β z ▸ hv)

theorem step_le_ker (ne : k ≠ .last _) (le : k + 1 ≤ s) :
    ((X.y β).step s).toSubmodule ≤ (X.level β z k).ker :=
  fun _ hv => (X.up_eq β z ▸ step_le_ker_level ne) ((X.y β).antitone_step le hv)

theorem level_mem_step_x (ne : k ≠ .last _) (le : k + 1 ≤ s)
    (hv : v ∈ ((X.x β z).step c ⊔ (X.y β).step s).toSubmodule) :
    X.level β z k v ∈ ((X.x β z).step c).toSubmodule := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ((Sub.toSubmodule_sup ..).le hv)
  rw [map_add, X.step_le_ker ne le hb, add_zero]
  exact level_mem_stabilizer _ _ (X.splits_x β z β z fun _ => rfl) c a ha

theorem level_mem_step_total (ne : k ≠ .last _)
    (hv : v ∈ (X.distributionsUpTo β z θ).toSubmodule) :
    X.level β z k v ∈ ((X.total β).step (-θ + k)).toSubmodule := by
  obtain ⟨inside, order⟩ := Sub.mem_inf.1 hv
  rw [total, ← X.coneAdd_eq β z]
  exact (X.x β z).step_inf_step_le_step_coneAdd _ (-θ) k <| Sub.mem_inf.2
    ⟨X.level_mem_step_x ne (mod_cast Fin.val_lt_last ne) order, X.level_mem_step_y fun _ => inside⟩

theorem level_mem_step_x_of_total (ne : k ≠ .last _)
    (hv : v ∈ ((X.total β).step (c + (k + 1))).toSubmodule) :
    X.level β z k v ∈ ((X.x β z).step c).toSubmodule := by
  rw [total, ← X.coneAdd_eq β z] at hv
  exact X.level_mem_step_x ne le_rfl ((X.x β z).step_coneAdd_le_sup _ c (k + 1) hv)

variable (β) in
def blockOperators : Subalgebra K (Module.End K M.Carrier) :=
  M.stabilizer {x | ∀ z, (X.splitting β z).Splits x}

theorem level_mem_blockOperators : X.level β z k ∈ X.blockOperators β :=
  fun x hx => level_mem_stabilizer _ x (hx z)

variable (β χ χ' c) in
def moving : Submodule K (Module.End K M.Carrier) where
  carrier := {u ∈ X.blockOperators β | ∀ ⦃θ v⦄, v ∈ (X.distributionsUpTo β χ θ).toSubmodule →
    u v ∈ (X.distributionsUpTo β χ' (θ + c)).toSubmodule}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun _ _ hv => add_mem (h.2 hv) (h'.2 hv)⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => zero_mem _⟩
  smul_mem' a _ h := ⟨SMulMemClass.smul_mem a h.1, fun _ _ hv => Submodule.smul_mem _ a (h.2 hv)⟩

variable (β I) in
def weightRaising : Submodule K (Module.End K M.Carrier) where
  carrier := {u | (u ≠ 0 → ∀ γ ∈ I.support, γ ≤ β) ∧ ∀ ⦃k l : Fin (R + 1)⦄, (k : ℝ) < l + wt I →
    ∀ z z', X.level β z' k * u * X.level β z l = 0}
  add_mem' h h' := ⟨by grind, fun _ _ lt => by simp [mul_add, add_mul, h.2 lt, h'.2 lt]⟩
  zero_mem' := by simp
  smul_mem' a _ h := ⟨h.1 ∘ right_ne_zero_of_smul, fun _ _ lt => by simp [h.2 lt]⟩

variable (β χ χ' c I) in
abbrev raising : Submodule K (Module.End K M.Carrier) :=
  X.moving β χ χ' (wt I + c) ⊓ X.weightRaising β I

section

variable {X} {χ'' : WittVector p K} {c' c'' : ℝ}

theorem apply_mem_step_y (hu : u ∈ X.blockOperators β) :
    v ∈ ((X.y γ).step c).toSubmodule → u v ∈ ((X.y γ).step c).toSubmodule :=
  hu _ (X.splits_y β · γ) c v

theorem moving_mono (le : c ≤ c') : X.moving β χ χ' c ≤ X.moving β χ χ' c' :=
  fun _ hu => ⟨hu.1, fun _ _ hv => X.distributionsUpTo_mono (by linarith) (hu.2 hv)⟩

theorem mul_mem_moving (hu : u ∈ X.moving β χ' χ'' c) (hu' : u' ∈ X.moving β χ χ' c')
    (le : c' + c ≤ c'') : u * u' ∈ X.moving β χ χ'' c'' :=
  moving_mono le ⟨mul_mem hu.1 hu'.1, fun _ _ hv => add_assoc _ c' c ▸ hu.2 (hu'.2 hv)⟩

theorem level_apply_eq_zero (hu : u ∈ X.weightRaising β I)
    (low : ∀ l : Fin (R + 1), (l : ℝ) + wt I ≤ k → X.level β z l v = 0) :
    X.level β z' k (u v) = 0 := by
  have term (l) : (X.level β z' k * u * X.level β z l) v = 0 := by
    obtain lt | le := lt_or_ge (k : ℝ) (l + wt I)
    · simp [hu.2 lt]
    · simp [low l le]
  calc X.level β z' k (u v) = ∑ l, (X.level β z' k * u * X.level β z l) v := by
        rw [← LinearMap.sum_apply, ← Finset.mul_sum, X.sum_level, mul_one, Module.End.mul_apply]
    _ = 0 := Finset.sum_eq_zero fun l _ => term l

theorem level_mul_eq_zero (hu : u ∈ X.weightRaising β I) (lt : (k : ℝ) < wt I) :
    X.level β z k * u = 0 :=
  LinearMap.ext fun _ => level_apply_eq_zero (z := z) hu fun l le =>
    absurd le (by linarith [l.1.cast_nonneg (α := ℝ)])

theorem mul_mem_weightRaising (hu : u ∈ X.weightRaising β I) (hu' : u' ∈ X.weightRaising β J) :
    u * u' ∈ X.weightRaising β (I + J) := by
  classical
  refine ⟨fun ne γ mem => ?_, fun k l lt z z' => LinearMap.ext fun v => ?_⟩
  · exact (Finset.mem_union.1 (Finsupp.support_add mem)).elim
      (hu.1 (left_ne_zero_of_mul ne) γ) (hu'.1 (right_ne_zero_of_mul ne) γ)
  ·
    refine level_apply_eq_zero (z := z) (v := u' (X.level β z l v)) hu fun j le => ?_
    have unreached : (j : ℝ) < l + wt J := by linarith [map_add wt I J]
    exact congr($(hu'.2 unreached z z) v)

theorem mul_mem_raising (hu : u ∈ X.raising β χ' χ'' c I) (hu' : u' ∈ X.raising β χ χ' c' J)
    (le : c' + c ≤ c'') : u * u' ∈ X.raising β χ χ'' c'' (I + J) :=
  ⟨mul_mem_moving hu.1 hu'.1 (by rw [map_add]; linarith), mul_mem_weightRaising hu.2 hu'.2⟩

theorem weightRaising_le (hJ : J ∈ (WittJet.translate dep ξ (monomial I (1 : K))).support) :
    X.weightRaising β I ≤ X.weightRaising β J := fun u hu => by
  obtain rfl | ne := eq_or_ne u 0
  · exact zero_mem _
  obtain ⟨block, light⟩ := mem_supportedWeightLE.1 (translate_mem_supportedWeightLE (.Iic β) ξ
    (monomial_mem_supportedWeightLE.2 ⟨hu.1 ne, le_refl (wt I)⟩)) J hJ
  exact ⟨fun _ => block, fun k l lt => hu.2 (by linarith)⟩

end

section

variable {l : Fin (p ^ (S.a + 1) + 1)} (le : l ≤ k) (one_le : 1 ≤ c)
include le one_le

theorem level_mul_level_mem_moving :
    X.level β z' k * X.level β z l ∈ X.moving β z z' (k - l + c) := by
  have mem : X.level β z' k * X.level β z l ∈ X.blockOperators β :=
    mul_mem X.level_mem_blockOperators X.level_mem_blockOperators
  refine ⟨mem, fun θ v hv => ?_⟩
  have inside : v ∈ ((X.y β).step 0).toSubmodule := (Sub.mem_inf.1 hv).1
  refine Sub.mem_inf.2 ⟨apply_mem_step_y mem inside, ?_⟩
  set u := X.level β z l v
  obtain rfl | ne := eq_or_ne k (.last _)
  ·
    have top : X.level β z' (.last _) u ∈ ((X.y β).step (R : ℕ)).toSubmodule :=
      X.level_mem_step_y (k := .last _) fun _ => apply_mem_step_y X.level_mem_blockOperators inside
    exact le_sup_right (α := M.Sub Unit) top
  have ne' : l ≠ .last _ := ne_top_of_le_ne_top ne le
  have total : u ∈ ((X.total β).step (-θ + l)).toSubmodule :=
    X.level_mem_step_total ne' hv
  have sharp : X.level β z' k u ∈ ((X.x β z').step (-(θ + (k - l + c)))).toSubmodule :=
    X.level_mem_step_x_of_total ne ((X.total β).antitone_step (by linarith) total)
  exact le_sup_left (α := M.Sub Unit) sharp

theorem level_mul_level_mem_raising (block : ∀ γ ∈ I.support, γ ≤ β) (rise : wt I = k - l) :
    X.level β z' k * X.level β z l ∈ X.raising β z z' c I := by
  refine ⟨rise ▸ X.level_mul_level_mem_moving le one_le, fun _ => block, fun k' l' lt _ _ => ?_⟩
  obtain below | above := lt_or_ge k' k
  · simp [← mul_assoc, level_mul_level X.up_eq_up below]
  · have above : (k : ℝ) ≤ k' := mod_cast above
    have below : (l : ℝ) < l' := by linarith
    simp [mul_assoc, level_mul_level (k := l) (l := l') X.up_eq_up (mod_cast below)]

end

variable (β) in
def blockSubspaces : Sublattice (M.Sub Unit) where
  carrier := {A | ∀ γ ≠ β, ∀ u ∈ X.blockOperators γ, A.toSubmodule ∈ u.invtSubmodule}
  supClosed' A h B h' γ ne u hu :=
    A.toSubmodule_sup B ▸ u.invtSubmodule.sup_mem (h γ ne u hu) (h' γ ne u hu)
  infClosed' A h B h' γ ne u hu :=
    A.toSubmodule_inf B ▸ u.invtSubmodule.inf_mem (h γ ne u hu) (h' γ ne u hu)

theorem step_x_mem : (X.x β χ).step c ∈ X.blockSubspaces β :=
  fun γ ne _ hu => hu _ (X.splits_x γ · β χ (absurd · ne.symm)) c

theorem step_y_mem : (X.y β).step c ∈ X.blockSubspaces β :=
  fun γ _ _ hu => hu _ (X.splits_y γ · β) c

theorem step_total_mem : (X.total β).step c ∈ X.blockSubspaces β :=
  fun γ _ _ hu => hu _ (X.splits_total γ · β) c

theorem distributionsUpTo_mem : X.distributionsUpTo β χ θ ∈ X.blockSubspaces β :=
  Sublattice.inf_mem X.step_y_mem (Sublattice.sup_mem X.step_x_mem X.step_y_mem)

section

variable (z : WittIndex dep → ℕ) (ω : WittIndex dep → Fin (p ^ (S.a + 1) + 1))
  {f : WittIndex dep → Module.End K M.Carrier}

def projectedProduct :
    MultilinearMap K (fun _ : WittIndex dep => Module.End K M.Carrier) (Module.End K M.Carrier) :=
  (orderedProduct K).compLinearMap fun β => .mulLeft K (X.level β (z β) (ω β))

theorem mem_of_forall_projectedProduct_mem [DecidableEq ι] {A : Submodule K M.Carrier}
    (mem : ∀ ω, X.projectedProduct z ω f v ∈ A) : orderedProduct K f v ∈ A := by
  simpa [projectedProduct, ← LinearMap.sum_apply, ← Finset.sum_mul, X.sum_level,
    ← (orderedProduct K).map_sum fun β k => X.level β (z β) k * f β] using
    A.sum_mem fun ω (_ : ω ∈ Finset.univ) => mem ω

variable {X z ω}

theorem projectedProduct_eq_zero (zero : X.level β (z β) (ω β) * f β = 0) :
    X.projectedProduct z ω f = 0 :=
  (orderedProduct K).map_coord_zero (m := fun β => X.level β (z β) (ω β) * f β) β zero

variable (hf : ∀ β, f β ∈ X.blockOperators β)
include hf

theorem projectedProduct_mem {A B : M.Sub Unit} (hA : A ∈ X.blockSubspaces β)
    (hB : B ∈ X.blockSubspaces β)
    (maps : ∀ v ∈ A.toSubmodule, X.level β (z β) (ω β) (f β v) ∈ B.toSubmodule)
    (hv : v ∈ A.toSubmodule) : X.projectedProduct z ω f v ∈ B.toSubmodule :=
  have block (γ) := mul_mem (X.level_mem_blockOperators (z := z γ) (k := ω γ)) (hf γ)
  orderedProduct_apply_mem β (fun γ ne => ⟨hA γ ne _ (block γ), hB γ ne _ (block γ)⟩) maps hv

theorem projectedProduct_mem_step_y (hv : v ∈ X.window.toSubmodule) (β) :
    X.projectedProduct z ω f v ∈ ((X.y β).step (ω β)).toSubmodule :=
  projectedProduct_mem hf X.step_y_mem X.step_y_mem
    (fun _ hu => X.level_mem_step_y fun _ => apply_mem_step_y (hf β) hu) (mem_iInf.1 hv β)

end

theorem projectedProduct_mem_distributionsAt {w : ι → ℤ_[p]} {f ω}
    (moves : ∀ β, f β ∈ X.moving β (ξ β.1) (.ofPadicInt p K (w β.1)) c) (ne : ∀ β, ω β ≠ .last _)
    (hv : v ∈ (X.distributionsAt T ξ θ).toSubmodule) :
    X.projectedProduct (fun β => (w β.1).appr S.n) ω f v ∈
      (X.distributionsAt T (.ofPadicInt p K <| w ·) (θ + c)).toSubmodule := by
  have block (β) : f β ∈ X.blockOperators β := (moves β).1
  refine Sub.mem_inf.2 ⟨mem_iInf.2 fun β => ?weight, Sub.mem_finset_inf.2 fun β hβ => ?order⟩
  case weight =>
    exact (X.y β).antitone_step (by positivity)
      (projectedProduct_mem_step_y block (Sub.mem_inf.1 hv).1 β)
  case order =>
    refine projectedProduct_mem block X.distributionsUpTo_mem X.step_x_mem (fun m hm => ?_)
      (X.distributionsAt_le hβ hv)
    have moved : f β m ∈ (X.distributionsUpTo β (.ofPadicInt p K (w β.1)) (θ + c)).toSubmodule :=
      (moves β).2 hm
    simp only [distributionsUpTo, x_ofPadicInt] at moved ⊢
    exact X.level_mem_step_x (ne β) (mod_cast Fin.val_lt_last (ne β)) (Sub.mem_inf.1 moved).2

variable (β) in
abbrev highPart : M.Sub Unit :=
  (X.y β).step (p ^ (S.a + 1)) ⊔
    ((X.x β (lastPoint p β)).step (S.Δ - S.N) ⊔ (X.total β).step S.Δ)

abbrev highSpan : M.Sub Unit := ⨆ β, X.highPart β

end DistributionModel

end LocalComparison
