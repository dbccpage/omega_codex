import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateDecomposition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
open Filter Topology Submodule Module Matrix Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism AnabelianReciprocityLaw.DeRham Two

variable {p g n w : ℕ} [Fact p.Prime]

theorem isCharacter_algebraMap {P : Type} [Group P] [TopologicalSpace P] {φ : P → PadicAlgCl p} (h : IsCharacter ⊤ φ) :
    IsCharacter ⊤ (algebraMap _ ℂ_[p] ∘ φ) :=
  ⟨(continuous_algebraMap _ _).comp_continuousOn h.1, fun a ha b hb => by
    simp only [Function.comp_apply, h.2 a ha b hb, map_add]⟩

def HasWeight {P : Type} [Group P] [TopologicalSpace P] (Y : Curve p (PadicAlgCl p) P) (β : P → ℂ_[p]) (w : ℕ) : Prop :=
  w = 0 ∧ β ∈ weightZero (localAut Y) ⊤ ∧ β ≠ 0 ∨ w = 1 ∧ β ∉ weightZero (localAut Y) ⊤

variable {P : ProfiniteGrp.{0}} {Y : Curve p (PadicAlgCl p) P} {β : P → ℂ_[p]}

theorem eventually_translate {c} (h : IsSemiInvariant (localAut Y) ⊤ c β) :
    ∀ᶠ σ in 𝓝 1, HodgeTate.translate Y σ β = c σ • β :=
  h.2.mono fun σ h => funext <| (localAut Y σ).surjective.forall.2 fun γ =>
    (HodgeTate.translate_apply Y σ γ).trans (h γ trivial)

theorem exists_coordinate {B : Set (P → ℂ_[p])} (independent : LinearIndepOn ℂ_[p] id B)
    (semi : ∀ b ∈ B, ∃ c, IsSemiInvariant (localAut Y) ⊤ c b) {x : (P → ℂ_[p]) →₀ ℂ_[p]} (hx : ↑x.support ⊆ B) {c}
    (mem : β ∈ x.support) (hβ : IsSemiInvariant (localAut Y) ⊤ c β) :
    ∃ ℓ : Dual ℂ_[p] (P → ℂ_[p]), ℓ (x.sum fun b r => r • b) ≠ 0 ∧
      ∀ b ∈ span ℂ_[p] B, ∀ᶠ σ in 𝓝 1, ℓ (HodgeTate.translate Y σ b) = c σ * act σ (ℓ b) := by
  obtain ⟨ℓ, zero, one⟩ := LinearMap.exists_extend_of_notMem 0 (independent.notMem_span (hx mem)) (1 : ℂ_[p])
  replace one : ℓ β = 1 := one
  replace zero {b} (hb : b ∈ B) (ne : b ≠ β) : ℓ b = 0 := LinearMap.congr_fun zero ⟨b, subset_span ⟨b, ⟨hb, ne⟩, rfl⟩⟩
  refine ⟨ℓ, ?_, fun b hb => ?_⟩
  · rw [Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem β mem fun b hb ne => by simp [zero (hx hb) ne]]
    simpa [one] using mem
  induction hb using span_induction with
  | mem b hb =>
    obtain rfl | ne := eq_or_ne b β
    · filter_upwards [eventually_translate hβ] with σ h using by simp [h, one]
    · filter_upwards [eventually_translate (semi b hb).choose_spec] with σ h using by simp [h, zero hb ne]
  | zero => exact .of_forall fun σ => by simp [show HodgeTate.translate Y σ 0 = 0 from funext fun _ => map_zero (act σ)]
  | add a b _ _ ha hb =>
    filter_upwards [ha, hb] with σ ha hb
    rw [ℓ.map_add a b, map_add, mul_add, ← ha, ← hb, ← map_add]
    exact congrArg ℓ (funext fun _ => map_add (act σ) _ _)
  | smul r b _ hb =>
    filter_upwards [hb] with σ hb
    rw [ℓ.map_smul r b, smul_eq_mul, map_mul, mul_left_comm, ← hb, ← smul_eq_mul, ← map_smul]
    exact congrArg ℓ (funext fun _ => map_mul (act σ) _ _)

variable [RiemannExistence] (tate : AxSenTate p) (hP : IsProSurfaceGroup p g P) (hg : 2 ≤ g)
include tate hP hg

theorem HasWeight.exists_dual (h : HasWeight Y β w) (hβ : IsCharacter ⊤ β) :
    ∃ ℓ : Dual ℂ_[p] (P → ℂ_[p]), ℓ β ≠ 0 ∧ ∀ b, IsCharacter ⊤ b →
      ∀ᶠ σ in 𝓝 1, ℓ (HodgeTate.translate Y σ b) = (cyclotomicValue σ ^ w)⁻¹ * act σ (ℓ b) := by
  obtain ⟨B₀, sub₀, span₀, independent₀⟩ := exists_linearIndependent ℂ_[p] {b | IsSemiInvariant (localAut Y) ⊤ 1 b}
  obtain ⟨B, sub, le, spans, independent⟩ := exists_linearIndepOn_id_extension (K := ℂ_[p]) (s := B₀) independent₀
    (Set.subset_union_left (t := {b | IsSemiInvariant (localAut Y) ⊤ (fun σ => (cyclotomicValue σ)⁻¹) b}))
  have mem {b : P → ℂ_[p]} (hb : IsCharacter ⊤ b) : b ∈ span ℂ_[p] B := by
    obtain ⟨_, _, pencil⟩ := Y.exists_isCanonicalPencil hg hP
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
      exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
    refine span_le.2 spans ?_
    rw [span_union, span₀]
    exact HodgeTate.mem_sup (Y := Y) (hP := hP) (M := whole P) T tate hb
  obtain ⟨x, hx, rfl, a, ha, semi⟩ : ∃ x : (P → ℂ_[p]) →₀ ℂ_[p], ↑x.support ⊆ B ∧ (x.sum fun b r => r • b) = β ∧
      ∃ a ∈ x.support, IsSemiInvariant (localAut Y) ⊤ (fun σ => (cyclotomicValue σ ^ w)⁻¹) a := by
    obtain ⟨rfl, zero, ne⟩ | ⟨rfl, out⟩ := h
    · obtain ⟨x, hx, rfl⟩ := mem_span_set.1 (span₀.ge zero)
      obtain ⟨a, ha⟩ := Finset.nonempty_of_sum_ne_zero ne
      exact ⟨x, hx.trans le, rfl, a, ha, by simpa [Pi.one_def] using sub₀ (hx ha)⟩
    · obtain ⟨x, hx, rfl⟩ := mem_span_set.1 (mem hβ)
      obtain ⟨a, ha, out⟩ := Set.not_subset.1 fun h => out (span₀.le (mem_span_set.2 ⟨x, h, rfl⟩))
      exact ⟨x, hx, rfl, a, ha, by simpa using (sub (hx ha)).resolve_left out⟩
  obtain ⟨ℓ, ne, h⟩ := exists_coordinate independent (fun b hb => (sub hb).elim (⟨_, sub₀ ·⟩) (⟨_, ·⟩)) hx ha semi
  exact ⟨ℓ, ne, fun b hb => h b (mem hb)⟩

theorem exists_vector {φ : Fin n → P → PadicAlgCl p} (hφ : ∀ i, IsCharacter ⊤ (φ i)) {c : Fin n → ℂ_[p]}
    (h : HasWeight Y (∑ i, c i • (algebraMap _ ℂ_[p] ∘ φ i)) w) :
    ∃ v : Fin n → ℂ_[p], v ≠ 0 ∧ ∀ᶠ σ in 𝓝 1, ∀ M : Matrix (Fin n) (Fin n) (PadicAlgCl p),
      (∀ i y, φ i (localAut Y σ y) = ∑ j, M i j * φ j y) →
      M.map (algebraMap _ ℂ_[p]) *ᵥ (act σ ∘ v) = cyclotomicValue σ ^ w • v := by
  obtain ⟨ℓ, ne, hℓ⟩ := h.exists_dual tate hP hg (.sum (fun i => isCharacter_algebraMap (hφ i)) c)
  refine ⟨fun i => ℓ (algebraMap _ ℂ_[p] ∘ φ i), fun zero => ne ?_, ?_⟩
  · simp only [map_sum, map_smul, funext_iff.1 zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  obtain ⟨e, b, dual⟩ := Y.exists_isDualBasis hP.1 ⊤
  have fixed i : ∀ᶠ σ : LocalGroup p in 𝓝 1, ∀ y, σ (φ i y) = φ i y := by
    filter_upwards [eventually_all.2 fun j => eventually_map.1 (eventually_localGalois_apply (φ i (e j)))] with σ h y
    rw [← (dual.padic (PadicAlgCl p)).eq_sum (hφ i) y trivial, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul σ _ _).trans (congrArg₂ _ (h j) (σ.commutes _))
  filter_upwards [eventually_all.2 fixed, eventually_all.2 fun i => hℓ _ (isCharacter_algebraMap (hφ i))]
    with σ fixed hℓ M hM
  funext i
  have : algebraMap _ ℂ_[p] ∘ φ i =
      ∑ j, algebraMap _ ℂ_[p] (M i j) • HodgeTate.translate Y σ (algebraMap _ ℂ_[p] ∘ φ j) := by
    refine funext ((localAut Y σ).surjective.forall.2 fun y => ?_)
    simp only [Function.comp_apply, hM, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      HodgeTate.translate_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg _ ((act_coe σ _).trans (congrArg _ (fixed j y))).symm
  rw [Pi.smul_apply, this, map_sum, Finset.smul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hℓ, smul_comm, smul_eq_mul (_ ^ w), mul_inv_cancel_left₀ (by simp [cyclotomicValue])]
  rfl

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
