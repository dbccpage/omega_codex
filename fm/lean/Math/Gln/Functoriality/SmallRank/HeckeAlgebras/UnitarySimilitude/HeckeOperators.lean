import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Hk
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {R V : Type} [Field R] [AddCommGroup V] [Module R V]
  {ρ : Γ →* Module.End R V}

theorem mem_subgroupFixedVectors₂ {x : V} : x ∈ subgroupFixedVectors K ρ ↔ ∀ a ∈ K, ρ a x = x := by
  simp [subgroupFixedVectors, Representation.mem_invariants]

theorem fix_mul {x : V} (hx : x ∈ subgroupFixedVectors K ρ) (g : Γ) {a : Γ} (ha : a ∈ K) : ρ (g * a) x = ρ g x := by
  rw [map_mul, Module.End.mul_apply, mem_subgroupFixedVectors₂.1 hx a ha]

def sup {φ : Γ → ℤ} (hφ : HFn K φ) : Finset (Γ ⧸ K) := hφ.2.toFinset

theorem mem_sup {φ : Γ → ℤ} (hφ : HFn K φ) {δ : Γ ⧸ K} : δ ∈ sup hφ ↔ φ δ.out ≠ 0 := by
  simp [sup]

theorem hk_eq_sum_of_support_subset (φ : Γ → ℤ) (S : Finset (Γ ⧸ K)) (hS : ∀ δ ∉ S, φ δ.out = 0) :
    hk K ρ φ = ∑ δ ∈ S, φ δ.out • ρ δ.out := by
  unfold hk
  apply finsum_eq_sum_of_support_subset
  intro δ h
  by_contra h'
  exact (Function.mem_support.1 h) (by rw [hS δ h', zero_smul])

theorem hk_eq {φ : Γ → ℤ} (hφ : HFn K φ) : hk K ρ φ = ∑ δ ∈ sup hφ, φ δ.out • ρ δ.out :=
  hk_eq_sum_of_support_subset φ _ fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')

theorem hk_apply_eq_sum_of_support_subset (φ : Γ → ℤ) (S : Finset (Γ ⧸ K)) (hS : ∀ δ ∉ S, φ δ.out = 0) (x : V) :
    hk K ρ φ x = ∑ δ ∈ S, φ δ.out • ρ δ.out x := by
  rw [hk_eq_sum_of_support_subset φ S hS, LinearMap.sum_apply]; rfl

theorem term {φ : Γ → ℤ} (hφ : HFn K φ) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) (h g : Γ) :
    φ (h * (g : Γ ⧸ K).out) • ρ (g : Γ ⧸ K).out x = φ (h * g) • ρ g x := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [ha, ← mul_assoc, (hφ.1 a a.2 _).2, fix_mul hx _ a.2]

theorem phi_out {φ : Γ → ℤ} (hφ : HFn K φ) (h g : Γ) : φ (h * (g : Γ ⧸ K).out) = φ (h * g) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [ha, ← mul_assoc, (hφ.1 a a.2 _).2]

theorem smul_out (b : Γ) (δ : Γ ⧸ K) : b • δ = ((b * δ.out : Γ) : Γ ⧸ K) := by
  conv_lhs => rw [← QuotientGroup.out_eq' δ]
  rfl

theorem phi_smul {φ : Γ → ℤ} (hφ : HFn K φ) {b : Γ} (hb : b ∈ K) (δ : Γ ⧸ K) :
    φ (b • δ).out = φ δ.out := by
  rw [smul_out, ← one_mul (QuotientGroup.mk _ : Γ ⧸ K).out, phi_out hφ, one_mul, (hφ.1 b hb _).1]

theorem heckeOperator_eq_sum_representatives₄ {φ : Γ → ℤ} (hφ : HFn K φ) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) (s : Γ ⧸ K → Γ)
    (hs : ∀ δ, (s δ : Γ ⧸ K) = δ) (S : Finset (Γ ⧸ K)) (hS : ∀ δ ∉ S, φ δ.out = 0) :
    hk K ρ φ x = ∑ δ ∈ S, φ (s δ) • ρ (s δ) x := by
  rw [hk_apply_eq_sum_of_support_subset φ S hS]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have := term hφ hx 1 (s δ)
  rw [hs, one_mul, one_mul] at this
  exact this

theorem conv_eq_of (φ φ' : Γ → ℤ) (S : Finset (Γ ⧸ K)) (hS : ∀ δ ∉ S, φ δ.out = 0) (g : Γ) :
    conv K φ φ' g = ∑ δ ∈ S, φ δ.out * φ' (δ.out⁻¹ * g) := by
  unfold conv
  apply finsum_eq_sum_of_support_subset
  intro δ h
  by_contra h'
  exact (Function.mem_support.1 h) (by rw [hS δ h', zero_mul])

theorem smul_mk' (b g : Γ) : (b • (g : Γ ⧸ K)) = ((b * g : Γ) : Γ ⧸ K) := rfl

theorem mem_img {φ' : Γ → ℤ} (hφ' : HFn K φ') (b : Γ) (η : Γ ⧸ K) (h : φ' (b⁻¹ * η.out) ≠ 0) :
    η ∈ (sup hφ').image (b • ·) := by
  refine Finset.mem_image.2 ⟨((b⁻¹ * η.out : Γ) : Γ ⧸ K), (mem_sup hφ').2 ?_, ?_⟩
  · rw [← one_mul (QuotientGroup.mk _ : Γ ⧸ K).out, phi_out hφ', one_mul]; exact h
  · simp only [smul_mk', mul_inv_cancel_left, QuotientGroup.out_eq']

theorem shift {φ' : Γ → ℤ} (hφ' : HFn K φ') {x : V} (hx : x ∈ subgroupFixedVectors K ρ) (b : Γ) (T : Finset (Γ ⧸ K))
    (hT : (sup hφ').image (b • ·) ⊆ T) :
    ∑ η ∈ T, φ' (b⁻¹ * η.out) • ρ η.out x = ∑ ε ∈ sup hφ', φ' ε.out • ρ (b * ε.out) x := by
  rw [← Finset.sum_subset hT (fun η _ hη => by
    by_contra h; exact hη (mem_img hφ' b η fun h' => h (by rw [h', zero_smul])))]
  rw [Finset.sum_image (fun _ _ _ _ h => smul_left_cancel b h)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [smul_out, term hφ' hx, inv_mul_cancel_left]

theorem heckeOperator_conv {φ φ' : Γ → ℤ} (hφ : HFn K φ) (hφ' : HFn K φ') {x : V} (hx : x ∈ subgroupFixedVectors K ρ) :
    hk K ρ (conv K φ φ') x = hk K ρ φ (hk K ρ φ' x) := by
  set T := (sup hφ).biUnion fun δ => (sup hφ').image (δ.out • ·)
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  have hT : ∀ η ∉ T, conv K φ φ' η.out = 0 := by
    intro η hη
    rw [conv_eq_of φ φ' _ hA]
    refine Finset.sum_eq_zero fun δ hδ => ?_
    by_contra h
    exact hη (Finset.mem_biUnion.2 ⟨δ, hδ, mem_img hφ' _ η (right_ne_zero_of_mul h)⟩)
  rw [hk_apply_eq_sum_of_support_subset _ T hT, hk_eq hφ, LinearMap.sum_apply]
  simp_rw [conv_eq_of φ φ' _ hA, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [← Finset.smul_sum, shift hφ' hx δ.out T (fun η hη => Finset.mem_biUnion.2 ⟨δ, hδ, hη⟩),
    LinearMap.smul_apply, hk_eq hφ', LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [LinearMap.smul_apply, map_zsmul, map_mul, Module.End.mul_apply]

theorem heckeOperator_mem_fixedVectors₃ {φ : Γ → ℤ} (hφ : HFn K φ) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) : hk K ρ φ x ∈ subgroupFixedVectors K ρ := by
  refine mem_subgroupFixedVectors₂.2 fun a ha => ?_
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  set T := sup hφ ∪ (sup hφ).image (a • ·)
  have e := shift hφ hx a T Finset.subset_union_right
  simp_rw [(hφ.1 a⁻¹ (inv_mem ha) _).1] at e
  have hT := hk_apply_eq_sum_of_support_subset (ρ := ρ) φ T (fun δ h => hA δ fun h' => h (Finset.mem_union_left _ h')) x
  rw [e] at hT
  conv_lhs => rw [hk_apply_eq_sum_of_support_subset _ _ hA, map_sum]
  rw [hT]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_zsmul, map_mul, Module.End.mul_apply]
end Hk
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Hk
variable {Γ : Type} [Group Γ] {K : Subgroup Γ}

theorem conv_right {φ φ' : Γ → ℤ} (hφ' : HFn K φ') {a : Γ} (ha : a ∈ K) (g : Γ) :
    conv K φ φ' (g * a) = conv K φ φ' g := by
  unfold conv
  refine finsum_congr fun δ => ?_
  rw [← mul_assoc, (hφ'.1 a ha _).2]

theorem conv_left {φ φ' : Γ → ℤ} (hφ : HFn K φ) (hφ' : HFn K φ') {a : Γ} (ha : a ∈ K) (g : Γ) :
    conv K φ φ' (a * g) = conv K φ φ' g := by
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  rw [conv_eq_of φ φ' _ hA, conv_eq_of φ φ' _ hA]
  have ha' : a⁻¹ ∈ K := inv_mem ha
  refine Finset.sum_nbij' (a⁻¹ • ·) (a • ·) (fun δ h => ?_) (fun δ h => ?_) (fun δ _ => ?_)
    (fun δ _ => ?_) (fun δ _ => ?_)
  · rw [mem_sup, phi_smul hφ ha']; exact (mem_sup hφ).1 h
  · rw [mem_sup, phi_smul hφ ha]; exact (mem_sup hφ).1 h
  · exact smul_inv_smul a δ
  · exact inv_smul_smul a δ
  · rw [phi_smul hφ ha', smul_out]
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul K (a⁻¹ * δ.out)
    rw [hb]
    have : (a⁻¹ * δ.out * (b : Γ))⁻¹ * g = (b : Γ)⁻¹ * (δ.out⁻¹ * (a * g)) := by group
    rw [this, (hφ'.1 _ (inv_mem b.2) _).1]

def csup {φ φ' : Γ → ℤ} (hφ : HFn K φ) (hφ' : HFn K φ') : Finset (Γ ⧸ K) :=
  (sup hφ).biUnion fun δ => (sup hφ').image (δ.out • ·)

theorem conv_zero {φ φ' : Γ → ℤ} (hφ : HFn K φ) (hφ' : HFn K φ') (η : Γ ⧸ K) (hη : η ∉ csup hφ hφ') :
    conv K φ φ' η.out = 0 := by
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  rw [conv_eq_of φ φ' _ hA]
  refine Finset.sum_eq_zero fun δ hδ => ?_
  by_contra h
  exact hη (Finset.mem_biUnion.2 ⟨δ, hδ, mem_img hφ' _ η (right_ne_zero_of_mul h)⟩)

theorem conv_heckeFunction {φ φ' : Γ → ℤ} (hφ : HFn K φ) (hφ' : HFn K φ') : HFn K (conv K φ φ') :=
  ⟨fun a ha g => ⟨conv_left hφ hφ' ha g, conv_right hφ' ha g⟩,
    (csup hφ hφ').finite_toSet.subset fun η h => by
      by_contra h'; exact h (conv_zero hφ hφ' η h')⟩
end Hk
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HS
open Hk
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V}

def avg (K L : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) : Module.End ℂ V :=
  ∑ᶠ κ : K ⧸ L.subgroupOf K, ρ (κ.out : K)

theorem avg_apply {L : Subgroup Γ} [Fintype (K ⧸ L.subgroupOf K)] (x : V) :
    avg K L ρ x = ∑ κ : K ⧸ L.subgroupOf K, ρ (κ.out : K) x := by
  unfold avg
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem avg_fix {L : Subgroup Γ} [Fintype (K ⧸ L.subgroupOf K)] {x : V} (hx : x ∈ subgroupFixedVectors K ρ) :
    avg K L ρ x = (Fintype.card (K ⧸ L.subgroupOf K) : ℂ) • x := by
  rw [avg_apply]
  have h : ∀ κ : K ⧸ L.subgroupOf K, ρ (κ.out : K) x = x := fun κ => mem_subgroupFixedVectors₂.1 hx _ κ.out.2
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

theorem rho_eq {a b : Γ} (h : (a : Γ ⧸ K) = b) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) : ρ a x = ρ b x := by
  have hm : a⁻¹ * b ∈ K := QuotientGroup.eq.1 h
  have e : b = a * (a⁻¹ * b) := by group
  rw [e, fix_mul hx _ hm]

def cf (K L : Subgroup Γ) (g : Γ) (κ : K ⧸ L.subgroupOf K) : Γ ⧸ K :=
  (((κ.out : K) : Γ) * g : Γ)

def cnt (K L : Subgroup Γ) [Fintype (K ⧸ L.subgroupOf K)] (g h : Γ) : ℤ :=
  ((Finset.univ.filter fun κ : K ⧸ L.subgroupOf K => cf K L g κ = (h : Γ ⧸ K)).card : ℤ)

theorem cosetMap_smul {L : Subgroup Γ} {g : Γ} (hg : ∀ l ∈ L, g⁻¹ * l * g ∈ K) (a : K)
    (κ : K ⧸ L.subgroupOf K) : cf K L g (a • κ) = (a : Γ) • cf K L g κ := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (L.subgroupOf K) (a * κ.out)
  have e : a • κ = ((a * κ.out : K) : K ⧸ L.subgroupOf K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' κ]
    rfl
  unfold cf
  rw [e, hc, smul_mk']
  refine QuotientGroup.eq.2 ?_
  have hc' : ((c⁻¹ : L.subgroupOf K) : K).1 ∈ L := Subgroup.mem_subgroupOf.1 (c⁻¹).2
  have := hg _ hc'
  convert this using 1
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, mul_inv_rev, inv_mul_cancel_left]

variable {L : Subgroup Γ} [Fintype (K ⧸ L.subgroupOf K)] {g : Γ}

theorem cnt_right (h : Γ) {a : Γ} (ha : a ∈ K) : cnt K L g (h * a) = cnt K L g h := by
  unfold cnt
  rw [QuotientGroup.mk_mul_of_mem h ha]

theorem cnt_left (hg : ∀ l ∈ L, g⁻¹ * l * g ∈ K) {a : Γ} (ha : a ∈ K) (h : Γ) :
    cnt K L g (a * h) = cnt K L g h := by
  unfold cnt
  congr 1
  refine Finset.card_nbij' (fun κ => (⟨a, ha⟩ : K)⁻¹ • κ) (fun κ => (⟨a, ha⟩ : K) • κ) ?_ ?_ ?_ ?_
  · intro κ hκ
    have h1 : cf K L g κ = ((a * h : Γ) : Γ ⧸ K) := by simpa using hκ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [cosetMap_smul hg, h1, ← smul_mk']
    simp
  · intro κ hκ
    have h1 : cf K L g κ = (h : Γ ⧸ K) := by simpa using hκ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [cosetMap_smul hg, h1, ← smul_mk']
  · intro κ _; exact smul_inv_smul _ κ
  · intro κ _; exact inv_smul_smul _ κ

theorem heckeFunction_cosetCount (hg : ∀ l ∈ L, g⁻¹ * l * g ∈ K) : HFn K (cnt K L g) := by
  refine ⟨fun a ha h => ⟨cnt_left hg ha h, cnt_right h ha⟩, ?_⟩
  refine (Set.finite_range (cf K L g)).subset fun δ hδ => ?_
  have h0 : (Finset.univ.filter fun κ : K ⧸ L.subgroupOf K =>
      cf K L g κ = (δ.out : Γ ⧸ K)).card ≠ 0 := fun h => hδ (by simp only [cnt, h]; simp)
  obtain ⟨κ, hκ⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
  refine ⟨κ, ?_⟩
  have h1 : cf K L g κ = (δ.out : Γ ⧸ K) := by simpa using hκ
  rw [h1, QuotientGroup.out_eq']

theorem avg_hecke {x : V} (hx : x ∈ subgroupFixedVectors K ρ) :
    avg K L ρ (ρ g x) = hk K ρ (cnt K L g) x := by
  set S : Finset (Γ ⧸ K) := Finset.univ.image (cf K L g) with hS
  have h0 : ∀ δ ∉ S, cnt K L g δ.out = 0 := by
    intro δ hδ
    simp only [cnt, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, forall_true_left, QuotientGroup.out_eq']
    intro κ h
    exact hδ (Finset.mem_image.2 ⟨κ, Finset.mem_univ _, h⟩)
  rw [hk_apply_eq_sum_of_support_subset _ S h0, avg_apply,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := cf K L g)
      (fun κ _ => Finset.mem_image_of_mem _ (Finset.mem_univ κ))]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have h1 : ∀ κ ∈ Finset.univ.filter (fun κ : K ⧸ L.subgroupOf K => cf K L g κ = δ),
      ρ (κ.out : K) (ρ g x) = ρ δ.out x := by
    intro κ hκ
    have h2 : cf K L g κ = δ := by simpa using hκ
    rw [← Module.End.mul_apply, ← map_mul]
    exact rho_eq (by rw [QuotientGroup.out_eq']; exact h2) hx
  rw [Finset.sum_congr rfl h1, Finset.sum_const]
  simp only [cnt, QuotientGroup.out_eq', natCast_zsmul]
end HS
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HS
open Hk
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V}

def orb (ρ : Γ →* Module.End ℂ V) (W : Submodule ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ {z | ∃ g, ∃ x ∈ W, z = ρ g x}

def IsStableSubmodule₁₂ (ρ : Γ →* Module.End ℂ V) (M : Submodule ℂ V) : Prop := ∀ g, ∀ f ∈ M, ρ g f ∈ M

theorem le_orb (W : Submodule ℂ V) : W ≤ orb ρ W := fun x hx =>
  Submodule.subset_span ⟨1, x, hx, by simp⟩

theorem orb_st (W : Submodule ℂ V) : IsStableSubmodule₁₂ ρ (orb ρ W) := by
  intro h f hf
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, x, hx, rfl⟩ := hz
    exact Submodule.subset_span ⟨h * g, x, hx, by rw [map_mul, Module.End.mul_apply]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem orb_le {W M : Submodule ℂ V} (hM : IsStableSubmodule₁₂ ρ M) (h : W ≤ M) : orb ρ W ≤ M :=
  Submodule.span_le.2 fun _ ⟨g, x, hx, e⟩ => e ▸ hM g x (h hx)

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem fin_idx (hK : IsCompact (K : Set Γ)) {L : Subgroup Γ} (hL : IsOpen (L : Set Γ)) :
    Finite (K ⧸ L.subgroupOf K) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact Subgroup.quotient_finite_of_isOpen _ (hL.preimage continuous_subtype_val)

def cj (g : Γ) (K : Subgroup Γ) : Subgroup Γ := K.comap (MulAut.conj g⁻¹).toMonoidHom

theorem isOpen_conjSubgroup₄ (g : Γ) (hK : IsOpen (K : Set Γ)) : IsOpen (cj g K : Set Γ) := by
  have hc : Continuous fun l : Γ => g⁻¹ * l * g⁻¹⁻¹ := by fun_prop
  exact hK.preimage hc

theorem conj_mem_of_mem_conjSubgroup {g l : Γ} (h : l ∈ cj g K) : g⁻¹ * l * g ∈ K := by
  have : g⁻¹ * l * g⁻¹⁻¹ ∈ K := h
  simpa using this

variable (K ρ) in
def AveragesInSubspace (W : Submodule ℂ V) : Submodule ℂ V where
  carrier := {z | ∃ L₀ : Subgroup Γ, IsOpen (L₀ : Set Γ) ∧
    ∀ L : Subgroup Γ, IsOpen (L : Set Γ) → L ≤ L₀ → avg K L ρ z ∈ W}
  add_mem' := by
    rintro a b ⟨L₁, h₁, H₁⟩ ⟨L₂, h₂, H₂⟩
    refine ⟨L₁ ⊓ L₂, h₁.inter h₂, fun L hL hle => ?_⟩
    rw [map_add]
    exact add_mem (H₁ L hL (hle.trans inf_le_left)) (H₂ L hL (hle.trans inf_le_right))
  zero_mem' := ⟨⊤, isOpen_univ, fun L _ _ => by rw [map_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro c a ⟨L₁, h₁, H₁⟩
    exact ⟨L₁, h₁, fun L hL hle => by rw [map_smul]; exact Submodule.smul_mem _ _ (H₁ L hL hle)⟩

theorem orbitSpan_le_averagesInSubspace (hKo : IsOpen (K : Set Γ)) (hKc : IsCompact (K : Set Γ)) {W : Submodule ℂ V}
    (hW : W ≤ subgroupFixedVectors K ρ) (hst : ∀ φ, HFn K φ → ∀ x ∈ W, hk K ρ φ x ∈ W) :
    orb ρ W ≤ AveragesInSubspace K ρ W := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, x, hx, rfl⟩
  refine ⟨cj g K, isOpen_conjSubgroup₄ g hKo, fun L hL hle => ?_⟩
  haveI := fin_idx hKc hL
  letI := Fintype.ofFinite (K ⧸ L.subgroupOf K)
  have hg : ∀ l ∈ L, g⁻¹ * l * g ∈ K := fun l hl => conj_mem_of_mem_conjSubgroup (hle hl)
  rw [avg_hecke (hW hx)]
  exact hst _ (heckeFunction_cosetCount hg) x hx

theorem key (hKo : IsOpen (K : Set Γ)) (hKc : IsCompact (K : Set Γ)) {W : Submodule ℂ V}
    (hW : W ≤ subgroupFixedVectors K ρ) (hst : ∀ φ, HFn K φ → ∀ x ∈ W, hk K ρ φ x ∈ W) :
    orb ρ W ⊓ subgroupFixedVectors K ρ ≤ W := by
  rintro y ⟨hy, hf⟩
  obtain ⟨L₀, h₀, H⟩ := orbitSpan_le_averagesInSubspace hKo hKc hW hst hy
  have h := H L₀ h₀ le_rfl
  haveI := fin_idx hKc h₀
  letI := Fintype.ofFinite (K ⧸ L₀.subgroupOf K)
  haveI : Nonempty (K ⧸ L₀.subgroupOf K) := ⟨QuotientGroup.mk 1⟩
  rw [avg_fix hf] at h
  exact (W.smul_mem_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h
end HS
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace LocalHeckeLift
variable {Γ H : Type} [Group Γ] [Group H]

structure Sp (p : Γ →* H) (a : H →* Γ) (K : Subgroup Γ) (K₀ : Subgroup H) : Prop where
  pa : ∀ g, p (a g) = g
  comm : ∀ g δ, p δ = 1 → Commute (a g) δ
  aK : ∀ g ∈ K₀, a g ∈ K
  pK : ∀ δ ∈ K, p δ ∈ K₀

def up (p : Γ →* H) (a : H →* Γ) (K : Subgroup Γ) (D : H → ℤ) (δ : Γ) : ℤ :=
  if ∃ h, (a h)⁻¹ * δ ∈ K then D (p δ) else 0

variable {p : Γ →* H} {a : H →* Γ} {K : Subgroup Γ} {K₀ : Subgroup H}

theorem Sp.lp (S : Sp p a K K₀) (δ : Γ) : p ((a (p δ))⁻¹ * δ) = 1 := by
  rw [map_mul, map_inv, S.pa, inv_mul_cancel]

theorem Sp.split (S : Sp p a K K₀) (δ : Γ) : ∃ l, p l = 1 ∧ δ = a (p δ) * l :=
  ⟨_, S.lp δ, by group⟩

theorem Sp.splitK (S : Sp p a K K₀) {k : Γ} (hk : k ∈ K) : ∃ c ∈ K₀, ∃ c' ∈ K, p c' = 1 ∧ k = a c * c' :=
  ⟨p k, S.pK k hk, (a (p k))⁻¹ * k, mul_mem (inv_mem (S.aK _ (S.pK k hk))) hk, S.lp k, by group⟩

theorem Sp.ex_iff (S : Sp p a K K₀) {l : Γ} (hl : p l = 1) (h : H) :
    (∃ h', (a h')⁻¹ * (a h * l) ∈ K) ↔ l ∈ K := by
  constructor
  · rintro ⟨h', e⟩
    have e1 : p ((a h')⁻¹ * (a h * l)) = h'⁻¹ * h := by simp [S.pa, hl]
    have e2 := S.aK _ (S.pK _ e)
    rw [e1] at e2
    have : l = (a (h'⁻¹ * h))⁻¹ * ((a h')⁻¹ * (a h * l)) := by simp [map_mul, mul_assoc]
    rw [this]; exact mul_mem (inv_mem e2) e
  · intro e; exact ⟨h, by simpa using e⟩

theorem Sp.lift_apply_mul_ker (S : Sp p a K K₀) (D : H → ℤ) {l : Γ} (hl : p l = 1) (h : H) :
    up p a K D (a h * l) = if l ∈ K then D h else 0 := by
  unfold up
  by_cases e : l ∈ K
  · rw [if_pos ((S.ex_iff hl h).2 e), if_pos e, map_mul, S.pa, hl, mul_one]
  · rw [if_neg (fun x => e ((S.ex_iff hl h).1 x)), if_neg e]

theorem Sp.up_a (S : Sp p a K K₀) (D : H → ℤ) (h : H) : up p a K D (a h) = D h := by
  have := S.lift_apply_mul_ker D (map_one p) h
  rwa [mul_one, if_pos (one_mem _)] at this

theorem Sp.up_r (S : Sp p a K K₀) {D : H → ℤ} (hD : HFn K₀ D) {k : Γ} (hk : k ∈ K) (g : Γ) :
    up p a K D (g * k) = up p a K D g := by
  obtain ⟨l, hl, e⟩ := S.split g
  obtain ⟨c, hc, c', hc', h1, rfl⟩ := S.splitK hk
  have e' : g * (a c * c') = a (p g * c) * (l * c') := by
    conv_lhs => rw [e]
    rw [map_mul, mul_assoc, ← mul_assoc l, (S.comm c l hl).eq.symm]
    simp only [mul_assoc]
  rw [e', S.lift_apply_mul_ker D (by simp [hl, h1])]
  conv_rhs => rw [e]
  rw [S.lift_apply_mul_ker D hl, (hD.1 c hc _).2]
  by_cases m : l ∈ K
  · rw [if_pos (mul_mem m hc'), if_pos m]
  · rw [if_neg (fun x => m (by simpa using mul_mem x (inv_mem hc'))), if_neg m]

theorem Sp.up_l (S : Sp p a K K₀) {D : H → ℤ} (hD : HFn K₀ D) {k : Γ} (hk : k ∈ K) (g : Γ) :
    up p a K D (k * g) = up p a K D g := by
  obtain ⟨l, hl, e⟩ := S.split g
  obtain ⟨c, hc, c', hc', h1, rfl⟩ := S.splitK hk
  have e' : a c * c' * g = a (c * p g) * (c' * l) := by
    conv_lhs => rw [e]
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc c', (S.comm (p g) c' h1).eq.symm]
    simp only [mul_assoc]
  rw [e', S.lift_apply_mul_ker D (by simp [hl, h1])]
  conv_rhs => rw [e]
  rw [S.lift_apply_mul_ker D hl, (hD.1 c hc _).1]
  by_cases m : l ∈ K
  · rw [if_pos (mul_mem hc' m), if_pos m]
  · rw [if_neg (fun x => m (by simpa using mul_mem (inv_mem hc') x)), if_neg m]

def sl (a : H →* Γ) (K : Subgroup Γ) (K₀ : Subgroup H) (l : Γ) (η : H ⧸ K₀) : Γ ⧸ K :=
  ((a η.out * l : Γ) : Γ ⧸ K)

theorem Sp.conj (S : Sp p a K K₀) {l : Γ} (hl : p l = 1) (h h' : H) :
    (a h * l)⁻¹ * (a h' * l) = a (h⁻¹ * h') := by
  have : (a h * l)⁻¹ * (a h' * l) = l⁻¹ * (a (h⁻¹ * h') * l) := by
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
  rw [this, (S.comm _ l hl).eq, inv_mul_cancel_left]

theorem Sp.mk_eq (S : Sp p a K K₀) {l : Γ} (hl : p l = 1) {h h' : H}
    (e : ((a h * l : Γ) : Γ ⧸ K) = ((a h' * l : Γ) : Γ ⧸ K)) : (h : H ⧸ K₀) = h' := by
  rw [QuotientGroup.eq] at e ⊢
  rw [S.conj hl] at e
  simpa [S.pa] using S.pK _ e

theorem Sp.sl_inj (S : Sp p a K K₀) {l : Γ} (hl : p l = 1) : Function.Injective (sl a K K₀ l) := by
  intro η η' e
  have := S.mk_eq hl e
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this

theorem Sp.sl_mk (S : Sp p a K K₀) {l : Γ} (hl : p l = 1) (h : H) :
    sl a K K₀ l (h : H ⧸ K₀) = ((a h * l : Γ) : Γ ⧸ K) := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K₀ h
  unfold sl
  rw [QuotientGroup.eq, e, S.conj hl]
  simpa using S.aK _ k.2

theorem out_r {M : Type} {G : Γ → M} (hG : ∀ g, ∀ k ∈ K, G (g * k) = G g) (g : Γ) :
    G (g : Γ ⧸ K).out = G g := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [e, hG _ _ k.2]

theorem Sp.sum_sl (S : Sp p a K K₀) {M : Type} [AddCommMonoid M] {l : Γ} (hl : p l = 1) (G : Γ → M)
    (hG : ∀ g, ∀ k ∈ K, G (g * k) = G g) (hs : ∀ g, G g ≠ 0 → ∃ h, ∃ k ∈ K, g = a h * l * k) :
    ∑ᶠ δ : Γ ⧸ K, G δ.out = ∑ᶠ η : H ⧸ K₀, G (a η.out * l) := by
  have e1 : ∀ η : H ⧸ K₀, G (a η.out * l) = G (sl a K K₀ l η).out := fun η => (out_r hG _).symm
  simp_rw [e1]
  rw [← finsum_mem_range (f := fun δ : Γ ⧸ K => G δ.out) (S.sl_inj hl), ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ _ _ fun δ hδ => ?_
  simp only [Set.mem_univ, true_iff]
  obtain ⟨h, k, hk, e⟩ := hs _ hδ
  refine ⟨(h : H ⧸ K₀), ?_⟩
  rw [S.sl_mk hl, ← QuotientGroup.out_eq' δ, e, QuotientGroup.mk_mul_of_mem _ hk]

theorem Sp.heckeFunction_lift (S : Sp p a K K₀) {D : H → ℤ} (hD : HFn K₀ D) : HFn K (up p a K D) := by
  refine ⟨fun k hk g => ⟨S.up_l hD hk g, S.up_r hD hk g⟩, ?_⟩
  refine (hD.2.image (sl a K K₀ 1)).subset fun δ hδ => ?_
  have hδ' : up p a K D δ.out ≠ 0 := hδ
  have hne : ∃ h, (a h)⁻¹ * δ.out ∈ K := by
    by_contra x; exact hδ' (if_neg x)
  obtain ⟨h, hk⟩ := hne
  have e : δ = ((a h : Γ) : Γ ⧸ K) := by
    rw [← QuotientGroup.out_eq' δ, eq_comm, QuotientGroup.eq]; exact hk
  refine ⟨(h : H ⧸ K₀), ?_, ?_⟩
  · have h2 : D (h : H ⧸ K₀).out = D h := out_r (fun g k hk => (hD.1 k hk g).2) h
    show D (h : H ⧸ K₀).out ≠ 0
    rw [h2, ← S.up_a D h, ← out_r (fun g k hk => S.up_r hD hk g) (a h), ← e]
    exact hδ'
  · rw [S.sl_mk (map_one p), mul_one, e]

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V] {ρ : Γ →* Module.End R V}

theorem heckeOperator_eq_finsum {L : Type} [Group L] {U : Subgroup L} {ρ : L →* Module.End R V} {φ : L → ℤ} (hφ : HFn U φ) (x : V) :
    hk U ρ φ x = ∑ᶠ δ : L ⧸ U, φ δ.out • ρ δ.out x := by
  have hA : ∀ δ ∉ Hk.sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((Hk.mem_sup hφ).2 h')
  rw [Hk.hk_apply_eq_sum_of_support_subset φ _ hA, finsum_eq_sum_of_support_subset]
  intro δ h
  simp only [Function.mem_support] at h
  by_contra h'
  exact h (by rw [hA δ h', zero_smul])

theorem Sp.heckeOperator_lift_eq (S : Sp p a K K₀) {D : H → ℤ} (hD : HFn K₀ D) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) :
    hk K ρ (up p a K D) x = hk K₀ (ρ.comp a) D x := by
  rw [heckeOperator_eq_finsum (S.heckeFunction_lift hD), heckeOperator_eq_finsum hD,
    S.sum_sl (map_one p) (fun δ => up p a K D δ • ρ δ x) (fun g k hk => by
      simp only [S.up_r hD hk, Hk.fix_mul hx _ hk]) (fun g hg => ?_)]
  · simp only [mul_one, S.up_a, MonoidHom.comp_apply]
  · have : up p a K D g ≠ 0 := fun e => hg (by simp only [e, zero_smul])
    have hne : ∃ h, (a h)⁻¹ * g ∈ K := by
      by_contra x; exact this (if_neg x)
    obtain ⟨h, hk⟩ := hne
    exact ⟨h, _, hk, by simp⟩

end LocalHeckeLift
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace LocalHeckeLift
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ} {K : Subgroup Γ} {K₀ : Subgroup H}

theorem Sp.heckeFunction_slice (S : Sp p a K K₀) {φ : Γ → ℤ} (hφ : HFn K φ) {l : Γ} (hl : p l = 1) :
    HFn K₀ fun h => φ (a h * l) := by
  refine ⟨fun k hk g => ⟨?_, ?_⟩, ?_⟩
  · show φ (a (k * g) * l) = φ (a g * l)
    rw [map_mul, mul_assoc, (hφ.1 _ (S.aK k hk) _).1]
  · show φ (a (g * k) * l) = φ (a g * l)
    rw [map_mul, mul_assoc, (S.comm k l hl).eq, ← mul_assoc, (hφ.1 _ (S.aK k hk) _).2]
  · refine (hφ.2.preimage (S.sl_inj hl).injOn).subset fun η hη => ?_
    have hη' : φ (a η.out * l) ≠ 0 := hη
    show φ (sl a K K₀ l η).out ≠ 0
    rwa [sl, out_r (fun g k hk => (hφ.1 k hk g).2)]

theorem Sp.conv_up_l (S : Sp p a K K₀) {T : H → ℤ} (hT : HFn K₀ T) {φ : Γ → ℤ} (hφ : HFn K φ)
    (l : Γ) (h : H) :
    conv K (up p a K T) φ (a h * l) = conv K₀ T (fun h => φ (a h * l)) h := by
  unfold conv
  rw [S.sum_sl (map_one p) (fun δ => up p a K T δ * φ (δ⁻¹ * (a h * l))) (fun g k hk => ?_) (fun g hg => ?_)]
  · refine finsum_congr fun η => ?_
    simp only [mul_one, S.up_a, map_mul, map_inv, mul_assoc]
  · simp only [S.up_r hT hk, mul_inv_rev, mul_assoc, (hφ.1 _ (inv_mem hk) _).1]
  · have : up p a K T g ≠ 0 := fun e => hg (by simp only [e, zero_mul])
    have hne : ∃ h, (a h)⁻¹ * g ∈ K := by
      by_contra x; exact this (if_neg x)
    obtain ⟨h, hk⟩ := hne
    exact ⟨h, _, hk, by simp⟩

theorem Sp.conv_up_r (S : Sp p a K K₀) {T : H → ℤ} (hT : HFn K₀ T) {φ : Γ → ℤ} (hφ : HFn K φ)
    {l : Γ} (hl : p l = 1) (h : H) :
    conv K φ (up p a K T) (a h * l) = conv K₀ (fun h => φ (a h * l)) T h := by
  unfold conv
  rw [S.sum_sl hl (fun δ => φ δ * up p a K T (δ⁻¹ * (a h * l))) (fun g k hk => ?_) (fun g hg => ?_)]
  · refine finsum_congr fun η => ?_
    have e := S.conj (K := K) (K₀ := K₀) hl η.out h
    simp only [e, S.up_a]
  · rw [(hφ.1 k hk g).2, mul_inv_rev, mul_assoc, S.up_l hT (inv_mem hk)]
  · have : up p a K T (g⁻¹ * (a h * l)) ≠ 0 := fun e => hg (by simp only [e, mul_zero])
    have hne : ∃ h', (a h')⁻¹ * (g⁻¹ * (a h * l)) ∈ K := by
      by_contra x; exact this (if_neg x)
    obtain ⟨h', hk⟩ := hne
    obtain ⟨c, hc, c', hc', h1, e⟩ := S.splitK (inv_mem hk)
    refine ⟨h * c * h'⁻¹, c', hc', ?_⟩
    have e2 : g = a h * l * ((a h')⁻¹ * (g⁻¹ * (a h * l)))⁻¹ * (a h')⁻¹ := by group
    rw [e] at e2
    have c1 := (S.comm c l hl).eq
    have c2 := (S.comm h'⁻¹ c' h1).eq
    have c3 := (S.comm h'⁻¹ l hl).eq
    calc g = a h * (l * a c) * (c' * a h'⁻¹) := e2.trans (by simp only [map_inv, mul_assoc])
      _ = a h * (a c * l) * (a h'⁻¹ * c') := by rw [c1, c2]
      _ = a h * a c * (l * a h'⁻¹) * c' := by simp only [mul_assoc]
      _ = a h * a c * (a h'⁻¹ * l) * c' := by rw [c3]
      _ = _ := by simp only [map_mul, mul_assoc]

theorem Sp.conv_comm (S : Sp p a K K₀) {T : H → ℤ} (hT : HFn K₀ T) {φ : Γ → ℤ} (hφ : HFn K φ)
    (hc : ∀ D, HFn K₀ D → conv K₀ T D = conv K₀ D T) : conv K (up p a K T) φ = conv K φ (up p a K T) := by
  funext g
  obtain ⟨l, hl, e⟩ := S.split g
  rw [e, S.conv_up_l hT hφ l, S.conv_up_r hT hφ hl, hc _ (S.heckeFunction_slice hφ hl)]

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V] {ρ : Γ →* Module.End R V}

theorem Sp.heckeOperator_lift_comm (S : Sp p a K K₀) {T : H → ℤ} (hT : HFn K₀ T) {φ : Γ → ℤ} (hφ : HFn K φ)
    (hc : ∀ D, HFn K₀ D → conv K₀ T D = conv K₀ D T) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) :
    hk K ρ (up p a K T) (hk K ρ φ x) = hk K ρ φ (hk K ρ (up p a K T) x) := by
  rw [← Hk.heckeOperator_conv (S.heckeFunction_lift hT) hφ hx, ← Hk.heckeOperator_conv hφ (S.heckeFunction_lift hT) hx, S.conv_comm hT hφ hc]

section gelfand
variable {G : Type} [Group G] {U : Subgroup G}

theorem fs_aut {M : Type} [AddCommMonoid M] (σ : G ≃* G) (h1 : ∀ k ∈ U, σ k ∈ U) (h2 : ∀ k ∈ U, σ.symm k ∈ U)
    {f : G → M} (hf : ∀ g, ∀ k ∈ U, f (g * k) = f g) :
    ∑ᶠ δ : G ⧸ U, f (σ δ.out) = ∑ᶠ δ : G ⧸ U, f δ.out := by
  let e : G ⧸ U ≃ G ⧸ U :=
    { toFun := fun δ => ((σ δ.out : G) : G ⧸ U)
      invFun := fun δ => ((σ.symm δ.out : G) : G ⧸ U)
      left_inv := fun δ => by
        obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul U (σ δ.out)
        simp only [e, map_mul, MulEquiv.symm_apply_apply]
        rw [QuotientGroup.mk_mul_of_mem _ (h2 _ k.2), QuotientGroup.out_eq']
      right_inv := fun δ => by
        obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul U (σ.symm δ.out)
        simp only [e, map_mul, MulEquiv.apply_symm_apply]
        rw [QuotientGroup.mk_mul_of_mem _ (h1 _ k.2), QuotientGroup.out_eq'] }
  exact (finsum_congr fun δ => (out_r hf _).symm).trans (finsum_comp_equiv e (f := fun δ : G ⧸ U => f δ.out))

theorem fs_left {M : Type} [AddCommMonoid M] (b : G) {f : G → M} (hf : ∀ g, ∀ k ∈ U, f (g * k) = f g) :
    ∑ᶠ δ : G ⧸ U, f (b * δ.out) = ∑ᶠ δ : G ⧸ U, f δ.out := by
  refine (finsum_congr fun δ => ?_).trans
    (finsum_comp_equiv (MulAction.toPerm b : Equiv.Perm (G ⧸ U)) (f := fun δ : G ⧸ U => f δ.out))
  show _ = f (b • δ).out
  rw [Hk.smul_out, out_r hf]

theorem gelfand (τ : G → G) (hm : ∀ x y, τ (x * y) = τ y * τ x) (hi : ∀ x, τ (τ x) = x)
    (hU : ∀ k ∈ U, τ k ∈ U) (hd : ∀ g, ∃ k ∈ U, ∃ k' ∈ U, τ g = k * g * k') {φ ψ : G → ℤ} (hφ : HFn U φ)
    (hψ : HFn U ψ) : conv U φ ψ = conv U ψ φ := by
  have sym : ∀ {f : G → ℤ}, (∀ a ∈ U, ∀ g, f (a * g) = f g ∧ f (g * a) = f g) → ∀ g, f (τ g) = f g := by
    intro f hf g
    obtain ⟨k, hk, k', hk', e⟩ := hd g
    rw [e, (hf _ hk' _).2, (hf _ hk _).1]
  have h1 : τ 1 = 1 := by
    have := hm 1 1
    rw [mul_one] at this
    exact mul_left_cancel (a := τ 1) (by rw [mul_one]; exact this.symm)
  have hinv : ∀ x, τ x⁻¹ = (τ x)⁻¹ := fun x => eq_inv_of_mul_eq_one_left (by rw [← hm, mul_inv_cancel, h1])
  let σ : G ≃* G :=
    { toFun := fun g => (τ g)⁻¹
      invFun := fun g => (τ g)⁻¹
      left_inv := fun g => by simp [← hinv, hi]
      right_inv := fun g => by simp [← hinv, hi]
      map_mul' := fun x y => by simp [hm] }
  have hσ : ∀ k ∈ U, σ k ∈ U := fun k hk => inv_mem (hU k hk)
  funext g
  have hc := Hk.conv_heckeFunction hφ hψ
  rw [← sym hc.1 g]
  unfold conv
  have r1 : ∀ x, ∀ k ∈ U, (fun δ => φ δ * ψ (δ⁻¹ * τ g)) (x * k) = (fun δ => φ δ * ψ (δ⁻¹ * τ g)) x := fun x k hk => by
    simp only [(hφ.1 k hk x).2, mul_inv_rev, mul_assoc, (hψ.1 _ (inv_mem hk) _).1]
  have r2 : ∀ x, ∀ k ∈ U, (fun δ => ψ δ * φ (δ⁻¹ * g)) (x * k) = (fun δ => ψ δ * φ (δ⁻¹ * g)) x := fun x k hk => by
    simp only [(hψ.1 k hk x).2, mul_inv_rev, mul_assoc, (hφ.1 _ (inv_mem hk) _).1]
  refine (fs_aut (f := fun δ => φ δ * ψ (δ⁻¹ * τ g)) σ hσ hσ r1).symm.trans (Eq.trans (finsum_congr fun δ => ?_) (fs_left (f := fun δ => ψ δ * φ (δ⁻¹ * g)) g r2))
  show φ (τ δ.out)⁻¹ * ψ ((τ δ.out)⁻¹⁻¹ * τ g) = ψ (g * δ.out) * φ ((g * δ.out)⁻¹ * g)
  rw [inv_inv, ← hm, sym hψ.1, ← hinv, sym hφ.1, mul_comm]
  congr 2
  group

end gelfand
end LocalHeckeLift
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open LocalHeckeLift
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ} {K₁ : Subgroup Γ} {K₀ : Subgroup H}
  {L : Subgroup p.ker}

def em (a : H →* Γ) (K₁ : Subgroup Γ) (K₀ : Subgroup H) (L : Subgroup p.ker) (q : (H ⧸ K₀) × (p.ker ⧸ L)) :
    Γ ⧸ K₁ :=
  ((a q.1.out * (q.2.out : Γ) : Γ) : Γ ⧸ K₁)

theorem em_inj (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) :
    Function.Injective (em a K₁ K₀ L) := by
  rintro ⟨η, μ⟩ ⟨η', μ'⟩ e
  simp only [em] at e
  rw [QuotientGroup.eq] at e
  have hμ : p (μ.out : Γ) = 1 := μ.out.2
  have hμ' : p (μ'.out : Γ) = 1 := μ'.out.2
  have e1 : p ((a η.out * μ.out)⁻¹ * (a η'.out * μ'.out)) = η.out⁻¹ * η'.out := by
    simp [S.pa, hμ, hμ']
  have hη : η = η' := by
    have := S.pK _ e
    rw [e1] at this
    rw [← QuotientGroup.out_eq' η, ← QuotientGroup.out_eq' η', QuotientGroup.eq]
    exact this
  subst hη
  refine Prod.ext rfl ?_
  show μ = μ'
  rw [← QuotientGroup.out_eq' μ, ← QuotientGroup.out_eq' μ', QuotientGroup.eq, ← hL]
  have : (a η.out * μ.out)⁻¹ * (a η.out * μ'.out) = ((μ.out⁻¹ * μ'.out : p.ker) : Γ) := by
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, Subgroup.coe_mul, Subgroup.coe_inv]
  rwa [this] at e

theorem em_surj (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) :
    Function.Surjective (em a K₁ K₀ L) := by
  intro δ
  obtain ⟨l, hl, hg⟩ := S.split δ.out
  refine ⟨(((p δ.out : H) : H ⧸ K₀), ((⟨l, hl⟩ : p.ker) : p.ker ⧸ L)), ?_⟩
  obtain ⟨k₀, e₀⟩ := QuotientGroup.mk_out_eq_mul K₀ (p δ.out)
  obtain ⟨κ, eκ⟩ := QuotientGroup.mk_out_eq_mul L (⟨l, hl⟩ : p.ker)
  conv_rhs => rw [← QuotientGroup.out_eq' δ]
  simp only [em]
  rw [QuotientGroup.eq, e₀, eκ]
  have c' : (a k₀)⁻¹ * l = l * (a k₀)⁻¹ := by rw [← map_inv]; exact (S.comm _ l hl).eq
  have key : ∀ (h : H) (κ' : Γ), (a (h * k₀) * (l * κ'))⁻¹ * (a h * l) = κ'⁻¹ * (a k₀)⁻¹ := by
    intro h κ'
    simp only [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [c', inv_mul_cancel_left]
  have k2 := key (p δ.out) ((κ : p.ker) : Γ)
  rw [← hg] at k2
  rw [Subgroup.coe_mul, k2]
  exact mul_mem (inv_mem ((hL _).2 κ.2)) (inv_mem (S.aK _ k₀.2))

theorem em_slice {M : Type} {b : Γ → M} (hb : ∀ g, ∀ k ∈ K₁, b (g * k) = b g) (q : (H ⧸ K₀) × (p.ker ⧸ L)) :
    b (em a K₁ K₀ L q).out = b (a q.1.out * q.2.out) :=
  out_r hb _

theorem exT (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) {b : Γ → ℤ}
    (hb : ∀ g, ∀ k ∈ K₁, b (g * k) = b g) (hfin : {δ : Γ ⧸ K₁ | b δ.out ≠ 0}.Finite) :
    ∃ T : Finset (p.ker ⧸ L), ∀ μ ∉ T, ∀ h, b (a h * μ.out) = 0 := by
  let e := Equiv.ofBijective _ ⟨em_inj S hL, em_surj S hL⟩
  refine ⟨hfin.toFinset.image fun δ => (e.symm δ).2, fun μ hμ h => ?_⟩
  by_contra hne
  have h2 : b (a (h : H ⧸ K₀).out * μ.out) ≠ 0 := by
    rwa [out_r (M := ℤ) (G := fun x : H => b (a x * μ.out)) (fun g k hk => ?_) h]
    show b (a (g * k) * μ.out) = b (a g * μ.out)
    rw [map_mul, mul_assoc, (S.comm k _ μ.out.2).eq, ← mul_assoc, hb _ _ (S.aK k hk)]
  refine hμ (Finset.mem_image.2 ⟨em a K₁ K₀ L ((h : H ⧸ K₀), μ), ?_, ?_⟩)
  · rw [Set.Finite.mem_toFinset]; show b _ ≠ 0; rw [em_slice hb]; exact h2
  · show (e.symm (e _)).2 = μ; rw [Equiv.symm_apply_apply]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem hk_decomposition_along_ker (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) (ρ : Γ →* Module.End ℂ V)
    {b : Γ → ℤ} (hb : ∀ g, ∀ k ∈ K₁, b (g * k) = b g) (hfin : {δ : Γ ⧸ K₁ | b δ.out ≠ 0}.Finite)
    {x : V} (hx : x ∈ subgroupFixedVectors K₁ ρ) (T : Finset (p.ker ⧸ L)) (hT : ∀ μ ∉ T, ∀ h, b (a h * μ.out) = 0) :
    hk K₁ ρ b x = ∑ μ ∈ T, hk K₀ (ρ.comp a) (fun h => b (a h * μ.out)) (ρ μ.out x) := by
  let e := Equiv.ofBijective _ ⟨em_inj S hL, em_surj S hL⟩
  set A := hfin.toFinset.image fun δ => (e.symm δ).1
  have hA : ∀ η ∉ A, ∀ μ : p.ker ⧸ L, b (a η.out * μ.out) = 0 := by
    intro η hη μ
    by_contra h
    apply hη
    refine Finset.mem_image.2 ⟨em a K₁ K₀ L (η, μ), ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]; show b _ ≠ 0; rw [em_slice hb]; exact h
    · show (e.symm (e (η, μ))).1 = η; rw [Equiv.symm_apply_apply]
  have hS : ∀ δ ∉ (A ×ˢ T).image (em a K₁ K₀ L), b δ.out = 0 := by
    intro δ hδ
    by_contra h
    obtain ⟨⟨η, μ⟩, rfl⟩ := em_surj S hL δ
    rw [em_slice hb] at h
    exact hδ (Finset.mem_image.2 ⟨(η, μ), Finset.mem_product.2
      ⟨by_contra fun h' => h (hA η h' μ), by_contra fun h' => h (hT μ h' _)⟩, rfl⟩)
  rw [Hk.hk_apply_eq_sum_of_support_subset b _ hS, Finset.sum_image (fun q _ q' _ h => em_inj S hL h), Finset.sum_product_right]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Hk.hk_apply_eq_sum_of_support_subset _ A (fun η hη => hA η hη μ)]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hG : ∀ g, ∀ k ∈ K₁, (fun g => b g • ρ g x) (g * k) = (fun g => b g • ρ g x) g := fun g k hk => by
    simp only [hb g k hk, Hk.fix_mul hx g hk]
  have := out_r (K := K₁) (G := fun g => b g • ρ g x) hG (a η.out * μ.out)
  show b (em a K₁ K₀ L (η, μ)).out • ρ (em a K₁ K₀ L (η, μ)).out x = _
  rw [show em a K₁ K₀ L (η, μ) = ((a η.out * μ.out : Γ) : Γ ⧸ K₁) from rfl, this]
  simp only [map_mul, MonoidHom.comp_apply, Module.End.mul_apply]
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open LocalHeckeLift
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ} {K₁ : Subgroup Γ} {K₀ : Subgroup H}
  {L : Subgroup p.ker} {V : Type} [AddCommGroup V] [Module ℂ V]

def opA (ρ : Γ →* Module.End ℂ V) (T : Finset (p.ker ⧸ L)) {ι : Type} (X : p.ker ⧸ L → ι) (i : ι) :
    Module.End ℂ V :=
  ∑ μ ∈ T.filter (fun μ => X μ = i), ρ (μ.out : Γ)

theorem hk_eq_sum_image_opA (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) (ρ : Γ →* Module.End ℂ V)
    {b : Γ → ℤ} (hb : ∀ g, ∀ k ∈ K₁, b (g * k) = b g) (hfin : {δ : Γ ⧸ K₁ | b δ.out ≠ 0}.Finite)
    {x : V} (hx : x ∈ subgroupFixedVectors K₁ ρ) (T : Finset (p.ker ⧸ L)) (hT : ∀ μ ∉ T, ∀ h, b (a h * μ.out) = 0)
    {ι : Type} (X : p.ker ⧸ L → ι) (B : ι → H → ℤ) (hB : ∀ μ ∈ T, ∀ h, b (a h * μ.out) = B (X μ) h) :
    hk K₁ ρ b x = ∑ i ∈ T.image X, hk K₀ (ρ.comp a) (B i) (opA ρ T X i x) := by
  rw [hk_decomposition_along_ker S hL ρ hb hfin hx T hT,
    ← Finset.sum_fiberwise_of_maps_to (g := X) (t := T.image X) (fun μ hμ => Finset.mem_image_of_mem X hμ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [opA, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hμ
  have : (fun h => b (a h * μ.out)) = B i := funext fun h => by rw [hB μ h1 h, h2]
  rw [this]

theorem kernelSumOperator_comm (S : LocalHeckeLift.Sp p a K₁ K₀) (ρ : Γ →* Module.End ℂ V) (T : Finset (p.ker ⧸ L)) {ι : Type}
    (X : p.ker ⧸ L → ι) (i : ι) (g : H) : opA ρ T X i * ρ (a g) = ρ (a g) * opA ρ T X i := by
  rw [opA, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← map_mul, ← map_mul, (S.comm g _ μ.out.2).eq]

theorem kernelSumOperator_mem (ρ : Γ →* Module.End ℂ V) (T : Finset (p.ker ⧸ L)) {ι : Type} (X : p.ker ⧸ L → ι) (i : ι)
    {P : Submodule ℂ V} (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) {x : V} (hx : x ∈ P) : opA ρ T X i x ∈ P := by
  rw [opA, LinearMap.sum_apply]
  exact P.sum_mem fun μ _ => hP _ _ hx

theorem kernelSumOperator_mem_fixedVectors (ρ : Γ →* Module.End ℂ V) (T : Finset (p.ker ⧸ L)) {ι : Type} (X : p.ker ⧸ L → ι) (i : ι)
    (hT : ∀ k ∈ L, ∀ μ ∈ T, k • μ ∈ T) (hX : ∀ k ∈ L, ∀ μ, X (k • μ) = X μ) {x : V}
    (hx : x ∈ subgroupFixedVectors (L.map p.ker.subtype) ρ) : opA ρ T X i x ∈ subgroupFixedVectors (L.map p.ker.subtype) ρ := by
  refine Hk.mem_subgroupFixedVectors₂.2 fun k' hk' => ?_
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hk'
  rw [opA, LinearMap.sum_apply, map_sum]
  have hkm : ∀ μ, k • μ ∈ T.filter (fun μ => X μ = i) ↔ μ ∈ T.filter (fun μ => X μ = i) := by
    intro μ
    simp only [Finset.mem_filter, hX k hk]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨hT k hk μ h.1, h.2⟩⟩
    have := hT k⁻¹ (inv_mem hk) _ h.1
    rwa [inv_smul_smul] at this
  refine Finset.sum_equiv (MulAction.toPerm k) (fun μ => (hkm μ).symm) fun μ _ => ?_
  show ρ (p.ker.subtype k) (ρ (μ.out : Γ) x) = ρ ((k • μ).out : Γ) x
  obtain ⟨κ, eκ⟩ := QuotientGroup.mk_out_eq_mul L (k * μ.out)
  have hκ : ρ (((κ : L) : p.ker) : Γ) x = x := Hk.mem_subgroupFixedVectors₂.1 hx _ (Subgroup.mem_map_of_mem p.ker.subtype κ.2)
  rw [Hk.smul_out k μ, eκ, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hκ, Subgroup.coe_mul, map_mul,
    Module.End.mul_apply]
  rfl
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem finite_support_or_hk_eq_zero (ρ : Γ →* Module.End ℂ V) (φ : Γ → ℤ) :
    {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite ∨ hk K ρ φ = 0 := by
  by_cases hV : Subsingleton V
  · exact Or.inr (LinearMap.ext fun x => Subsingleton.elim _ _)
  rw [not_subsingleton_iff_nontrivial] at hV
  by_cases h : {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite
  · exact Or.inl h
  refine Or.inr (finsum_of_infinite_support fun hf => h (hf.subset fun δ hδ => ?_))
  have hδ' : φ δ.out ≠ 0 := hδ
  have hr : ρ δ.out ≠ 0 := fun e => by
    have h1 : ρ δ.out * ρ δ.out⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [e, zero_mul] at h1
    exact zero_ne_one h1
  simp only [Function.mem_support, ne_eq]
  intro e
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_zero] at e
  rcases e with e | e
  · exact hδ' (by exact_mod_cast e)
  · exact hr e

theorem hk_mem_fixK_of_biinvariant {ρ : Γ →* Module.End ℂ V} {φ : Γ → ℤ} (hφ : ∀ a ∈ K, ∀ g, φ (a * g) = φ g ∧ φ (g * a) = φ g)
    {x : V} (hx : x ∈ subgroupFixedVectors K ρ) : hk K ρ φ x ∈ subgroupFixedVectors K ρ := by
  rcases finite_support_or_hk_eq_zero (K := K) ρ φ with h | h
  · exact Hk.heckeOperator_mem_fixedVectors₃ ⟨hφ, h⟩ hx
  · rw [h, LinearMap.zero_apply]; exact Submodule.zero_mem _

theorem commute_hk_of_commute_rep (ρ : Γ →* Module.End ℂ V) (φ : Γ → ℤ) {c : Module.End ℂ V} (hc : ∀ g, c * ρ g = ρ g * c) :
    c * hk K ρ φ = hk K ρ φ * c := by
  rcases finite_support_or_hk_eq_zero (K := K) ρ φ with h | h
  · rw [Hk.hk_eq_sum_of_support_subset φ h.toFinset (fun δ hδ => by by_contra e; exact hδ (h.mem_toFinset.2 e)),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, hc]
  · rw [h, mul_zero, zero_mul]

def resRep {H : Type} [Group H] (σ : H →* Module.End ℂ W) (Q : Submodule ℂ W) (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q) :
    H →* Module.End ℂ Q where
  toFun g := (σ g).restrict (hQ g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp)

variable {H : Type} [Group H] {K₀ : Subgroup H}

theorem resRep_apply (σ : H →* Module.End ℂ W) (Q : Submodule ℂ W) (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q) (g : H)
    (x : Q) : ((resRep σ Q hQ g x : Q) : W) = σ g x := rfl

theorem mem_fix_res (σ : H →* Module.End ℂ W) (Q : Submodule ℂ W) (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q) (x : Q) :
    x ∈ subgroupFixedVectors K₀ (resRep σ Q hQ) ↔ (x : W) ∈ subgroupFixedVectors K₀ σ := by
  rw [Hk.mem_subgroupFixedVectors₂, Hk.mem_subgroupFixedVectors₂]
  exact forall₂_congr fun a _ => Subtype.ext_iff

theorem coe_heckeOperator_resRep (σ : H →* Module.End ℂ W) (Q : Submodule ℂ W) (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q) (φ : H → ℤ)
    (hf : {δ : H ⧸ K₀ | φ δ.out ≠ 0}.Finite) (x : Q) :
    ((hk K₀ (resRep σ Q hQ) φ x : Q) : W) = hk K₀ σ φ x := by
  have hS : ∀ δ ∉ hf.toFinset, φ δ.out = 0 := fun δ hδ => by by_contra e; exact hδ (hf.mem_toFinset.2 e)
  rw [Hk.hk_apply_eq_sum_of_support_subset φ _ hS, Hk.hk_apply_eq_sum_of_support_subset φ _ hS, Submodule.coe_sum]
  rfl
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ}

structure IsCommutingSplitting (p : Γ →* H) (a : H →* Γ) : Prop where
  pa : ∀ g, p (a g) = g
  comm : ∀ g δ, p δ = 1 → Commute (a g) δ

def rest (p : Γ →* H) (a : H →* Γ) (δ : Γ) : Γ := (a (p δ))⁻¹ * δ

theorem IsCommutingSplitting.p_rest (S : IsCommutingSplitting p a) (δ : Γ) : p (rest p a δ) = 1 := by
  rw [rest, map_mul, map_inv, S.pa, inv_mul_cancel]

theorem dec_rest (δ : Γ) : δ = a (p δ) * rest p a δ := by rw [rest, mul_inv_cancel_left]

theorem IsCommutingSplitting.rest_mul (S : IsCommutingSplitting p a) (δ ε : Γ) : rest p a (δ * ε) = rest p a δ * rest p a ε := by
  have c := (S.comm (p ε)⁻¹ _ (S.p_rest δ)).eq
  simp only [rest, map_mul, mul_inv_rev, map_inv] at c ⊢
  calc (a (p ε))⁻¹ * (a (p δ))⁻¹ * (δ * ε) = (a (p ε))⁻¹ * ((a (p δ))⁻¹ * δ) * ε := by group
    _ = (a (p δ))⁻¹ * δ * (a (p ε))⁻¹ * ε := by rw [c]
    _ = _ := by group

theorem IsCommutingSplitting.rest_inv (S : IsCommutingSplitting p a) (δ : Γ) : rest p a δ⁻¹ = (rest p a δ)⁻¹ := by
  have c := (S.comm (p δ) _ (S.p_rest δ)).eq
  have e : rest p a δ⁻¹ = a (p δ) * (rest p a δ)⁻¹ * (a (p δ))⁻¹ := by
    simp only [rest, map_inv, inv_inv, mul_inv_rev]; group
  rw [e]
  have c' : a (p δ) * (rest p a δ)⁻¹ = (rest p a δ)⁻¹ * a (p δ) := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, c, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [c', mul_inv_cancel_right]

theorem IsCommutingSplitting.rest_ker (S : IsCommutingSplitting p a) {l : Γ} (hl : p l = 1) : rest p a l = l := by
  rw [rest, hl, map_one, inv_one, one_mul]

theorem IsCommutingSplitting.rest_a (S : IsCommutingSplitting p a) (g : H) : rest p a (a g) = 1 := by
  rw [rest, S.pa, inv_mul_cancel]

def SplitProductSubgroup (S : IsCommutingSplitting p a) (J : Subgroup H) (M : Subgroup Γ) : Subgroup Γ where
  carrier := {δ | p δ ∈ J ∧ rest p a δ ∈ M}
  mul_mem' := fun {δ ε} hδ hε => ⟨by rw [map_mul]; exact mul_mem hδ.1 hε.1,
    by rw [S.rest_mul]; exact mul_mem hδ.2 hε.2⟩
  one_mem' := ⟨by rw [map_one]; exact one_mem _, by rw [S.rest_ker (map_one p)]; exact one_mem _⟩
  inv_mem' := fun {δ} hδ => ⟨by rw [map_inv]; exact inv_mem hδ.1, by rw [S.rest_inv]; exact inv_mem hδ.2⟩

variable (S : IsCommutingSplitting p a)

theorem mem_splitProductSubgroup {J : Subgroup H} {M : Subgroup Γ} {δ : Γ} : δ ∈ SplitProductSubgroup S J M ↔ p δ ∈ J ∧ rest p a δ ∈ M := Iff.rfl

theorem Sp_Km (J : Subgroup H) (M : Subgroup Γ) : LocalHeckeLift.Sp p a (SplitProductSubgroup S J M) J where
  pa := S.pa
  comm := S.comm
  aK g hg := ⟨by rw [S.pa]; exact hg, by rw [S.rest_a]; exact one_mem _⟩
  pK δ hδ := hδ.1

theorem mem_splitProductSubgroup_of_mem_ker {J : Subgroup H} {M : Subgroup Γ} {l : Γ} (hl : p l = 1) : l ∈ SplitProductSubgroup S J M ↔ l ∈ M := by
  rw [mem_splitProductSubgroup, hl, S.rest_ker hl]; exact ⟨fun h => h.2, fun h => ⟨one_mem _, h⟩⟩

theorem coe_mem_Km_iff (J : Subgroup H) (M : Subgroup Γ) (l : p.ker) : (l : Γ) ∈ SplitProductSubgroup S J M ↔ l ∈ M.subgroupOf p.ker := by
  rw [mem_splitProductSubgroup_of_mem_ker S l.2, Subgroup.mem_subgroupOf]

theorem eq_splitProductSubgroup {K : Subgroup Γ} {K₀ : Subgroup H} (SK : LocalHeckeLift.Sp p a K K₀) : K = SplitProductSubgroup S K₀ K := by
  ext δ
  refine ⟨fun h => ⟨SK.pK δ h, mul_mem (inv_mem (SK.aK _ (SK.pK δ h))) h⟩, fun h => ?_⟩
  rw [dec_rest (p := p) (a := a) δ]
  exact mul_mem (SK.aK _ h.1) h.2

theorem splitProductSubgroup_le {K : Subgroup Γ} {K₀ : Subgroup H} (SK : LocalHeckeLift.Sp p a K K₀) {J : Subgroup H} {M : Subgroup Γ}
    (hJ : J ≤ K₀) (hM : M ≤ K) : SplitProductSubgroup S J M ≤ K := fun δ h => by
  rw [dec_rest (p := p) (a := a) δ]
  exact mul_mem (SK.aK _ (hJ h.1)) (hM h.2)

theorem Km_le_Km {J J' : Subgroup H} {M M' : Subgroup Γ} (hJ : J ≤ J') (hM : M ≤ M') : SplitProductSubgroup S J M ≤ SplitProductSubgroup S J' M' :=
  fun _ h => ⟨hJ h.1, hM h.2⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem mem_fixedVectors_splitProductSubgroup {ρ : Γ →* Module.End ℂ V} {J : Subgroup H} {M : Subgroup Γ} {x : V} :
    x ∈ subgroupFixedVectors (SplitProductSubgroup S J M) ρ ↔ x ∈ subgroupFixedVectors J (ρ.comp a) ∧ x ∈ subgroupFixedVectors (M ⊓ p.ker) ρ := by
  simp only [Hk.mem_subgroupFixedVectors₂]
  refine ⟨fun h => ⟨fun g hg => h _ ((Sp_Km S J M).aK g hg), fun l hl => h _ ((mem_splitProductSubgroup_of_mem_ker S hl.2).2 hl.1)⟩,
    fun ⟨h1, h2⟩ δ hδ => ?_⟩
  rw [dec_rest (p := p) (a := a) δ, map_mul, Module.End.mul_apply, h2 _ ⟨hδ.2, S.p_rest δ⟩]
  exact h1 _ hδ.1

theorem isOpen_splitProductSubgroup [TopologicalSpace Γ] [TopologicalSpace H] [IsTopologicalGroup Γ] (hp : Continuous p)
    (ha : Continuous a) {J : Subgroup H} {M : Subgroup Γ} (hJ : IsOpen (J : Set H)) (hM : IsOpen (M : Set Γ)) :
    IsOpen (SplitProductSubgroup S J M : Set Γ) := by
  have hr : Continuous (rest p a) := ((ha.comp hp).inv).mul continuous_id
  exact (hJ.preimage hp).inter (hM.preimage hr)
end Cg
end UnitarySimilitudeShimura
end
end
