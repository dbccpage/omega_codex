import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SectionAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Summands
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {R A X : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : Frame K) (hp : p ≠ 2) {η η' : Kˣ →ₜ* Rˣ} {k j : Emb p K → ℕ} {c : H η}

theorem up (η : Kˣ →ₜ* Rˣ) (k : Emb p K → ℕ) : Shift k (η * BlockBundleRank.X R (k ·)) η := BlockBundleRank.shift_iff.2 rfl

def img (η : Kˣ →ₜ* Rˣ) (k : Emb p K → ℕ) : Submodule R (H η) := LinearMap.range (F.shift (up η k))

theorem mem_img (h : Shift k η' η) : c ∈ img F η k ↔ ∃ x, F.shift h x = c := by obtain rfl := BlockBundleRank.shift_iff.1 h; rfl

theorem img_anti (h : k ≤ j) : img F η j ≤ img F η k := fun _ ⟨x, e⟩ =>
  let ⟨_, h⟩ := exists_add_of_le h; ⟨_, (F.shift_shift _ (SecAux.shift_sub (up η k) (up η j) h) _ x).trans e⟩

theorem map_wtPoly {f : R →+* A} {δ} (s : Spec f η δ) (l : IsLin p f) (k) : f (wtPoly η k) = wtPoly δ k := by simp [wtPoly, s.wt_eq l]

include hp

theorem img_add (d : ∀ σ, k σ = 0 ∨ j σ = 0) : c ∈ img F η k → c ∈ img F η j → c ∈ img F η (k + j) := by
  rintro ⟨x, rfl⟩ ⟨y, e⟩; exact SecAux.range_inf F hp _ _ _ d e.symm

theorem img_pos {s} (a : Cut (ofChar η) 0) (e : Shift (fun σ => if side σ = s then 0 else k σ) η' η) (a' : Cut (ofChar η') 0)
    (h : c ∈ pos (ofChar η) 0 s) : wtPoly η (fun σ => if side σ = s then k σ else 0) • c ∈ img F η k := by
  obtain ⟨x, -, q⟩ := (F.mul_bijOn hp (t := s) (F.isPeriod e) a' a (N := ∑ σ, k σ) (by
    rw [Matrix.det_unique, Matrix.of_apply, cmType, Finset.prod_filter]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun σ m => ?_
    by_cases z : side σ = s
    · simp [z]
    · rw [if_neg z, if_pos (Bool.eq_not.2 z)]; exact pow_dvd_pow _ (Finset.single_le_sum (by simp) m))).surjOn h
  refine img_anti F (fun σ => ?_) (img_add F hp (fun σ => ?_) (F.exists_shift_eq hp (up _ _) c) (Submodule.smul_mem _ _ ((mem_img F e).2 ⟨x, q⟩))) <;>
    by_cases z : side σ = s <;> simp [z]

variable [IsLocalRing A] {ev : X → R →+* A} {δ : X → Kˣ →ₜ* Aˣ} (sp : ∀ x, Spec (ev x) η (δ x)) (lin : ∀ x, IsLin p (ev x)) {x₀ : X}
include lin

theorem chart (o : Off (δ x₀)) : ∃ (g : R) (s : Emb p K → H η) (d : H η →ₗ[R] Emb p K → R), IsUnit (ev x₀ g) ∧ (∀ x, g • x = ∑ σ, d x σ • s σ) ∧
    ∀ x, IsUnit (ev x g) → ∃ b : Module.Basis (Emb p K) A (H (δ x)), ∀ σ, b σ = (sp x).map (s σ) := by
  obtain ⟨N, g, s, d, e, h⟩ := exists_charts hp η
  replace h x := h A _ _ (sp x) (lin x)
  obtain ⟨i, u⟩ : ∃ i, IsUnit (ev x₀ (g i)) := by
    by_contra! n
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (eq_top_mono (Ideal.span_le.2 (Set.range_subset_iff.2 n)) ((h x₀).1.1 o))
  exact ⟨g i, s i, d i, u, e i, fun x => (h x).2 i⟩

variable {N : ℕ} (nil : ∀ a : A, IsUnit a ∨ a ^ N = 0) (o : ∀ {k ξ}, Shift k ξ (δ x₀) → Off ξ)
include nil o

theorem img_of_reduced (reg : IsRegular (wtPoly η k)) (rad : ∀ a, (∀ x, ev x (wtPoly η k) = 0 → ev x a = 0) → wtPoly η k ∣ a)
    (h : ∀ x, (sp x).map c ∈ img F (δ x) k) : ∃ g, IsUnit (ev x₀ g) ∧ g • c ∈ img F η k := by
  obtain ⟨η', e⟩ := BlockBundleRank.exists_up η k
  obtain ⟨δ', sp'⟩ : ∃ δ' : X → _, ∀ x, Spec (ev x) η' (δ' x) := ⟨_, fun x => (sp x).hom.spec _⟩
  have e' x := BlockBundleRank.shift_map e (sp x) (sp' x) (lin x)
  obtain ⟨g, s, d, u, sum, bas⟩ := chart hp sp lin (o (k := 0) (ξ := δ x₀) fun _ => by simp)
  obtain ⟨g', s', d', u', sum', bas'⟩ := chart hp sp' lin (o (e' x₀))
  have inj := F.shift_injective hp e reg
  obtain ⟨Y, hY⟩ : ∃ Y : H η →ₗ[R] H η', ∀ z, F.shift e (Y z) = wtPoly η k • z := by
    choose Y hY using F.exists_shift_eq hp e
    exact ⟨⟨⟨Y, fun _ _ => inj (by simp [hY])⟩, fun a _ => inj (by simp [hY, smul_comm a])⟩, hY⟩
  have hY' z : Y (F.shift e z) = wtPoly η k • z := inj (by simp [hY])
  have this τ := rad ((g * g') ^ N * d' (Y c) τ) fun x z => by
    rw [map_mul, map_pow, map_mul]
    refine (nil _).elim (fun u => mul_eq_zero_of_right _ ?_) (mul_eq_zero_of_left · _)
    obtain ⟨b, hb⟩ := bas x (isUnit_of_mul_isUnit_left u)
    obtain ⟨b', hb'⟩ := bas' x (isUnit_of_mul_isUnit_right u)
    obtain ⟨L, hL⟩ : ∃ L : H (δ x) →ₗ[A] A, ∀ σ, L (b σ) = ev x (d' (Y (s σ)) τ) := ⟨_, b.constr_basis A _⟩
    have q z : L ((sp x).map z) = ev x (d' (Y z) τ) := (isUnit_of_mul_isUnit_left u).mul_left_cancel <| by
      have : L ((sp x).map (g • z)) = ev x (d' (Y (g • z)) τ) := by rw [sum]; simp [← hb, hL]
      simpa using this
    have : L ∘ₗ F.shift (e' x) = 0 := b'.ext fun σ => by simp [hb', ← F.map_shift (sp x) (sp' x) (lin x) e, q, hY', z]
    obtain ⟨y, hy⟩ := (mem_img F (e' x)).1 (h x)
    rw [← q, ← hy]; exact LinearMap.congr_fun this y
  choose q hq using this
  refine ⟨g * ((g * g') ^ N * g'), by simp only [map_mul, map_pow]; exact u.mul (((u.mul u').pow _).mul u'), (mem_img F e).2 ⟨g • ∑ τ, q τ • s' τ, ?_⟩⟩
  have a : wtPoly η k • ∑ τ, q τ • s' τ = Y (((g * g') ^ N * g') • c) := by
    rw [Y.map_smul, mul_smul, sum']; simp only [Finset.smul_sum, smul_smul, hq]
  replace a := congrArg (fun z => d (F.shift e z)) a
  simp only [hY] at a
  rw [LinearMap.map_smul, d.map_smul, d.map_smul] at a
  rw [LinearMap.map_smul, mul_smul, sum, sum]
  exact Finset.sum_congr rfl fun σ _ => congrArg (· • s σ) (reg.1 (congrFun a σ))

theorem img_of_points (reg : ∀ (σ : Emb p K) (i : ℕ), IsRegular (wt η σ + i) ∧ ∀ a, (∀ x, ev x (wt η σ + i) = 0 → ev x a = 0) → wt η σ + i ∣ a)
    (h : ∀ x, (sp x).map c ∈ img F (δ x) k) : ∃ g, IsUnit (ev x₀ g) ∧ g • c ∈ img F η k := by
  classical
  have this σ := img_of_reduced F hp sp lin nil o (k := Pi.single σ (k σ)) (c := c) (.prod fun τ _ => .prod fun i _ => (reg τ i).1) (by
    rw [wtPoly, Fintype.prod_eq_single σ (by simp +contextual)]
    refine fun a z => Finset.prod_dvd_of_coprime (fun i _ j _ ne => ?_) fun i m => (reg σ i).2 a fun x e => z x (by rw [map_prod, Finset.prod_eq_zero m e])
    obtain ⟨v, e⟩ := ((sub_ne_zero.2 (Nat.cast_injective.ne ne)).isUnit.map (algebraMap (PadicAlgCl p) R)).exists_left_inv
    rw [map_sub, map_natCast, map_natCast] at e
    exact ⟨v, -v, by linear_combination e⟩) fun x => img_anti F (fun τ => by by_cases e : τ = σ <;> simp [e]) (h x)
  rw [← Finset.univ_sum_single k]
  induction (Finset.univ : Finset (Emb p K)) using Finset.cons_induction with
  | empty => exact ⟨_, by simp [wtPoly], F.exists_shift_eq hp (up _ _) c⟩
  | cons σ s n ih =>
    obtain ⟨⟨g, u, a⟩, g', u', a'⟩ := And.intro (this σ) ih
    rw [Finset.sum_cons]
    refine ⟨g * g', by simp [u, u'], img_add F hp (fun τ => by by_cases e : τ = σ <;> simp [e, n]) ?_ ?_⟩
    · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ a
    · rw [mul_smul]; exact Submodule.smul_mem _ _ a'

end ArtinSoluble.L.Crys.CrystallineBlocks
