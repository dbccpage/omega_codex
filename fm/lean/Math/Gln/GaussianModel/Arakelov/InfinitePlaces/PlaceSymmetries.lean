import Gln.GaussianModel.Arakelov.InfinitePlaces.ProjectionLength

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology QuaternionForms MulOpposite Matrix GaussianVarieties GaussianFoundations.Laurent
open GaussianCohomology (mrank)
open Arakelov.Transfer (size sizes gap)
open Arakelov.Transfer (Link Ruler dim)
open Arakelov.Current (Moderate)
open Arakelov.Eigen (im ops IsSub)
open Fintype (card)
open scoped Kronecker
variable {F R E Λ ι ν : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Current.Divisible τ]
  [Fintype Λ] [DecidableEq Λ] [Fintype ι] [Fintype ν] [DecidableEq ν] (𝔓 : Current.Infinite τ γ E) (φ : Qbar →+* ℂ)

theorem exists_proj (Y : Submodule Qbar (ι → Qbar)) : ∃ e : Matrix ι ι Qbar, (∀ p, e p ∈ Y) ∧ (∀ y ∈ Y, y ᵥ* e = y) ∧ ∀ p q, ‖φ (e p q)‖ ≤ 1 := by
  classical
  have b := Module.finBasis Qbar Y
  have ind : LinearIndependent Qbar fun k p => (b k).1 p := b.linearIndependent.map' Y.subtype Y.ker_subtype
  let B : Matrix ι _ Qbar := of fun p k => (b k).1 p
  obtain ⟨x₀, unit⟩ : ∃ x, IsUnit (B.submatrix x id) := by
    obtain ⟨κ, x, inj, span, free⟩ := exists_linearIndependent' Qbar B.row
    have := Fintype.ofInjective x inj
    have e := Fintype.equivFinOfCardEq (α := κ) (n := Module.finrank Qbar Y) (by
      rw [← finrank_span_eq_card free, span, ← rank_eq_finrank_span_row, ← rank_transpose, LinearIndependent.rank_matrix (M := Bᵀ) ind]; simp)
    exact ⟨x ∘ e.symm, linearIndependent_rows_iff_isUnit.1 (free.comp _ e.symm.injective)⟩
  have := Nonempty.intro x₀
  obtain ⟨x, max⟩ := Finite.exists_max fun x => ‖φ (B.submatrix x id).det‖
  have ne : IsUnit (B.submatrix x id).det := Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 unit).ne_zero (by simpa [z] using max x₀)
  let C := B * (B.submatrix x id)⁻¹
  have inj : x.Injective := fun j k e => by_contra fun n => ne.ne_zero (det_zero_of_row_eq n (congrArg B e))
  refine ⟨of fun p => ∑ k, if x k = p then Cᵀ k else 0, fun p => sum_mem fun k _ => ?_, fun y m => ?_, fun p q => ?_⟩
  · split_ifs; swap; simp
    convert Y.sum_smul_mem (t := .univ) ((B.submatrix x id)⁻¹ · k) fun j _ => (b j).2; ext; simp [C, B, mul_apply, mul_comm]
  · obtain ⟨c, rfl⟩ : ∃ c, B *ᵥ c = y := ⟨b.repr ⟨y, m⟩, funext fun p => by simpa [-Module.Basis.sum_repr, B, mulVec, dotProduct, mul_comm] using congr(($(b.sum_repr ⟨y, m⟩)).1 p)⟩
    refine .trans (b := C *ᵥ B.submatrix x id *ᵥ c) (funext fun q => ?_) (by simp [C, nonsing_inv_mul _ ne, Matrix.mul_assoc])
    simp only [vecMul, dotProduct, of_apply, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]; simp [ite_apply, mulVec, dotProduct, mul_comm (C ..)]
  obtain ⟨k, rfl⟩ | n := em (∃ k, x k = p); swap; simp_all
  have e := congrFun (det_smul_inv_vecMul_eq_cramer_transpose _ (B q) ne) k
  rw [cramer_transpose_apply, show updateRow (B.submatrix x id) k (B q) = B.submatrix (Function.update x k q) id from (Function.comp_update B ..).symm] at e
  simpa [inj.eq_iff, ← e, ne.ne_zero, ite_apply, apply_ite φ] using! max (Function.update x k q)

def proj (Y : Submodule Qbar (ι → Qbar)) := (exists_proj φ Y).choose
theorem proj_mem (Y : Submodule Qbar (ι → Qbar)) : ∀ p, proj φ Y p ∈ Y := (exists_proj φ Y).choose_spec.1
theorem vecMul_proj {Y : Submodule Qbar (ι → Qbar)} {y} : y ∈ Y → y ᵥ* proj φ Y = y := (exists_proj φ Y).choose_spec.2.1 y
theorem im_proj (Y : Submodule Qbar (ι → Qbar)) : (proj φ Y).vecMulLinear.range = Y :=
  le_antisymm ((range_vecMulLinear _).trans_le (Submodule.span_le.2 (Set.range_subset_iff.2 (proj_mem φ Y)))) fun y m => ⟨y, vecMul_proj φ m⟩

variable {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l : Λ ↪ GaussianFoundations.Site) (P : Place Λ V) (Y : ∀ i, Submodule Qbar (V i → Qbar))

theorem moderate_proj : Entries Moderate fun i => (proj φ (Y i)).map φ := fun _ m => ⟨0, m.mono fun i ⟨p, q, e⟩ => by simpa [← e] using! (exists_proj φ (Y i)).choose_spec.2.2 p q⟩

def value := (𝔓.mat l P P fun i => (proj φ (Y i)).map φ).vecMulLinear.range

variable {𝔓 φ l P Y} {Q : Place Λ W}

theorem mem_value {C} (h : Entries Moderate C) (m : ∀ᶠ i in τ.𝒰, ∀ p, C i p ∈ Submodule.span ℂ ((φ ∘ ·) '' (Y i : Set (V i → Qbar)))) (x) : x ᵥ* 𝔓.mat l Q P C ∈ value 𝔓 φ l P Y :=
  ⟨x ᵥ* 𝔓.mat l Q P C, by
    rw [vecMulLinear_apply, vecMul_vecMul, 𝔓.mat_mul h (moderate_proj φ Y)]; exact congrArg _ <| 𝔓.mat_congr (m.mono fun i m => funext fun p =>
      LinearMap.eqOn_span (f := ((proj φ (Y i)).map φ).vecMulLinear) (g := .id) (Set.forall_mem_image.2 fun y m => funext fun _ => (φ.map_vecMul ..).symm.trans congr(φ ($(vecMul_proj φ m) _))) (m p))⟩

theorem value_map {A : ∀ i, Matrix (V i) (W i) Qbar} {Z} (h : Entries Moderate (A · |>.map φ)) (m : ∀ᶠ i in τ.𝒰, ∀ y ∈ Y i, y ᵥ* A i ∈ (Z : ∀ i, Submodule Qbar _) i) :
    ∀ x ∈ value 𝔓 φ l P Y, x ᵥ* 𝔓.mat l P Q (A · |>.map φ) ∈ value 𝔓 φ l Q Z := by
  rintro _ ⟨x, rfl⟩
  rw [vecMulLinear_apply, vecMul_vecMul, 𝔓.mat_mul (moderate_proj φ Y) h]
  exact mem_value ((moderate_proj φ Y).mul h P.poly RingClosed.mul) (m.mono fun i m p => Submodule.subset_span ⟨_, m _ (proj_mem φ _ p), funext (φ.map_vecMul _ _)⟩) x

variable (𝔓 l P Q) in
theorem range_le_value {A : ∀ i, Matrix (W i) (V i) Qbar} (h : Entries Moderate (A · |>.map φ)) : (𝔓.mat l Q P (A · |>.map φ)).vecMulLinear.range ≤ value 𝔓 φ l P (A · |>.vecMulLinear.range) :=
  open Classical in fun _ ⟨x, e⟩ => e ▸ mem_value (Y := (A · |>.vecMulLinear.range)) h (.of_forall fun _ p => Submodule.subset_span ⟨_, ⟨_, single_one_vecMul p _⟩, rfl⟩) x

theorem value_mono {Z} (h : ∀ᶠ i in τ.𝒰, Y i ≤ (Z : ∀ i, Submodule Qbar _) i) : value 𝔓 φ l P Y ≤ value 𝔓 φ l P Z :=
  fun _ ⟨x, e⟩ => e ▸ mem_value (moderate_proj φ Y) (h.mono fun _ h p => Submodule.subset_span ⟨_, h (proj_mem φ _ p), rfl⟩) x

theorem value_congr {A B : ∀ i, Matrix (V i) (W i) Qbar} (h : Entries Moderate (A · |>.map φ)) (k : Entries Moderate (B · |>.map φ)) (m : ∀ᶠ i in τ.𝒰, ∀ y ∈ Y i, y ᵥ* A i = y ᵥ* B i) :
    ∀ x ∈ value 𝔓 φ l P Y, x ᵥ* 𝔓.mat l P Q (A · |>.map φ) = x ᵥ* 𝔓.mat l P Q (B · |>.map φ) := by
  rintro _ ⟨x, rfl⟩
  simp only [vecMulLinear_apply, vecMul_vecMul, 𝔓.mat_mul (moderate_proj φ Y), h, k, ← Matrix.map_mul]
  exact congrArg _ (𝔓.mat_congr (m.mono fun _ m => congrArg (map · φ) (funext fun p => m _ (proj_mem φ _ p))))

theorem mrank_map_le {A : ∀ i, Matrix (V i) (W i) Qbar} (h : Entries Moderate (A · |>.map φ)) :
    mrank (𝔓.mat l P Q (A · |>.map φ)) ≤ Transfer.share (card Λ) fun i => (A i).vecMulLinear.range := le_of_forall_gt_imp_ge_of_dense fun _ lt =>
  𝔓.mrank_le h (((Transfer.tendsto_share Q _).eventually_le_const lt).mono fun i h => by
    rw [GaussianVarieties.Transfer.rank_map, GaussianVarieties.Transfer.rank_rows]; exact (div_le_iff₀ (by have := τ.N_pos i; positivity)).1 h)

theorem moderate_map {A : ∀ i, Matrix (V i) (W i) Qbar} (h : Entries RankTwoForms.Planes.Adm A) (σ : Qbar →+* Qbar) : Entries Moderate (A · |>.map ((algebraMap Qbar ℂ).comp σ)) :=
  h.map _ fun h => Current.moderate (admissible_iff_adm.1 ((admissible_iff_adm.2 h).map σ))

variable {J : Type} {κ : J → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

structure Fall (emb : J → F →+* Eᵐᵒᵖ) (ν : Type) [Fintype ν] [DecidableEq ν] (κ : J → Type) [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] where
  ℱ : Filter (∀ j, Matrix ν ν F →+* Matrix (ν × κ j) (ν × κ j) Eᵐᵒᵖ)
  neBot : ℱ.NeBot
  near : ∀ ε > 0, ∀ᶠ r in ℱ, ∀ j, ∃ X : (Matrix (ν × κ j) (ν × κ j) Eᵐᵒᵖ)ˣ, Near ε X.1 ∧ Near ε X⁻¹.1 ∧ ∀ y, r j y * X.1 = X.1 * y.map (emb j) ⊗ₖ 1

variable (𝔓 J) in
structure PlaceSymmetryFamily where
  q : J → ℕ+
  gal : J → Qbar ≃+* Qbar
  act : J → F →ₒ F
  const (j t) : act j (γ.const t) = γ.const t
  emb : J → F →+* Eᵐᵒᵖ
  same {ι : Type} [Fintype ι] [DecidableEq ι] (y : Matrix ι ι F) (A t) : ∃ c, ∀ j, level (im (y.map (emb j))) A (q j * t) = q j * c
  scale {s t} : s < t → ∀ e : GaussianFoundations.Site ↪ GaussianFoundations.Site, ∃ y, Lies (.range e) y ∧ ∀ j, Within (q j * s) (q j * t) (𝔓.real.coef (act j y)).unop
  base (ν : Type) [Fintype ν] [DecidableEq ν] [Nonempty ν] {Λ : Type} [Fintype Λ] [DecidableEq Λ] (l : Λ ↪ GaussianFoundations.Site) {U} {β : ℕ+} (ι : ∀ j, Link τ U (β * q j)) : ¬U.free →
    ∃ 𝔉 : Fall emb ν fun j => Λ → Fin (β * q j), (∀ y, (fun j => scalar _ (𝔓.real.coef (act j y))) ∈ ops 𝔉.ℱ) ∧
      ∀ Y, (Transfer.pascal Qbar ν Λ U).Mem Y → IsSub 𝔉.ℱ fun j => value 𝔓 ((algebraMap Qbar ℂ).comp (gal j)) l ((ι j).place Λ ν) (Y <| ι j ·)

end Arakelov.Arch
