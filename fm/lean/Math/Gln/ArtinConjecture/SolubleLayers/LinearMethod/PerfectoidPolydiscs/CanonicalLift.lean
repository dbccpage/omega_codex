import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeltaOperator
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Lift
open Jacquet (Smooth unip co killed₂ rep_mul)
variable {p : ℕ} [Fact p.Prime] {K : PField p} {N : ℕ} {M M' B B' Γ : Type} [AddCommGroup M] [Module ℂ_[p] M] [AddCommGroup M']
  [Module ℂ_[p] M'] [AddCommGroup B] [Module ℂ_[p] B] [AddCommGroup B'] [Module ℂ_[p] B'] [Group Γ]

variable (K N) in
abbrev GG : Type := GL (Fin N) K × GL (Fin N) K
variable (K N) in
abbrev TT : Type := (Fin N → Kˣ) × (Fin N → Kˣ)
def inc : TT K N →* GG K N := diag.prodMap diag
theorem inc_apply (t : TT K N) : inc t = (diag t.1, diag t.2) := rfl
theorem jacquet_diag_eq_diag (t : Fin N → Kˣ) : Jacquet.diag t = diag t := rfl
@[simp] theorem det_diag (t : Fin N → Kˣ) : (diag t).det = ∏ k, t k := Units.ext (by simp)
theorem upper_diag (t : Fin N → Kˣ) : Multivectors.Upper (diag t) t := ⟨Matrix.blockTriangular_diagonal _, by simp⟩
theorem upper_one : Multivectors.Upper (1 : GL (Fin N) K) 1 := by simpa using upper_diag (1 : Fin N → Kˣ)
theorem mem_unip {g : GL (Fin N) K} : g ∈ unip N K ↔ Multivectors.Upper g 1 := by
  refine ⟨fun h => ⟨fun i j l => (h i j (le_of_lt l)).trans (if_neg (ne_of_gt l)), fun k => by simpa using h k k le_rfl⟩, fun h k l e => ?_⟩
  rcases e.eq_or_lt with rfl | e
  · simpa using h.2 l
  · rw [if_neg e.ne']; exact h.1 e

structure Stable (ρ : Representation ℂ_[p] Γ M) (ρ' : Representation ℂ_[p] Γ M') (R : M → M' → Prop) : Prop where
  add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)
  smul : ∀ {a b}, R a b → ∀ c : ℂ_[p], R (c • a) (c • b)
  act : ∀ {a b}, R a b → ∀ g, R (ρ g a) (ρ' g b)

section
variable {ρ : Representation ℂ_[p] Γ M} {ρ' : Representation ℂ_[p] Γ M'} {R : M → M' → Prop} {a : M} {b : M'}
theorem Stable.alg (h : Stable ρ ρ' R) (e : R a b) (x) : R (ρ.asAlgebraHom x a) (ρ'.asAlgebraHom x b) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simpa using h.smul e 0
  | add x y u v => simpa using h.add u v
  | single g c => simpa using h.smul (h.act e g) c
theorem Stable.comb (h : Stable ρ ρ' R) (e : R a b) (x) :
    R (Finsupp.linearCombination ℂ_[p] (ρ · a) x) (Finsupp.linearCombination ℂ_[p] (ρ' · b) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simpa using h.smul e 0
  | add x y u v => simpa using h.add u v
  | single g c => simpa using h.smul (h.act e g) c
theorem Stable.graph (f : M →ₗ[ℂ_[p]] M') (h : ∀ g a, f (ρ g a) = ρ' g (f a)) : Stable ρ ρ' fun a b => f a = b :=
  ⟨fun u v => by simp [u, v], fun u _ => by simp [u], fun u _ => by simp [h, u]⟩
end

variable (ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ)
def chr (k : Fin N) : Kˣ →* ℂ_[p] := (Units.coeHom _).comp (ε k).toMonoidHom
@[simp] theorem chr_apply (k u) : chr ε k u = ε k u := rfl
@[simp] theorem continuousCharacter_inv_apply (χ : Kˣ →ₜ* ℂ_[p]ˣ) (u) : χ⁻¹ u = (χ u)⁻¹ := rfl
abbrev Proj := Jacquet.Projector (K := K) (C := ℂ_[p]) (chr ε) (chr ε⁻¹)
def torusPairCharacter : TT K N →* ℂ_[p] where
  toFun t := (∏ k, chr ε k (t.1 k)) * ∏ k, chr ε⁻¹ k (t.2 k)
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]; ring
variable (K N) in
def T0 : Subgroup (Fin N → Kˣ) where
  carrier := {t | ∀ k, ‖(t k : K)‖ = 1}
  one_mem' _ := norm_one
  mul_mem' a b k := by rw [Pi.mul_apply, Units.val_mul, norm_mul, a, b, mul_one]
  inv_mem' a k := by rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, a, inv_one]

theorem isCompact_units [FiniteDimensional ℚ_[p] K] : IsCompact {u : Kˣ | ‖(u : K)‖ = 1} := by
  have := FiniteDimensional.proper ℚ_[p] K
  simp only [← mem_sphere_zero_iff_norm]
  exact Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere (0 : K) 1) fun x h =>
    ⟨.mk0 x (ne_zero_of_mem_unit_sphere ⟨x, h⟩), rfl⟩

variable {ε} (J : Proj ε) {ρ : Representation ℂ_[p] (GG K N) M} {ρ' : Representation ℂ_[p] (GG K N) M'}
variable (ρ) in
abbrev tor : Representation ℂ_[p] (TT K N) M := ρ.comp inc

theorem killed_le {P : Submodule ℂ_[p] M} (h : ∀ g g', Multivectors.Upper g 1 → Multivectors.Upper g' 1 → ∀ m, ρ (g, g') m - m ∈ P)
    (h' : ∀ t ∈ (T0 K N).prod (T0 K N), ∀ m, ρ (inc t) m - torusPairCharacter ε t • m ∈ P) : killed₂ (K := K) (C := ℂ_[p]) (chr ε) (chr ε⁻¹) ρ ≤ P := by
  refine sup_le (Jacquet.killed_le (fun i j l b => h _ _ (mem_unip.1 (Jacquet.elementary_mem_unipotent l b)) upper_one) fun t ht m => ?_)
    (Jacquet.killed_le (fun i j l b => h _ _ upper_one (mem_unip.1 (Jacquet.elementary_mem_unipotent l b))) fun t ht m => ?_)
  · simpa [inc_apply, torusPairCharacter, jacquet_diag_eq_diag] using h' (t, 1) ⟨ht, one_mem (T0 K N)⟩ m
  · simpa [inc_apply, torusPairCharacter, jacquet_diag_eq_diag] using h' (1, t) ⟨one_mem (T0 K N), ht⟩ m

theorem exists_stab (h : Smooth ρ) (a : M) : ∃ H : OpenSubgroup (GG K N), ∀ g ∈ H, ρ g a = a :=
  let _ := MulAction.compHom M ρ
  ⟨⟨MulAction.stabilizer (GG K N) a, Subgroup.isOpen_of_mem_nhds _ (h a)⟩, fun _ h => h⟩

theorem Stable.proj {R : M → M' → Prop} (h : Stable ρ ρ' R) (s : Smooth ρ) (s' : Smooth ρ') {a b} (e : R a b) : R (J.P ρ a) (J.P ρ' b) := by
  obtain ⟨H, u⟩ := exists_stab s a
  obtain ⟨H', v⟩ := exists_stab s' b
  obtain ⟨x, hx⟩ := J.exists_groupRing (H ⊓ H')
  rw [hx s a fun g h => u g h.1, hx s' b fun g h => v g h.2]
  exact h.comb e x

theorem exists_hecke (H : OpenSubgroup (GG K N)) (t : GG K N) : ∃ x : GG K N →₀ ℂ_[p], ∀ {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
    {ρ : Representation ℂ_[p] (GG K N) M}, Smooth ρ → ∀ v, (∀ g ∈ H, ρ g v = v) → J.P ρ (ρ t v) = Finsupp.linearCombination ℂ_[p] (ρ · v) x := by
  obtain ⟨x, hx⟩ := J.exists_groupRing (H.comap (MulAut.conj t⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj t⁻¹))
  refine ⟨x.mapDomain (· * t), fun {M _ _ ρ} s v hv => ?_⟩
  rw [hx s _ fun g hg => ?_, Finsupp.linearCombination_mapDomain]
  · simp only [Function.comp_def, rep_mul]
  · simpa using congrArg (ρ t) (hv (t⁻¹ * g * t⁻¹⁻¹) hg)

theorem proj_alg (s : Smooth ρ) (x) (m : M) : J.P ρ ((tor ρ).asAlgebraHom x (J.P ρ m)) = J.P ρ ((tor ρ).asAlgebraHom x m) := by
  refine Stable.alg (R := fun a b => J.P ρ a = J.P ρ b) ⟨fun u v => by simp only [map_add, u, v], fun u _ => by simp only [map_smul, u], fun u t => ?_⟩ (J.idem s m) x
  rw [MonoidHom.comp_apply, inc_apply, ← jacquet_diag_eq_diag, ← jacquet_diag_eq_diag, ← J.apply_diag s, u, J.apply_diag s]

theorem alg_comm (τ : Representation ℂ_[p] (TT K N) B) (x y) (b : B) :
    τ.asAlgebraHom x (τ.asAlgebraHom y b) = τ.asAlgebraHom y (τ.asAlgebraHom x b) :=
  LinearMap.congr_fun ((Commute.all x y).map τ.asAlgebraHom).eq b

variable (M B) in
structure Res (Δ : MonoidAlgebra ℂ_[p] (TT K N)) where
  ρ : Representation ℂ_[p] (GG K N) M
  τ : Representation ℂ_[p] (TT K N) B
  r : M →ₗ[ℂ_[p]] B
  smooth : Smooth ρ
  equiv : ∀ t m, r (tor ρ t m) = τ t (r m)
  triv : ∀ g g', Multivectors.Upper g 1 → Multivectors.Upper g' 1 → ∀ m, r (ρ (g, g') m) = r m
  coker : ∀ b, ∃ m, r m = τ.asAlgebraHom Δ b
  ker : ∀ m, r m = 0 → (tor ρ).asAlgebraHom Δ m ∈ co ρ {g | Multivectors.Upper g.1 1 ∧ Multivectors.Upper g.2 1}

namespace Res
variable {Δ : MonoidAlgebra ℂ_[p] (TT K N)} (X : Res M B Δ) (Y : Res M' B' Δ)

theorem r_alg (x m) : X.r ((tor X.ρ).asAlgebraHom x m) = X.τ.asAlgebraHom x (X.r m) := (Stable.graph X.r X.equiv).alg rfl x

theorem congr {m m' : M} (h : X.r m = X.r m') : J.P X.ρ ((tor X.ρ).asAlgebraHom Δ m) = J.P X.ρ ((tor X.ρ).asAlgebraHom Δ m') := by
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  rw [← map_sub]
  refine Jacquet.co_le (P := LinearMap.ker (J.P X.ρ)) (fun g hg v => ?_) (X.ker _ h)
  rw [LinearMap.sub_mem_ker_iff]
  exact J.apply_unip X.smooth (mem_unip.2 hg.1) (mem_unip.2 hg.2) v

def lift : B →ₗ[ℂ_[p]] M where
  toFun b := J.P X.ρ ((tor X.ρ).asAlgebraHom Δ (X.coker b).choose)
  map_add' a b := by
    rw [← map_add, ← map_add]
    exact X.congr J (by rw [(X.coker _).choose_spec, X.r.map_add, (X.coker _).choose_spec, (X.coker _).choose_spec, map_add])
  map_smul' c b := by
    rw [← map_smul, ← map_smul]
    exact X.congr J (by rw [(X.coker _).choose_spec, X.r.map_smul, (X.coker _).choose_spec, map_smul]; rfl)

theorem lift_eq {m b} (h : X.r m = X.τ.asAlgebraHom Δ b) : X.lift J b = J.P X.ρ ((tor X.ρ).asAlgebraHom Δ m) :=
  X.congr J ((X.coker b).choose_spec.trans h.symm)

theorem lift_fixed (b) : ∀ g ∈ J.level.prod J.level, X.ρ g (X.lift J b) = X.lift J b := fun g h => J.fixed X.smooth g.1 h.1 g.2 h.2 _

theorem lift_alg (x b) : X.lift J (X.τ.asAlgebraHom x b) = J.P X.ρ ((tor X.ρ).asAlgebraHom x (X.lift J b)) := by
  obtain ⟨m, h⟩ := X.coker b
  rw [X.lift_eq J h, proj_alg J X.smooth, alg_comm]
  exact X.lift_eq J (by rw [r_alg, h, alg_comm])

theorem lift_tor (t b) : X.lift J (X.τ t b) = J.P X.ρ (X.ρ (inc t) (X.lift J b)) := by
  simpa using X.lift_alg J (MonoidAlgebra.of _ _ t) b

structure IsHom (f : M →ₗ[ℂ_[p]] M') (g : B →ₗ[ℂ_[p]] B') : Prop where
  ρ : ∀ γ m, f (X.ρ γ m) = Y.ρ γ (f m)
  τ : ∀ t b, g (X.τ t b) = Y.τ t (g b)
  r : ∀ m, Y.r (f m) = g (X.r m)

variable {X Y} in
theorem IsHom.lift {f g} (h : X.IsHom Y f g) (b) : f (X.lift J b) = Y.lift J (g b) := by
  obtain ⟨m, e⟩ := X.coker b
  rw [X.lift_eq J e, ← J.natural X.smooth Y.smooth f fun γ _ _ => h.ρ γ,
    (Stable.graph (ρ := tor X.ρ) (ρ' := tor Y.ρ) f fun t => h.ρ (inc t)).alg rfl]
  exact (Y.lift_eq J (by rw [h.r, e, (Stable.graph g h.τ).alg rfl])).symm

theorem r_lift [FiniteDimensional ℚ_[p] K] (hε : ∀ k, IsLocallyConstant (ε k)) {b} (hb : ∀ t ∈ (T0 K N).prod (T0 K N), X.τ t b = torusPairCharacter ε t • b) :
    X.r (X.lift J b) = X.τ.asAlgebraHom Δ (X.τ.asAlgebraHom Δ b) := by
  obtain ⟨m, e⟩ := X.coker b
  rw [X.lift_eq J e, ← e, ← r_alg, eq_comm, ← LinearMap.sub_mem_ker_iff]
  have ne (t : TT K N) : torusPairCharacter ε t ≠ 0 := ((Group.isUnit t).map (torusPairCharacter ε)).ne_zero
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation ℂ_[p] ((T0 K N).prod (T0 K N)) M, ∀ t v, σ t v = (torusPairCharacter ε t.1)⁻¹ • tor X.ρ t.1 v :=
    ⟨⟨⟨fun t => (torusPairCharacter ε t.1)⁻¹ • tor X.ρ t.1, by simp⟩, fun _ _ => by simp only [Subgroup.coe_mul, map_mul, mul_inv, smul_mul_smul_comm]⟩, fun _ _ => rfl⟩
  have c0 : IsCompact (T0 K N : Set (Fin N → Kˣ)) := isCompact_pi_infinite fun _ => isCompact_units
  have : CompactSpace ((T0 K N).prod (T0 K N)) := isCompact_iff_compactSpace.1 (c0.prod c0)
  refine Jacquet.mem_of_fixed (σ := σ) (S := .univ) (fun v => IsLocallyConstant.range_finite ?_) (fun t v hv => ?_) (fun t => ?_)
    (killed_le (fun g g' h h' v => Submodule.mem_sup_left (LinearMap.sub_mem_ker_iff.2 (X.triv g g' h h' v))) (fun t ht v => ?_) (J.sub_mem X.smooth _))
  · have l1 : IsLocallyConstant (X.ρ · v) := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
      rw [← map_mul_left_nhds_one, eventually_map]
      filter_upwards [X.smooth v] with g hg; rw [rep_mul, hg]
    have l2 : IsLocallyConstant (torusPairCharacter ε) := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
      filter_upwards [eventually_all.2 fun k => ((hε k).comp_continuous ((continuous_apply k).comp continuous_fst)).eventually_eq a,
        eventually_all.2 fun k => ((hε k).comp_continuous ((continuous_apply k).comp continuous_snd)).eventually_eq a] with t u v
      simp only [Function.comp_apply] at u v
      simp [torusPairCharacter, u, v]
    simp only [hσ]
    exact (l2.comp₂ (l1.comp_continuous (Jacquet.continuous_diag.prodMap Jacquet.continuous_diag)) fun c v => c⁻¹ • v).comp_continuous continuous_subtype_val
  · rw [LinearMap.mem_ker] at hv ⊢; rw [hσ, map_smul, X.equiv, hv, map_zero, smul_zero]
  · have c (b) : X.τ t.1 (X.τ.asAlgebraHom Δ b) = X.τ.asAlgebraHom Δ (X.τ t.1 b) := by simpa using alg_comm X.τ (MonoidAlgebra.of _ _ t.1) Δ b
    have d (v) : tor X.ρ t.1 (J.P X.ρ v) = torusPairCharacter ε t.1 • J.P X.ρ v := J.eigen X.smooth _ _ t.2.1 t.2.2 v
    rw [LinearMap.sub_mem_ker_iff]
    simp only [map_sub, hσ, d, map_smul, X.equiv, r_alg, e, c, hb _ t.2, smul_sub, inv_smul_smul₀ (ne _)]
  · have := Jacquet.sub_mem_co (σ := σ) (Set.mem_univ ⟨t, ht⟩) (torusPairCharacter ε t • v)
    rw [hσ, map_smul, inv_smul_smul₀ (ne _)] at this
    exact Submodule.mem_sup_right this

def can : B →ₗ[ℂ_[p]] M := X.lift J ∘ₗ X.τ.asAlgebraHom Δ

theorem can_apply (b) : X.can J b = X.lift J (X.τ.asAlgebraHom Δ b) := rfl
theorem can_fixed (b) : ∀ g ∈ J.level.prod J.level, X.ρ g (X.can J b) = X.can J b := X.lift_fixed J _
theorem can_tor (t b) : X.can J (X.τ t b) = J.P X.ρ (X.ρ (inc t) (X.can J b)) := by
  rw [can_apply, can_apply, ← lift_tor]
  exact congrArg _ (by simpa using alg_comm X.τ Δ (MonoidAlgebra.of _ _ t) b)
variable {X Y} in
theorem IsHom.can {f g} (h : X.IsHom Y f g) (b) : f (X.can J b) = Y.can J (g b) := by
  rw [can_apply, h.lift, (Stable.graph g h.τ).alg rfl, can_apply]

theorem can_rel [FiniteDimensional ℚ_[p] K] (hε : ∀ k, IsLocallyConstant (ε k)) {R S} (hR : Stable X.ρ Y.ρ R) (hS : Stable X.τ Y.τ S)
    (res : ∀ a h b, R a h → S (X.r a) b → Y.r h = b) {s b h} (hs : ∀ t ∈ (T0 K N).prod (T0 K N), X.τ t s = torusPairCharacter ε t • s)
    (e : S s b) (ex : R (X.lift J s) h) : R (X.can J s) (Y.can J b) := by
  rw [can_apply, lift_alg, can_apply, Y.lift_eq J (res _ _ _ ex (X.r_lift J hε hs ▸ hS.alg (hS.alg e Δ) Δ))]
  exact hR.proj J X.smooth Y.smooth (Stable.alg (R := R) (ρ := tor X.ρ) (ρ' := tor Y.ρ) ⟨hR.add, hR.smul, fun h t => hR.act h (inc t)⟩ ex Δ)
end Res

def theta (i k : Fin N) (u : Kˣ) : TT K N := ((Pi.mulSingle i u)⁻¹, Pi.mulSingle k u⁻¹)

def Delta (u : Fin N → Fin N → Kˣ) (L : List (Fin N × Fin N × ℤ)) : MonoidAlgebra ℂ_[p] (TT K N) :=
  (L.map fun x => Multivectors.modul (u x.1 x.2.1 : K) ^ x.2.2 • MonoidAlgebra.of ℂ_[p] _ (theta x.1 x.2.1 (u x.1 x.2.1)) - 1).prod

def detChar (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) : GG K N →* ℂ_[p] where
  toFun g := ϑ (g.1⁻¹.det * g.2.det)
  map_one' := by simp
  map_mul' _ _ := by simp; ring
theorem detChar_apply (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (g : GG K N) : detChar ϑ g = ϑ (g.1⁻¹.det * g.2.det) := rfl
@[simp] theorem detChar_one (g : GG K N) : detChar 1 g = 1 := rfl
theorem detChar_theta (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (i k : Fin N) (u) : detChar ϑ (inc (theta i k u)) = 1 := by
  simp [detChar_apply, inc_apply, theta]
end ArtinSoluble.L.BerkovichSpaces.Lift
