import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.SmoothCapDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.DimensionShifting
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.StandardResolution
noncomputable section
namespace ArtinAllFields.Cx
open Ch
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R W W' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] {X : Side p K} {S : Set (Pl K)} {A : Set (Pos K)} {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')}
  {φ : List (GA K N) → (GA K N → W) → W'} {c : Ker N N K R} {la : (Af K)ˣ → R}

namespace StandardResolution₂
open ArtinSoluble.Z.K (cob_cons cob_add cob_smul cob_zero cob_congr)

variable (X S A π) in
abbrev sys := X.sys (coef S (cong p K N) π) A

variable (X S A π π') in
structure IsLoc (T : (GA K N → W) → GA K N → W') : Prop where
  loc : ∃ φ, T = locOp S φ
  lin : LinOn (coef S (cong p K N) π) T
  mem : ∀ f ∈ coef S (cong p K N) π, T f ∈ coef S (cong p K N) π'
  null : ∀ t : List (SubspaceFlagVertex K N), ∀ f ∈ coef S (cong p K N) π, (∀ x ∈ X.alive A t, f x = 0) → ∀ x ∈ X.alive A t, T f x = 0

namespace IsLoc
variable {T : (GA K N → W) → GA K N → W'} (h : IsLoc X S A π π' T)
include h

theorem isMap : (sys X S A π).IsMap (sys X S A π') id id T where
  act _ _ := rfl
  lin _ _ := h.lin
  eqv γ _ _ f _ := by obtain ⟨φ, rfl⟩ := h.loc; ext; simp only [locOp, Side.sys_ρ, id, mul_assoc]
  sub _ _ := h.mem
  null s _ f m z := by rw [List.map_id]; exact h.null s f m z

theorem isHom : IsHom 0 ((sys X S A π).map (sys X S A π') id T) := h.isMap.isHom X.valid_sys X.valid_sys

theorem map_of {s f} (m : f ∈ coef S (cong p K N) π) : (sys X S A π).map (sys X S A π') id T (Sys.of _ s f) = Sys.of _ s (T f) := by
  rw [h.isMap.map_of m, List.map_id]

theorem zeta (z : X.IsStdZ S c la) (hA : X.IsSupp S A) (x) :
    X.zeta S c la _ ((sys X S A π).map (sys X S A π') id T x) = (sys X S A π).map _ id T (X.zeta S c la _ x) := by
  obtain ⟨φ, rfl⟩ := h.loc
  exact LinearMap.congr_fun (z.natural (.sys π A hA) (.sys π' A hA) subset_rfl h.isMap h.isMap) x

end IsLoc

theorem good {k F} (m : F ∈ coef S (cong p K N) (res S π k)) : Good S (coef S (cong p K N) π) k (val F) := good_val Lc.isOpen_cong m

theorem isLoc_D (k) : IsLoc X S A (res S π k) (res S π (k + 1)) D where
  loc := ⟨fun F => cob (F 1), by ext; simp [D, locOp]⟩
  lin := ⟨fun _ _ _ _ => funext₂ fun _ _ => cob_add, fun r _ _ => funext₂ fun _ _ => cob_smul r⟩
  mem F m := by simpa only [← val_D, uncurry_val] using (good m).cob.uncurry_mem_coef
  null _ F _ z x m := by rw [D, z x m]; exact funext fun _ => cob_zero

theorem isLoc_nil : IsLoc X S A (res S π 0) π (val · []) where
  loc := ⟨fun F => F 1 [], by ext; simp [val, locOp]⟩
  lin := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  mem _ m := (good m).mem _
  null _ _ _ z x m := congrFun (z x m) _

theorem isCap (k) : (sys X S A (res S π (k + 1))).IsCap (sys X S A π) id id k fun t F => val F (t.map fun v => X.emb v.g) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv γ t _ f _ := funext fun x => by
    have : ∀ v : SubspaceFlagVertex K N, (γ • v).g = γ * v.g := fun _ => rfl
    simp only [val, Side.sys, id, List.map_map, Function.comp_def, this, map_mul, mul_inv_rev, inv_inv, mul_assoc]
  sub _ _ _ _ _ m := (good m).mem _
  null s _ _ _ F _ z := by rw [List.map_id]; exact mem_vanish.2 fun x m => congrFun (mem_vanish.1 z x m) _

variable (X S A π) in
def U (k : ℕ) := (sys X S A (res S π (k + 1))).cap (sys X S A π) id k fun t F => val F (t.map fun v => X.emb v.g)

variable (X S A π) in
def δ (k : ℕ) := (sys X S A (res S π k)).map (sys X S A (res S π (k + 1))) id D

theorem U_of {k s F} (m : F ∈ coef S (cong p K N) (res S π (k + 1))) :
    U X S A π k (Sys.of _ s F) = Sys.of _ (s.take (s.length - k)) (val F ((s.drop (s.length - (k + 1))).map fun v => X.emb v.g)) := by
  rw [U, (isCap k).cap_of X.valid_sys X.valid_sys m, List.map_id]

theorem U_zero (x) : U X S A π 0 (δ X S A π 0 x) = Sys.map _ _ id (val · []) x := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s F m =>
    rw [δ, (isLoc_D 0).map_of m, U_of ((isLoc_D (X := X) (A := A) 0).mem F m), isLoc_nil.map_of m, val_D, Nat.sub_zero, List.take_length]
    cases s using List.reverseRecOn <;> simp [cob_cons]

theorem U_d (k : ℕ) {n : ℤ} {x} (m : x ∈ DifferentialGrading.X n) :
    U X S A π k (d x) = d (U X S A π k x) - ((n - k).negOnePow : ℤ) • U X S A π (k + 1) (δ X S A π _ x) := by
  refine sub_eq_zero.1 (Sys.mem_of_deg (S := ⊥) (U X S A π k ∘ₗ Sys.D _ -
    (Sys.D _ ∘ₗ U X S A π k - ((n - k).negOnePow : ℤ) • (U X S A π (k + 1) ∘ₗ δ X S A π _))) (fun s F m l => ?_) m)
  simp only [AddSubgroup.mem_bot, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Sys.D_apply, sub_eq_zero]
  rw [δ, (isLoc_D _).map_of m, U_of ((isLoc_D (X := X) (A := A) _).mem F m), U, (isCap k).cap_d X.valid_sys X.valid_sys m, List.map_id, val_D,
    ArtinSoluble.Z.K.cob_map]
  obtain e | e := le_total s.length (k + 1)
  · simp only [Nat.sub_eq_zero_of_le e, List.take_zero, Sys.of_nil, smul_zero]
  · rw [show n - k = (s.length - (k + 1) : ℕ) by omega, Int.coe_negOnePow_natCast]

theorem exact (k : ℕ) : LinearMap.ker (δ X S A π (k + 1)) ≤ LinearMap.range (δ X S A π k) := by
  rw [δ, (isLoc_D _).isMap.ker X.valid_sys X.valid_sys, Submodule.span_le]
  rintro _ ⟨s, F, m, z, rfl⟩
  obtain ⟨Ψ, G, e⟩ := (good m).exact
  have m' := (isLoc_D (X := X) (A := A) k).mem _ G.uncurry_mem_coef
  refine ⟨Sys.of _ s (un Ψ), ?_⟩
  rw [δ, (isLoc_D k).map_of G.uncurry_mem_coef, ← sub_add_cancel (D (un Ψ)) F, ((Sys.isCo_of _).lin s).add _ (sub_mem m' m) _ m, add_eq_right]
  refine Sys.of_null (mem_vanish.2 fun x hx => sub_eq_zero.2 (funext fun t => ?_))
  rw [← uncurry_val (D (un Ψ)), val_D, val_uncurry, ← uncurry_val F]
  exact e x (fun t => by rw [← val_D]; exact congrFun (mem_vanish.1 z x hx) _) _

theorem main (z : X.IsStdZ S c la) (hA : X.IsSupp S A) {P : Type} [AddCommGroup P] [Module R P] [DifferentialGrading P] [Module.Projective R P] (hP : IsDifferentialGraded R P)
    (k : ℕ) (ψ : P →ₗ[R] (sys X S A (res S π (k + 1))).Ch) (hψ : IsHom 0 ψ) (cl : ∀ x, δ X S A π _ (ψ x) = 0) :
    Htpy R (-k) (fun x => U X S A π k (X.zeta S c la _ (ψ x))) fun x => X.zeta S c la _ (U X S A π k (ψ x)) := by
  have Z : IsHom 0 (X.zeta S c la (sys X S A π)) := z.isHom (.sys _ A hA)
  have Z' (k) : IsHom 0 (X.zeta S c la (sys X S A (res S π k))) := z.isHom (.sys _ A hA)
  have comm (k x) : X.zeta S c la _ (δ X S A π k x) = δ X S A π k (X.zeta S c la _ x) := (isLoc_D k).zeta z hA x
  have deg (k : ℕ) : Deg (-k) (U X S A π k) := (isCap k).deg X.valid_sys X.valid_sys
  refine ((shift (C := fun k => (sys X S A (res S π k)).Ch) hP (fun _ => X.valid_sys.isDifferentialGraded₂) (δ X S A π) (fun k => (isLoc_D k).isHom)
    (fun k _ h => exact k h) (fun k => U X S A π k ∘ₗ X.zeta S c la _ - X.zeta S c la _ ∘ₗ U X S A π k)
    (fun k n x m => ?_) (fun x => ?_) (fun k n x m => ?_) k ψ hψ cl).cast (zero_sub _)).congr fun _ => (sub_zero _).symm
  all_goals simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  · exact sub_mem (deg k (add_zero n ▸ (Z' _).deg m)) (add_zero (n + -(k : ℤ)) ▸ Z.deg (deg k m))
  · rw [comm, U_zero, U_zero, isLoc_nil.zeta z hA, sub_self]
  · rw [← (Z' _).comm, U_d k ((Z' _).deg m), U_d k m, add_zero, comm, map_sub, map_zsmul, map_sub, Z.comm]
    module

variable (S φ) in
def taut (g : ℕ) (f : GA K N → W) : GA K N → List (GA K N) → W' := un fun s => if s.length = g + 1 then locCap S φ s f else 0

theorem D_taut {f g} (h : ∀ s, cob (locCap S φ · f) s = 0) : D (taut S φ g f) = 0 := by
  rw [← uncurry_val (D _), val_D, taut, val_uncurry]
  refine congrArg un (a₂ := 0) (funext fun s => ?_)
  by_cases l : s.length = g + 2
  exacts [(cob_congr fun t _ e => if_pos (by omega)).trans (h s), (cob_congr fun t _ e => if_neg (by omega)).trans cob_zero]

theorem isLoc_taut (h : X.IsSmoothCap S A (coef S (cong p K N) π) (coef S (cong p K N) π') φ) (g : ℕ) :
    IsLoc X S A π (res S π' (g + 1)) (taut S φ g) where
  loc := ⟨fun f s => if s.length = g + 1 then φ (s.map (part S)) f else 0, by ext; simp [taut, un, locOp, locCap, ite_apply, Function.comp_def]⟩
  lin := by
    refine ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩ <;> ext x s
    · by_cases l : s.length = g + 1 <;> simp [taut, un, l, (h.lin _).add a ha b hb]
    · by_cases l : s.length = g + 1 <;> simp [taut, un, l, (h.lin _).smul r a ha]
  null t f m z x hx := by ext s; simp [taut, un, ite_apply, mem_vanish.1 (h.null t _ f m z) x hx]
  mem f m := by
    refine Good.uncurry_mem_coef ⟨⟨fun s l => if_neg l, fun s => ?_, fun s => ?_, fun Y _ l => ?_⟩, m.2.2.1.mono fun y e s x => ?_,
      m.2.2.2.imp fun C k => ⟨k.1, fun x hx s => ?_⟩⟩
    · ext; simp [ite_apply, locCap, Function.comp_def, part_part]
    · split_ifs
      exacts [h.mem s f m, zero_mem _]
    · by_cases e : l.length = g + 1 <;> simp only [List.length_map, e, if_true, if_false]
      · obtain ⟨w, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn e
        simp only [List.map_ofFn]
        exact (h.smooth _ f m).comp_continuous (continuous_pi fun i => (w i).continuous)
      · exact .const _
    · simp [ite_apply, locCap, Function.comp_def, mul_assoc, e]
    · have : locCap S φ s f x = locCap S φ s 0 x := congrArg (φ _) (funext fun a => k.2 _ (by simpa [part_part, Lc.part_empty]))
      simp [ite_apply, this, (h.lin s).zero]

end StandardResolution₂

theorem Side.IsSmoothCap.htpy_zeta (h : X.IsSmoothCap S A (coef S (cong p K N) π) (coef S (cong p K N) π') φ) (z : X.IsStdZ S c la) (hA : X.IsSupp S A)
    [Module.Projective R (X.sys (coef S (cong p K N) π) A).Ch] (closed : ∀ s, ∀ f ∈ coef S (cong p K N) π, cob (locCap S φ · f) s = 0) (g : ℕ) :
    let M := (X.sys (coef S (cong p K N) π) A).cap (X.sys (coef S (cong p K N) π') A) id g (X.ratCap S φ)
    Htpy R (-g) (M ∘ X.zeta S c la _) (X.zeta S c la _ ∘ M) := by
  intro M
  have B := StandardResolution₂.isLoc_taut h g
  have e (x) : StandardResolution₂.U X S A π' g (Sys.map _ _ id (StandardResolution₂.taut S φ g) x) = M x := by
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f m =>
      rw [B.map_of m, StandardResolution₂.U_of (B.mem f m), (h.isCap g).cap_of X.valid_sys X.valid_sys m, List.map_id, StandardResolution₂.taut, StandardResolution₂.val_uncurry]
      obtain l | ⟨-, l⟩ := CapAux.faces g s
      · simp only [l, Sys.of_nil]
      · exact congrArg _ (if_pos ((List.length_map _).trans l))
  refine (StandardResolution₂.main z hA X.valid_sys.isDifferentialGraded₂ g _ B.isHom fun x => ?_).congr fun x => ?_
  · induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b, add_zero]
    | of s f m => rw [B.map_of m, StandardResolution₂.δ, (StandardResolution₂.isLoc_D _).map_of (B.mem f m), StandardResolution₂.D_taut (closed · f m), Sys.of_zero]
  · rw [B.zeta z hA, e, e]
    rfl

end ArtinAllFields.Cx
