import Gln.ArtinConjecture.AllFields.Chains.Index
import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.GroupChains
noncomputable section
open scoped Classical
open CategoryTheory
namespace ArtinAllFields.Ch.Bar
open Top.HomotopyCayleyHamilton Sys
variable {R Γ I A V : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V] {n : ℕ}

def cls (ρ : Representation R Γ V) (x : Fin (n + 1) → Γ) : V →ₗ[R] (Fin n → Γ) →₀ V :=
  Finsupp.lsingle (fun i => (x i.castSucc)⁻¹ * x i.succ) ∘ₗ ρ (x 0)⁻¹

variable {ρ : Representation R Γ V}

theorem cls_apply (x : Fin (n + 1) → Γ) (a : V) : cls ρ x a = .single (fun i => (x i.castSucc)⁻¹ * x i.succ) (ρ (x 0)⁻¹ a) := rfl

theorem cls_mul (γ : Γ) (x : Fin (n + 1) → Γ) (a : V) : cls ρ (fun i => γ * x i) (ρ γ a) = cls ρ x a := by
  simp [cls_apply, mul_assoc]

theorem cls_partialProd (g : Fin n → Γ) (a : V) : cls ρ (Fin.partialProd g) a = .single g a := by
  simp [cls_apply, Fin.partialProd_right_inv]

theorem dd_cls_eq_alternating_sum (x : Fin (n + 2) → Γ) (a : V) :
    dd ρ (n + 1) n (cls ρ x a) = ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.1 • cls ρ (fun i => x (j.succAbove i)) a := by
  obtain ⟨γ, g, rfl⟩ : ∃ γ g, (fun i => γ * Fin.partialProd g i) = x := ⟨_, _, Fin.partialProd_left_inv x⟩
  obtain ⟨a, rfl⟩ : ∃ b, ρ γ b = a := ⟨ρ γ⁻¹ a, by simp⟩
  simp only [cls_mul]
  rw [cls_partialProd, groupBoundary_single, Fin.sum_univ_succ (n := n + 1)]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul, Fin.zero_succAbove, cls_apply, Fin.succ_castSucc, Fin.partialProd_right_inv]
    rw [Fin.partialProd_succ]; simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cls_apply, Fin.succ_succAbove_succ, Fin.inv_partialProd_mul_eq_contractNth]
    simp

structure IsConst (Φ : Sys R Γ I A) (ρ : Representation R Γ V) (e : V →ₗ[R] A) (fr : I → Γ) : Prop where
  act_one : ∀ i, Φ.act 1 i = i
  act_mul : ∀ γ γ' i, Φ.act (γ * γ') i = Φ.act γ (Φ.act γ' i)
  fr_act : ∀ γ i, fr (Φ.act γ i) = γ * fr i
  lin : ∀ γ, IsLinearMap R (Φ.ρ γ)
  ρ_one : ∀ a, Φ.ρ 1 a = a
  ρ_mul : ∀ γ γ' a, Φ.ρ (γ * γ') a = Φ.ρ γ (Φ.ρ γ' a)
  inj : Function.Injective e
  sub : ∀ s a, a ∈ Φ.sub s ↔ ∃ b, e b = a
  null : ∀ s, ∀ a ∈ Φ.null s, a = 0
  eqv : ∀ γ b, Φ.ρ γ (e b) = e (ρ γ b)

variable {Φ : Sys R Γ I A} {e : V →ₗ[R] A} {fr : I → Γ}

variable (ρ fr) in
def barClassOfList (n : ℕ) (s : List I) : V →ₗ[R] (Fin n → Γ) →₀ V := if h : s.length = n + 1 then cls ρ fun i => fr s[i] else 0

theorem barClassOfList_ofFn (x : Fin (n + 1) → I) : barClassOfList ρ fr n (.ofFn x) = cls ρ fun i => fr (x i) := by
  simp [barClassOfList, -List.ofFn_succ]

variable (Φ ρ e fr) in
def toBar (n : ℕ) : Φ.Ch →ₗ[R] (Fin n → Γ) →₀ V := Φ.desc fun s a => barClassOfList ρ fr n s (Function.invFun e a)

namespace IsConst
variable (h : IsConst Φ ρ e fr)
include h

theorem mem (s b) : e b ∈ Φ.sub s := (h.sub _ _).2 ⟨b, rfl⟩

theorem inv (b) : Function.invFun e (e b) = b := Function.leftInverse_invFun h.inj b

theorem all {s} {P : A → Prop} : (∀ a ∈ Φ.sub s, P a) ↔ ∀ b, P (e b) := by simp [h.sub]

theorem valid : Φ.Valid where
  act_one := h.act_one
  act_mul := h.act_mul
  free γ i k := by simpa [k] using h.fr_act γ i
  lin := h.lin
  ρ_one := h.ρ_one
  ρ_mul := h.ρ_mul
  sub_anti _ _ _ _ _ m := (h.sub _ _).2 ((h.sub _ _).1 m)
  null_anti _ _ _ _ _ m := h.null _ _ m ▸ zero_mem _
  sub_act _ _ := h.all.2 fun _ => h.eqv _ _ ▸ h.mem _ _
  null_act γ _ _ m := by rw [h.null _ _ m, (h.lin γ).map_zero]; exact zero_mem _

theorem toBar_of (s b) : toBar ρ Φ e fr n (Φ.of s (e b)) = barClassOfList ρ fr n s b := by
  refine (IsCo.desc_of ⟨by simp [barClassOfList], fun s => ⟨?_, ?_⟩, fun s a _ m => ?_, fun γ s => h.all.2 fun b _ => ?_⟩ (h.mem s b)).trans (by rw [h.inv])
  · exact h.all.2 fun a => h.all.2 fun b => by rw [← e.map_add, h.inv, h.inv, h.inv, map_add]
  · exact fun r => h.all.2 fun a => by rw [← e.map_smul, h.inv, h.inv, map_smul]
  · rw [h.null s a m, ← e.map_zero, h.inv, map_zero]
  · rw [h.eqv, h.inv, h.inv]
    by_cases l : s.length = n + 1 <;> simp [barClassOfList, l, h.fr_act, cls_mul]

theorem toBar_eq_zero {m : ℤ} {x : Φ.Ch} (hx : x ∈ DifferentialGrading.X m) (ne : m ≠ n) : toBar ρ Φ e fr n x = 0 :=
  mem_of_deg (toBar ρ Φ e fr n) (S := ⊥) (fun s => h.all.2 fun b l => by
    rw [h.toBar_of, barClassOfList, dif_neg (by omega)]; rfl) hx

theorem ext_deg {M : Type} [AddCommGroup M] [Module R M] (f g : Φ.Ch →ₗ[R] M)
    (k : ∀ (x : Fin (n + 1) → I) b, f (Φ.of (.ofFn x) (e b)) = g (Φ.of (.ofFn x) (e b))) {x} (hx : x ∈ DifferentialGrading.X (n : ℤ)) : f x = g x :=
  sub_eq_zero.1 <| mem_of_deg (f - g) (S := ⊥) (fun s => h.all.2 fun b l => by
    obtain ⟨x, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn (s := s) (d := n + 1) (by omega)
    exact sub_eq_zero.2 (k x b)) hx

theorem toBar_d {x : Φ.Ch} (hx : x ∈ DifferentialGrading.X ((n + 1 : ℕ) : ℤ)) : toBar ρ Φ e fr n (d x) = dd ρ (n + 1) n (toBar ρ Φ e fr (n + 1) x) :=
  h.ext_deg (toBar ρ Φ e fr n ∘ₗ Φ.D) (dd ρ (n + 1) n ∘ₗ toBar ρ Φ e fr (n + 1)) (fun x b => by
    simp only [LinearMap.comp_apply, D_apply, h.valid.d_of (h.mem _ _), ArtinSoluble.Z.K.cob_ofFn, map_sum, map_zsmul, h.toBar_of, barClassOfList_ofFn, dd_cls_eq_alternating_sum]) hx

def ofBar (i : I) (n : ℕ) : ((Fin n → Γ) →₀ V) →ₗ[R] Φ.Ch := Finsupp.lsum R fun g =>
  (Φ.isCo_of.lin (.ofFn fun j => Φ.act (Fin.partialProd g j) i)).lm ∘ₗ e.codRestrict _ (h.mem _)

theorem ofBar_single (i : I) (g : Fin n → Γ) (b) : h.ofBar i n (.single g b) = Φ.of (.ofFn fun j => Φ.act (Fin.partialProd g j) i) (e b) := by
  rw [ofBar, Finsupp.lsum_single]; rfl

theorem ofBar_cls (i : I) (x : Fin (n + 1) → Γ) (b) : h.ofBar i n (cls ρ x b) = Φ.of (.ofFn fun j => Φ.act (x j) i) (e b) := by
  obtain ⟨γ, g, rfl⟩ : ∃ γ g, (fun i => γ * Fin.partialProd g i) = x := ⟨_, _, Fin.partialProd_left_inv x⟩
  obtain ⟨a, rfl⟩ : ∃ a, ρ γ a = b := ⟨ρ γ⁻¹ b, by simp⟩
  rw [cls_mul, cls_partialProd, ofBar_single, ← Φ.isCo_of.inv γ _ _ (h.mem _ _) (h.eqv _ _ ▸ h.mem _ _), h.eqv, List.map_ofFn]
  simp only [h.act_mul]; rfl

theorem ofBar_mem (i : I) (c) : h.ofBar i n c ∈ DifferentialGrading.X (n : ℤ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b x y => rw [map_add]; exact add_mem x y
  | single g b => rw [ofBar_single]; exact of_mem (by simp)

theorem d_ofBar (i : I) (c) : d (h.ofBar i (n + 1) c) = h.ofBar i n (dd ρ (n + 1) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b x y => simp only [map_add, x, y]
  | single g b =>
    rw [← cls_partialProd (ρ := ρ)]
    simp only [dd_cls_eq_alternating_sum, map_sum, map_zsmul, ofBar_cls, h.valid.d_of (h.mem _ _), ArtinSoluble.Z.K.cob_ofFn]

theorem exists_htpy (i : I) : ∃ H : Module.End R Φ.Ch, Deg 1 H ∧
    ∀ n : ℕ, ∀ x ∈ DifferentialGrading.X (n : ℤ), x = h.ofBar i n (toBar ρ Φ e fr n x) + (d (H x) + H (d x)) := by
  have s {s t a} (m : a ∈ Φ.sub s) : a ∈ Φ.sub t := (h.sub _ _).2 ((h.sub _ _).1 m)
  have z {s t a} (m : a ∈ Φ.null s) : a ∈ Φ.null t := h.null _ _ m ▸ zero_mem _
  have k (π : I → I) (a : ∀ γ j, π (Φ.act γ j) = Φ.act γ (π j)) : Φ.IsMap Φ id π id :=
    ⟨a, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => s, fun _ _ _ _ => z⟩
  have k₁ := k id fun _ _ => rfl
  have k₂ := k (fun j => Φ.act (fr j) i) fun _ _ => by rw [h.fr_act, h.act_mul]
  obtain ⟨H, dg, eq⟩ := k₁.prism k₂ h.valid h.valid fun _ _ _ m => ⟨s m, z⟩
  refine ⟨H, dg, fun n x hx => ?_⟩
  rw [← eq]
  refine h.ext_deg .id (h.ofBar i n ∘ₗ toBar ρ Φ e fr n + (Φ.map Φ id id - Φ.map Φ _ id)) (fun x b => ?_) hx
  simp [-List.ofFn_succ, k₁.map_of (h.mem _ _), k₂.map_of (h.mem _ _), h.toBar_of, barClassOfList_ofFn, ofBar_cls, Function.comp_def]

end IsConst

omit [Group Γ] in
theorem desc_congr {M : Type} [AddCommGroup M] [Module R M] {η θ : List I → A → M} (h : ∀ s, ∀ a ∈ Φ.sub s, η s a = θ s a) :
    Φ.desc η = Φ.desc θ := by
  simp +contextual only [desc, h]

namespace IsConst
variable {P : Rep.{0} R Γ} {e : P.V →ₗ[R] A} (h : IsConst Φ P.ρ e fr)
include h

theorem isMap (φ : P ⟶ P) : Φ.IsMap Φ id id fun a => e (φ.hom (Function.invFun e a)) where
  act _ _ := rfl
  lin _ _ := ⟨h.all.2 fun a => h.all.2 fun b => by rw [← e.map_add a, h.inv, h.inv, h.inv, map_add, map_add],
    fun r => h.all.2 fun a => by rw [← e.map_smul r a, h.inv, h.inv, map_smul, map_smul]⟩
  eqv γ _ _ := h.all.2 fun a => by rw [h.eqv, h.eqv, h.inv, h.inv, Rep.hom_comm_apply]; rfl
  sub _ _ _ _ := h.mem _ _
  null s _ a _ m := by rw [h.null s a m, ← e.map_zero, h.inv, map_zero, map_zero]; exact zero_mem _

theorem map_of (φ : P ⟶ P) (s b) : Φ.map Φ id (fun a => e (φ.hom (Function.invFun e a))) (Φ.of s (e b)) = Φ.of s (e (φ.hom b)) := by
  rw [(h.isMap φ).map_of (h.mem _ _), h.inv, List.map_id]

def act : End P →ₐ[R] Module.End R Φ.Ch :=
  .ofLinearMap
    { toFun := fun φ => Φ.map Φ id fun a => e (φ.hom (Function.invFun e a))
      map_add' := fun φ ψ => hom_ext fun s _ => h.all.2 fun b => by
        rw [LinearMap.add_apply, h.map_of, h.map_of, h.map_of, ← (Φ.isCo_of.lin s).add _ (h.mem _ _) _ (h.mem _ _), ← map_add]; rfl
      map_smul' := fun r φ => hom_ext fun s _ => h.all.2 fun b => by
        rw [LinearMap.smul_apply, h.map_of, h.map_of, ← (Φ.isCo_of.lin s).smul _ _ (h.mem _ _), ← map_smul]; rfl }
    (hom_ext fun s _ => h.all.2 fun b => h.map_of _ s b)
    fun φ ψ => hom_ext fun s _ => h.all.2 fun b =>
      (h.map_of _ s b).trans ((congrArg _ (h.map_of ψ s b)).trans (h.map_of φ s _)).symm

theorem act_of (φ : End P) (s b) : h.act φ (Φ.of s (e b)) = Φ.of s (e (φ.hom b)) := h.map_of φ s b

theorem act_eq {φ : End P} {f : A → A} (k : ∀ b, e (φ.hom b) = f (e b)) : h.act φ = Φ.map Φ id f :=
  desc_congr fun _ => h.all.2 fun b => by simp only [h.inv, k]

theorem exists_null (i : I) {φ : End P} {k : ℕ} (hφ : Top.Null φ k) :
    ∃ H : Module.End R Φ.Ch, Deg 1 H ∧ ∀ x ∈ DifferentialGrading.X (k : ℤ), h.act φ x = d (H x) + H (d x) := by
  have hom : IsHom 0 (h.act φ) := (h.isMap φ).isHom h.valid h.valid
  have nat (c) : h.act φ (h.ofBar i k c) = h.ofBar i k (cm φ k c) := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b x y => simp only [map_add, x, y]
    | single g b => simp [-List.ofFn_succ, cm, ofBar_single, act_of]
  have dg (n) (f : ((Fin n → Γ) →₀ P.V) →ₗ[R] (Fin (n + 1) → Γ) →₀ P.V) : Deg 1 (h.ofBar i (n + 1) ∘ₗ f ∘ₗ toBar P.ρ Φ e fr n) := by
    intro m x hx
    by_cases c : m = n
    · exact c ▸ h.ofBar_mem i _
    · simp [h.toBar_eq_zero hx c]
  obtain ⟨G, dG, eG⟩ : ∃ G : Module.End R Φ.Ch, Deg 1 G ∧
      ∀ x ∈ DifferentialGrading.X (k : ℤ), h.ofBar i k (cm φ k (toBar P.ρ Φ e fr k x)) = d (G x) + G (d x) := by
    obtain ⟨f, g, eq⟩ := null_iff.1 hφ
    have z {x : Φ.Ch} (hx : x ∈ DifferentialGrading.X (k : ℤ)) := h.toBar_eq_zero (n := k) (h.valid.isDifferentialGraded₂.d_mem hx) (by omega)
    cases k with
    | zero => exact ⟨_, dg 0 g, fun x hx => by simp [eq, z hx, h.d_ofBar, dd_eq_zero_of_ne P.ρ (i := 0) (j := 0 - 1) (by omega)]⟩
    | succ k =>
      refine ⟨h.ofBar i _ ∘ₗ f ∘ₗ toBar P.ρ Φ e fr k + h.ofBar i _ ∘ₗ g ∘ₗ toBar P.ρ Φ e fr (k + 1),
        fun m x hx => add_mem (dg k f hx) (dg _ g hx), fun x hx => ?_⟩
      simp only [LinearMap.add_apply, LinearMap.comp_apply, eq, z hx, h.toBar_eq_zero (n := k) hx (by omega), map_zero, zero_add, add_zero,
        h.d_ofBar, h.toBar_d hx, map_add]
      exact add_comm _ _
  obtain ⟨H, dH, eH⟩ := h.exists_htpy i
  refine ⟨G + h.act φ * H, fun m x hx => add_mem (dG hx) (by simpa using hom.deg (dH hx)), fun x hx => ?_⟩
  conv_lhs => rw [eH k x hx]
  simp only [map_add, nat, eG x hx, LinearMap.add_apply, Module.End.mul_apply, hom.comm]
  abel

end ArtinAllFields.Ch.Bar.IsConst
