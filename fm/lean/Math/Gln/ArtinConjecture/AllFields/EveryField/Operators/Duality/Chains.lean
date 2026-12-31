import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Group
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
variable {p N N' : ℕ} {K R R' W W' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [CommRing R'] [AddCommGroup W']
  (h : N = N') {X : Side p K} {S : Set (Pl K)} {π : Submodule R (GA K N → W)} {A A' A₀ A₀' : Set (Pos K)}

def fn (π : Submodule R (GA K N → W)) : Submodule R (GA K N' → W) := π.comap (.funLeft R W (dl h))
@[simp] theorem mem_fn {f} : f ∈ fn h π ↔ (fun a => f (dl h a)) ∈ π := .rfl
@[simp] theorem fn_fn (h' : N' = N) : fn h' (fn h π) = π := by ext; simp

theorem fn_eq {π'} (a : fn h π ≤ π') (b : fn h.symm π' ≤ π) : fn h π = π' := a.antisymm fun f m => (mem_fn h).2 (b (by simpa using m))

theorem comp_groupDual_mem_coef {f} : f ∈ coef S (cong p K N) π → (fun a => f (dl h.symm a)) ∈ coef S (cong p K N') (fn h π) := fun ⟨a, b, c, C, k, e⟩ =>
  ⟨fun x => by simpa [dl_part_comm] using a (dl h.symm x), fun u m x => by simpa [dl_part_comm] using b _ (dl_mem_cong h.symm m) (dl h.symm x),
    (((continuous_groupDual h.symm).tendsto' 1 1 (map_one _)).eventually c).mono fun _ k _ => by simp [k], _, k.image (continuous_groupDual h),
    fun a n => e _ fun m => n ⟨_, m, by simp [dl_part_comm]⟩⟩

theorem fn_coef : fn h (coef S (cong p K N) π) = coef S (cong p K N') (fn h π) :=
  le_antisymm (fun f m => by simpa using comp_groupDual_mem_coef h ((mem_fn h).1 m)) fun f m => by simpa using comp_groupDual_mem_coef h.symm m

@[simps -fullyApplied] def sys (Ψ : OrdinaryCoefficientSystem N K R W) : OrdinaryCoefficientSystem N' K R W := ⟨fun γ v => vx h (Ψ.act (dl h.symm γ) (vx h.symm v)),
  fun γ f a => Ψ.ρ (dl h.symm γ) (fun a => f (dl h a)) (dl h.symm a), fun s => fn h (Ψ.sub (s.map (vx h.symm))), fun s => fn h (Ψ.null (s.map (vx h.symm)))⟩

def D (Ψ : OrdinaryCoefficientSystem N K R W) (Ψ' : OrdinaryCoefficientSystem N' K R W) : Ψ.Ch →ₗ[R] Ψ'.Ch := Ψ.map Ψ' (vx h) fun f a => f (dl h.symm a)

def dual (Z : ∀ Ψ : OrdinaryCoefficientSystem N K R W, Module.End R Ψ.Ch) (Ψ : OrdinaryCoefficientSystem N K R W) : Module.End R Ψ.Ch := D rfl (sys rfl Ψ) Ψ ∘ₗ Z _ ∘ₗ D rfl Ψ _

variable {h}

theorem Supp.vanish (k : Supp h X A A') (s) : fn h (vanish R W (X.alive A (List.map (vx h.symm) s))) = vanish R W (X.alive A' s) := by
  ext f
  simp [(groupDual_surjective h.symm).forall, k.symm.alive]

theorem sys_sys (k : Supp h X A A') : sys h (X.sys (coef S (cong p K N) π) A) = X.sys (coef S (cong p K N') (fn h π)) A' := by
  simp [sys, Side.sys, dualVertex_smul, dl_emb_comm, fn_coef, k.vanish]

theorem sys_rel (k₀ : Supp h X A₀ A₀') (k : Supp h X A A') : sys h (X.rel (coef S (cong p K N) π) A₀ A) = X.rel (coef S (cong p K N') (fn h π)) A₀' A' := by
  have e (a b : Submodule R (GA K N → W)) : fn h (a ⊓ b) = fn h a ⊓ fn h b := rfl
  simp [sys, Side.rel, Side.sys, dualVertex_smul, dl_emb_comm, fn_coef, k.vanish, k₀.vanish, e]

variable {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N' K R W}

theorem isOrd (k : X.IsOrd S Ψ) : X.IsOrd S (sys h Ψ) := by
  suffices ∀ Θ, X.IsPair S (cong p K N) (cong p K N) Ψ Θ → X.IsOrd S (sys h Ψ) from this _ k
  rintro _ (⟨π, A, a⟩ | ⟨π, A₀, A, a, b⟩)
  · rw [sys_sys (supp_supp h a)]; exact .sys _ _ isSupp_supp
  · rw [sys_rel (supp_supp h a) (supp_supp h b)]; exact .rel _ _ _ isSupp_supp isSupp_supp

section
variable (e : sys h Ψ = Ψ')
include e

theorem sys_symm : sys h.symm Ψ' = Ψ := by subst e; simp [sys, comp_def]
theorem mem_sub {s f} (m : f ∈ Ψ.sub s) : (fun a => f (dl h.symm a)) ∈ Ψ'.sub (s.map (vx h)) := by subst e; simpa [comp_def] using m

theorem isMap : Ψ.IsMap Ψ' (dl h) (vx h) fun f a => f (dl h.symm a) := by
  subst e
  exact ⟨by simp, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp, by simp [comp_def], by simp [comp_def]⟩

theorem valid (v : Ψ.Valid) : Ψ'.Valid := by
  subst e
  exact ⟨by simp [v.act_one], by simp [v.act_mul], fun γ i k => by simpa using congrArg (dl h) (v.free (dl h.symm γ) (vx h.symm i) (by simpa using congrArg (vx h.symm) k)),
    fun γ => (LinearMap.funLeft R W (dl h.symm) ∘ₗ (v.lin (dl h.symm γ)).mk' _ ∘ₗ .funLeft R W (dl h)).isLinear, by simp [v.ρ_one], by simp [v.ρ_mul],
    fun t s n l => Submodule.comap_mono (v.sub_anti (by simpa) (List.map_subset _ l)), fun t s n l => Submodule.comap_mono (v.null_anti (by simpa) (List.map_subset _ l)),
    fun γ s a m => by simpa [comp_def] using v.sub_act (dl h.symm γ) _ _ ((mem_fn h).1 m), fun γ s a m => by simpa [comp_def] using v.null_act (dl h.symm γ) _ _ ((mem_fn h).1 m)⟩

theorem D_of {s f} (m : f ∈ Ψ.sub s) : D h Ψ Ψ' (Ψ.of s f) = Ψ'.of (s.map (vx h)) fun a => f (dl h.symm a) := (isMap e).map_of m
theorem isHom_D (v : Ψ.Valid) : IsHom 0 (D h Ψ Ψ') := (isMap e).isHom v (valid e v)

theorem D_D (x) : D h.symm Ψ' Ψ (D h Ψ Ψ' x) = x :=
  Sys.Ch.ind (fun s f m => by rw [D_of e m, D_of (sys_symm e) (mem_sub e m)]; simp [comp_def]) (by simp +contextual) x

theorem bijective_D : Bijective (D h Ψ Ψ') := bijective_iff_has_inverse.2 ⟨_, D_D e, D_D (sys_symm e)⟩

theorem dual_eq (Z : ∀ N, ∀ Ψ : OrdinaryCoefficientSystem N K R W, Module.End R Ψ.Ch) : dual (Z N) Ψ = D h.symm Ψ' Ψ ∘ₗ Z N' Ψ' ∘ₗ D h Ψ Ψ' := by subst h e; rfl

theorem map_dual [Module R W'] {Θ : OrdinaryCoefficientSystem N K R W'} {Θ' F} (e' : sys h Θ = Θ') (k : Ψ.IsMap Θ id id F) {F' : _ → _ → W'}
    (eq : ∀ f a, F' f a = F (fun a => f (dl h a)) (dl h.symm a)) :
    Ψ'.IsMap Θ' id id F' ∧ ∀ x, D h Θ Θ' (Ψ.map Θ id F x) = Ψ'.map Θ' id F' (D h Ψ Ψ' x) := by
  obtain rfl := funext₂ eq
  refine (and_iff_left_of_imp fun k' => LinearMap.congr_fun (f := _ ∘ₗ _) (g := _ ∘ₗ _) (Sys.hom_ext fun s n f m => ?_)).2 ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, k.map_of m, D_of e m, D_of e' (k.sub s n f m), k'.map_of (mem_sub e m)]; simp
  subst e e'
  have ne {s : List (SubspaceFlagVertex K N')} (n : s ≠ []) : s.map (vx h.symm) ≠ [] := by simpa
  exact ⟨fun _ _ => congrArg (vx h) (k.act _ _), fun s n => ⟨fun _ a _ b => congrArg (· ∘ dl h.symm) ((k.lin _ (ne n)).add _ a _ b),
    fun r _ a => congrArg (· ∘ dl h.symm) ((k.lin _ (ne n)).smul r _ a)⟩, fun γ s n f m => by simp [k.eqv _ _ (ne n) _ ((mem_fn h).1 m)],
    fun s n f m => by simpa using k.sub _ (ne n) _ ((mem_fn h).1 m), fun s n f m z => by simpa using k.null _ (ne n) _ ((mem_fn h).1 m) z⟩

theorem change_dual [Module R' W'] {Θ : OrdinaryCoefficientSystem N K R' W'} {Θ'} (e' : sys h Θ = Θ') {φ : R →+* R'} {w : W →ₛₗ[φ] W'} (k : IsChange w Ψ Θ) :
    IsChange w Ψ' Θ' ∧ ∀ x, D h Θ Θ' (change w Ψ Θ x) = change w Ψ' Θ' (D h Ψ Ψ' x) := by
  refine (and_iff_left_of_imp fun k' => ?_).2 ?_
  · refine Sys.Ch.ind (fun s f m => ?_) (by simp +contextual)
    rw [k.of m, D_of e m, D_of e' (k.sub s f m), k'.of (mem_sub e m)]; rfl
  subst e e'
  exact ⟨by simp [sys, k.act], fun γ f => congrArg (· ∘ dl h.symm) (k.eqv _ _), fun _ _ => k.sub _ _, fun _ _ => k.null _ _⟩
end

variable {Z : ∀ Ψ : OrdinaryCoefficientSystem N K R W, Module.End R Ψ.Ch}

theorem isHom_dual (v : Ψ.Valid) (k : IsHom 0 (Z (sys rfl Ψ))) : IsHom 0 (dual Z Ψ) :=
  (isHom_D (sys_symm (h := rfl) rfl) (valid rfl v)).comp (k.comp (isHom_D rfl v))

theorem dual_change [Module R' W'] {Θ : OrdinaryCoefficientSystem N K R' W'} {φ : R →+* R'} {w : W →ₛₗ[φ] W'} (k : IsChange w Ψ Θ) {Z' : ∀ Ψ : OrdinaryCoefficientSystem N K R' W', Module.End R' Ψ.Ch}
    (H : IsChange w (sys rfl Ψ) (sys rfl Θ) → ∀ x, Z' _ (change w (sys rfl Ψ) (sys rfl Θ) x) = change w _ _ (Z _ x)) (x) :
    dual Z' Θ (change w Ψ Θ x) = change w Ψ Θ (dual Z Ψ x) := by
  obtain ⟨a, b⟩ := change_dual (h := rfl) rfl rfl k
  simp only [dual, LinearMap.comp_apply, b, H a, (change_dual (sys_symm rfl) (sys_symm rfl) a).2]

theorem twist_dual (e : sys h Ψ = Ψ') {Θ : OrdinaryCoefficientSystem N K R W} {Θ'} (e' : sys h Θ = Θ') {ξ : (Af K)ˣ → R} (k : Ψ.IsMap Θ id id (X.twist ξ)) :
    Ψ'.IsMap Θ' id id (X.twist (ξ ·⁻¹)) ∧ ∀ x, D h Θ Θ' (Ψ.map Θ id (X.twist ξ) x) = Ψ'.map Θ' id (X.twist (ξ ·⁻¹)) (D h Ψ Ψ' x) :=
  map_dual e e' k (by simp [Side.twist])

variable [Fact p.Prime] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ)

variable (p) in
def chr (i : Fin N) : (Af K)ˣ →* Rˣ := (δ i.rev * eps p .univ R ^ (N - 1))⁻¹
@[simp] theorem chr_chr : chr p (chr p δ) = δ := by ext i x : 2; simp [chr]

theorem wt_chr (t) : X.wt S (chr p δ) t = X.wt S δ fun i => (t i.rev)⁻¹ := by
  have e (x) : eps p .univ R x = eps p X.P R x * eps p X.Pᶜ R x := by simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl, part_univ]
  simp only [Side.wt, MonoidHom.finset_prod_apply]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  rw [chr, show N - 1 = i.1 + i.rev.1 by rw [Fin.val_rev]; omega]
  apply Additive.ofMul.injective
  simp [-Fin.val_rev, e, add_smul]; abel

theorem fn_flagged_eq_flagged_chr : fn rfl (X.principalSeriesAt W S δ) = X.principalSeriesAt W S (chr p δ) := by
  suffices ∀ δ : Fin N → (Af K)ˣ →* Rˣ, fn rfl (X.principalSeriesAt W S δ) ≤ X.principalSeriesAt W S (chr p δ) from fn_eq _ (this δ) (by simpa using this (chr p δ))
  intro δ f m b t k a
  have tri : X.IsTri (dl rfl b⁻¹) (fun i => (t i.rev)⁻¹)⁻¹ := fun i j l => by
    rw [map_inv Cx.diag, show Cx.diag (fun i => (t i.rev)⁻¹) = dl rfl (Cx.diag t) from (groupDual_diag rfl t).symm, ← map_inv, ← groupDual_nat, map_inv X.nat]
    exact k _ _ (Fin.rev_le_rev.2 l)
  have := (mem_fn _).1 m _ _ tri (dl rfl (a * part S b))
  simp only [map_mul, map_inv, dl_part_comm, groupDual_groupDual, mul_inv_cancel_right, ← wt_chr] at this
  rw [this, smul_smul, Units.mul_inv, one_smul]

end ArtinAllFields.EF.Op.DualOperator
