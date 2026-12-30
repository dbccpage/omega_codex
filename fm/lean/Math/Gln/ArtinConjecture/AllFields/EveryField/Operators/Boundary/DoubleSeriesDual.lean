import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsLocal
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
open Function Filter
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
open Sh.Face Sh.ExactFreeChains
open Sh (Oper HasCen)
open Sh.Oper (twistBy)
open ArtinAllFields.EF.Op.Bd.BoundaryCoefficients (Pack)
variable {p N n n' : ℕ} [Fact p.Prime] {K R W W₁ W₂ J : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {X : Side p K} {S : Set (Pl K)} {χ χ₁ χ₂ : (Af K)ˣ →* Rˣ}
  {π π' : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)} {μ : W₁ →ₗ[R] W₂ →ₗ[R] W} {π₁ π₁' : Submodule R (GA K n → W₁)}
  {π₂ π₂' : Submodule R (GA K n' → W₂)} {b : Bool} {T : Oper (n + n') R X S} {T' : Oper (n' + n) R X S} {𝓈 : ℕ → Finset J} {r : J → J → R}
  {T₁ U₁ : J → Oper n R X S} {T₂ U₂ : J → Oper n' R X S} {e : (ends X S π {b}).Ch →ₗ[R] (low X S π₁).Ch ⊗[R] (low X S π₂).Ch}

def Stops (F : ℕ → Module.End R W) (G : Module.End R W) : Prop := ∀ x, ∀ᶠ j in atTop, F j x = G x

theorem Stops.image {F} {G : Module.End R W₁} (h : Stops F G) (g : W₁ →ₗ[R] W₂) (su : Surjective g) (F' : ℕ → Module.End R W₂) (c : ∀ j x, g (F j x) = F' j (g x)) :
    ∃ G', Stops F' G' ∧ ∀ x, g (G x) = G' (g x) := by
  choose G' k using (su.forall.2 fun x => ⟨g (G x), (h x).mono fun j e => by rw [← c, e]⟩ : ∀ y, ∃ z, ∀ᶠ j in atTop, F' j y = z)
  refine ⟨⟨⟨G', fun x y => ?_⟩, fun r x => ?_⟩, k, fun x => ?_⟩
  · obtain ⟨j, a, b, c⟩ := ((k x).and ((k y).and (k (x + y)))).exists; rw [← a, ← b, ← c, map_add]
  · obtain ⟨j, a, b⟩ := ((k x).and (k (r • x))).exists; simp [← a, ← b]
  · obtain ⟨j, a, b⟩ := ((h x).and (k (g x))).exists; rwa [← a, c]

theorem Stops.isHom [DifferentialGrading W] {F} {G : Module.End R W} (h : Stops F G) (k : ∀ j, IsHom 0 (F j)) : IsHom 0 G :=
  ⟨fun _ x m => have ⟨j, e⟩ := (h x).exists; e ▸ (k j).deg m, fun x => by obtain ⟨j, a, b⟩ := ((h x).and (h (d x))).exists; rw [← a, ← b, (k j).comm]⟩

variable (𝓈 r) in
def psum (f : J → Module.End R W₁) (g : J → Module.End R W₂) (N : ℕ) := ∑ i ∈ 𝓈 N, ∑ j ∈ 𝓈 N, r i j • TensorProduct.map (f i) (g j)

theorem psum_apply (f : J → Module.End R W₁) (g : J → Module.End R W₂) (N) :
    ⇑(psum 𝓈 r f g N) = fun x => ∑ i ∈ 𝓈 N, ∑ j ∈ 𝓈 N, r i j • TensorProduct.map (f i) (g j) x := by ext; simp [psum]

variable (T 𝓈 r T₁ T₂ e) in
def IsLinearBoundaryValue : Prop := ∀ F, inc X S π b ∘ₗ F = T.lin π _ ∘ₗ inc X S π b → ∃ G : Module.End R _,
  Htpy R (-(deg K * (n * n') : ℕ)) (e ∘ₗ F) (G ∘ₗ e) ∧ Stops (psum 𝓈 r (fun i => (T₁ i).lin π₁ ∅) fun j => (T₂ j).lin π₂ ∅) G

theorem IsLinearBoundaryValue.post (H : IsLinearBoundaryValue T 𝓈 r T₁ T₂ e) {f : (low X S π₁).Ch →ₗ[R] (low X S π₁').Ch} {g : (low X S π₂).Ch →ₗ[R] (low X S π₂').Ch} (hf : IsHom 0 f) (hg : IsHom 0 g)
    (sf : Surjective f) (sg : Surjective g) (a : ∀ i x, f ((T₁ i).lin π₁ ∅ x) = (U₁ i).lin π₁' ∅ (f x)) (c : ∀ i x, g ((T₂ i).lin π₂ ∅ x) = (U₂ i).lin π₂' ∅ (g x)) :
    IsLinearBoundaryValue T 𝓈 r U₁ U₂ (TensorProduct.map f g ∘ₗ e) := fun F k => by
  obtain ⟨G, H, st⟩ := H F k
  obtain ⟨G', st, eq⟩ := st.image _ (TensorProduct.map_surjective sf sg) (psum 𝓈 r (fun i => (U₁ i).lin π₁' ∅) fun j => (U₂ j).lin π₂' ∅) fun j x => by
    have a (i) : f ∘ₗ (T₁ i).lin π₁ ∅ = _ ∘ₗ f := LinearMap.ext (a i)
    have c (i) : g ∘ₗ (T₂ i).lin π₂ ∅ = _ ∘ₗ g := LinearMap.ext (c i)
    simp only [psum_apply, map_sum, map_smul, TensorProduct.map_map, a, c]
  exact ⟨G', ((H.left (isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ hf hg)).cast (add_zero _)).trans (.of_eq fun x => eq _), st⟩

theorem IsLinearBoundaryValue.pre (H : IsLinearBoundaryValue T 𝓈 r T₁ T₂ e) (lev : IsLev p S) (t : IsCoeffTwist X S χ π' π) :
    IsLinearBoundaryValue (twistBy χ T) 𝓈 r T₁ T₂ (e ∘ₗ (ends X S π' {b}).map _ id (tf X χ)) := fun F k => by
  have i {χ} {π π' : Submodule R (GA K (n + n') → W)} (t : IsCoeffTwist X S χ π π') : ∀ x, inc X S π' b (Sys.map _ _ id (tf X χ) x) = Sys.map _ _ id (tf X χ) (inc X S π b x) :=
    LinearMap.congr_fun (f := _ ∘ₗ _) (g := _ ∘ₗ _) <| Sys.hom_ext fun s n f m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, inc_of m, (t.rel _ _).map_of m, inc_of ((t.rel _ _).sub s n f m), (t.sys _).map_of m.1]
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at k
  refine (H (Sys.map _ _ id (tf X χ) ∘ₗ F ∘ₗ Sys.map _ _ id (tf X χ⁻¹)) (LinearMap.ext fun x => ?_)).imp fun G => And.imp_left fun H => ((H.right
    ((t.rel _ _).isHom X.valid_rel X.valid_rel)).cast (zero_add _)).congr fun x => ?_ <;> simp only [Function.comp_apply, LinearMap.comp_apply]
  · rw [i t, k, lin_twist T (X.isSupp_allow lev) t, ← i t]
    exact congrArg _ (congrArg _ (map_twistFun_inv_map_twistFun X.valid_rel (t.symm.rel _ _) (t.rel _ _) x))
  · rw [map_twistFun_inv_map_twistFun X.valid_rel (t.rel _ _) (t.symm.rel _ _)]

theorem swap_onto {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {Φ : OrdinaryCoefficientSystem n K R W₁} {Ψ : OrdinaryCoefficientSystem n' K R W₂} {f : Φ.Ch →ₗ[R] M} {g : Ψ.Ch →ₗ[R] N} {s}
    (sw : IsSwap f g s) (sf : Surjective f) (sg : Surjective g) : Surjective s := fun z => by
  change z ∈ LinearMap.range s
  refine z.induction_on (zero_mem _) (sg.forall.2 fun y => sf.forall.2 fun x => ?_) fun _ _ => add_mem
  refine Sys.Ch.ind (fun l u _ => Sys.Ch.ind (fun l' v _ => ?_) (fun _ _ => by rw [map_add, TensorProduct.add_tmul]; exact add_mem) y)
    (fun _ _ => by rw [map_add, TensorProduct.tmul_add]; exact add_mem) x
  obtain _ | ⟨i, l⟩ := l; · simp
  obtain _ | ⟨j, l'⟩ := l'; · simp
  refine ⟨(-1 : ℤ) ^ (l.length * l'.length) • (Φ.of (i :: l) u ⊗ₜ Ψ.of (j :: l') v), ?_⟩
  rw [map_zsmul, sw l.length l'.length _ (Sys.of_mem (by simp)) _ (Sys.of_mem (by simp)), smul_smul, ← mul_pow]; simp

theorem tw_onto (t : IsCoeffTwist X S χ π₁ π₁') : Surjective ((low X S π₁).map (low X S π₁') id (tf X χ)) := fun x => ⟨_, map_twistFun_inv_map_twistFun X.valid_sys (t.symm.sys _) (t.sys _) x⟩

theorem IsLinearBoundaryValue.back (t₁ : IsCoeffTwist X S χ₁ π₁ π₁') (t₂ : IsCoeffTwist X S χ₂ π₂ π₂')
    (H : IsLinearBoundaryValue T 𝓈 r T₁ T₂ (TensorProduct.map (Sys.map _ (low X S π₁') id (tf X χ₁)) (Sys.map _ (low X S π₂') id (tf X χ₂)) ∘ₗ e)) :
    IsLinearBoundaryValue T 𝓈 r (fun i => twistBy χ₁ (T₁ i)) (fun i => twistBy χ₂ (T₂ i)) e := by
  have := H.post ((t₁.symm.sys ∅).isHom X.valid_sys X.valid_sys) ((t₂.symm.sys ∅).isHom X.valid_sys X.valid_sys) (tw_onto t₁.symm) (tw_onto t₂.symm)
    (fun i => lin_back (T₁ i) empty_supp t₁)
    fun i => lin_back (T₂ i) empty_supp t₂
  have i {N χ} {W : Type} [AddCommGroup W] [Module R W] {π π' : Submodule R (GA K N → W)} (t : IsCoeffTwist X S χ π π') :
    Sys.map _ _ id (tf X χ⁻¹) ∘ₗ (low X S π).map (low X S π') id (tf X χ) = .id := LinearMap.ext (map_twistFun_inv_map_twistFun X.valid_sys (t.sys _) (t.symm.sys _))
  rwa [← LinearMap.comp_assoc, ← TensorProduct.map_comp, i t₁, i t₂, TensorProduct.map_id, LinearMap.id_comp] at this

theorem IsLinearBoundaryValue.dual (c : n + n' = n' + n) (h : IsStep X S π σ) (k : IsProd p S σ μ π₁ π₂) (eq : HEq T T')
    (H : IsLinearBoundaryValue T' 𝓈 (fun i j => r j i) T₂ T₁ (endMap X S b (fn c π) (dualLeviFunctions σ) μ.flip (fn rfl π₂) (fn rfl π₁) {b})) :
    IsLinearBoundaryValue T.dual 𝓈 r (fun i => (T₁ i).dual) (fun i => (T₂ i).dual) (endMap X S b π σ μ π₁ π₂ {b}) := fun F o => by
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at o
  have e := sys_ends (X := X) (π := π) c h.lev {b}
  obtain ⟨(hi : IsHom 0 (inc X S π b)), -, (inj : Injective (inc X S π b)), -⟩ := X.exact_rel (S := S) (U := cong p K _) (π := π)
    (A₀ := X.allow S (types n n' ∅)) (A := X.allow S (types n n' {b})) fun _ m => ⟨m.1, fun T s => Set.image_mono (Set.empty_subset _) (m.2 T s)⟩
  have hT := isHom_lin (π := π) (A := X.allow S (types n n' {b})) T.dual (X.isSupp_allow h.lev)
  have v : IsDifferentialGraded R (ends X S π {b}).Ch := X.valid_rel.isDifferentialGraded₂
  have hF : IsHom 0 F := ⟨fun j x a => by
    rw [← show v.part (j + 0) (F x) = F x from inj (by rw [hi.deg.map_part v X.valid_sys.isDifferentialGraded₂, o, IsDifferentialGraded.part_self _ (hT.deg (hi.deg a))])]; exact v.part_mem _ _,
    fun x => inj (by rw [← hi.comm, o, o, hT.comm, hi.comm])⟩
  have i : ∀ x, inc X S (fn c π) b (D c _ _ x) = D c _ _ (inc X S π b x) := Sys.Ch.ind (fun s f m => by
    rw [D_of e m, inc_of m, inc_of (mem_sub e m), D_of (sys_sys (supp_types c h.lev _)) m.1]) fun _ _ a b => by simp only [map_add, a, b]
  obtain ⟨G, H, st⟩ := H (D c _ _ ∘ₗ F ∘ₗ D c.symm _ _) <| LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply]
    rw [i, o, lin_dual T eq (X.isSupp_allow h.lev) (X.isSupp_allow h.lev) (supp_types c h.lev _), ← i, D_D (sys_symm e)]
  obtain ⟨u, s, sw, hs, E⟩ := endMap_dual h c k b
  have dg : IsDifferentialGraded R ((low X S π₁).Ch ⊗[R] (low X S π₂).Ch) := .tensor X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
  obtain ⟨G', st, eq⟩ := st.image s (swap_onto sw (fun x => ⟨_, D_D (sys_low _) x⟩) fun x => ⟨_, D_D (sys_low _) x⟩)
    (psum 𝓈 r (fun i => (T₁ i).dual.lin π₁ ∅) fun j => (T₂ j).dual.lin π₂ ∅) fun j x => by
      simp only [psum_apply, map_sum, map_smul]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _
        (sw.comm X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (isHom_lin _ empty_supp) (isHom_lin _ empty_supp) (fun x => ?_) (fun x => ?_) x)) <;>
        rw [lin_low, LinearMap.comp_apply, LinearMap.comp_apply, D_D (sys_symm (sys_low _))]
  refine ⟨G', htpy_conj dg E (H.cast (by rw [mul_comm n'])) (isHom_D e X.valid_rel) hs hF (fun x => ?_) (st.isHom fun j => ?_) eq, st⟩
  · simp only [LinearMap.comp_apply, D_D e]
  rw [psum_apply]
  exact .sum fun i _ => .sum fun j _ => .smul (isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
    (isHom_lin _ empty_supp) (isHom_lin _ empty_supp)) dg _

theorem isProd_congr (k : IsProd p S σ μ π₁ π₂) (e : coef S (cong p K n') π₂' = coef S (cong p K n') π₂) : IsProd p S σ μ π₁ π₂' := by
  unfold Sh.Face.IsProd; rwa [e]

section
open ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
variable [NeZero n] [NeZero n']

set_option maxHeartbeats 900000 in
theorem extends_left' {τ : Submodule R (GA K n → W)} {δ π₂} (c : IsChar p S δ) (h : IsStep X S π σ) (k₀ : IsProd p S σ (LinearMap.lsmul R W).flip τ π₂)
    (eσ : σ = pair τ (X.principalSeriesAt W S δ)) (le : π₂ ≤ X.principalSeriesAt R S δ) (e₂ : coef S (cong p K n') π₂ = X.ps R S δ) :
    (Pack.mk h k₀).Extends := fun _ _ (π₀ : Submodule R (GA K n → W)) f B _ _ ℓ (E : Env (W := W) ℓ ⊥) => by
  subst eσ
  have key (Ψ) (e : Ψ = low X S (X.principalSeriesAt R S δ)) : IsExt (change (algebraMap R E.A).toSemilinearMap Ψ (low X S (X.principalSeriesAt E.A S (E.chr δ)))) := e ▸ E.isExt X c
  have ex := key (low X S π₂) (congrArg (X.sys · ∅) e₂)
  have k := Sh.Face.isProd_left (X := X) (E.lift τ) (E.isChar c)
  rw [← E.lift_flaggedFunctions_eq, ← E.lift_pair] at k
  refine ⟨⟨E.isStep h, k⟩, ⟨E.up, E.up, (algebraMap R E.A).toSemilinearMap, fun x r => E.up.map_smulₛₗ r x, E.up_mem bot_le, E.up_mem bot_le, fun f m => E.alg_mem X S δ f (le m)⟩,
    E.lift π₀, ⟨?_, E.cen_lift f.fst, E.hasCen_flagged c e₂ f.snd⟩, isChange_sys X S (E.up_mem bot_le) ∅, _, (E.good X S bot_le).left ex⟩
  have e : coef S (cong p K n) (Sh.Face.twSub X S n' π₀) = coef S (cong p K n) τ := SetLike.coe_injective <|
    (Sh.Face.twist_inv (X := X) (eps p .univ R ^ n')).injective.image_injective ((Sh.Face.bijOn_twSub c.lev c.nil).image_eq.trans f.bij.image_eq.symm)
  have := Sh.Face.bijOn_twSub (X := X) (n' := n') (π₀ := E.lift π₀) c.lev (E.isChar c).nil
  rwa [← E.lift_twSub, (E.coef_lift e.le).antisymm (E.coef_lift e.ge)] at this

set_option maxHeartbeats 900000 in
theorem extends_right' {τ : Submodule R (GA K n' → W)} {δ π₁ π₂} (c : IsChar p S δ) (h : IsStep X S π σ) (k₀ : IsProd p S σ (LinearMap.lsmul R W) π₁ π₂)
    (eσ : σ = pair (X.principalSeriesAt W S δ) τ) (e₁ : π₁ = X.principalSeriesAt R S δ) (e₂ : coef S (cong p K n') π₂ = coef S (cong p K n') τ) :
    (Pack.mk h k₀).Extends := fun _ _ (π₀ : Submodule R (GA K n → R)) f B _ _ ℓ (E : Env (W := W) ℓ ⊥) => by
  subst eσ e₁
  have k := Sh.Face.isProd_right (X := X) (E.isChar c) (E.lift τ)
  rw [← E.lift_flaggedFunctions_eq, ← E.lift_pair] at k
  replace k := isProd_congr k ((E.coef_lift e₂.le).antisymm (E.coef_lift e₂.ge))
  obtain ⟨γ, c', eq⟩ := exists_div c h.isClassFn_tw
  have ep (x : (Af K)ˣ) : algebraMap R E.A (eps p .univ R x) = eps p .univ E.A x := map_padic c.nil _ _
  have a := Sh.Face.bijOn_twSub (X := X) (n' := n') (π₀ := X.principalSeriesAt R S γ) c.lev c.nil
  have a' := Sh.Face.bijOn_twSub (X := X) (n' := n') (π₀ := X.principalSeriesAt E.A S (E.chr γ)) c.lev (E.isChar c).nil
  rw [Sh.Face.twSub_flagged_eq_flagged_eps_pow] at a a'
  rw [eq] at a
  rw [show (fun i => eps p .univ E.A ^ n' * E.chr γ i) = E.chr δ by rw [← eq]; ext; simp [Env.chr, ep]] at a'
  have e : coef S (cong p K n) π₀ = X.ps R S γ := SetLike.coe_injective (f.bij.image_eq.symm.trans a.image_eq)
  have key (Ψ) (e : Ψ = low X S (X.principalSeriesAt R S γ)) : IsChange (algebraMap R E.A).toSemilinearMap Ψ (low X S (X.principalSeriesAt E.A S (E.chr γ))) ∧
      IsExt (change (algebraMap R E.A).toSemilinearMap Ψ (low X S (X.principalSeriesAt E.A S (E.chr γ)))) := by subst e; exact ⟨isChange_sys X S (E.alg_mem X S γ) ∅, E.isExt X c'⟩
  obtain ⟨ch, ex⟩ := key (low X S π₀) (congrArg (X.sys · ∅) e)
  exact ⟨⟨E.isStep h, k⟩, ⟨E.up, (algebraMap R E.A).toSemilinearMap, E.up, fun r x => E.up.map_smulₛₗ r x, E.up_mem bot_le, E.alg_mem X S δ, E.up_mem bot_le⟩,
    X.principalSeriesAt E.A S (E.chr γ), ⟨a', E.hasCen_flagged c' e f.fst, E.cen_lift f.snd⟩, ch, _, (E.good X S bot_le).right ex⟩

theorem std_extends (s : IsStdProd X S σ μ π₁ π₂) (h : IsStep X S π σ) (k : IsProd p S σ μ π₁ π₂) : (Pack.mk h k).Extends := by
  cases s with
  | left _ c => exact extends_left c h
  | right c _ => exact extends_right c h
end

theorem tsub_flagged_eq_flagged_inv_mul (δ : Fin N → (Af K)ˣ →* Rˣ) : tsub X S χ (X.principalSeriesAt W S δ) = X.principalSeriesAt W S fun i => χ⁻¹ * δ i := by
  refine Submodule.ext fun f => mem_tsub.trans (forall₄_congr fun b t i a => ?_)
  have key : X.wt S (fun i => χ⁻¹ * δ i) t = χ (X.cls (part S b)) * X.wt S δ t := by
    simp only [Side.wt, MonoidHom.finsetProd_apply, map_prod, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, cls_part, BorelIwasawa.cls_tri X i,
      ← Finset.prod_mul_distrib, mul_inv, inv_inv, mul_assoc, Pi.evalMonoidHom_apply]
  simp only [← Units.smul_def]
  rw [inv_smul_eq_iff, key, smul_smul, smul_smul]
  simp only [map_mul, part_part, Set.inter_self, mul_assoc (χ (X.cls (part S a))), mul_inv_cancel_comm_assoc]

theorem extends_flip (s : IsStdProd X S σ μ π₁ π₂) (cl : IsClassFn S χ) {π τ} (le : τ ≤ tsub X S χ (fn rfl π₁)) (t : IsCoeffTwist X S χ (fn rfl π₁) τ)
    (h : IsStep X S π (lsub X S χ (dualLeviFunctions σ))) (k : IsProd p S (lsub X S χ (dualLeviFunctions σ)) μ.flip (tsub X S χ (fn rfl π₂)) τ) : (Pack.mk h k).Extends := by
  have := NeZero.mk h.pos
  have := NeZero.mk h.pos'
  have e : coef S (cong p K n) τ = _ := Submodule.ext fun f => (t.symm.mem f).symm.trans ((tw_tsub X _ cl).symm.mem f)
  have ch {N} {δ : Fin N → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) : IsChar p S fun i => χ⁻¹ * chr p δ i := ⟨c.lev, c.nil, fun i => by
    have := ((cl.smooth.prodMk (eps_smooth (T := .univ) c.nil X.totallyComplex)).comp_continuous (f := part S) (Lc.continuous_part S)).comp₂ (c.smooth i.rev)
      fun a b => a.1⁻¹ * (b * a.2 ^ (N - 1))⁻¹
    simpa only [Function.comp_def, chr, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply] using this⟩
  have pr (a : Submodule R (GA K n → W)) (b : Submodule R (GA K n' → W)) : lsub X S χ (dualLeviFunctions (pair a b)) = pair (tsub X S χ (fn rfl b)) (tsub X S χ (fn rfl a)) := by
    have su {N} : Surjective (dl rfl : GA K N → GA K N) := fun x => ⟨dl rfl x, by simp⟩
    rw [show dualLeviFunctions (pair a b) = pair (fn rfl b) (fn rfl a) from Submodule.ext fun f => ⟨fun m => ⟨su.forall.2 m.2, su.forall.2 m.1⟩, fun m => ⟨su.forall.1 m.2, su.forall.1 m.1⟩⟩]
    refine Submodule.ext fun f => and_congr (forall_congr' fun y => ?_) (forall_congr' fun y => ?_) <;>
    · rw [mem_tsub, ← Submodule.smul_mem_iff' _ (χ (X.cls (part S y)))]
      refine iff_of_eq (congrArg _ (funext fun x => ?_))
      simp [scale_apply, cls_part, smul_smul, Sh.Face.cls_levi]
  cases s with
  | left _ c => refine extends_right' (ch c) h k ?_ ?_ e <;> simp only [pr, fn_flagged_eq_flagged_chr, tsub_flagged_eq_flagged_inv_mul]
  | right c _ => rw [fn_flagged_eq_flagged_chr, tsub_flagged_eq_flagged_inv_mul] at e le; exact extends_left' (ch c) h k (by simp only [pr, fn_flagged_eq_flagged_chr, tsub_flagged_eq_flagged_inv_mul]) le e

variable (b T 𝓈 r T₁ T₂) in
def BdSer (all : Bool) (𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)) : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (φ : R →+* A) (P : Pack n n' A X S), 
  (bif all then P.Extends else IsStdProd X S P.σ P.μ P.π₁ P.π₂) → ∀ π₀,
  P.Fits (Prod.map id φ '' 𝒵₁) (Prod.map id φ '' 𝒵₂) π₀ → IsLinearBoundaryValue (T.push φ S) 𝓈 (fun i j => φ (r i j)) (fun i => (T₁ i).push φ S) (fun i => (T₂ i).push φ S)
    (((low X S P.π₁).map (low X S π₀) id (tf X (ep p K A n'))).rTensor (low X S P.π₂).Ch ∘ₗ endMap X S b P.π P.σ P.μ P.π₁ P.π₂ {b})

theorem tw_inf {τ} (a : IsCoeffTwist X S χ π₁ π₁') (b : IsCoeffTwist X S χ π₁ τ) : IsCoeffTwist X S χ π₁ (π₁' ⊓ τ) :=
  ⟨a.cls, fun f => ⟨fun m => (a.mem f).1 ⟨fun x => (m.1 x).1, m.2⟩, fun m => ⟨fun x => ⟨((a.mem f).2 m).1 x, ((b.mem f).2 m).1 x⟩, ((a.mem f).2 m).2⟩⟩⟩

theorem BdSer.std [NeZero n] [NeZero n'] {𝒵₁ 𝒵₂} (H : BdSer b T 𝓈 r T₁ T₂ true 𝒵₁ 𝒵₂) : BdSer b T 𝓈 r T₁ T₂ false 𝒵₁ 𝒵₂ :=
  fun A _ _ φ P s => H A φ P (std_extends s _ _)

theorem BdSer.flip {𝒵₁ 𝒵₂} (H : BdSer b T' 𝓈 (fun i j => r j i) T₂ T₁ true (flipCen p n' S '' 𝒵₂) (flipCen p n S '' 𝒵₁)) (nil : IsNilpotent (p : R)) (eq : HEq T T') :
    BdSer b T.flip 𝓈 r (fun i => (T₁ i).flip) (fun i => (T₂ i).flip) false 𝒵₁ 𝒵₂ := by
  rintro A _ _ φ @⟨W, W₁, W₂, _, _, _, _, _, _, π, σ, μ, π₁, π₂, h, k⟩ std π₀ ⟨bij, z₁, z₂⟩
  dsimp only at π₀ bij z₁ z₂ ⊢
  rw [show Sh.Face.tw n' A X = _ from (tf_ep_natCast_eq n').symm] at bij
  have c := Nat.add_comm n n'
  have cl := isClassFn_epsPow X h.lev h.nil
  have t₀ : IsCoeffTwist X S (ep p K A n') π₁ π₀ := ⟨cl _, fun f => (Set.ext_iff.1 bij.image_eq _).symm.trans (LeftInverse.injective twistFun_inv_twistFun).mem_set_image⟩
  have t := tw_tsub X (fn c π) (cl (1 - (n + n' : ℕ)))
  have t₂ := tw_tsub X (fn rfl π₂) (cl (1 - (n + n' : ℕ)))
  have u := tw_tsub X (fn rfl π₂) (cl (1 - n'))
  have v := t₂.symm.trans u
  have t₁ := t₀.dual.trans (tw_tsub X _ (cl (1 - n)))
  have e₁ : (1 - n + -n' : ℤ) = 1 - (n + n' : ℕ) := by omega
  rw [ep_inv_eq_ep_neg, epsPow_mul] at v t₁
  rw [e₁] at t₁
  have t₃ := tw_tsub X (fn rfl π₁) (cl (1 - (n + n' : ℕ)))
  replace t₁ := tw_inf t₁ t₃
  rw [show (1 - n' + -(1 - (n + n' : ℕ)) : ℤ) = n by omega] at v
  have z (N 𝒵) : Prod.map id φ '' (flipCen p N S '' 𝒵) = flipCen p N S '' (Prod.map id φ '' 𝒵) :=
    Set.image_comm fun z => Prod.ext rfl ((φ.map_mul _ _).trans (congrArg (φ z.2 * ·) (EndMap.map_padic h.nil φ _)))
  have r := H A φ ⟨isStep_tw (isStep c h) t, isProd_tw t₂ t₁ (isProd k)⟩ (extends_flip std (cl _) inf_le_right t₁ _ _) (tsub X S (ep p K A (1 - n')) (fn rfl π₂))
    ⟨by rw [show Sh.Face.tw n A X = _ from (tf_ep_natCast_eq n).symm]; exact ⟨fun f => (v.mem f).2, (LeftInverse.injective twistFun_inv_twistFun).injOn, fun f m => ⟨_, (v.symm.mem f).2 m, tf_tf_inv_cancel f⟩⟩,
      by rw [z]; exact hasCen z₂, by rw [z]; exact fun y my f m => hasCen z₁ y my f m.1⟩
  dsimp only at r
  have m := (map_then X.valid_sys (t₂.sys ∅) (v.sys ∅) (tf X (ep p K A (1 - n'))) fun _ _ f _ => by rw [twistFun_twistFun, epsPow_mul]; congr 2; omega).2
  simp only [← LinearMap.comp_apply, ← LinearMap.ext_iff] at m
  replace r := r.pre h.lev t
  rw [LinearMap.comp_assoc, endMap_twist (isStep c h) (isProd k) t t₂ t₁, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_map, m] at r
  have q {N N'} (h : N = N') {T : Oper N R X S} {T' : Oper N' R X S} (e : HEq T T') (χ) : HEq (twistBy χ (T.push φ S)) (twistBy χ (T'.push φ S)) := by subst h e; rfl
  simp only [Oper.push_flip _ h.lev nil φ h.lev le_rfl]
  simp only [Oper.flip_eq]
  refine ((r.back u t₁).dual c h k (q c eq _)).post (U₁ := fun i => (twistBy (ep p K A (1 - n)) ((T₁ i).push φ S)).dual) (g := .id)
    ((t₀.sys ∅).isHom X.valid_sys X.valid_sys) .id (tw_onto t₀) surjective_id (fun i x => ?_) fun _ _ => rfl
  rw [← lin_twist _ empty_supp t₀, Oper.twistBy_dual _ (cl _), ep_inv_eq_ep_neg, ← Oper.twistBy_mul _ (cl _) (cl _), epsPow_mul, e₁]

end ArtinAllFields.EF.Op.DualOperator
