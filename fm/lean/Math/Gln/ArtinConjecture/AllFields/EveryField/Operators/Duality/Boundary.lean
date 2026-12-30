import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.FaceMap
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
open Sh.Face Sh.ExactFreeChains
open Sh (Oper HasCen)
open Sh.Oper (twistBy)
variable {p N N' n n' : ℕ} [Fact p.Prime] {K R W W₁ W₂ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {X : Side p K} {S : Set (Pl K)} {χ χ₁ χ₂ : (Af K)ˣ →* Rˣ}

section
variable (T : Oper N R X S) {π π' : Submodule R (GA K N → W)} {A A' : Set (Pos K)}

theorem empty_supp : X.IsSupp S ∅ := fun _ m => m.elim

theorem lin_eq (a : X.IsSupp S A) : T.lin π A = T.ch ⟨W, π, A, a⟩ := by
  have o : T.on π A = T.1 ⟨W, π, A, a⟩ := dif_pos a
  have ⟨h, e⟩ : IsHom 0 (T.lin π A) ∧ T.on π A = IsDifferentialGraded.toHom _ _ (T.lin π A) :=
    Classical.epsilon_spec (p := fun F : Module.End R (X.sys (coef S (cong p K N) π) A).Ch => IsHom 0 F ∧ T.on π A = IsDifferentialGraded.toHom _ _ F)
      ⟨_, T.isHom_zero_operator_ch ⟨W, π, A, a⟩, o.trans (T.toHom_chainMap _).symm⟩
  refine val_ext (dg ⟨W, π, A, a⟩) fun i x => .trans ?_ (T.chainMap_val ⟨W, π, A, a⟩ i x).symm
  rw [← o, e]; exact (IsDifferentialGraded.val_toHom _ _ h x).symm

theorem isHom_lin (a : X.IsSupp S A) : IsHom 0 (T.lin π A) := by rw [lin_eq T a]; exact T.isHom_zero_operator_ch ⟨W, π, A, a⟩

theorem lin_twist (a : X.IsSupp S A) (t : IsCoeffTwist X S χ π π') (x) : Sys.map _ _ id (tf X χ) ((twistBy χ T).lin π A x) = T.lin π' A (Sys.map _ _ id (tf X χ) x) := by
  rw [lin_eq _ a, lin_eq _ a]; exact T.map_twistBy ⟨W, π, A, a⟩ t x

theorem lin_back (a : X.IsSupp S A) (t : IsCoeffTwist X S χ π π') (x) : Sys.map _ _ id (tf X χ⁻¹) (T.lin π' A x) = (twistBy χ T).lin π A (Sys.map _ _ id (tf X χ⁻¹) x) := by
  rw [← lin_twist _ a t.symm, ← T.twistBy_mul t.cls t.symm.cls, show χ * χ⁻¹ = 1 from mul_inv_cancel χ, T.twistBy_one]

theorem lin_dual {h : N = N'} {T' : Oper N' R X S} (e : HEq T T') (a : X.IsSupp S A) (a' : X.IsSupp S A') (k : Supp h X A A') (x) :
    D h _ _ (T.dual.lin π A x) = T'.lin (fn h π) A' (D h _ _ x) := by
  subst h e
  rw [lin_eq _ a, lin_eq _ a']; exact T.D_dual ⟨W, π, A, a⟩ (sys_sys k) x

theorem lin_low : T.dual.lin π ∅ = D rfl _ (low X S π) ∘ₗ T.lin (fn rfl π) ∅ ∘ₗ D rfl (low X S π) _ := LinearMap.ext fun x =>
  (D_D (sys_low π) _).symm.trans (congrArg _ (lin_dual T .rfl empty_supp empty_supp (supp_empty rfl X) x))

theorem tw_fn_flagged_rev_inv (lev : IsLev p S) (nil : IsNilpotent (p : R)) (δ : Fin N → (Af K)ˣ →* Rˣ) :
    IsCoeffTwist X S (ep p K R (1 - N)) (fn rfl (X.principalSeriesAt W S δ)) (X.principalSeriesAt W S fun i => (δ i.rev)⁻¹) := by
  have t {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn S χ) (δ : Fin N → (Af K)ˣ →* Rˣ) : IsCoeffTwist X S χ (X.principalSeriesAt W S (δ · * χ)) (X.principalSeriesAt W S δ) := by
    refine ⟨c, fun f => ⟨fun m => ?_, BorelIwasawa.twist_mem X c⟩⟩
    rw [← twistFun_inv_twistFun (X := X) (χ := χ) f]
    refine BorelIwasawa.twist_mem X (tw_tsub X (X.principalSeriesAt W S δ) c).symm.cls ?_
    exact (congrArg (X.ps W S) (funext fun i => mul_inv_cancel_right (δ i) χ)).ge m
  rw [fn_flagged_eq_flagged_chr, show chr p δ = fun i => (δ i.rev)⁻¹ * ep p K R (1 - N) from funext fun i => MonoidHom.ext fun x => by
    rw [show (1 - N : ℤ) = -(N - 1 : ℕ) by have := i.2; omega]; simp [chr, ep_apply_eq_eps_pow, mul_comm]]
  exact t (isClassFn_epsPow X lev nil _) _

variable (p N S) in
def flipCen (z : (Af K)ˣ × R) : (Af K)ˣ × R := (z.1⁻¹, z.2 * (eps p .univ R ((part S z.1 ^ N) ^ (1 - N : ℤ)) : Rˣ))

theorem flipCen_flipCen (z : (Af K)ˣ × R) : flipCen p N S (flipCen p N S z) = z := by
  simp only [flipCen, inv_inv, map_inv, inv_pow, _root_.inv_zpow, Units.mul_inv_cancel_right]

theorem hasCen {𝒵} (h : HasCen X S π 𝒵) : HasCen X S (tsub X S (ep p K R (1 - N)) (fn rfl π)) (flipCen p N S '' 𝒵) := by
  rintro _ ⟨z, m, rfl⟩ f k a
  have e := h z m _ ((mem_fn _).1 (mem_tsub.1 k)) (dl rfl a)
  simp only [map_mul, groupDual_groupDual, dl_part_comm, groupDual_nat, groupDual_diag, cls_part, part_part, Set.inter_self, cls_nat, det_diag, Fin.prod_const] at e
  rw [mul_inv, mul_smul, smul_comm z.2, smul_left_cancel_iff] at e
  rw [← e, inv_pow, map_inv, map_inv, inv_inv, map_pow, ep_apply_eq_eps_pow, ← map_zpow]
  exact mul_smul ..
end

variable {π π' : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)} {μ : W₁ →ₗ[R] W₂ →ₗ[R] W} {π₁ π₁' : Submodule R (GA K n → W₁)}
  {π₂ π₂' : Submodule R (GA K n' → W₂)} {b : Bool}

variable (X S χ σ) in
def lsub : Submodule R (LeviGroup n n' (Af K) → W) := σ.comap (scale fun a => (χ (X.cls (part S (Op.levi a))))⁻¹).toLinearMap

variable (X χ) in
def leviCharacterScaleEquiv : (LeviGroup n n' (Af K) → W) ≃ₗ[R] LeviGroup n n' (Af K) → W := scale fun a => χ (X.cls a.1) * χ (X.cls a.2)

theorem leviCharacterScaleEquiv_box (f : GA K n → W₁) (g : GA K n' → W₂) : leviCharacterScaleEquiv X χ (Sh.Face.box μ f g) = Sh.Face.box μ (tf X χ f) (tf X χ g) := funext fun a =>
  show (χ (X.cls a.1) * χ (X.cls a.2)) • μ (f a.1) (g a.2) = μ (tf X χ f a.1) (tf X χ g a.2) by simp [twistFun_apply, smul_smul, mul_comm]

theorem leviCharacterScaleEquiv_mem_lcoef_iff (c : IsClassFn S χ) {f} : leviCharacterScaleEquiv X χ f ∈ lcoef p S (lsub X S χ σ) ↔ f ∈ lcoef p S σ := by
  refine and_congr (forall_congr' fun x => ?_) (and_congr (forall₃_congr fun u m a => by simp [leviCharacterScaleEquiv, leviPart_apply, cong_one c m.1, cong_one c m.2])
    (and_congr (Filter.eventually_congr (((near_one (X := X) c).prod_nhds (near_one (X := X) c)).mono fun x e => by simp [leviCharacterScaleEquiv, e])) (by simp [leviCharacterScaleEquiv, smul_eq_zero_iff_eq])))
  rw [← σ.smul_mem_iff' (χ (X.cls (Op.levi x)))]
  simp only [leviCharacterScaleEquiv, ← map_mul, ← Sh.Face.cls_levi]
  simp [lsub, part_levi_eq_levi_leviPart, smul_smul, Pi.smul_def]

theorem isStep_tw (h : IsStep X S π σ) (t : IsCoeffTwist X S χ π π') : IsStep X S π' (lsub X S χ σ) := by
  have e : tsub X S χ (Sh.Face.ind X S σ) = Sh.Face.ind X S (lsub X S χ σ) := by
    refine Submodule.ext fun f => mem_tsub.trans (forall_congr' fun a => and_congr (by simp [cls_part]) ?_)
    rw [← σ.smul_mem_iff' (χ (X.cls (part S a))), lsub, Submodule.mem_comap]
    refine iff_of_eq (congrArg (· ∈ σ) (funext fun m => ?_))
    simp only [Pi.smul_apply, LinearEquiv.coe_coe, scale_apply, map_mul, mul_inv, mul_smul]
    rw [smul_comm (χ _), smul_inv_smul, smul_comm, part_part, Set.inter_self]
  exact ⟨h.lev, h.nil, h.pos, h.pos', Submodule.ext fun f => by rw [← e, ← tf_tf_inv_cancel (X := X) (χ := χ) f, t.mem, (tw_tsub X _ t.cls).mem, h.eq]⟩

theorem isProd_tw (t₁ : IsCoeffTwist X S χ π₁ π₁') (t₂ : IsCoeffTwist X S χ π₂ π₂') : IsProd p S σ μ π₁ π₂ → IsProd p S (lsub X S χ σ) μ π₁' π₂' := by
  rintro ⟨e, k⟩
  have i {M : Type} [AddCommGroup M] [Module R M] (u : M ≃ₗ[R] M) {A B : Submodule R M} (h : ∀ x, u x ∈ B ↔ x ∈ A) : ∃ i : A ≃ₗ[R] B, ∀ x, (i x).1 = u x :=
    ⟨u.ofSubmodules _ _ (by ext; simp [← h]), fun _ => rfl⟩
  obtain ⟨u, hu⟩ := i (M := GA K n → W₁) (scale fun a => χ (X.cls a)) t₁.mem
  obtain ⟨v, hv⟩ := i (M := GA K n' → W₂) (scale fun a => χ (X.cls a)) t₂.mem
  obtain ⟨w, hw⟩ := i (M := LeviGroup n n' (Af K) → W) (leviCharacterScaleEquiv X χ) fun _ => leviCharacterScaleEquiv_mem_lcoef_iff (σ := σ) t₁.cls
  refine ⟨(TensorProduct.congr u v).symm ≪≫ₗ e ≪≫ₗ w, u.surjective.forall.2 fun f => v.surjective.forall.2 fun g => ?_⟩
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_symm_tmul, LinearEquiv.symm_apply_apply, hu, hv, hw, k]
  exact leviCharacterScaleEquiv_box _ _

theorem endMap_twist (h : IsStep X S π σ) (k : IsProd p S σ μ π₁ π₂) (t : IsCoeffTwist X S χ π π') (t₁ : IsCoeffTwist X S χ π₁ π₁') (t₂ : IsCoeffTwist X S χ π₂ π₂') :
    endMap X S b π' (lsub X S χ σ) μ π₁' π₂' {b} ∘ₗ (ends X S π {b}).map _ id (tf X χ) =
      TensorProduct.map (Sys.map _ _ id (tf X χ)) (Sys.map _ _ id (tf X χ)) ∘ₗ endMap X S b π σ μ π₁ π₂ {b} := by
  have aw (r) : ∀ f ∈ lcoef p S σ, leviAlexanderWhitney X S (lsub X S χ σ) μ π₁' π₂' (Sys.of _ r (leviCharacterScaleEquiv X χ f)) =
      TensorProduct.map (Sys.map _ _ id (tf X χ)) (Sys.map _ _ id (tf X χ)) (leviAlexanderWhitney X S σ μ π₁ π₂ (Sys.of _ r f)) := by
    refine k.induct (fun f hf g hg => ?_) fun f hf g hg a a' => ?_
    · rw [leviCharacterScaleEquiv_box, (k.kunneth X).1 r f hf g hg, ((isProd_tw t₁ t₂ k).kunneth X).1 r _ ((t₁.mem f).2 hf) _ ((t₂.mem g).2 hg), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.map_tmul, (t₁.sys ∅).map_of hf, (t₂.sys ∅).map_of hg, List.map_id, List.map_id]
    · rw [map_add, of_add hf hg, of_add ((leviCharacterScaleEquiv_mem_lcoef_iff t.cls).2 hf) ((leviCharacterScaleEquiv_mem_lcoef_iff t.cls).2 hg)]
      simp only [map_add, a, a']
  refine Sys.hom_ext fun s ne f m => ?_
  simp only [endMap, LinearMap.comp_apply, toLevi]
  rw [(t.rel _ _).map_of m, (h.isCo_endCo (Set.mem_singleton b)).desc_of m, ((isStep_tw h t).isCo_endCo (Set.mem_singleton b)).desc_of ((t.rel _ _).sub s ne f m),
    List.map_id, endCo, endCo]
  split_ifs with ex
  swap; simp only [map_zero]
  have sh := ex.choose_spec
  generalize ex.choose = γ at sh ⊢
  by_cases inn : Inner₂ ((s.map (γ • ·)).map (Sh.Face.leviVertex b))
  swap; simp only [cup, of_take inn, map_zero]
  have m' := mem_parCoef (f := fun a => f ((X.emb γ)⁻¹ * a)) (E := {b}) h (by simpa) sh (X.valid_rel.sub_act γ s f m) inn
  have T : IsCellTrace X S b (cellTr n n' R X S b) := isCellTrace h.lev
  have e (u) : χ (princ u) = 1 := by simpa using t.cls.princ 1 u
  rw [cup, cup, ← aw _ _ (endCap_mem h T.cocycle _ m')]
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  have c (w) : χ (X.cls ((X.emb γ)⁻¹ * cell X b w y)) = χ (X.cls y.1) * χ (X.cls y.2) := by simp [cell, cls_nat, Sh.Face.cls_levi, X.cls_emb, e]
  simp only [endCap, leviCharacterScaleEquiv, scale_apply, twistFun_apply, c, Units.smul_def]
  rw [integ_smul (T.cocycle.dist _ trivial) (isSch_cell h m' y), smul_comm]

variable {T : Oper (n + n') R X S} {T' : Oper (n' + n) R X S} {len : ℕ} {T₁ U₁ : ℕ → Oper n R X S} {T₂ U₂ : ℕ → Oper n' R X S}
  {e : (ends X S π {b}).Ch →ₗ[R] (low X S π₁).Ch ⊗[R] (low X S π₂).Ch}

variable (X S π b) in
abbrev inc := (ends X S π {b}).map (high X S π {b}) id id

theorem inc_of {s f} (m : f ∈ (ends X S π {b}).sub s) : inc X S π b (Sys.of _ s f) = Sys.of _ s f :=
  have k : (ends X S π {b}).IsMap (high X S π {b}) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ z => by rwa [List.map_id]⟩
  (k.map_of m).trans (by rw [List.map_id, id])

variable (T len T₁ T₂ e) in
def Raw : Prop := ∀ F, inc X S π b ∘ₗ F = T.lin π _ ∘ₗ inc X S π b →
  Htpy R (-(deg K * (n * n') : ℕ)) (e ∘ₗ F) ((∑ a ∈ Finset.range len, TensorProduct.map ((T₁ a).lin π₁ ∅) ((T₂ a).lin π₂ ∅)) ∘ₗ e)

theorem Raw.post (H : Raw T len T₁ T₂ e) {f : (low X S π₁).Ch →ₗ[R] (low X S π₁').Ch} {g : (low X S π₂).Ch →ₗ[R] (low X S π₂').Ch} (hf : IsHom 0 f) (hg : IsHom 0 g)
    (a : ∀ i x, f ((T₁ i).lin π₁ ∅ x) = (U₁ i).lin π₁' ∅ (f x)) (c : ∀ i x, g ((T₂ i).lin π₂ ∅ x) = (U₂ i).lin π₂' ∅ (g x)) :
    Raw T len U₁ U₂ (TensorProduct.map f g ∘ₗ e) := fun F k => by
  refine (((H F k).left (isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ hf hg)).cast (add_zero _)).trans (.of_eq fun x => ?_)
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, TensorProduct.map_map]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (congrArg₂ _ (LinearMap.ext (a i)) (LinearMap.ext (c i))) _

theorem Raw.pre (H : Raw T len T₁ T₂ e) (lev : IsLev p S) (t : IsCoeffTwist X S χ π' π) :
    Raw (twistBy χ T) len T₁ T₂ (e ∘ₗ (ends X S π' {b}).map _ id (tf X χ)) := fun F k => by
  have i {χ} {π π' : Submodule R (GA K (n + n') → W)} (t : IsCoeffTwist X S χ π π') : ∀ x, inc X S π' b (Sys.map _ _ id (tf X χ) x) = Sys.map _ _ id (tf X χ) (inc X S π b x) :=
    LinearMap.congr_fun (f := _ ∘ₗ _) (g := _ ∘ₗ _) <| Sys.hom_ext fun s n f m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, inc_of m, (t.rel _ _).map_of m, inc_of ((t.rel _ _).sub s n f m), (t.sys _).map_of m.1]
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at k
  refine (((H (Sys.map _ _ id (tf X χ) ∘ₗ F ∘ₗ Sys.map _ _ id (tf X χ⁻¹)) (LinearMap.ext fun x => ?_)).right
    ((t.rel _ _).isHom X.valid_rel X.valid_rel)).cast (zero_add _)).congr fun x => ?_ <;> simp only [Function.comp_apply, LinearMap.comp_apply]
  · rw [i t, k, lin_twist T (X.isSupp_allow lev) t, ← i t]
    exact congrArg _ (congrArg _ (map_twistFun_inv_map_twistFun X.valid_rel (t.symm.rel _ _) (t.rel _ _) x))
  · rw [map_twistFun_inv_map_twistFun X.valid_rel (t.rel _ _) (t.symm.rel _ _)]

theorem Raw.back (t₁ : IsCoeffTwist X S χ₁ π₁ π₁') (t₂ : IsCoeffTwist X S χ₂ π₂ π₂')
    (H : Raw T len T₁ T₂ (TensorProduct.map (Sys.map _ (low X S π₁') id (tf X χ₁)) (Sys.map _ (low X S π₂') id (tf X χ₂)) ∘ₗ e)) :
    Raw T len (fun i => twistBy χ₁ (T₁ i)) (fun i => twistBy χ₂ (T₂ i)) e := by
  have := H.post ((t₁.symm.sys ∅).isHom X.valid_sys X.valid_sys) ((t₂.symm.sys ∅).isHom X.valid_sys X.valid_sys) (fun i => lin_back (T₁ i) empty_supp t₁)
    fun i => lin_back (T₂ i) empty_supp t₂
  have i {N χ} {W : Type} [AddCommGroup W] [Module R W] {π π' : Submodule R (GA K N → W)} (t : IsCoeffTwist X S χ π π') :
    Sys.map _ _ id (tf X χ⁻¹) ∘ₗ (low X S π).map (low X S π') id (tf X χ) = .id := LinearMap.ext (map_twistFun_inv_map_twistFun X.valid_sys (t.sys _) (t.symm.sys _))
  rwa [← LinearMap.comp_assoc, ← TensorProduct.map_comp, i t₁, i t₂, TensorProduct.map_id, LinearMap.id_comp] at this

theorem Raw.dual (c : n + n' = n' + n) (h : IsStep X S π σ) (k : IsProd p S σ μ π₁ π₂) (eq : HEq T T')
    (H : Raw T' len T₂ T₁ (endMap X S b (fn c π) (dualLeviFunctions σ) μ.flip (fn rfl π₂) (fn rfl π₁) {b})) :
    Raw T.dual len (fun i => (T₁ i).dual) (fun i => (T₂ i).dual) (endMap X S b π σ μ π₁ π₂ {b}) := fun F o => by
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
  replace H := H (D c _ _ ∘ₗ F ∘ₗ D c.symm _ _) <| LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply]
    rw [i, o, lin_dual T eq (X.isSupp_allow h.lev) (X.isSupp_allow h.lev) (supp_types c h.lev _), ← i, D_D (sys_symm e)]
  refine (face_dual h c k (b := b) (u := 1) (Z := D c _ _ ∘ₗ F ∘ₗ D c.symm _ _) (H.congr fun x => ?_) ((isHom_D e X.valid_rel).comp (hF.comp (isHom_D (sys_symm e) X.valid_rel)))
    (fun i : Fin len => isHom_lin (T₁ i) empty_supp) fun i => isHom_lin (T₂ i) empty_supp).congr fun x => ?_ <;>
    simp only [Function.comp_apply, LinearMap.comp_apply, one_smul, Finset.sum_range, lin_low, D_D e]

theorem tf_ep_natCast_eq (j : ℕ) : tf (N := N) (W := W) X (ep p K R j) = X.twist fun z => (eps p .univ R z : R) ^ j :=
  congrArg X.twist (funext fun z => by rw [ep_apply_eq_eps_pow, zpow_natCast]; rfl)

theorem _root_.ArtinAllFields.EF.Sh.Oper.HasBd.flip {𝒵₁ 𝒵₂} (H : T'.HasBd b (flipCen p n' S '' 𝒵₂) (flipCen p n S '' 𝒵₁) len T₂ T₁) (nil : IsNilpotent (p : R)) (eq : HEq T T') :
    T.flip.HasBd b 𝒵₁ 𝒵₂ len (fun i => (T₁ i).flip) fun i => (T₂ i).flip := by
  intro A W W₁ W₂ _ _ _ _ _ _ _ _ φ π σ μ π₀ π₁ π₂ tw h k e bij z₁ z₂
  obtain rfl := e.trans (tf_ep_natCast_eq n').symm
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
  rw [show (1 - n' + -(1 - (n + n' : ℕ)) : ℤ) = n by omega] at v
  have z (N 𝒵) : Prod.map id φ '' (flipCen p N S '' 𝒵) = flipCen p N S '' (Prod.map id φ '' 𝒵) :=
    Set.image_comm fun z => Prod.ext rfl ((φ.map_mul _ _).trans (congrArg (φ z.2 * ·) (EndMap.map_padic h.nil φ _)))
  have r : Raw (T'.push φ S) len (fun i => (T₂ i).push φ S) (fun i => (T₁ i).push φ S) _ := H A W W₂ W₁ φ _ _ _ _ _ _ _ (isStep_tw (isStep c h) t)
    (isProd_tw t₂ t₁ (isProd k)) (tf_ep_natCast_eq n) ⟨fun f => (v.mem f).2, (LeftInverse.injective twistFun_inv_twistFun).injOn, fun f m => ⟨_, (v.symm.mem f).2 m, tf_tf_inv_cancel f⟩⟩
    (by rw [z]; exact hasCen z₂) (by rw [z]; exact hasCen z₁)
  have m := (map_then X.valid_sys (t₂.sys ∅) (v.sys ∅) (tf X (ep p K A (1 - n'))) fun _ _ f _ => by rw [twistFun_twistFun, epsPow_mul]; congr 2; omega).2
  simp only [← LinearMap.comp_apply, ← LinearMap.ext_iff] at m
  replace r := r.pre h.lev t
  rw [LinearMap.comp_assoc, endMap_twist (isStep c h) (isProd k) t t₂ t₁, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_map, m] at r
  have q {N N'} (h : N = N') {T : Oper N R X S} {T' : Oper N' R X S} (e : HEq T T') (χ) : HEq (twistBy χ (T.push φ S)) (twistBy χ (T'.push φ S)) := by subst h e; rfl
  simp only [Oper.push_flip _ h.lev nil φ h.lev le_rfl]
  simp only [Oper.flip_eq]
  refine ((r.back u t₁).dual c h k (q c eq _)).post (U₁ := fun i => (twistBy (ep p K A (1 - n)) ((T₁ i).push φ S)).dual) (g := .id)
    ((t₀.sys ∅).isHom X.valid_sys X.valid_sys) .id (fun i x => ?_) fun _ _ => rfl
  rw [← lin_twist _ empty_supp t₀, Oper.twistBy_dual _ (cl _), ep_inv_eq_ep_neg, ← Oper.twistBy_mul _ (cl _) (cl _), epsPow_mul, e₁]

end ArtinAllFields.EF.Op.DualOperator
