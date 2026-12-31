import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CommutingMaps
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.PartitionsOfUnity
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} {S T : Set (Pl K)} {φ : R →+* R'} {la : (Af K)ˣ → R}
  {H : Hyp n R X S} {H' : Hyp n R' X S} {χ : (Af K)ˣ →* Rˣ} {χ' : (Af K)ˣ →* R'ˣ} {B B' : Set Bool}

theorem isMap_res (le : B' ⊆ B) : (H.high χ B).IsMap (H.high χ B') id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ z => by
    rw [List.map_id]; exact fun a m => z a (End.support_step_mono le m)⟩

theorem isMap_edge (b) : (H.edge χ b).IsMap (H.high χ {b}) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ z => by rwa [List.map_id]⟩

variable (H χ) in
abbrev endIn (b : Bool) : (H.edge χ b).Ch →ₗ[R] (H.high χ .univ).Ch := X.endIn S b H.π χ H.𝓘 _

section
variable (h : H.Ok χ)
include h
theorem ord_low : Ord X S H.low := ⟨⟨h.pos⟩, h.lev, h.nil, .sys _ _ (X.isSupp_allow h.lev)⟩
theorem ord_high (B) : Ord X S (H.high χ B) := ⟨inferInstance, h.lev, h.nil, .sys _ _ (X.isSupp_allow h.lev)⟩
theorem ord_edge (b) : Ord X S (H.edge χ b) := ⟨inferInstance, h.lev, h.nil, .rel _ _ _ (X.isSupp_allow h.lev) (X.isSupp_allow h.lev)⟩
theorem ord_part (b) : Ord X S (X.endPart S b H.π χ H.𝓘) := ⟨inferInstance, h.lev, h.nil, .rel _ _ _ (X.isSupp_allow h.lev) (X.isSupp_allow h.lev)⟩
theorem ord_one : Ord X S (X.one S χ) := ⟨inferInstance, h.lev, h.nil, .sys _ _ fun _ _ _ _ => trivial⟩
theorem admissible_one₂ : H.Ok 1 := { h with smooth := fun _ => IsLocallyConstant.const 1 }

theorem comm_res (le : B' ⊆ B) : Comm X S (inc (H.high χ B) (H.high χ B')) := comm_inc (ord_high h _) (ord_high h _) (isMap_res le)
theorem comm_edge (b) : Comm X S (inc (H.edge χ b) (H.high χ {b})) := comm_inc (ord_edge h _) (ord_high h _) (isMap_edge b)
theorem comm_endIn (b) : Comm X S (endIn H χ b) := (comm_inc (ord_part h b) (ord_edge h b) End.isMap_ends).of_surj
  (comm_inc (ord_part h b) (ord_high h _) End.isMap_high) (h.bijective_endPart b).2 (h.exact_end b).1 h.endIn_map
end

variable (H H' χ χ') in
structure Hom (w : H.W →ₛₗ[φ] H'.W) : Prop where
  src : H.Ok χ
  tgt : H'.Ok χ'
  types : H'.𝓘 = H.𝓘
  π : ∀ f ∈ H.π, w ∘ f ∈ H'.π
  chr : ∀ x, χ' (part S x) = φ (χ (part S x))

section
variable {N : ℕ} {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {w : W →ₛₗ[φ] W'} {π : Submodule R (GA K N → W)}
  {π' : Submodule R' (GA K N → W')} {A A₀ : Set (Pos K)} {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R' W'}

theorem change_sys (h : ∀ f ∈ π, w ∘ f ∈ π') : IsChange w (X.sys (coef S (cong p K N) π) A) (X.sys (coef S (cong p K N) π') A) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ ⟨a, b, c, C, k, e⟩ => ⟨fun x => h _ (a x), fun u m x => congrArg w (b u m x), c.mono fun _ c x => congrArg w (c x),
    C, k, fun x m => (congrArg w (e x m)).trans w.map_zero⟩, fun _ _ e x m => (congrArg w (e x m)).trans w.map_zero⟩

theorem change_rel (h : ∀ f ∈ π, w ∘ f ∈ π') : IsChange w (X.rel (coef S (cong p K N) π) A₀ A) (X.rel (coef S (cong p K N) π') A₀ A) :=
  have k (A) := change_sys (X := X) (S := S) (A := A) h
  ⟨rfl, fun _ _ => rfl, fun s f m => ⟨(k A).sub s f m.1, (k A₀).null s f m.2⟩, (k A).null⟩

variable (X S w Ψ Ψ') in
structure Good : Prop extends Chg X S Ψ Ψ' w where
  good : Module.Projective R Ψ.Ch ∧ IsQuo (RingHom.ker φ) (change w Ψ Ψ')

theorem wt_map (nil : IsNilpotent (p : R)) {δ : Fin N → (Af K)ˣ →* Rˣ} {δ' : Fin N → (Af K)ˣ →* R'ˣ} (e : ∀ i x, δ' i (part S x) = φ (δ i (part S x))) (t) :
    (X.wt S δ' t : R') = φ (X.wt S δ t) := by
  have a (T : Set (Pl K)) (x) : eps p T R' x = Units.map (φ : R →* R') (eps p T R x) := Units.ext (eps_map nil φ T x).symm
  have b (i x) : δ' i (part S x) = Units.map (φ : R →* R') (δ i (part S x)) := Units.ext (e i x)
  exact congrArg Units.val (show X.wt S δ' t = Units.map (φ : R →* R') (X.wt S δ t) by simp only [BorelIwasawa.wt_apply, map_prod, map_inv, map_mul, map_pow, a, b])

theorem comp_mem_flagged (nil : IsNilpotent (p : R)) {δ : Fin N → (Af K)ˣ →* Rˣ} {δ' : Fin N → (Af K)ˣ →* R'ˣ} (e : ∀ i x, δ' i (part S x) = φ (δ i (part S x))) :
    ∀ f ∈ X.principalSeriesAt W S δ, w ∘ f ∈ X.principalSeriesAt W' S δ' := fun f m b t h a => by
  simp only [Function.comp_apply, m b t h, map_smulₛₗ, wt_map nil e]

theorem good_of_tensor [Module R W'] [Module.Projective R W] (sm : ∀ (a : R) (x : W'), φ a • x = a • x) (quo : IsQuo (RingHom.ker φ) w) (c : IsChange w Ψ Ψ')
    {Φ : OrdinaryCoefficientSystem N K R R} (pr : Module.Projective R Φ.Ch) (sub : ∀ s, ∀ f ∈ Φ.sub s, ∀ x : W, (f · • x) ∈ Ψ.sub s)
    (h : ∃ E : W ⊗[R] Φ.Ch ≃ₗ[R] Ψ.Ch, ∀ x s, ∀ f ∈ Φ.sub s, E (x ⊗ₜ Φ.of s f) = Ψ.of s (f · • x))
    (E' : W' ⊗[R] Φ.Ch ≃+ Ψ'.Ch) (h' : ∀ x s, ∀ f ∈ Φ.sub s, E' (x ⊗ₜ Φ.of s f) = Ψ'.of s (f · • x)) :
    Module.Projective R Ψ.Ch ∧ IsQuo (RingHom.ker φ) (change w Ψ Ψ') := by
  obtain ⟨E, h⟩ := h
  let l : W →ₗ[R] W' := ⟨w.1, fun a x => (w.2 a x).trans (sm _ _)⟩
  have e (z) : change w Ψ Ψ' (E z) = E' (l.rTensor _ z) := by
    induction z with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | tmul x y =>
      induction y using Sys.Ch.ind with
      | add _ _ a b => simp only [TensorProduct.tmul_add, map_add, a, b]
      | of s f m => rw [h _ _ _ m, LinearMap.rTensor_tmul, h' _ _ _ m, c.of (sub s f m x)]; exact congrArg _ (funext fun _ => l.map_smul _ _)
  refine ⟨.of_equiv E, fun y => ?_, E.surjective.forall.2 fun z k => ?_⟩
  · obtain ⟨z, rfl⟩ := E'.surjective.comp (LinearMap.rTensor_surjective Φ.Ch (g := l) quo.surj) y
    exact ⟨_, e z⟩
  · obtain ⟨y, rfl⟩ := (rTensor_exact Φ.Ch l.exact_subtype_ker_map quo.surj z).1 (E'.map_eq_zero_iff.1 (e z ▸ k))
    clear k
    induction y with
    | zero => simp
    | add _ _ a b => simpa only [map_add] using add_mem a b
    | tmul x y => exact Submodule.smul_top_le_comap_smul_top _ (E.toLinearMap ∘ₗ (TensorProduct.mk R W _).flip y) (quo.ker x x.2)

variable (X S φ π π') in
def PS : Prop := ∃ (δ : Fin N → (Af K)ˣ →* Rˣ) (δ' : Fin N → (Af K)ˣ →* R'ˣ), IsChar p S δ ∧ (∀ i x, δ' i (part S x) = φ (δ i (part S x))) ∧
  π = X.principalSeriesAt W S δ ∧ π' = X.principalSeriesAt W' S δ'

theorem PS.ind (h : PS X S φ π π') (sm : IsLocallyConstant (χ ∘ part S)) (k : ∀ x, χ' (part S x) = φ (χ (part S x))) :
    PS X S φ (X.ind S π χ) (X.ind S π' χ') := by
  obtain ⟨δ, δ', h, e, rfl, rfl⟩ := h
  have := X.totallyComplex
  refine ⟨Fin.snoc (fun i => δ i / eps p .univ R) χ, Fin.snoc (fun i => δ' i / eps p .univ R') χ', ⟨h.lev, h.nil, Fin.lastCases ?_ fun i => ?_⟩,
    Fin.lastCases ?_ fun i x => ?_, ?_, ?_⟩ <;> simp only [BorelIwasawa.principalSeries_succ_eq_ind, Fin.snoc_last, Fin.snoc_castSucc]
  iterate 2 (congr 2; exact funext fun i => MonoidHom.ext fun x => (mul_div_cancel _ _).symm)
  · exact sm
  · exact (h.smooth i).div ((eps_smooth .univ h.nil).comp_continuous (Lc.continuous_part S))
  · exact k
  · rw [MonoidHom.div_apply, MonoidHom.div_apply, div_eq_mul_inv, div_eq_mul_inv, ← map_inv (eps p _ R), ← map_inv (eps p _ R'), Units.val_mul, Units.val_mul, map_mul, eps_map h.nil, e]

variable [Module.Projective R W] (h : PS X S φ π π') (quo : IsQuo (RingHom.ker φ) w) (hA : X.IsSupp S A)
include h quo hA

theorem PS.sys : Module.Projective R (X.sys (coef S (cong p K N) π) A).Ch ∧
    IsQuo (RingHom.ker φ) (change w (X.sys (coef S (cong p K N) π) A) (X.sys (coef S (cong p K N) π') A)) := by
  obtain ⟨δ, δ', h, e, rfl, rfl⟩ := h
  let := φ.toAlgebra
  let := Module.compHom W' φ
  have : IsScalarTower R R' W' := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨E, k⟩ := BorelIwasawa.tensor_sys W' X h (δ' := δ') e A
  exact good_of_tensor (Φ := X.ord S δ A R) (fun _ _ => rfl) quo (change_sys (comp_mem_flagged h.nil e))
    (X.valid_sys.projective fun s _ => have := (X.free_stalk h hA hA s).1; .of_free) (fun _ _ m => BorelIwasawa.smul_mem_ps X m) (X.exists_tensor h hA) E.toAddEquiv k

theorem PS.rel (h₀ : X.IsSupp S A₀) : Module.Projective R (X.rel (coef S (cong p K N) π) A₀ A).Ch ∧
    IsQuo (RingHom.ker φ) (change w (X.rel (coef S (cong p K N) π) A₀ A) (X.rel (coef S (cong p K N) π') A₀ A)) := by
  obtain ⟨δ, δ', h, e, rfl, rfl⟩ := h
  let := φ.toAlgebra
  let := Module.compHom W' φ
  have : IsScalarTower R R' W' := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨E, k⟩ := BorelIwasawa.tensor_rel W' X h (δ' := δ') e A₀ A
  exact good_of_tensor (Φ := X.rel (X.ps R S δ) A₀ A) (fun _ _ => rfl) quo (change_rel (comp_mem_flagged h.nil e))
    (X.valid_rel.projective fun s _ => have := (X.free_stalk h hA h₀ s).2; .of_free)
    (fun _ _ m x => ⟨BorelIwasawa.smul_mem_ps X m.1 x, fun a l => smul_eq_zero_of_left (m.2 a l) x⟩) (X.exists_tensor_rel h) E.toAddEquiv k
end

variable (H H' χ χ') in
structure Quo (w : H.W →ₛₗ[φ] H'.W) : Prop extends Hom H H' χ χ' w where
  goodLow : Good X S w H.low H'.low
  goodHigh : ∀ B, Good X S w (H.high χ B) (H'.high χ' B)
  goodEdge : ∀ b, Good X S w (H.edge χ b) (H'.edge χ' b)

namespace Hom
variable {w : H.W →ₛₗ[φ] H'.W} (h : Hom H H' χ χ' w)
include h

theorem ind : ∀ f ∈ X.ind S H.π χ, w ∘ f ∈ X.ind S H'.π χ' := fun f m a => by
  refine ⟨fun x => congrArg w ((m a).1 x), fun x => ?_, by simpa only [Function.comp_def, map_smulₛₗ, eps_map h.src.nil] using h.π _ (m a).2.2⟩
  rw [Function.comp_apply, (m a).2.1, map_smulₛₗ]
  simp only [MonoidHom.inv_apply, ← map_inv]
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, eps_map h.src.nil, h.chr, Function.comp_apply]

theorem low : Chg X S H.low H'.low w := ⟨by rw [Hyp.low, Hyp.low, h.types]; exact change_sys h.π, ord_low h.src, ord_low h.tgt⟩
theorem high (B) : Chg X S (H.high χ B) (H'.high χ' B) w := ⟨by rw [Hyp.high, Hyp.high, h.types]; exact change_sys h.ind, ord_high h.src B, ord_high h.tgt B⟩
theorem edge (b) : Chg X S (H.edge χ b) (H'.edge χ' b) w := ⟨by rw [Hyp.edge, Hyp.edge, h.types]; exact change_rel h.ind, ord_edge h.src b, ord_edge h.tgt b⟩

theorem res (le : B' ⊆ B) (x) : inc (H'.high χ' B) (H'.high χ' B') (change w _ _ x) = change w _ _ (inc (H.high χ B) (H.high χ B') x) :=
  (h.high B).map (h.high B') (isMap_res le) (isMap_res le) (fun _ => rfl) x

theorem endIn (b x) : FrameConstruction.endIn H' χ' b (change w _ _ x) = change w _ _ (FrameConstruction.endIn H χ b x) := by
  have k : Chg X S (X.endPart S b H.π χ H.𝓘) (X.endPart S b H'.π χ' H'.𝓘) w := ⟨by rw [h.types]; exact change_rel h.ind, ord_part h.src b, ord_part h.tgt b⟩
  obtain ⟨x, rfl⟩ := (h.src.bijective_endPart b).2 x
  rw [← k.map (h.edge b) End.isMap_ends End.isMap_ends fun _ => rfl, h.src.endIn_map, h.tgt.endIn_map]
  exact k.map (h.high _) End.isMap_high End.isMap_high (fun _ => rfl) x

theorem quo [Module.Projective R H.W] (ps : PS X S φ H.π H'.π) (k : IsQuo (RingHom.ker φ) w) : Quo H H' χ χ' w := by
  have s {𝓘} : X.IsSupp S (X.allow S 𝓘) := X.isSupp_allow h.src.lev
  have i := ps.ind (h.src.smooth 0) h.chr
  obtain ⟨W, π, 𝓘⟩ := H'
  obtain rfl : 𝓘 = H.𝓘 := h.types
  exact ⟨h, ⟨h.low, ps.sys k s⟩, fun B => ⟨h.high B, i.sys k s⟩, fun b => ⟨h.edge b, i.rel k s s⟩⟩
end Hom

variable {θ : (Af K)ˣ →* (Cyc R q)ˣ} {τ : Chr q K}

theorem aug_single (g) (a : R) : Cyc.aug R q (.single g a) = a := by simp [Cyc.aug]

theorem down_up (x) : H.augmentationCoefficientMap q (H.upW q x) = x := show Cyc.aug R q 1 • x = x by rw [map_one, one_smul]

variable (χ τ θ) in
structure IsDef : Prop where
  smooth : IsLocallyConstant (τ ∘ part S)
  val : ∀ x, (θ x).val = .single (τ x) (χ x).val

theorem exists_def (sm : IsLocallyConstant (τ ∘ part S)) (χ : (Af K)ˣ →* Rˣ) : ∃ θ, IsDef (S := S) χ θ τ :=
  ⟨(Units.map (algebraMap R (Cyc R q) : R →* Cyc R q)).comp χ * univ R τ, sm, fun x => by simp [univ]⟩

variable (q H) in
def Deforms : Prop := ∀ ⦃χ θ⦄ ⦃τ : Chr q K⦄, H.Ok χ → IsDef (S := S) χ θ τ → Quo (H.ext q) H θ χ (H.augmentationCoefficientMap q)

variable [NeZero q]

theorem taylor (x : Cyc R q) : ∃ t, x = algebraMap R _ (Cyc.aug R q x) + per R q 0 * t := by
  suffices per R q 0 ∣ x - algebraMap R _ (Cyc.aug R q x) from this.imp fun _ => eq_add_of_sub_eq'
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => rw [map_add, map_add, add_sub_add_comm]; exact a.add b
  | single g a =>
    simpa [per, aug_single, mul_sub, ← ofAdd_nsmul] using
      (sub_one_dvd_pow_sub_one (MonoidAlgebra.of R _ (.ofAdd 1) : Cyc R q) g.toAdd.val).mul_left (algebraMap R _ a)

theorem Good.isRed {N : ℕ} {W W' : Type} [AddCommGroup W] [Module (Cyc R q) W] [AddCommGroup W'] [Module R W'] {w : W →ₛₗ[(Cyc.aug R q).toRingHom] W'}
    {Ψ : OrdinaryCoefficientSystem N K (Cyc R q) W} {Ψ' : OrdinaryCoefficientSystem N K R W'} (h : Good X S w Ψ Ψ') : IsRed R q (change w Ψ Ψ') := by
  refine ⟨h.src.dg, h.tgt.dg, h.good.1, map_add _, (change w Ψ Ψ').2, h.hom, h.good.2.surj, fun x e => ?_⟩
  refine Submodule.smul_induction_on (h.good.2.ker x e) (fun a m x _ => ?_) fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by rw [a, b, smul_add]⟩
  obtain ⟨t, e⟩ := taylor a
  rw [show Cyc.aug R q a = 0 from m, map_zero, zero_add] at e
  exact ⟨t • x, by rw [e, mul_smul]⟩

theorem ext_pi_eq_flagged_of_eq_flagged (nil : IsNilpotent (p : R)) {δ} (e : H.π = X.principalSeriesAt H.W S δ) :
    (H.ext q).π = X.principalSeriesAt (H.ext q).W S fun i => (Units.map (algebraMap R (Cyc R q) : R →* Cyc R q)).comp (δ i) := by
  refine le_antisymm (Submodule.span_le.2 <| Set.image_subset_iff.2 fun f m => comp_mem_flagged (w := H.upW q) nil (fun _ _ => rfl) f (e.le m)) ?_
  change X.principalSeriesAt (Cyc R q ⊗[R] H.W) S _ ≤ Submodule.span (Cyc R q) ((fun (f : GA K n → H.W) a => (1 : Cyc R q) ⊗ₜ[R] f a) '' H.π)
  intro f m
  have b := MonoidAlgebra.basis (Multiplicative (ZMod q)) R
  obtain ⟨c, k⟩ : ∃ c : _ → Cyc R q ⊗[R] H.W →ₗ[R] H.W, ∀ z, ∑ i, b i ⊗ₜ c i z = z := ⟨fun i => TensorProduct.lift (LinearMap.lsmul R H.W ∘ₗ b.coord i), fun z => by
    induction z with
    | zero => simp
    | add x y a b => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, a, b]
    | tmul x y => simp [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]⟩
  rw [show f = ∑ i, b i • fun a => (1 : Cyc R q) ⊗ₜ[R] c i (f a) from funext fun a => by simp [TensorProduct.smul_tmul', k]]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun a => c i (f a), e.ge fun b t h a => ?_, rfl⟩)
  beta_reduce
  rw [m b t h, wt_map (φ := algebraMap R (Cyc R q)) (δ := δ) nil fun _ _ => by rfl, algebraMap_smul, map_smul]

theorem admissible_ext (h : H.Ok χ) (sm : IsLocallyConstant (θ ∘ part S)) : (H.ext q).Ok θ :=
  ⟨⟨h.lev, nil_map h.nil (algebraMap R _), fun _ => sm⟩, h.pos, h.proper, h.cut.imp_left fun ⟨_, e⟩ => ⟨_, ext_pi_eq_flagged_of_eq_flagged h.nil e⟩⟩

variable (q) in
theorem hom_up (h : H.Ok χ) : Hom H (H.ext q) 1 1 (H.upW q) :=
  ⟨admissible_one₂ h, admissible_ext h (IsLocallyConstant.const 1), rfl, fun f m => Submodule.subset_span (R := Cyc R q) (M := GA K n → Cyc R q ⊗[R] H.W) ⟨f, m, rfl⟩, fun _ => (map_one _).symm⟩

theorem hom_down (h : H.Ok χ) (df : IsDef (S := S) χ θ τ) : Hom (H.ext q) H θ χ (H.augmentationCoefficientMap q) := by
  refine ⟨admissible_ext h (.desc _ Units.val ?_ Units.val_injective), h, rfl, ?_, fun x => by rw [df.val]; exact (aug_single _ _).symm⟩
  · simpa only [Function.comp_def, df.val] using df.smooth.comp₂ (h.smooth 0) fun g a => MonoidAlgebra.single g a.val
  · let F : (GA K n → (H.ext q).W) →ₛₗ[(Cyc.aug R q).toRingHom] GA K n → H.W :=
      ⟨⟨(H.augmentationCoefficientMap q ∘ ·), fun _ _ => funext fun _ => map_add _ _ _⟩, fun _ _ => funext fun _ => (H.augmentationCoefficientMap q).2 _ _⟩
    refine fun f m => (Submodule.span_le (p := H.π.comap F)).2 (Set.image_subset_iff.2 fun f m => ?_) m
    change (fun a => H.augmentationCoefficientMap q (H.upW q (f a))) ∈ H.π
    simp only [down_up]; exact m

variable (H) in
def IsPrincipalSeries : Prop := Module.Projective R H.W ∧ ∃ δ, IsChar p S δ ∧ H.π = X.principalSeriesAt H.W S δ

theorem isChar_map {N : ℕ} {δ : Fin N → (Af K)ˣ →* Rˣ} (h : IsChar p S δ) (φ : R →+* R') : IsChar p S fun i => (Units.map (φ : R →* R')).comp (δ i) :=
  ⟨h.lev, nil_map h.nil φ, fun i => (h.smooth i).comp (Units.map (φ : R →* R'))⟩

theorem IsPrincipalSeries.ext : IsPrincipalSeries H → IsPrincipalSeries (H.ext q) := fun ⟨_, _, h, e⟩ =>
  ⟨inferInstanceAs (Module.Projective _ (Cyc R q ⊗[R] H.W)), _, isChar_map h _, ext_pi_eq_flagged_of_eq_flagged h.nil e⟩

theorem IsPrincipalSeries.deforms (ps : IsPrincipalSeries H) : Deforms q H := fun χ θ τ ok df => by
  have := (ps.ext (q := q)).1
  obtain ⟨-, δ, h, e⟩ := ps
  have k (x : (H.ext q).W) : x - H.upW q (H.augmentationCoefficientMap q x) ∈ RingHom.ker (Cyc.aug R q).toRingHom • (⊤ : Submodule (Cyc R q) (H.ext q).W) := by
    have ind {P : Cyc R q ⊗[R] H.W → Prop} (of : ∀ (a : Cyc R q) x, P (a • 1 ⊗ₜ x)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
      x.induction_on (by simpa using of 0 0) (by simpa [TensorProduct.smul_tmul'] using of) add
    replace ind : ∀ {P : (H.ext q).W → Prop}, (∀ (a : Cyc R q) x, P (a • H.upW q x)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x := @ind
    revert x
    refine ind (fun a x => ?_) fun x y a b => ?_
    · rw [map_smulₛₗ, down_up, map_smulₛₗ, ← sub_smul]
      exact Submodule.smul_mem_smul (by simp [aug_single]) trivial
    · rw [map_add, map_add, add_sub_add_comm]; exact add_mem a b
  exact (hom_down ok df).quo ⟨_, δ, isChar_map h (algebraMap R _), fun i x => ((Cyc.aug R q).commutes _).symm, ext_pi_eq_flagged_of_eq_flagged h.nil e, e⟩
    ⟨fun x => ⟨_, down_up x⟩, fun x e => by simpa only [e, map_zero, sub_zero] using k x⟩

end ArtinAllFields.Zeta.FrameConstruction
