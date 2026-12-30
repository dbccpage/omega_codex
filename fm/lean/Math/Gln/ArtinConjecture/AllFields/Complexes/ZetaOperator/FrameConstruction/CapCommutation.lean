import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.EndOperators
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.TensorBockstein
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} {S T : Set (Pl K)} {φ : R →+* R'} {la : (Af K)ˣ → R}
  {H : Hyp n R X S} {b : Bool} {κ : X.KroneckerData R} {k : ℕ} [NeZero q]

variable (q H) in
abbrev up : H.low.Ch →ₛₗ[algebraMap R (Cyc R q)] (H.ext q).low.Ch := change (H.upW q) _ _

theorem Good.cap_zeta {N : ℕ} {W W' : Type} [AddCommGroup W] [Module (Cyc R q) W] [AddCommGroup W'] [Module R W'] {w : W →ₛₗ[(Cyc.aug R q).toRingHom] W'}
    {Ψ : OrdinaryCoefficientSystem N K (Cyc R q) W} {Ψ' : OrdinaryCoefficientSystem N K R W'} (h : Good X S w Ψ Ψ') (c : IsCyc R q) {cap} (bo : IsIteratedBockstein R q (change w Ψ Ψ') k cap) (κ : X.KroneckerData R)
    (cl : IsClassFn S la) : Sim R (fun x => X.zeta S (kernel κ N N) la Ψ' (cap x)) fun x => cap (X.zeta S (kernel κ N N) la Ψ' x) := by
  obtain ⟨κ', e⟩ := exists_isKroneckerKernelImage κ h.tgt.nil (algebraMap R (Cyc R q))
  have a (x) : (Cyc.aug R q).toRingHom (algebraMap R _ x) = x := (Cyc.aug R q).commutes x
  have cl' := cls_map cl (algebraMap R (Cyc R q))
  refine .of (h.isRed.iteratedBockstein_natural_up_to_homotopy c h.isRed bo bo (h.src.hom κ' cl') .zero fun x => ?_)
  simpa only [a] using (h.zeta (κ := κ') (κ' := κ) (fun _ _ _ _ => by rw [e, a]) h.src.lev le_rfl cl' x).symm

theorem Quo.cap_end {χ θ} (Q : Quo (H.ext q) H θ χ (H.augmentationCoefficientMap q)) (c : IsCyc R q) {cap} {cap₁ : Module.End R (X.one S χ).Ch}
    (bo : IsIteratedBockstein R q (change (H.augmentationCoefficientMap q) ((H.ext q).edge θ b) (H.edge χ b)) k cap) (b₁ : IsIteratedBockstein R q (RankOneChains.chg X S θ (Cyc.aug R q).toRingHom χ) k cap₁) :
    Sim R (fun x => H.endMap χ b (cap x)) fun x => cap₁.lTensor _ (H.endMap χ b x) := by
  have u := (hom_up q Q.tgt).low
  obtain ⟨re, bt⟩ := isIteratedBockstein_tensorProduct Q.goodLow.isRed (RankOneChains.isRed X Q.src.1 fun x => (Q.chr x).symm) u.hom (fun x => by
    induction x using Sys.Ch.ind with
    | add _ _ a b => simp only [map_add, a, b]
    | of s f a => rw [u.of a, Q.goodLow.of (u.sub s f a)]; simp only [Function.comp_def, down_up]) b₁
  exact .of ((Q.goodEdge b).isRed.iteratedBockstein_natural_up_to_homotopy c re bo bt (hom_end Q.src b) (X.even_deg.mul_right n).natCast.neg fun x =>
    (Q.src.endMap_change Q.tgt (Set.mem_singleton b) (H.augmentationCoefficientMap q) Q.π Q.chr x).symm)

theorem Hom.cap {H' : Hyp n R' X S} {χ χ' θ θ'} {τ : Chr q K} {w : H.W →ₛₗ[φ] H'.W} (h : Hom H H' χ χ' w) (c : IsCyc R q) (D : Deforms q H) (D' : Deforms q H')
    (df : IsDef (S := S) χ θ τ) (df' : IsDef (S := S) χ' θ' τ) {B cap cap'} (bo : IsIteratedBockstein R q (change (H.augmentationCoefficientMap q) ((H.ext q).high θ B) (H.high χ B)) k cap)
    (bo' : IsIteratedBockstein R' q (change (H'.augmentationCoefficientMap q) ((H'.ext q).high θ' B) (H'.high χ' B)) k cap') : ∃ G : (H.high χ B).Ch →ₛₗ[φ] (H'.high χ' B).Ch,
    Deg (0 - k + 1) G ∧ ∀ x, change w _ _ (cap x) - cap' (change w _ _ x) = d (G x) + G (d x) := by
  have Q := D h.src df
  have Q' := D' h.tgt df'
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Cyc R q →+* Cyc R' q, ∀ g a, Φ (.single g a) = .single g (φ a) := ⟨MonoidAlgebra.mapRingHom _ φ, by simp⟩
  have au (a) : Cyc.aug R' q (Φ a) = φ (Cyc.aug R q a) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | single g a => rw [hΦ, aug_single, aug_single]
  obtain ⟨v, v₁, v₂⟩ : ∃ v : (H.ext q).W →ₛₗ[Φ] (H'.ext q).W, (∀ x, v (H.upW q x) = H'.upW q (w x)) ∧ ∀ x, H'.augmentationCoefficientMap q (v x) = w (H.augmentationCoefficientMap q x) := by
    obtain ⟨t, ht⟩ : ∃ t : Cyc R q ⊗[R] H.W →ₛₗ[φ] Cyc R' q ⊗[R'] H'.W, ∀ a x, t (a ⊗ₜ x) = Φ a ⊗ₜ w x :=
      ⟨TensorProduct.map ⟨⟨Φ, Φ.map_add⟩, by simp [Algebra.smul_def, hΦ]⟩ w, fun _ _ => rfl⟩
    have sm (a : Cyc R q) (z : Cyc R q ⊗[R] H.W) : t (a • z) = Φ a • t z := z.inductionOn (by simp [TensorProduct.smul_tmul', ht]) (by simp +contextual)
    have dn (z : Cyc R q ⊗[R] H.W) : TensorProduct.lift (LinearMap.lsmul R' H'.W ∘ₗ (Cyc.aug R' q).toLinearMap) (t z) =
        w (TensorProduct.lift (LinearMap.lsmul R H.W ∘ₗ (Cyc.aug R q).toLinearMap) z) := z.inductionOn (by simp [ht, au]) (by simp +contextual)
    exact ⟨⟨t.1, sm⟩, fun x => (ht 1 x).trans (congrArg (· ⊗ₜ w x) Φ.map_one), dn⟩
  have e : Hom (H.ext q) (H'.ext q) θ θ' v := by
    let F : (GA K n → (H.ext q).W) →ₛₗ[Φ] GA K n → (H'.ext q).W := ⟨⟨(v ∘ ·), fun _ _ => funext fun _ => map_add _ _ _⟩, fun _ _ => funext fun _ => v.2 _ _⟩
    exact ⟨Q.src, Q'.src, h.types, fun f m => (Submodule.span_le (p := (H'.ext q).π.comap F)).2 (Set.image_subset_iff.2 fun f m =>
      Submodule.subset_span (R := Cyc R' q) (M := GA K n → Cyc R' q ⊗[R'] H'.W) ⟨_, h.π f m, funext fun a => (v₁ (f a)).symm⟩) m, fun x => by rw [df.val, df'.val, hΦ, h.chr]⟩
  simpa only [Int.negOnePow_zero, Units.val_one, one_pow, one_smul] using
    (Q.goodHigh B).isRed.bockstein_naturality c (Q'.goodHigh B).isRed bo bo' hΦ (e.high B).hom (f := change w (H.high χ B) (H'.high χ' B)) fun x => by
      induction x using Sys.Ch.ind with
      | add _ _ a b => simp only [map_add, a, b]
      | of s f a =>
        rw [(e.high B).of a, (Q.high B).of a, (Q'.high B).of ((e.high B).sub s f a), (h.high B).of ((Q.high B).sub s f a)]
        simp only [Function.comp_def, v₂]

variable {u : Fin (r + 1) → Kˣ} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

variable (H u σ τ ψ) in
structure Modp : Prop where
  ok : H.Ok 1
  ch : (p : R) = 0
  basis : IsBasis S u σ τ ψ
  df : Deforms q H
  df' : Deforms q (H.ext q)

variable (σ τ) in
def Caps {B} (cap : CyclicPatchedModules.Cap r → Module.End R (H.high 1 B).Ch) : Prop := ∀ i, IsIteratedBockstein R q (H.red (τ (i.getD σ)) B) (if i = none then 2 else 1) (cap i)

variable (σ τ) in
def EdgeCaps (cap : CyclicPatchedModules.Cap r → Module.End R (H.edge 1 b).Ch) : Prop :=
  ∀ i, IsIteratedBockstein R q (change (H.augmentationCoefficientMap q) ((H.ext q).edge (univ R (τ (i.getD σ))) b) (H.edge 1 b)) (if i = none then 2 else 1) (cap i)

theorem polar_map (lev : IsLev p S) (h : RankOneChains.IsPolar p S la) (φ : R →+* R') (g : (Af K)ˣ) : RankOneChains.IsPolar p S fun x => φ (la (g * x)) :=
  ⟨cls_map (cls_shift h.cls g) φ, fun x y => by
    simpa only [finsum_mem_eq_finite_toFinset_sum _ lev.finite.powerset, map_sum, map_zsmul, map_zero, mul_assoc] using congrArg φ (h.kills (g * x) y),
    h.pro.imp fun _ e x y => by simp only [← mul_assoc, e]⟩

namespace Modp
variable (h : Modp H u σ τ ψ)
include h

theorem cyc : IsCyc R q := ⟨p, Fact.out, h.ch, h.basis.pow⟩
theorem isDef (a) : IsDef (S := S) 1 (univ R (τ a)) (τ a) := ⟨h.basis.smooth a, fun _ => rfl⟩
theorem quo (a) : Quo (H.ext q) H (univ R (τ a)) 1 (H.augmentationCoefficientMap q) := h.df h.ok (h.isDef a)
theorem red (a B) : IsRed R q (H.red (τ a) B) := ((h.quo a).goodHigh B).isRed

theorem exists_caps (B) : ∃ cap : CyclicPatchedModules.Cap r → Module.End R (H.high 1 B).Ch, Caps σ τ cap :=
  Classical.skolem.1 fun i : CyclicPatchedModules.Cap r => (h.red (i.getD σ) B).exists_isIteratedBockstein h.cyc (if i = none then 2 else 1)

theorem exists_edgeCaps (b) : ∃ cap : CyclicPatchedModules.Cap r → Module.End R (H.edge 1 b).Ch, EdgeCaps σ τ cap :=
  Classical.skolem.1 fun i : CyclicPatchedModules.Cap r => ((h.quo (i.getD σ)).goodEdge b).isRed.exists_isIteratedBockstein h.cyc (if i = none then 2 else 1)

variable {B : Set Bool} {cW : CyclicPatchedModules.Cap r → Module.End R (H.high 1 .univ).Ch} {cY : CyclicPatchedModules.Cap r → Module.End R (H.high 1 B).Ch}
  {cB : CyclicPatchedModules.Cap r → Module.End R (H.edge 1 b).Ch}

theorem hom_cap (c : Caps σ τ cY) (i) : IsHom (-CyclicPatchedModules.capDeg i) (cY i) := ((h.red _ B).isHom_of_isIteratedBockstein h.cyc (c i)).cast (by cases i <;> rfl)

theorem hom_edgeCap (c : EdgeCaps σ τ cB) (i) : IsHom (-CyclicPatchedModules.capDeg i) (cB i) := (((h.quo _).goodEdge b).isRed.isHom_of_isIteratedBockstein h.cyc (c i)).cast (by cases i <;> rfl)

theorem cap_res (c : Caps σ τ cW) (c' : Caps σ τ cY) (i) : Sim R (fun x => inc _ (H.high 1 B) (cW i x)) fun x => cY i (inc _ _ x) :=
  .of ((h.red _ _).iteratedBockstein_natural_up_to_homotopy h.cyc (h.red _ B) (c i) (c' i) (comm_res (h.quo _).src B.subset_univ).hom .zero fun x => ((h.quo _).res B.subset_univ x).symm)

theorem cap_endIn (c : EdgeCaps σ τ cB) (c' : Caps σ τ cW) (i) : Sim R (fun x => endIn H 1 b (cB i x)) fun x => cW i (endIn H 1 b x) :=
  .of (((h.quo _).goodEdge b).isRed.iteratedBockstein_natural_up_to_homotopy h.cyc (h.red _ _) (c i) (c' i) (comm_endIn (h.quo _).src b).hom .zero fun x => ((h.quo _).endIn b x).symm)

theorem polar_edge (hc : EdgeCaps σ τ cB) (κ : X.KroneckerData R) (po : RankOneChains.IsPolar p S la) : ∃ k : List (CyclicPatchedModules.Cap r) → H.low.Ch →ₗ[R] (H.edge 1 b).Ch,
    (∀ η, IsHom ((deg K * n : ℕ) + CyclicPatchedModules.deg η) (k η)) ∧ ∀ N : ℕ, ∃ t, Sim R (X.zeta S (kernel κ _ _) la (H.edge 1 b)) t ∧
      ∀ i ≤ (N : ℤ), ∀ x ∈ DifferentialGrading.X i, t x = ∑ η ∈ CyclicPatchedModules.words r N, k η (H.aug b ((η.map cB).prod x)) := by
  have hE := (ord_low h.ok).dg
  have hC := (ord_one h.ok).dg
  have re (a) := RankOneChains.isRed X (χ := 1) (h.quo a).src.1 fun x => ((h.quo a).chr x).symm
  choose c₁ b₁ using fun i : CyclicPatchedModules.Cap r => (re (i.getD σ)).exists_isIteratedBockstein h.cyc (if i = none then 2 else 1)
  have wd := Sim.prod (f := H.endMap 1 b) (h.hom_edgeCap hc) (b := fun i => (c₁ i).lTensor _)
    (fun i => hom_lTensor hE hC (((re _).isHom_of_isIteratedBockstein h.cyc (b₁ i)).cast (by cases i <;> rfl))) fun i => (h.quo _).cap_end h.cyc (hc i) (b₁ i)
  have wt (η : List (CyclicPatchedModules.Cap r)) (x : H.low.Ch) (y) : (η.map fun i => (c₁ i).lTensor H.low.Ch).prod (x ⊗ₜ y) = x ⊗ₜ (η.map c₁).prod y := by
    induction η with
    | nil => rfl
    | cons i η ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, LinearMap.lTensor_tmul]
  obtain ⟨ι, _, e, g, ce, eq⟩ := cls_decomp X h.ok.lev.finite po.cls
  obtain ⟨c, -, bd⟩ := boundary κ S n b
  obtain ⟨z, hz, bd⟩ : ∃ z : ι → Module.End R H.low.Ch, (∀ i, IsHom 0 (z i)) ∧ Sim R (fun x => H.endMap 1 b (X.zeta S (kernel κ _ _) la _ x))
      fun x => ∑ i, TensorProduct.map (z i) (X.zeta S (kernel κ 1 1) (fun y => la (g i * y)) _) (H.endMap 1 b x) :=
    ⟨fun i => c.val • X.zeta S (kernel κ n n) (fun x => eps p .univ R x⁻¹ * e i x) _, fun i => ((ord_low h.ok).hom κ (cls_div X h.ok.lev h.ok.nil (ce i))).smul hE c,
      (Sim.of (bd H 1 h.ok S h.ok.lev le_rfl ι la e _ (fun i => ⟨ce i, cls_shift po.cls (g i)⟩) eq)).congr (fun _ => rfl) fun x => by
        simp only [Function.comp_apply, TensorProduct.map_smul_left, Finset.smul_sum, LinearMap.sum_apply]⟩
  choose v F hv hF fo using fun i => RankOneChains.zeta_polar X h.ok.lev h.ch h.basis κ (la := fun y => la (g i * y)) (polar_map h.ok.lev po (.id R) (g i)) (cap := c₁)
    fun i => ⟨_, (h.isDef _).val, b₁ i⟩
  obtain ⟨G, hG, l, -⟩ := exists_inv h.ok b
  obtain ⟨k, hk, ek⟩ : ∃ k : List (CyclicPatchedModules.Cap r) → H.low.Ch →ₗ[R] H.low.Ch ⊗[R] (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch, (∀ η, IsHom (CyclicPatchedModules.deg η) (k η)) ∧ ∀ η x, k η x = ∑ i, z i x ⊗ₜ v i η := by
    refine ⟨fun η => ∑ i, (TensorProduct.mk R _ _).flip (v i η) ∘ₗ z i, fun η => ?_, fun η x => LinearMap.sum_apply _ _ _⟩
    simp only [LinearMap.coe_sum, Finset.sum_fn]
    exact IsHom.sum fun i _ => hom_comp (hom_tmul hE hC (hv i η).1 (hv i η).2) (hz i)
  refine ⟨fun η => G ∘ₗ k η, fun η => hom_comp hG (hk η), fun N => ?_⟩
  have s₁ := bd.trans ((Sim.sum .univ fun i => sim_map hE hC (hz i) (.of (hF i))).right (hom_end h.ok b))
  have s₂ := Sim.sum (CyclicPatchedModules.words r N) fun η => ((wd η).left (hom_tot h.ok)).left (hk η)
  have sw {a a' b' b'' : (H.edge 1 b).Ch → H.low.Ch ⊗[R] (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch} (s : Sim R a a') (s' : Sim R b' b'') :
      ∃ t, Sim R a t ∧ ∀ x, a' x = b'' x → t x = b' x :=
    ⟨_, ((s.add (.refl (-b'' ·))).add s'.symm).congr (fun x => (neg_add_cancel_right _ _).symm) fun _ => rfl, fun x e => by simp [e]⟩
  obtain ⟨t, s, et⟩ := sw s₁ s₂
  refine ⟨_, (l.right ((ord_edge h.ok b).hom κ po.cls)).symm.trans (s.left hG), fun m le x mx => (congrArg G (et x ?_)).trans (map_sum G _ _)⟩
  have := KunnethModels.X_le hE hC (LinearMap.eqLocus (∑ i, TensorProduct.map (z i) (F i))
    (∑ η ∈ CyclicPatchedModules.words r N, k η ∘ₗ tot H ∘ₗ (η.map fun i => (c₁ i).lTensor H.low.Ch).prod)).toAddSubgroup (fun i j s x _ y my => ?_) ((hom_end h.ok b).deg mx)
  · simpa only [Submodule.mem_toAddSubgroup, LinearMap.mem_eqLocus, LinearMap.sum_apply, LinearMap.comp_apply] using this
  simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_eqLocus, LinearMap.sum_apply, LinearMap.comp_apply, wt, tot_tmul, map_smul, TensorProduct.map_tmul,
    fun i => fo i N j (by omega) y my, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  simp only [ek, Finset.smul_sum]
  exact Finset.sum_comm

end ArtinAllFields.Zeta.FrameConstruction.Modp
