import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.SpreadingOut
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.NoetherNormalisation
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GenericProperties
section
open CategoryTheory Limits TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace GenericBijectivity
theorem tors_of_tensor {P M : Type} [CommRing P] [IsDomain P] [AddCommGroup M] [Module P M]
    [Algebra P ℂ] [Module.Flat P ℂ] (x : M) (hx : (1 : ℂ) ⊗ₜ[P] x = 0) : ∃ t : P, t ≠ 0 ∧ t • x = 0 := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (LinearMap.toSpanSingleton P M x) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    by_contra h0
    exact hcon t h0 (by simpa using ht)
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) _ hinj
  have h3 : (1 : ℂ) ⊗ₜ[P] (1 : P) = 0 := by
    apply h2
    simpa using hx
  have h4 := congrArg (TensorProduct.rid P ℂ) h3
  simp at h4
theorem tors_ideal {P A : Type} [CommRing P] [IsDomain P] [CommRing A] [Algebra P A] (K : Ideal A) (hK : K.FG)
    (H : ∀ k ∈ K, ∃ t : P, t ≠ 0 ∧ t • k = 0) : ∃ t : P, t ≠ 0 ∧ ∀ k ∈ K, t • k = 0 := by
  obtain ⟨G, rfl⟩ := hK
  classical
  choose! τ hτ0 hτ using fun k (hk : k ∈ Ideal.span (G : Set A)) => H k hk
  refine ⟨∏ k ∈ G, τ k, Finset.prod_ne_zero_iff.mpr fun k hk => hτ0 k (Ideal.subset_span hk), fun k hk => ?_⟩
  induction hk using Submodule.span_induction with
  | mem x hx =>
    rw [← Finset.mul_prod_erase G τ hx, mul_comm, mul_smul, hτ x (Ideal.subset_span hx), smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_comm, hx, smul_zero]
section
variable {P A C : Type} [CommRing P] [CommRing A] [CommRing C] [Algebra P A] [Algebra P C]
theorem pow_range (μ : A →ₐ[P] C) (s : P) (G : Set C) (hG : Algebra.adjoin P G = ⊤)
    (H : ∀ c ∈ G, ∃ x, μ x = s • c) (c : C) : ∃ (n : ℕ) (x : A), μ x = s ^ n • c := by
  have hc : c ∈ Algebra.adjoin P G := hG ▸ Algebra.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem c hc => obtain ⟨x, hx⟩ := H c hc; exact ⟨1, x, by simpa using hx⟩
  | algebraMap r => exact ⟨0, algebraMap P A r, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, x, hx⟩ := ha
    obtain ⟨m, y, hy⟩ := hb
    refine ⟨n + m, s ^ m • x + s ^ n • y, ?_⟩
    rw [map_add, map_smul, map_smul, hx, hy, smul_add, smul_smul, smul_smul, pow_add, mul_comm (s ^ m), mul_comm (s ^ n) (s ^ m),
      mul_comm (s ^ m) (s ^ n)]
  | mul a b _ _ ha hb =>
    obtain ⟨n, x, hx⟩ := ha
    obtain ⟨m, y, hy⟩ := hb
    refine ⟨n + m, x * y, ?_⟩
    rw [map_mul, hx, hy, smul_mul_smul_comm, pow_add]
theorem isLoc (μ : A →ₐ[P] C) (s : P) (hK : ∀ k, μ k = 0 → s • k = 0)
    (hR : ∀ c : C, ∃ (n : ℕ) (x : A), μ x = s ^ n • c) (L : Type) [CommRing L] [Algebra C L] [Algebra A L]
    [IsLocalization.Away (algebraMap P C s) L] (ham : ∀ x : A, algebraMap A L x = algebraMap C L (μ x)) :
    IsLocalization.Away (algebraMap P A s) L := by
  set c₀ := algebraMap P C s with hc₀
  have hμ : μ (algebraMap P A s) = c₀ := μ.commutes s
  have hsm : ∀ (n : ℕ) (c : C), s ^ n • c = c₀ ^ n * c := fun n c => by
    rw [Algebra.smul_def, map_pow]
  rw [IsLocalization.Away, _root_.isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    rw [ham, hμ]
    exact (IsLocalization.Away.algebraMap_isUnit c₀).pow n
  · intro z
    obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers c₀) z
    obtain ⟨n, x, hx⟩ := hR c
    refine ⟨(x, ⟨algebraMap P A s ^ (n + m), n + m, rfl⟩), ?_⟩
    simp only at hz ⊢
    rw [ham, ham, hx, hsm, map_pow, hμ, map_mul, map_pow, ← hz, map_pow, pow_add, map_pow]
    ring
  · intro x y hxy
    rw [ham, ham] at hxy
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers c₀) _).mp hxy
    refine ⟨⟨algebraMap P A s ^ (n + 1), n + 1, rfl⟩, ?_⟩
    have h0 : μ (algebraMap P A s ^ n * (x - y)) = 0 := by
      rw [map_mul, map_pow, hμ, map_sub, mul_sub, sub_eq_zero]
      exact hc
    have h1 := hK _ h0
    simp only
    rw [Algebra.smul_def] at h1
    rw [← sub_eq_zero, ← mul_sub, pow_succ, mul_comm _ (algebraMap P A s), mul_assoc]
    exact h1
theorem isRingBaseChange_of_localization {κ D : Type} [CommRing κ] [CommRing D] (μ : A →ₐ[P] C) (s : P) (ψ : P →+* κ) (hs : IsUnit (ψ s))
    (L : Type) [CommRing L] [Algebra C L] [Algebra A L]
    [IsLocalization.Away (algebraMap P C s) L] [IsLocalization.Away (algebraMap P A s) L]
    (ham : ∀ x : A, algebraMap A L x = algebraMap C L (μ x))
    (k : κ →+* D) (m : C →+* D) (H : IsRingBaseChange ψ (algebraMap P C) k m) :
    IsRingBaseChange ψ (algebraMap P A) k (m.comp μ.toRingHom) := by
  have hw : ∀ p, k (ψ p) = m (algebraMap P C p) := fun p => congrArg (fun f => CommRingCat.Hom.hom f p) H.w
  have hμ : ∀ p, μ (algebraMap P A p) = algebraMap P C p := μ.commutes
  have key : ∀ (R : Type) [CommRing R] (u : κ →+* R) (v : A →+* R), u.comp ψ = v.comp (algebraMap P A) →
      ∃ w : D →+* R, w.comp k = u ∧ w.comp (m.comp μ.toRingHom) = v ∧
        ∀ w' : D →+* R, w'.comp k = u → w'.comp (m.comp μ.toRingHom) = v → w' = w := by
    intro R _ u v huv
    have hv : IsUnit (v (algebraMap P A s)) := by
      rw [← RingHom.comp_apply, ← huv]
      exact hs.map u
    let vl : L →+* R := IsLocalization.Away.lift (algebraMap P A s) hv
    have hvl : ∀ x, vl (algebraMap A L x) = v x := fun x => IsLocalization.Away.lift_eq _ hv x
    let v' : C →+* R := vl.comp (algebraMap C L)
    have hv' : ∀ x, v' (μ x) = v x := fun x => by
      change vl (algebraMap C L (μ x)) = v x
      rw [← ham, hvl]
    have w1 : u.comp ψ = v'.comp (algebraMap P C) := by
      ext p
      rw [huv, RingHom.comp_apply, RingHom.comp_apply, ← hμ, hv']
    have hD : ∃ w : D →+* R, w.comp k = u ∧ w.comp m = v' :=
      ⟨(H.desc (CommRingCat.ofHom u) (CommRingCat.ofHom v') (by ext x; exact congrArg (· x) w1)).hom,
        congrArg CommRingCat.Hom.hom (H.inl_desc _ _ _), congrArg CommRingCat.Hom.hom (H.inr_desc _ _ _)⟩
    obtain ⟨w, hwk, hwm⟩ := hD
    refine ⟨w, hwk, ?_, ?_⟩
    · ext x
      rw [← hv', ← hwm]
      rfl
    · intro w' h1 h2
      have ht : ∀ x, w' (m (μ x)) = v x := fun x => congrArg (· x) h2
      have htu : IsUnit ((w'.comp m) (algebraMap P C s)) := by
        rw [RingHom.comp_apply, ← hμ, ht]
        exact hv
      let tl : L →+* R := IsLocalization.Away.lift (algebraMap P C s) htu
      have htl : ∀ c, tl (algebraMap C L c) = w' (m c) := fun c => IsLocalization.Away.lift_eq _ htu c
      have e : tl = vl := IsLocalization.ringHom_ext (Submonoid.powers (algebraMap P A s)) (by
        ext x
        simp only [RingHom.comp_apply]
        rw [hvl, ham, htl, ht])
      have e2 : w'.comp m = w.comp m := by
        ext c
        rw [hwm, RingHom.comp_apply, ← htl, e]
        rfl
      have := H.hom_ext (k := CommRingCat.ofHom w') (l := CommRingCat.ofHom w)
        (by ext x; exact congrArg (· x) (h1.trans hwk.symm)) (by ext x; exact congrArg (· x) e2)
      exact congrArg CommRingCat.Hom.hom this
  have hsq : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom k =
      CommRingCat.ofHom (algebraMap P A) ≫ CommRingCat.ofHom (m.comp μ.toRingHom) := by
    ext p
    simpa [hμ] using hw p
  have hc : ∀ c : PushoutCocone (CommRingCat.ofHom ψ) (CommRingCat.ofHom (algebraMap P A)),
      c.inl.hom.comp ψ = c.inr.hom.comp (algebraMap P A) := fun c =>
    congrArg CommRingCat.Hom.hom c.condition
  refine ⟨⟨hsq⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun c => CommRingCat.ofHom (key c.pt c.inl.hom c.inr.hom (hc c)).choose) ?_ ?_ ?_⟩⟩
  · intro c
    ext x
    exact congrArg (· x) (key c.pt c.inl.hom c.inr.hom (hc c)).choose_spec.1
  · intro c
    ext x
    exact congrArg (· x) (key c.pt c.inl.hom c.inr.hom (hc c)).choose_spec.2.1
  · intro c w' h1 h2
    have := (key c.pt c.inl.hom c.inr.hom (hc c)).choose_spec.2.2 w'.hom
      (congrArg CommRingCat.Hom.hom h1) (congrArg CommRingCat.Hom.hom h2)
    exact CommRingCat.hom_ext this
theorem lTensor_bijective_of_isRingBaseChange {D : Type} [CommRing D] [Algebra P ℂ] (μ : A →ₐ[P] C) (k : ℂ →+* D) (m : C →+* D)
    (P1 : IsRingBaseChange (algebraMap P ℂ) (algebraMap P A) k (m.comp μ.toRingHom))
    (P2 : IsRingBaseChange (algebraMap P ℂ) (algebraMap P C) k m) :
    Function.Bijective (LinearMap.lTensor ℂ μ.toLinearMap) := by
  have TA := CommRingCat.isPushout_tensorProduct P ℂ A
  have TC := CommRingCat.isPushout_tensorProduct P ℂ C
  let iA := TA.isoIsPushout _ _ P1
  let iC := TC.isoIsPushout _ _ P2
  let f : ℂ ⊗[P] A →+* ℂ ⊗[P] C := (Algebra.TensorProduct.map (AlgHom.id P ℂ) μ).toRingHom
  have a1 := TA.inl_isoIsPushout_hom (CommRingCat.of ℂ) (CommRingCat.of A) P1
  have a3 := TA.inr_isoIsPushout_hom (CommRingCat.of ℂ) (CommRingCat.of A) P1
  have a2 := TC.inl_isoIsPushout_hom (CommRingCat.of ℂ) (CommRingCat.of C) P2
  have a4 := TC.inr_isoIsPushout_hom (CommRingCat.of ℂ) (CommRingCat.of C) P2
  have b1 : CommRingCat.ofHom (S := ℂ ⊗[P] A) Algebra.TensorProduct.includeLeftRingHom ≫ CommRingCat.ofHom f =
      CommRingCat.ofHom (S := ℂ ⊗[P] C) Algebra.TensorProduct.includeLeftRingHom := by
    ext x
    simp [f]
  have b2 : CommRingCat.ofHom (S := ℂ ⊗[P] A) Algebra.TensorProduct.includeRight.toRingHom ≫ CommRingCat.ofHom f =
      CommRingCat.ofHom μ.toRingHom ≫ CommRingCat.ofHom (S := ℂ ⊗[P] C) Algebra.TensorProduct.includeRight.toRingHom := by
    ext x
    simp [f]
  have hf : CommRingCat.ofHom f ≫ iC.hom = iA.hom := by
    apply TA.hom_ext
    · rw [← Category.assoc, b1]
      exact a2.trans a1.symm
    · rw [← Category.assoc, b2, Category.assoc]
      exact (congrArg (CommRingCat.ofHom μ.toRingHom ≫ ·) a4).trans a3.symm
  have e : CommRingCat.ofHom f = iA.hom ≫ iC.inv := by
    rw [← hf]
    simp
  have : IsIso (CommRingCat.ofHom f) := e ▸ inferInstance
  have hb : Function.Bijective f := ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom f)
  have ef : ⇑(LinearMap.lTensor ℂ μ.toLinearMap) = ⇑f := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [f]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [ef]
  exact hb
theorem generic_isRingBaseChange_of_bijective {D : Type} [CommRing D] [IsDomain P] [IsNoetherianRing P] [Algebra P ℂ] [Module.Flat P ℂ]
    [Algebra.FiniteType P A] [Algebra.FiniteType P C] (μ : A →ₐ[P] C) (k : ℂ →+* D) (m : C →+* D)
    (P1 : IsRingBaseChange (algebraMap P ℂ) (algebraMap P A) k (m.comp μ.toRingHom))
    (P2 : IsRingBaseChange (algebraMap P ℂ) (algebraMap P C) k m) :
    ∃ s : P, s ≠ 0 ∧ ∀ (κ D' : Type) [CommRing κ] [CommRing D'] (ψ : P →+* κ), IsUnit (ψ s) →
      ∀ (k' : κ →+* D') (m' : C →+* D'), IsRingBaseChange ψ (algebraMap P C) k' m' →
        IsRingBaseChange ψ (algebraMap P A) k' (m'.comp μ.toRingHom) := by
  have hb := lTensor_bijective_of_isRingBaseChange μ k m P1 P2
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing P A
  have h1 : ∀ x ∈ RingHom.ker μ, ∃ t : P, t ≠ 0 ∧ t • x = 0 := by
    intro x hx
    apply tors_of_tensor
    apply hb.1
    have hx' : μ x = 0 := hx
    simp [hx']
  obtain ⟨t₁, ht₁, hK⟩ := tors_ideal (P := P) (RingHom.ker μ) (IsNoetherian.noetherian _) h1
  have h2 : ∀ c : C, ∃ t : P, t ≠ 0 ∧ ∃ x, μ x = t • c := by
    intro c
    let q := (LinearMap.range μ.toLinearMap).mkQ
    have hq : (1 : ℂ) ⊗ₜ[P] q c = 0 := by
      obtain ⟨y, hy⟩ := hb.2 ((1 : ℂ) ⊗ₜ[P] c)
      have e : LinearMap.lTensor ℂ q (LinearMap.lTensor ℂ μ.toLinearMap y) = 0 := by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        have : q.comp μ.toLinearMap = 0 := by
          ext x
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
        rw [this, LinearMap.lTensor_zero]
        rfl
      rw [hy, LinearMap.lTensor_tmul] at e
      exact e
    obtain ⟨t, ht, hz⟩ := tors_of_tensor (q c) hq
    rw [← map_smul] at hz
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    exact ⟨t, ht, x, hx⟩
  obtain ⟨G, hG⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra P C).FG)
  classical
  choose τ hτ0 hτ using h2
  let t₂ : P := ∏ c ∈ G, τ c
  have ht₂ : t₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hτ0 c
  have hG2 : ∀ c ∈ G, ∃ x, μ x = t₂ • c := by
    intro c hc
    obtain ⟨x, hx⟩ := hτ c
    refine ⟨(∏ d ∈ G.erase c, τ d) • x, ?_⟩
    rw [map_smul, hx, smul_smul, mul_comm, Finset.mul_prod_erase G τ hc]
  let s : P := t₁ * t₂
  have hK' : ∀ x, μ x = 0 → s • x = 0 := fun x hx => by
    change (t₁ * t₂) • x = 0
    rw [mul_comm, mul_smul, hK x hx, smul_zero]
  have hR' := pow_range μ s (G : Set C) hG (fun c hc => by
    obtain ⟨x, hx⟩ := hG2 c hc
    exact ⟨t₁ • x, by
      change _ = (t₁ * t₂) • c
      rw [map_smul, hx, mul_smul]⟩)
  let L := Localization.Away (algebraMap P C s)
  letI : Algebra A L := ((algebraMap C L).comp μ.toRingHom).toAlgebra
  have ham : ∀ x : A, algebraMap A L x = algebraMap C L (μ x) := fun _ => rfl
  haveI := isLoc μ s hK' hR' L ham
  exact ⟨s, mul_ne_zero ht₁ ht₂, fun κ D' _ _ ψ hψ k' m' H => isRingBaseChange_of_localization μ s ψ hψ L ham k' m' H⟩
end
end GenericBijectivity
end UniformisedCompactification
end
end
section
open CategoryTheory Limits TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace GenericBijectivity
theorem ring_final {S S' A C D : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing C] [CommRing D]
    [Algebra S S'] [Algebra S' ℂ] [Algebra S ℂ] [IsScalarTower S S' ℂ] [IsDomain S'] [IsNoetherianRing S']
    [Module.Flat S' ℂ] (jA : S →+* A) (hjf : jA.FiniteType) (c : S' →+* C) (hc : c.FiniteType) (la : A →+* C)
    (w : la.comp jA = c.comp (algebraMap S S')) (k : ℂ →+* D) (m : C →+* D)
    (P2 : IsRingBaseChange (algebraMap S' ℂ) c k m) (P1 : IsRingBaseChange (algebraMap S ℂ) jA k (m.comp la)) :
    ∃ s : S', s ≠ 0 ∧ ∀ (κ D' : Type) [CommRing κ] [CommRing D'] (ψ : S' →+* κ), IsUnit (ψ s) →
      ∀ (k' : κ →+* D') (m' : C →+* D'), IsRingBaseChange ψ c k' m' →
        IsRingBaseChange (ψ.comp (algebraMap S S')) jA k' (m'.comp la) := by
  letI : Algebra S A := jA.toAlgebra
  letI : Algebra S' C := c.toAlgebra
  letI : Algebra S C := (c.comp (algebraMap S S')).toAlgebra
  haveI : IsScalarTower S S' C := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S A := hjf
  haveI : Algebra.FiniteType S' C := hc
  let g : A →ₐ[S] C := { la with commutes' := fun r => congrArg (· r) w }
  let μ : S' ⊗[S] A →ₐ[S'] C := Algebra.TensorProduct.lift (Algebra.ofId S' C) g (fun _ _ => Commute.all _ _)
  have T := CommRingCat.isPushout_tensorProduct S S' A
  have e0 : CommRingCat.ofHom (S := S' ⊗[S] A) Algebra.TensorProduct.includeLeftRingHom =
      CommRingCat.ofHom (algebraMap S' (S' ⊗[S] A)) := by
    ext x
    rfl
  rw [e0] at T
  have e3 : ∀ {D' : Type} [CommRing D'] (m' : C →+* D'),
      CommRingCat.ofHom (S := S' ⊗[S] A) Algebra.TensorProduct.includeRight.toRingHom ≫
        CommRingCat.ofHom (m'.comp μ.toRingHom) = CommRingCat.ofHom (m'.comp la) := by
    intro D' _ m'
    ext a
    change m' (μ (1 ⊗ₜ a)) = m' (la a)
    congr 1
    simp only [μ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have e1 : CommRingCat.ofHom (algebraMap S S') ≫ CommRingCat.ofHom (algebraMap S' ℂ) =
      CommRingCat.ofHom (algebraMap S ℂ) := by
    rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have P1' : IsRingBaseChange (algebraMap S' ℂ) (algebraMap S' (S' ⊗[S] A)) k (m.comp μ.toRingHom) := by
    have p : CommRingCat.ofHom (algebraMap S' ℂ) ≫ CommRingCat.ofHom k =
        CommRingCat.ofHom (algebraMap S' (S' ⊗[S] A)) ≫ CommRingCat.ofHom (m.comp μ.toRingHom) := by
      rw [P2.w]
      ext x
      exact congrArg m (μ.commutes x).symm
    refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (algebraMap S S')) (v₁₁ := CommRingCat.ofHom (algebraMap S A))
      (h₂₁ := CommRingCat.ofHom (S := S' ⊗[S] A) Algebra.TensorProduct.includeRight.toRingHom) ?_ p T
    rw [e1, e3]
    exact P1
  obtain ⟨s, hs, H⟩ := generic_isRingBaseChange_of_bijective μ k m P1' P2
  refine ⟨s, hs, fun κ D' _ _ ψ hψ k' m' Q => ?_⟩
  have Q' := H κ D' ψ hψ k' m' Q
  have big := T.paste_horiz Q'
  rw [e3] at big
  exact big
end GenericBijectivity
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
def FinitelyGeneratedModelOfSections : Prop := ForAllComplexBaseChanges fun S _ _ Z _ h hC eC => ∀ (U : Z.Opens) (T : Finset Γ(Z, U)),
  (sectionsStructureHom hC (eC ⁻¹ᵁ U)).FiniteType →
  ∃ (B : Subring Γ(Z, U)) (j : S →+* B), B.subtype.comp j = sectionsStructureHom h U ∧ j.FiniteType ∧ (∀ t ∈ T, t ∈ B) ∧
    IsRingBaseChange (algebraMap S ℂ) j (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ((eC.app U).hom.comp B.subtype)
def SectionsBaseChangeOnGenericFibres : Prop := ForAllComplexBaseChanges fun S _ _ Z ZC h hC eC => ∀ (U : Z.Opens) (G : Finset Γ(Z, U))
  (B : Subring Γ(Z, U)) (j : S →+* B), B.subtype.comp j = sectionsStructureHom h U → j.FiniteType → (∀ g ∈ G, g ∈ B) →
  (∀ g ∈ G, IsAffineOpen (ZC.basicOpen (eC.app U g))) → (⨆ g ∈ G, ZC.basicOpen (eC.app U g)) = eC ⁻¹ᵁ U →
  IsRingBaseChange (algebraMap S ℂ) j (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ((eC.app U).hom.comp B.subtype) →
  HoldsOnGenericFibres h fun _ _ _ φ h' e => IsRingBaseChange φ j (sectionsStructureHom h' (e ⁻¹ᵁ U)) ((e.app U).hom.comp B.subtype)
theorem generic_iso_of_complex_of_fibre (hCp : FinitelyGeneratedModelOfSections) (hFp : SectionsBaseChangeOnGenericFibres) : SectionsCommuteWithGenericBaseChange := by
  classical
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U G T hG hcov hft
  obtain ⟨B, j, hj, hjf, hT, hbc⟩ := hCp S Z ZC h hC eC hpb U (G ∪ T) hft
  exact ⟨B, j, hj, hjf, fun t ht => hT t (Finset.mem_union_right _ ht), hbc,
    hFp S Z ZC h hC eC hpb U G B j hj hjf (fun g hg => hT g (Finset.mem_union_left _ hg)) hG hcov hbc⟩
namespace GenericFibreTransfer
theorem holdsGenericallyOnBase_and {S : Type} [CommRing S] [IsDomain S] {P Q : ∀ (κ : Type) [Field κ], (S →+* κ) → Prop}
    (hP : HoldsGenericallyOnBase S P) (hQ : HoldsGenericallyOnBase S Q) : HoldsGenericallyOnBase S fun κ _ φ => P κ φ ∧ Q κ φ := by
  obtain ⟨s, hs, hsP⟩ := hP
  obtain ⟨t, ht, htQ⟩ := hQ
  refine ⟨s * t, mul_ne_zero hs ht, fun κ _ _ φ hφ => ?_⟩
  rw [map_mul] at hφ
  exact ⟨hsP κ φ (left_ne_zero_of_mul hφ), htQ κ φ (right_ne_zero_of_mul hφ)⟩
theorem holdsGenericallyOnBase_mono {S : Type} [CommRing S] {P Q : ∀ (κ : Type) [Field κ], (S →+* κ) → Prop}
    (hP : HoldsGenericallyOnBase S P) (hPQ : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : S →+* κ), P κ φ → Q κ φ) :
    HoldsGenericallyOnBase S Q := by
  obtain ⟨s, hs, hsP⟩ := hP
  exact ⟨s, hs, fun κ _ _ φ hφ => hPQ κ φ (hsP κ φ hφ)⟩
theorem holdsGenericallyOnBase_true (S : Type) [CommRing S] [Nontrivial S] : HoldsGenericallyOnBase S fun _ _ _ => True :=
  ⟨1, one_ne_zero, fun _ _ _ _ _ => trivial⟩
theorem holdsGenericallyOnBase_finset {S : Type} [CommRing S] [IsDomain S] {ι : Type} (I : Finset ι)
    {P : ι → ∀ (κ : Type) [Field κ], (S →+* κ) → Prop} (hP : ∀ i ∈ I, HoldsGenericallyOnBase S (P i)) :
    HoldsGenericallyOnBase S fun κ _ φ => ∀ i ∈ I, P i κ φ := by
  classical
  induction I using Finset.induction_on with
  | empty => exact holdsGenericallyOnBase_mono (holdsGenericallyOnBase_true S) fun _ _ _ _ _ i hi => absurd hi (Finset.notMem_empty i)
  | insert a I ha ih =>
    refine holdsGenericallyOnBase_mono (holdsGenericallyOnBase_and (hP a (Finset.mem_insert_self a I))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))) fun κ _ _ φ hφ i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hφ.1
    · exact hφ.2 i hi
end GenericFibreTransfer
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
def GIsoF1 : Prop := ForAllComplexBaseChanges fun _ _ _ Z ZC _ _ eC => ∀ (U : Z.Opens) (G : Finset Γ(Z, U)),
  (⨆ g ∈ G, ZC.basicOpen (eC.app U g)) = eC ⁻¹ᵁ U →
  HoldsOnGenericFibres ‹Z ⟶ _› fun _ _ Z' _ _ e => (⨆ g ∈ G, Z'.basicOpen (e.app U g)) = e ⁻¹ᵁ U
def GenericFibreBasicOpenAffine : Prop := ForAllComplexBaseChanges fun _ _ _ Z ZC h _ eC => ∀ (U : Z.Opens) (g : Γ(Z, U)),
  IsAffineOpen (ZC.basicOpen (eC.app U g)) → HoldsOnGenericFibres h fun _ _ Z' _ _ e => IsAffineOpen (Z'.basicOpen (e.app U g))
def GIsoF2 : Prop := ForAllComplexBaseChanges fun S _ _ Z ZC h hC eC => ∀ (U : Z.Opens) (G : Finset Γ(Z, U))
  (B : Subring Γ(Z, U)) (j : S →+* B), B.subtype.comp j = sectionsStructureHom h U → j.FiniteType → (∀ g ∈ G, g ∈ B) →
  (∀ g ∈ G, IsAffineOpen (ZC.basicOpen (eC.app U g))) → (⨆ g ∈ G, ZC.basicOpen (eC.app U g)) = eC ⁻¹ᵁ U →
  IsRingBaseChange (algebraMap S ℂ) j (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ((eC.app U).hom.comp B.subtype) →
  ∃ a₁ ∈ Ideal.span {b : B | (b : Γ(Z, U)) ∈ G}, ∃ a₂ ∈ Ideal.span {b : B | (b : Γ(Z, U)) ∈ G},
    HoldsGenericallyOnBase S fun κ _ φ => ∀ (C : Type) [CommRing C] (k : κ →+* C) (m : B →+* C), IsRingBaseChange φ j k m →
      IsSMulRegular C (m a₁) ∧ IsSMulRegular (C ⧸ Ideal.span {m a₁}) (m a₂)
def GenericFibreBasicOpenRing : Prop := ForAllComplexBaseChanges fun S _ _ Z ZC h hC eC => ∀ (U : Z.Opens) (G : Finset Γ(Z, U))
  (B : Subring Γ(Z, U)) (j : S →+* B), B.subtype.comp j = sectionsStructureHom h U → j.FiniteType → ∀ (hB : ∀ g ∈ G, g ∈ B),
  (∀ g ∈ G, IsAffineOpen (ZC.basicOpen (eC.app U g))) → (⨆ g ∈ G, ZC.basicOpen (eC.app U g)) = eC ⁻¹ᵁ U →
  IsRingBaseChange (algebraMap S ℂ) j (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ((eC.app U).hom.comp B.subtype) → ∀ g (hg : g ∈ G),
  HoldsOnGenericFibres h fun κ _ Z' φ h' e => ∀ (C : Type) [CommRing C] (k : κ →+* C) (m : B →+* C) (M : C →+* Γ(Z', e ⁻¹ᵁ U)),
    IsRingBaseChange φ j k m → M.comp k = sectionsStructureHom h' (e ⁻¹ᵁ U) → M.comp m = (e.app U).hom.comp B.subtype →
    letI := ((Z'.presheaf.map (homOfLE (Z'.basicOpen_le (M (m ⟨g, hB g hg⟩)))).op).hom.comp M).toAlgebra
    IsLocalization.Away (m ⟨g, hB g hg⟩) Γ(Z', Z'.basicOpen (M (m ⟨g, hB g hg⟩)))
namespace GenericFibreTransfer
theorem preimage_biSup {X Y : SmallScheme₂} (f : Y ⟶ X) {U : X.Opens} (G : Finset Γ(X, U)) :
    f ⁻¹ᵁ (⨆ g ∈ G, X.basicOpen g) = ⨆ g ∈ G, Y.basicOpen (f.app U g) := by
  simp only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen]
end GenericFibreTransfer
open GenericFibreTransfer in
theorem generic_fibre_cover_of_le (hL : GLe) : GIsoF1 := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U G hcov
  have hle : eC ⁻¹ᵁ U ≤ eC ⁻¹ᵁ (⨆ g ∈ G, Z.basicOpen g) := by rw [preimage_biSup, hcov]
  refine holdsGenericallyOnBase_mono (hL S Z ZC h hC eC hpb U _ hle) fun κ _ _ φ H Z' h' e he => ?_
  have := H Z' h' e he
  beta_reduce at this ⊢
  rw [preimage_biSup] at this
  exact le_antisymm (iSup₂_le fun g _ => Z'.basicOpen_le _) this
open GenericFibreTransfer in
theorem genericFibreBasicOpenAffine_of_generic_affine (hA : AffineOpenOnGenericFibres) : GenericFibreBasicOpenAffine := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U g hg
  rw [← Scheme.preimage_basicOpen] at hg
  refine holdsGenericallyOnBase_mono (hA S Z ZC h hC eC hpb _ hg) fun κ _ _ φ H Z' h' e he => ?_
  have := H Z' h' e he
  beta_reduce at this ⊢
  rwa [Scheme.preimage_basicOpen] at this
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericFibreTransfer
theorem flat_C (S : Type) [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] : Module.Flat S ℂ := by
  letI : Algebra (FractionRing S) ℂ :=
    (IsFractionRing.lift (K := FractionRing S) (FaithfulSMul.algebraMap_injective S ℂ)).toAlgebra
  haveI : IsScalarTower S (FractionRing S) ℂ := IsScalarTower.of_algebraMap_eq
    fun s => (IsFractionRing.lift_algebraMap (K := FractionRing S) (FaithfulSMul.algebraMap_injective S ℂ) s).symm
  haveI : Module.Flat S (FractionRing S) := IsLocalization.flat _ (nonZeroDivisors S)
  exact Module.Flat.trans S (FractionRing S) ℂ
theorem exists_gen {S L R RC : Type} [CommRing S] [CommRing L] [CommRing R] [CommRing RC] [Algebra S L]
    (jR : S →+* R) (c : L →+* RC) (ι : R →+* RC) (H : IsRingBaseChange (algebraMap S L) jR c ι) (hc : c.FiniteType) :
    ∃ F : Finset R, Subring.closure (Set.range c ∪ ι '' (F : Set R)) = ⊤ := by
  classical
  letI := c.toAlgebra
  have hcl : Subring.closure (Set.range c ∪ Set.range ι) = ⊤ :=
    CommRingCat.closure_range_union_range_eq_top_of_isPushout H
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType L RC from hc).out
  let A : Finset R → Subalgebra L RC := fun F => Algebra.adjoin L (ι '' (F : Set R))
  have hmono : Monotone A := fun F F' hF => Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr hF))
  have hall : ∀ x : RC, ∃ F, x ∈ A F := by
    intro x
    have hx : x ∈ (⨆ F, A F).toSubring := by
      have : Subring.closure (Set.range c ∪ Set.range ι) ≤ (⨆ F, A F).toSubring := by
        rw [Subring.closure_le]
        rintro _ (⟨l, rfl⟩ | ⟨r, rfl⟩)
        · exact (⨆ F, A F).algebraMap_mem l
        · have : ι r ∈ A {r} := Algebra.subset_adjoin ⟨r, by simp, rfl⟩
          exact (le_iSup A {r}) this
      exact this (hcl ▸ Subring.mem_top x)
    have hx' : x ∈ ((⨆ F, A F : Subalgebra L RC) : Set RC) := hx
    rw [Subalgebra.coe_iSup_of_directed hmono.directed_le, Set.mem_iUnion] at hx'
    exact hx'
  choose Fx hFx using hall
  refine ⟨s.biUnion Fx, ?_⟩
  have htop : A (s.biUnion Fx) = ⊤ := by
    rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    intro x hx
    exact hmono (Finset.subset_biUnion_of_mem Fx hx) (hFx x)
  have := Algebra.adjoin_eq_ring_closure (R := L) (ι '' ((s.biUnion Fx : Finset R) : Set R))
  have e2 : Set.range (algebraMap L RC) = Set.range c := rfl
  rw [e2] at this
  rw [← this]
  change (A (s.biUnion Fx)).toSubring = ⊤
  rw [htop]
  exact Algebra.top_toSubring
end GenericFibreTransfer
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericFibreTransfer
open TensorProduct in
theorem exists_finiteType_subring_isRingBaseChange {S L R RC : Type} [CommRing S] [CommRing L] [CommRing R] [CommRing RC] [Algebra S L]
    [Module.Flat S L] (jR : S →+* R) (c : L →+* RC) (ι : R →+* RC)
    (H : IsRingBaseChange (algebraMap S L) jR c ι) (hc : c.FiniteType) (T : Finset R) :
    ∃ (B : Subring R) (j : S →+* B), B.subtype.comp j = jR ∧ j.FiniteType ∧ (∀ t ∈ T, t ∈ B) ∧
      IsRingBaseChange (algebraMap S L) j c (ι.comp B.subtype) := by
  classical
  obtain ⟨F, hF⟩ := exists_gen jR c ι H hc
  letI : Algebra S R := jR.toAlgebra
  let A' : Subalgebra S R := Algebra.adjoin S ((F ∪ T : Finset R) : Set R)
  let B : Subring R := A'.toSubring
  let j : S →+* B := jR.codRestrict B fun s => A'.algebraMap_mem s
  have hjf : j.FiniteType := by
    have h1 : Algebra.FiniteType S A' := (Subalgebra.fg_iff_finiteType A').mp (Subalgebra.fg_adjoin_finset _)
    exact RingHom.finiteType_algebraMap.mpr h1
  refine ⟨B, j, rfl, hjf,
    fun t ht => Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ ht)), ?_⟩
  letI : Algebra S B := j.toAlgebra
  let g : B →ₐ[S] R := { B.subtype with commutes' := fun _ => rfl }
  let e0 := (CommRingCat.isPushout_tensorProduct S L R).isoIsPushout _ _ H
  have hL : ∀ l : L, e0.hom.hom (l ⊗ₜ (1 : R)) = c l := fun l => by
    have := congrArg (fun f => CommRingCat.Hom.hom f l) (IsPushout.inl_isoIsPushout_hom _ _
      (CommRingCat.isPushout_tensorProduct S L R) H)
    simp at this
    exact this
  have hR : ∀ r : R, e0.hom.hom ((1 : L) ⊗ₜ r) = ι r := fun r => by
    have := congrArg (fun f => CommRingCat.Hom.hom f r) (IsPushout.inr_isoIsPushout_hom _ _
      (CommRingCat.isPushout_tensorProduct S L R) H)
    simp at this
    exact this
  let Φ : L ⊗[S] B →+* RC := e0.hom.hom.comp (Algebra.TensorProduct.map (AlgHom.id S L) g).toRingHom
  have hΦ : ∀ (l : L) (b : B), Φ (l ⊗ₜ b) = c l * ι b := fun l b => by
    have : (l ⊗ₜ[S] (b : R) : L ⊗[S] R) = (l ⊗ₜ (1 : R)) * ((1 : L) ⊗ₜ (b : R)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    simp only [Φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rw [show g b = (b : R) from rfl, this, map_mul, hL, hR]
  have hsurj : Function.Surjective Φ := by
    have : Subring.closure (Set.range c ∪ ι '' (F : Set R)) ≤ Φ.range := by
      rw [Subring.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨l ⊗ₜ 1, by simp [hΦ]⟩
      · have hxB : x ∈ B := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
        exact ⟨1 ⊗ₜ ⟨x, hxB⟩, by simp [hΦ]⟩
    rw [hF] at this
    exact fun y => this (Subring.mem_top y)
  have hinj : Function.Injective Φ := by
    have h0 : Function.Injective (LinearMap.lTensor L g.toLinearMap) :=
      Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap Subtype.val_injective
    have h1 : ⇑(Algebra.TensorProduct.map (AlgHom.id S L) g) = ⇑(LinearMap.lTensor L g.toLinearMap) := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul l b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have h2 : Function.Injective e0.hom.hom := fun a b hab => e0.commRingCatIsoToRingEquiv.injective hab
    intro x y hxy
    exact h0 ((congrFun h1 x).symm.trans ((h2 hxy).trans (congrFun h1 y)))
  let eΦ := (RingEquiv.ofBijective Φ ⟨hinj, hsurj⟩).toCommRingCatIso
  refine (CommRingCat.isPushout_tensorProduct S L B).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eΦ
    (by simp) (by simp) ?_ ?_
  · ext l
    simp [eΦ]
    exact (hΦ l 1).trans (by simp)
  · ext b
    simp [eΦ]
    exact (hΦ 1 b).trans (by simp)
end GenericFibreTransfer
theorem generic_iso_complex_of_flatBaseChange (hF : FlatBaseChangeSections) : FinitelyGeneratedModelOfSections := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U T hft
  haveI := GenericFibreTransfer.flat_C S
  exact GenericFibreTransfer.exists_finiteType_subring_isRingBaseChange (sectionsStructureHom h U) (sectionsStructureHom hC (eC ⁻¹ᵁ U)) (eC.app U).hom (hF S Z ZC h hC eC hpb U) hft T
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UniformisedCompactification
namespace GenericFibreTransfer
theorem isLocalization_of_isPushout {B C A W : Type} [CommRing B] [CommRing C] [CommRing A] [CommRing W] [Algebra B A] (b : B)
    [IsLocalization.Away b A] (m : B →+* C) (ν : C →+* W) (m' : A →+* W)
    (H : IsPushout (CommRingCat.ofHom m) (CommRingCat.ofHom (algebraMap B A)) (CommRingCat.ofHom ν)
      (CommRingCat.ofHom m')) :
    letI := ν.toAlgebra
    IsLocalization.Away (m b) W := by
  letI := m.toAlgebra
  letI := ν.toAlgebra
  letI := m'.toAlgebra
  letI : Algebra B W := (ν.comp m).toAlgebra
  haveI : IsScalarTower B C W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hw : ∀ x, ν (m x) = m' (algebraMap B A x) := fun x =>
    congrArg (fun f => CommRingCat.Hom.hom f x) H.w
  haveI : IsScalarTower B A W := IsScalarTower.of_algebraMap_eq fun x => hw x
  have H' : Algebra.IsPushout B C A W := CommRingCat.isPushout_iff_isPushout.mp H
  have := (Algebra.isLocalization_iff_isPushout (R := B) (Submonoid.powers b) (A := A) (T := C) (B := W)).mpr H'
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at this
  exact this
end GenericFibreTransfer
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericFibreTransfer
theorem structureMap_comp_specMap {A A' : Type} [CommRing A] [CommRing A'] {Y : SmallScheme₂} (h' : Y ⟶ Sp A') (φ : A →+* A')
    (V : Y.Opens) : sectionsStructureHom (h' ≫ specMapOfRingHom₂ φ) V = (sectionsStructureHom h' V).comp φ := by
  have h1 : (h' ≫ specMapOfRingHom₂ φ).appLE ⊤ V le_top = (specMapOfRingHom₂ φ).appLE ⊤ ⊤ le_top ≫ h'.appLE ⊤ V le_top :=
    (Scheme.Hom.appLE_comp_appLE h' (specMapOfRingHom₂ φ) ⊤ ⊤ V le_top le_top).symm
  have h2 : (specMapOfRingHom₂ φ).appLE ⊤ ⊤ le_top = (specMapOfRingHom₂ φ).appTop := (Scheme.Hom.app_eq_appLE ..).symm
  have h3 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  ext a
  simp only [sectionsStructureHom, RingHom.comp_apply]
  rw [h1, h2, ← Category.assoc, ← h3]
  rfl
theorem fib_comm {S κ : Type} [CommRing S] [Field κ] {Z Z' : SmallScheme₂} {h : Z ⟶ Sp S} {h' : Z' ⟶ Sp κ}
    {e : Z' ⟶ Z} {φ : S →+* κ} (he : IsPullback e h' h (specMapOfRingHom₂ φ)) (U : Z.Opens) :
    (e.app U).hom.comp (sectionsStructureHom h U) = (sectionsStructureHom h' (e ⁻¹ᵁ U)).comp φ := by
  ext s
  have := appLE_structureMap_apply e h (h' ≫ specMapOfRingHom₂ φ) he.w U (e ⁻¹ᵁ U) le_rfl s
  rw [structureMap_comp_specMap] at this
  rw [RingHom.comp_apply, Scheme.Hom.app_eq_appLE, this]
theorem quasiSeparated_fibre {S κ : Type} [CommRing S] [Field κ] {Z Z' : SmallScheme₂} [IsQuasiCompactSeparated Z] {h : Z ⟶ Sp S} {h' : Z' ⟶ Sp κ}
    {e : Z' ⟶ Z} {φ : S →+* κ} (he : IsPullback e h' h (specMapOfRingHom₂ φ)) : IsQuasiCompactSeparated Z' := by
  haveI : IsAffineHom e := MorphismProperty.of_isPullback (P := @IsAffineHom) he.flip inferInstance
  exact NoetherNormalisationLemmas.qs_of_isAffineHom₂ e
end GenericFibreTransfer
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
open GenericFibreTransfer in
theorem generic_fibre_iso_of_hartogs (h1 : GIsoF1) (h2 : GIsoF2) (h3a : GenericFibreBasicOpenAffine) (h3b : GenericFibreBasicOpenRing) (hH : HartogsExtension) : SectionsBaseChangeOnGenericFibres := by
  classical
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U G B j hj hjf hB hG hcov hbc
  obtain ⟨a₁, ha₁, a₂, ha₂, hreg⟩ := h2 S Z ZC h hC eC hpb U G B j hj hjf hB hG hcov hbc
  have hcovF := h1 S Z ZC h hC eC hpb U G hcov
  have isAffineOpen_coverInter := holdsGenericallyOnBase_finset G fun g hg => h3a S Z ZC h hC eC hpb U g (hG g hg)
  have hloc := holdsGenericallyOnBase_finset G.attach fun g _ => h3b S Z ZC h hC eC hpb U G B j hj hjf hB hG hcov hbc g.1 g.2
  refine holdsGenericallyOnBase_mono (holdsGenericallyOnBase_and (holdsGenericallyOnBase_and hreg hcovF) (holdsGenericallyOnBase_and isAffineOpen_coverInter hloc)) ?_
  rintro κ _ _ φ ⟨⟨hR, hCv⟩, hA, hL⟩ Z' h' e he
  beta_reduce
  have : IsQuasiCompactSeparated Z' := quasiSeparated_fibre he
  have hCv' := hCv Z' h' e he
  beta_reduce at hCv'
  have w : CommRingCat.ofHom φ ≫ CommRingCat.ofHom (sectionsStructureHom h' (e ⁻¹ᵁ U)) =
      CommRingCat.ofHom j ≫ CommRingCat.ofHom ((e.app U).hom.comp B.subtype) := by
    ext s
    have := congrArg (fun f => f s) (fib_comm he U)
    simp only [RingHom.comp_apply] at this
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, Subring.coe_subtype]
    rw [← this, ← hj]
    rfl
  let Cc := pushout (CommRingCat.ofHom φ) (CommRingCat.ofHom j)
  let M : Cc ⟶ CommRingCat.of Γ(Z', e ⁻¹ᵁ U) := pushout.desc _ _ w
  let k : κ →+* Cc := (pushout.inl (CommRingCat.ofHom φ) (CommRingCat.ofHom j)).hom
  let m : B →+* Cc := (pushout.inr (CommRingCat.ofHom φ) (CommRingCat.ofHom j)).hom
  have hPO : IsRingBaseChange φ j k m := IsPushout.of_hasPushout _ _
  have hk : M.hom.comp k = sectionsStructureHom h' (e ⁻¹ᵁ U) := congrArg CommRingCat.Hom.hom (pushout.inl_desc _ _ w)
  have hm : M.hom.comp m = (e.app U).hom.comp B.subtype := congrArg CommRingCat.Hom.hom (pushout.inr_desc _ _ w)
  have hMm : ∀ b : B, M.hom (m b) = e.app U b := fun b => congrArg (fun f => f b) hm
  let Gc : Finset Cc := (G.subtype (· ∈ B)).image m
  have hspan : Ideal.map m (Ideal.span {b : B | (b : Γ(Z, U)) ∈ G}) ≤ Ideal.span (Gc : Set Cc) := by
    rw [Ideal.map_span]
    apply Ideal.span_mono
    rintro _ ⟨b, hb, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_subtype.mpr hb, rfl⟩)
  have hbij : Function.Bijective M.hom := by
    refine hH Z' (e ⁻¹ᵁ U) Cc M.hom Gc (m a₁) (m a₂) ?_ ?_ ?_ (hspan (Ideal.mem_map_of_mem m ha₁))
      (hspan (Ideal.mem_map_of_mem m ha₂)) (hR Cc k m hPO).1 (hR Cc k m hPO).2
    · rw [← hCv']
      simp only [TopologicalSpace.Opens.coe_iSup]
      exact G.isCompact_biUnion fun g hg => (hA g hg Z' h' e he).isCompact
    · apply le_antisymm
      · exact iSup₂_le fun c _ => Z'.basicOpen_le _
      · refine hCv'.symm.le.trans (iSup₂_le fun g hg => ?_)
        have hc : m ⟨g, hB g hg⟩ ∈ Gc := Finset.mem_image.mpr ⟨⟨g, hB g hg⟩, Finset.mem_subtype.mpr hg, rfl⟩
        refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun c (_ : c ∈ Gc) => Z'.basicOpen (M.hom c)) _ hc)
        rw [hMm]
    · intro c hc
      obtain ⟨⟨g, hgB⟩, hgG, rfl⟩ := Finset.mem_image.mp hc
      exact hL ⟨g, Finset.mem_subtype.mp hgG⟩ (Finset.mem_attach _ _) Z' h' e he Cc k m M.hom hPO hk hm
  let iso : Cc ≅ CommRingCat.of Γ(Z', e ⁻¹ᵁ U) := (RingEquiv.ofBijective M.hom hbij).toCommRingCatIso
  refine IsPushout.of_iso (IsPushout.of_hasPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom j))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) iso (by simp) (by simp) ?_ ?_
  · exact (pushout.inl_desc _ _ w).trans (Category.id_comp _).symm
  · exact (pushout.inr_desc _ _ w).trans (Category.id_comp _).symm
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
def DepthDesc : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ]
  [FaithfulSMul S ℂ] (B RC : Type) [CommRing B] [CommRing RC] (j : S →+* B) (c : ℂ →+* RC) (mC : B →+* RC)
  (Gs : Set B), j.FiniteType → IsRingBaseChange (algebraMap S ℂ) j c mC →
  (∀ y, (∀ x ∈ Ideal.span (mC '' Gs), x * y = 0) → y = 0) →
  (∀ a ∈ Ideal.span (mC '' Gs), IsSMulRegular RC a → ∀ y, (∀ x ∈ Ideal.span (mC '' Gs), a ∣ x * y) → a ∣ y) →
  ∃ a₁ ∈ Ideal.span Gs, ∃ a₂ ∈ Ideal.span Gs, HoldsGenericallyOnBase S fun κ _ φ => ∀ (C : Type) [CommRing C] (k : κ →+* C)
    (m : B →+* C), IsRingBaseChange φ j k m → IsSMulRegular C (m a₁) ∧ IsSMulRegular (C ⧸ Ideal.span {m a₁}) (m a₂)
open GenericFibreTransfer in
theorem generic_fibre_depth_of_descent (hH : HartogsDepthOfQuasiAffineRing) (hD : DepthDesc) : GIsoF2 := by
  classical
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U G B j hj hjf hB hG hcov hbc
  haveI : IsQuasiCompactSeparated ZC := quasiSeparated_fibre hpb
  let GC : Finset Γ(ZC, eC ⁻¹ᵁ U) := G.image (eC.app U).hom
  have hset : ((eC.app U).hom.comp B.subtype) '' {b : B | (b : Γ(Z, U)) ∈ G} = (GC : Set Γ(ZC, eC ⁻¹ᵁ U)) := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, RingHom.comp_apply, Subring.coe_subtype, Finset.coe_image, GC]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hB g hg⟩, hg, rfl⟩
  have hAff : ∀ g ∈ GC, IsAffineOpen (ZC.basicOpen g) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hg
    exact hG g' hg'
  have hCov : (⨆ g ∈ GC, ZC.basicOpen g) = eC ⁻¹ᵁ U := by
    exact Finset.iSup_finset_image.trans hcov
  obtain ⟨H1, H2⟩ := hH ZC (eC ⁻¹ᵁ U) GC hAff hCov
  rw [← hset] at H1 H2
  exact hD S B Γ(ZC, eC ⁻¹ᵁ U) j (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ((eC.app U).hom.comp B.subtype) _ hjf hbc H1 H2
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UniformisedCompactification
def FaithfullyFlatOverGenericFibre : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] (B RC : Type)
  [CommRing B] [CommRing RC] (j : S →+* B) (c : ℂ →+* RC) (mC : B →+* RC), IsRingBaseChange (algebraMap S ℂ) j c mC →
  ∀ (BK : Type) [CommRing BK] [Algebra B BK] [IsLocalization ((nonZeroDivisors S).map j) BK] (τ : BK →+* RC),
  τ.comp (algebraMap B BK) = mC →
  Function.Injective τ ∧ (∀ a y : BK, τ a ∣ τ y → a ∣ y) ∧ ∀ a : BK, IsSMulRegular BK a → IsSMulRegular RC (τ a)
def PushoutQuotient : Prop := ∀ (S κ B C : Type) [CommRing S] [CommRing κ] [CommRing B] [CommRing C] (φ : S →+* κ)
  (j : S →+* B) (k : κ →+* C) (m : B →+* C) (a : B), IsRingBaseChange φ j k m →
  IsRingBaseChange φ ((Ideal.Quotient.mk (Ideal.span {a})).comp j) ((Ideal.Quotient.mk (Ideal.span {m a})).comp k)
    (Ideal.quotientMap (Ideal.span {m a}) m
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))))
namespace GenericFibreTransfer
theorem span_ind {B RC : Type} [CommRing B] [CommRing RC] (mC : B →+* RC) (Gs : Set B) (P : RC → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ r x, P x → P (r * x))
    (hgen : ∀ g ∈ Gs, P (mC g)) : ∀ x ∈ Ideal.span (mC '' Gs), P x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact hgen g hg
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hmul r x hx
end GenericFibreTransfer
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UniformisedCompactification
open GenericFibreTransfer in
theorem depthDesc_of (hF : FaithfullyFlatOverGenericFibre) (hQ : PushoutQuotient) (hDp : RDepth) (hRg : RegularElementsStayRegular) : DepthDesc := by
  classical
  intro S _ _ _ _ _ B RC _ _ j c mC Gs hjf hbc H1 H2
  letI : Algebra S B := j.toAlgebra
  haveI : IsNoetherianRing B := by
    haveI : Algebra.FiniteType S B := hjf
    exact Algebra.FiniteType.isNoetherianRing S B
  let M : Submonoid B := (nonZeroDivisors S).map j
  haveI : IsNoetherianRing (Localization M) := IsLocalization.isNoetherianRing M _ inferInstance
  have hw : ∀ s, mC (j s) = c (algebraMap S ℂ s) := fun s =>
    (congrArg (fun f => CommRingCat.Hom.hom f s) hbc.w).symm
  have hunit : ∀ y : M, IsUnit (mC y) := by
    rintro ⟨_, s, hs, rfl⟩
    show IsUnit (mC (j s))
    rw [hw]
    refine (IsUnit.mk0 _ ?_).map c
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S ℂ)).mpr (nonZeroDivisors.ne_zero hs)
  let τ : Localization M →+* RC := IsLocalization.lift hunit
  have hτ : τ.comp (algebraMap B (Localization M)) = mC := IsLocalization.lift_comp hunit
  have hτg : ∀ b, τ (algebraMap B (Localization M) b) = mC b := fun b => congrArg (fun f => f b) hτ
  obtain ⟨P1, P2, P3⟩ := hF S B RC j c mC hbc (Localization M) τ hτ
  let IK : Ideal (Localization M) := Ideal.span (algebraMap B (Localization M) '' Gs)
  have hyp1 : ∀ y, (∀ x ∈ IK, x * y = 0) → y = 0 := by
    intro y hy
    apply P1
    rw [map_zero]
    apply H1
    refine span_ind mC Gs (fun x => x * τ y = 0) (zero_mul _)
      (fun x z hx hz => by rw [add_mul, hx, hz, add_zero]) (fun r x hx => by rw [mul_assoc, hx, mul_zero]) ?_
    intro g hg
    rw [← hτg, ← map_mul, hy _ (Ideal.subset_span ⟨g, hg, rfl⟩), map_zero]
  have hτI : ∀ a ∈ IK, τ a ∈ Ideal.span (mC '' Gs) := by
    intro a ha
    have : Ideal.map τ IK ≤ Ideal.span (mC '' Gs) := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨g, hg, (hτg g).symm⟩
    exact this (Ideal.mem_map_of_mem τ ha)
  have hyp2 : ∀ a ∈ IK, IsSMulRegular (Localization M) a → ∀ y, (∀ x ∈ IK, a ∣ x * y) → a ∣ y := by
    intro a ha hreg y hy
    apply P2
    apply H2 (τ a) (hτI a ha) (P3 a hreg) (τ y)
    refine span_ind mC Gs (fun x => τ a ∣ x * τ y) (by simp)
      (fun x z hx hz => by rw [add_mul]; exact dvd_add hx hz)
      (fun r x hx => by rw [mul_assoc]; exact dvd_mul_of_dvd_right hx r) ?_
    intro g hg
    rw [← hτg, ← map_mul]
    exact map_dvd τ (hy _ (Ideal.subset_span ⟨g, hg, rfl⟩))
  obtain ⟨a₁', ha₁', a₂', ha₂', hr₁', hr₂'⟩ := hDp (Localization M) IK hyp1 hyp2
  let alg := algebraMap B (Localization M)
  have hclear : ∀ a ∈ IK, ∃ b ∈ Ideal.span Gs, ∃ u, IsUnit u ∧ alg b = a * u := by
    intro a ha
    have hIK : IK = Ideal.map alg (Ideal.span Gs) := by rw [Ideal.map_span]
    rw [hIK] at ha
    obtain ⟨⟨⟨b, hb⟩, ⟨mm, hmm⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff M (Localization M)).mp ha
    exact ⟨b, hb, alg mm, IsLocalization.map_units (Localization M) ⟨mm, hmm⟩, hx.symm⟩
  obtain ⟨a₁, ha₁, u₁, hu₁, he₁⟩ := hclear a₁' ha₁'
  obtain ⟨a₂, ha₂, u₂, hu₂, he₂⟩ := hclear a₂' ha₂'
  have hr₁ : IsSMulRegular (Localization M) (alg a₁) := by
    rw [he₁]
    exact hr₁'.mul (hu₁.isSMulRegular _)
  have hsp : Ideal.span {alg a₁} = Ideal.span {a₁'} := by
    rw [he₁, Ideal.span_singleton_mul_right_unit hu₁]
  have hr₂ : IsSMulRegular (Localization M ⧸ Ideal.span {alg a₁}) (alg a₂) := by
    rw [hsp, he₂]
    exact hr₂'.mul (hu₂.isSMulRegular _)
  have hreg1 := hRg S B j a₁ hjf (by
    intro y hy
    have : alg y = 0 := hr₁ (by
      show alg a₁ * alg y = alg a₁ * 0
      rw [← map_mul, hy, map_zero, mul_zero])
    obtain ⟨⟨_, s, hs, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff M (Localization M) y).mp this
    exact ⟨s, nonZeroDivisors.ne_zero hs, hm⟩)
  let q := Ideal.Quotient.mk (Ideal.span {a₁})
  have hjf' : (q.comp j).FiniteType :=
    (RingHom.FiniteType.of_surjective q Ideal.Quotient.mk_surjective).comp hjf
  have hreg2 := hRg S (B ⧸ Ideal.span {a₁}) (q.comp j) (q a₂) hjf' (by
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hy
    obtain ⟨z, hz⟩ := hy
    have h1 : Ideal.Quotient.mk (Ideal.span {alg a₁}) (alg y) = 0 := by
      apply hr₂
      show alg a₂ • Ideal.Quotient.mk (Ideal.span {alg a₁}) (alg y) = alg a₂ • 0
      rw [smul_zero]
      change Ideal.Quotient.mk _ (alg a₂ * alg y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← map_mul, ← hz, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h1
    obtain ⟨w, hw'⟩ := h1
    obtain ⟨⟨b, ⟨_, s'', hs'', rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M w
    have h2 : alg (y * j s'') = alg (b * a₁) := by
      rw [map_mul, ← hw', mul_right_comm, IsLocalization.mk'_spec, map_mul]
    obtain ⟨⟨_, s', hs', rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists M (Localization M)).mp h2
    have h3 : j (s' * s'') * y = j s' * (b * a₁) := by
      rw [map_mul, mul_assoc, mul_comm (j s'') y]
      exact hc
    refine ⟨s' * s'', mul_ne_zero (nonZeroDivisors.ne_zero hs') (nonZeroDivisors.ne_zero hs''), ?_⟩
    rw [RingHom.comp_apply, ← map_mul, h3, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  refine ⟨a₁, ha₁, a₂, ha₂, holdsGenericallyOnBase_mono (holdsGenericallyOnBase_and hreg1 hreg2) ?_⟩
  rintro κ _ _ φ ⟨h₁, h₂⟩ C _ k m hkm
  refine ⟨h₁ C k m hkm, ?_⟩
  have := h₂ (C ⧸ Ideal.span {m a₁}) ((Ideal.Quotient.mk _).comp k) _ (hQ S κ B C φ j k m a₁ hkm)
  rw [Ideal.quotientMap_mk] at this
  intro x y hxy
  apply this
  show Ideal.Quotient.mk _ (m a₂) * x = Ideal.Quotient.mk _ (m a₂) * y
  rw [← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def, ← Algebra.smul_def]
  exact hxy
end UniformisedCompactification
end
end
section
open CategoryTheory Limits
noncomputable section
namespace UniformisedCompactification
theorem pushoutQuotient_holds : PushoutQuotient := by
  intro S κ B C _ _ _ _ φ j k m a H
  let q := Ideal.Quotient.mk (Ideal.span {a})
  let qC := Ideal.Quotient.mk (Ideal.span {m a})
  have hle : Ideal.span {a} ≤ (Ideal.span {m a}).comap m :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))
  let m' : B ⧸ Ideal.span {a} →+* C ⧸ Ideal.span {m a} := Ideal.quotientMap _ m hle
  have hm' : ∀ b, m' (q b) = qC (m b) := fun b => Ideal.quotientMap_mk
  have hkm : ∀ s, k (φ s) = m (j s) := fun s => congrArg (fun t => CommRingCat.Hom.hom t s) H.w
  have w : CommRingCat.ofHom φ ≫ CommRingCat.ofHom (qC.comp k) =
      CommRingCat.ofHom (q.comp j) ≫ CommRingCat.ofHom m' := by
    ext s
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    rw [hm', hkm]
  let f := pushout.desc _ _ w
  have w0 : CommRingCat.ofHom φ ≫ pushout.inl (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp j)) =
      CommRingCat.ofHom j ≫ (CommRingCat.ofHom q ≫ pushout.inr _ _) := by
    rw [← Category.assoc, pushout.condition]
    rfl
  let g0 := H.desc _ _ w0
  have hg0l : ∀ x, g0.hom (k x) = (pushout.inl (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp j))).hom x :=
    fun x => congrArg (fun t => CommRingCat.Hom.hom t x) (H.inl_desc _ _ w0)
  have hg0r : ∀ b, g0.hom (m b) = (pushout.inr (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp j))).hom (q b) :=
    fun b => congrArg (fun t => CommRingCat.Hom.hom t b) (H.inr_desc _ _ w0)
  have hJ : ∀ x ∈ Ideal.span {m a}, g0.hom x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, hg0r, show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero, mul_zero]
  let g : CommRingCat.of (C ⧸ Ideal.span {m a}) ⟶ pushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp j)) :=
    CommRingCat.ofHom (Ideal.Quotient.lift _ g0.hom hJ)
  have hfl : ∀ x, f.hom ((pushout.inl (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp j))).hom x) = qC (k x) :=
    fun x => congrArg (fun t => CommRingCat.Hom.hom t x) (pushout.inl_desc _ _ w)
  have hfr : ∀ y, f.hom ((pushout.inr (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp j))).hom y) = m' y :=
    fun y => congrArg (fun t => CommRingCat.Hom.hom t y) (pushout.inr_desc _ _ w)
  have hgq : ∀ y, g.hom (qC y) = g0.hom y := fun y => Ideal.Quotient.lift_mk _ _ _
  have hfg0 : ∀ y, f.hom (g0.hom y) = qC y := by
    have : g0 ≫ f = CommRingCat.ofHom qC := by
      apply H.hom_ext
      · ext x
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
        rw [hg0l, hfl]
      · ext b
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
        rw [hg0r, hfr, hm']
    exact fun y => congrArg (fun t => CommRingCat.Hom.hom t y) this
  let e : pushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp j)) ≅ CommRingCat.of (C ⧸ Ideal.span {m a}) :=
    { hom := f, inv := g
      hom_inv_id := by
        apply pushout.hom_ext
        · ext x
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
          rw [hfl, hgq, hg0l]
        · ext b
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
          rw [hfr, hm', hgq, hg0r]
      inv_hom_id := by
        ext y
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
        rw [hgq, hfg0] }
  exact IsPushout.of_iso (IsPushout.of_hasPushout _ _) (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) ((pushout.inl_desc _ _ w).trans (Category.id_comp _).symm)
    ((pushout.inr_desc _ _ w).trans (Category.id_comp _).symm)
end UniformisedCompactification
end
end
section
open CategoryTheory Limits TensorProduct
noncomputable section
namespace UniformisedCompactification
theorem faithfullyFlatOverGenericFibre_holds : FaithfullyFlatOverGenericFibre := by
  intro S _ _ _ _ B RC _ _ j c mC hbc BK _ _ _ τ hτ
  have hinj := FaithfulSMul.algebraMap_injective S ℂ
  let ιK : FractionRing S →+* ℂ := IsFractionRing.lift hinj
  have hu : ∀ s : nonZeroDivisors S, IsUnit (((algebraMap B BK).comp j) s) := fun s =>
    IsLocalization.map_units BK (⟨j s, Submonoid.mem_map_of_mem j s.2⟩ : Submonoid.map j (nonZeroDivisors S))
  let fm : FractionRing S →+* BK := IsLocalization.lift hu
  have hfm : fm.comp (algebraMap S (FractionRing S)) = (algebraMap B BK).comp j := IsLocalization.lift_comp hu
  have t := CommRingCat.isPushout_of_isLocalization j fm hfm (nonZeroDivisors S)
  have hs : IsPushout (CommRingCat.ofHom j)
      (CommRingCat.ofHom (algebraMap S (FractionRing S)) ≫ CommRingCat.ofHom ιK)
      (CommRingCat.ofHom (algebraMap B BK) ≫ CommRingCat.ofHom τ) (CommRingCat.ofHom c) := by
    have e0 : ιK.comp (algebraMap S (FractionRing S)) = algebraMap S ℂ := IsLocalization.lift_comp _
    have e1 : CommRingCat.ofHom (algebraMap S (FractionRing S)) ≫ CommRingCat.ofHom ιK =
        CommRingCat.ofHom (algebraMap S ℂ) := by
      rw [← CommRingCat.ofHom_comp, e0]
    have e2 : CommRingCat.ofHom (algebraMap B BK) ≫ CommRingCat.ofHom τ = CommRingCat.ofHom mC := by
      rw [← CommRingCat.ofHom_comp, hτ]
    rw [e1, e2]
    exact hbc.flip
  have hw : ∀ s, mC (j s) = c (algebraMap S ℂ s) := fun s =>
    (congrArg (fun f => CommRingCat.Hom.hom f s) hbc.w).symm
  have hp : τ.comp fm = c.comp ιK := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors S)
    ext s
    simp only [RingHom.comp_apply]
    have h1 := congrArg (fun f => f s) hfm
    simp only [RingHom.comp_apply] at h1
    rw [h1, ← RingHom.comp_apply τ, hτ, hw, IsFractionRing.lift_algebraMap]
  have p : CommRingCat.ofHom fm ≫ CommRingCat.ofHom τ = CommRingCat.ofHom ιK ≫ CommRingCat.ofHom c := by
    ext x
    exact congrArg (fun f => f x) hp
  have bot := IsPushout.of_top hs p t
  letI : Algebra (FractionRing S) BK := fm.toAlgebra
  letI : Algebra (FractionRing S) ℂ := ιK.toAlgebra
  let e := (CommRingCat.isPushout_tensorProduct (FractionRing S) BK ℂ).isoIsPushout _ _ bot
  have hl : ∀ b : BK, e.hom.hom (b ⊗ₜ (1 : ℂ)) = τ b := fun b => by
    have := congrArg (fun f => CommRingCat.Hom.hom f b) (IsPushout.inl_isoIsPushout_hom _ _
      (CommRingCat.isPushout_tensorProduct (FractionRing S) BK ℂ) bot)
    exact this
  have heinj : Function.Injective e.hom.hom := fun x y hxy => e.commRingCatIsoToRingEquiv.injective hxy
  have heinv : ∀ x, e.hom.hom (e.inv.hom x) = x := fun x => by simp
  have hincl : Function.Injective (fun b : BK => b ⊗ₜ[FractionRing S] (1 : ℂ)) := by
    have h0 := Module.Flat.lTensor_preserves_injective_linearMap (M := BK)
      (Algebra.linearMap (FractionRing S) ℂ) ιK.injective
    intro x y hxy
    apply (TensorProduct.rid (FractionRing S) BK).symm.injective
    apply h0
    simp only [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
    exact hxy
  have P1 : Function.Injective τ := fun x y hxy => hincl (heinj (by rw [hl, hl]; exact hxy))
  have hmulL : ∀ (a : BK) (z : BK ⊗[FractionRing S] ℂ),
      (LinearMap.mulLeft (FractionRing S) a).rTensor ℂ z = (a ⊗ₜ (1 : ℂ)) * z := by
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  have P3 : ∀ a : BK, IsSMulRegular BK a → IsSMulRegular RC (τ a) := by
    intro a ha x y hxy
    have h0 := Module.Flat.rTensor_preserves_injective_linearMap (M := ℂ)
      (LinearMap.mulLeft (FractionRing S) a) (fun u v huv => ha huv)
    have h1 : (a ⊗ₜ (1 : ℂ)) * e.inv.hom x = (a ⊗ₜ (1 : ℂ)) * e.inv.hom y := by
      apply heinj
      rw [map_mul, map_mul, hl, heinv, heinv]
      exact hxy
    rw [← hmulL, ← hmulL] at h1
    have := h0 h1
    rw [← heinv x, ← heinv y, this]
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (FractionRing S) ℂ)
    (LinearMap.ker_eq_bot.mpr ιK.injective)
  have hπ1 : π 1 = 1 := by
    have := congrArg (fun f => f 1) hπ
    simpa using this
  let ρ : BK ⊗[FractionRing S] ℂ →ₗ[FractionRing S] BK :=
    (TensorProduct.rid (FractionRing S) BK).toLinearMap ∘ₗ π.lTensor BK
  have hρ1 : ∀ y : BK, ρ (y ⊗ₜ 1) = y := fun y => by simp [ρ, hπ1]
  have hρ2 : ∀ (a : BK) (z : BK ⊗[FractionRing S] ℂ), ρ ((a ⊗ₜ (1 : ℂ)) * z) = a * ρ z := by
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b w =>
      simp only [ρ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_smul_comm]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  have P2 : ∀ a y : BK, τ a ∣ τ y → a ∣ y := by
    rintro a y ⟨r, hr⟩
    refine ⟨ρ (e.inv.hom r), ?_⟩
    have h : y ⊗ₜ (1 : ℂ) = (a ⊗ₜ (1 : ℂ)) * e.inv.hom r := by
      apply heinj
      rw [map_mul, hl, hl, heinv]
      exact hr
    rw [← hρ1 y, h, hρ2]
  exact ⟨P1, P2, P3⟩
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
def GIsoAff : Prop := ForAllComplexBaseChanges fun S _ _ Z ZC h hC eC => ∀ (U : Z.Opens) (g : Γ(Z, U)) (A : Type) [CommRing A]
  (jA : S →+* A) (la : A →+* Γ(Z, Z.basicOpen g)), la.comp jA = sectionsStructureHom h (Z.basicOpen g) → jA.FiniteType →
  IsAffineOpen (ZC.basicOpen (eC.app U g)) →
  IsRingBaseChange (algebraMap S ℂ) jA (sectionsStructureHom hC (ZC.basicOpen (eC.app U g)))
    ((eC.appLE _ _ (Scheme.preimage_basicOpen eC g).ge).hom.comp la) →
  HoldsOnGenericFibres h fun _ _ Z' φ h' e => IsRingBaseChange φ jA (sectionsStructureHom h' (Z'.basicOpen (e.app U g)))
    ((e.appLE _ _ (Scheme.preimage_basicOpen e g).ge).hom.comp la)
namespace GenericFibreTransfer
theorem restrict_comp_structureMap {A : Type} [CommRing A] {Y : SmallScheme₂} (g : Y ⟶ Sp A) {V W : Y.Opens} (hle : W ≤ V) :
    (Y.presheaf.map (homOfLE hle).op).hom.comp (sectionsStructureHom g V) = sectionsStructureHom g W := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appLE ⊤ V (fun _ _ => trivial)) ≫
      Y.presheaf.map (homOfLE hle).op = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appLE ⊤ W (fun _ _ => trivial) := by
    rw [Category.assoc]
    congr 1
    erw [Scheme.Hom.appLE_map]
  exact congrArg CommRingCat.Hom.hom key
theorem app_restrict_basicOpen {X Y : SmallScheme₂} (e : Y ⟶ X) (U : X.Opens) (g b : Γ(X, U)) :
    (Y.presheaf.map (homOfLE (Y.basicOpen_le (e.app U g))).op).hom (e.app U b) =
    (e.appLE _ _ (Scheme.preimage_basicOpen e g).ge).hom ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b) := by
  have h2 := Scheme.Hom.map_appLE e (Scheme.preimage_basicOpen e g).ge (homOfLE (X.basicOpen_le g)).op
  exact (congrArg (fun f => CommRingCat.Hom.hom f b) h2).symm
theorem loc_transfer {Y : SmallScheme₂} {V : Y.Opens} {C : Type} [CommRing C] (M : C →+* Γ(Y, V)) (c : C)
    (x y : Γ(Y, V)) (hxy : x = y)
    (H : letI := ((Y.presheaf.map (homOfLE (Y.basicOpen_le x)).op).hom.comp M).toAlgebra
      IsLocalization.Away c Γ(Y, Y.basicOpen x)) :
    letI := ((Y.presheaf.map (homOfLE (Y.basicOpen_le y)).op).hom.comp M).toAlgebra
    IsLocalization.Away c Γ(Y, Y.basicOpen y) := by
  subst hxy
  exact H
end GenericFibreTransfer
open GenericFibreTransfer in
theorem genericFibreBasicOpenRing_of_affine (hAf : GIsoAff) : GenericFibreBasicOpenRing := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U G B j hj hjf hB hG hcov hbc g hg
  let b₀ : B := ⟨g, hB g hg⟩
  let resZ := (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom
  have hunit : IsUnit (resZ.comp B.subtype b₀) := RingedSpace.isUnit_res_basicOpen _ g
  let la : Localization.Away b₀ →+* Γ(Z, Z.basicOpen g) := IsLocalization.Away.lift b₀ hunit
  have hla : la.comp (algebraMap B (Localization.Away b₀)) = resZ.comp B.subtype :=
    IsLocalization.Away.lift_comp b₀ hunit
  let jA := (algebraMap B (Localization.Away b₀)).comp j
  have hjA : la.comp jA = sectionsStructureHom h (Z.basicOpen g) := by
    rw [← RingHom.comp_assoc, hla, RingHom.comp_assoc, hj]
    exact restrict_comp_structureMap h (Z.basicOpen_le g)
  have hjAf : jA.FiniteType :=
    RingHom.FiniteType.comp (RingHom.finiteType_holdsForLocalizationAway _ b₀) hjf
  have hgA := hG g hg
  haveI : IsQuasiCompactSeparated ZC := quasiSeparated_fibre hpb
  have hUC : IsCompact ((eC ⁻¹ᵁ U : ZC.Opens) : Set ZC) := by
    rw [← hcov]
    simp only [TopologicalSpace.Opens.coe_iSup]
    exact G.isCompact_biUnion fun g hg => (hG g hg).isCompact
  have hloc := isLocalization_basicOpen_of_qcqs hUC (IsQuasiSeparated.of_quasiSeparatedSpace _) (eC.app U g)
  let resC := (ZC.presheaf.map (homOfLE (ZC.basicOpen_le (eC.app U g))).op).hom
  let mC := (eC.app U).hom.comp B.subtype
  let fmC := (eC.appLE _ _ (Scheme.preimage_basicOpen eC g).ge).hom.comp la
  have hfm : fmC.comp (algebraMap B (Localization.Away b₀)) = resC.comp mC := by
    ext b
    simp only [fmC, RingHom.comp_apply]
    rw [← RingHom.comp_apply la, hla]
    exact (app_restrict_basicOpen eC U g b).symm
  letI : Algebra Γ(ZC, eC ⁻¹ᵁ U) Γ(ZC, ZC.basicOpen (eC.app U g)) := resC.toAlgebra
  haveI : IsLocalization ((Submonoid.powers b₀).map mC) Γ(ZC, ZC.basicOpen (eC.app U g)) := by
    rw [Submonoid.map_powers]
    exact hloc
  have sq := CommRingCat.isPushout_of_isLocalization mC fmC hfm (Submonoid.powers b₀)
  have big := hbc.paste_vert sq
  have hC1 : IsRingBaseChange (algebraMap S ℂ) jA (sectionsStructureHom hC (ZC.basicOpen (eC.app U g))) fmC := by
    have e2 : CommRingCat.ofHom (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ≫
        CommRingCat.ofHom (algebraMap Γ(ZC, eC ⁻¹ᵁ U) Γ(ZC, ZC.basicOpen (eC.app U g))) =
        CommRingCat.ofHom (sectionsStructureHom hC (ZC.basicOpen (eC.app U g))) := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg _ (restrict_comp_structureMap hC _)
    unfold IsRingBaseChange
    rw [← e2]
    exact big
  have gen := hAf S Z ZC h hC eC hpb U g (Localization.Away b₀) jA la hjA hjAf hgA hC1
  refine holdsGenericallyOnBase_mono gen ?_
  intro κ _ _ φ H Z' h' e he C _ k m M hkm hMk hMm
  have hQ := H Z' h' e he
  beta_reduce at hQ
  have hx : M (m ⟨g, hB g hg⟩) = e.app U g := congrArg (fun f => f ⟨g, hB g hg⟩) hMm
  refine loc_transfer M _ _ _ hx.symm ?_
  let resF := (Z'.presheaf.map (homOfLE (Z'.basicOpen_le (e.app U g))).op).hom
  let ν := resF.comp M
  let fmF := (e.appLE _ _ (Scheme.preimage_basicOpen e g).ge).hom.comp la
  have p : CommRingCat.ofHom m ≫ CommRingCat.ofHom ν =
      CommRingCat.ofHom (algebraMap B (Localization.Away b₀)) ≫ CommRingCat.ofHom fmF := by
    ext b
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, ν, fmF]
    rw [← RingHom.comp_apply la, hla, ← RingHom.comp_apply M, hMm]
    exact app_restrict_basicOpen e U g b
  have outer : IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom j ≫ CommRingCat.ofHom (algebraMap B (Localization.Away b₀)))
      (CommRingCat.ofHom k ≫ CommRingCat.ofHom ν) (CommRingCat.ofHom fmF) := by
    have e3 : CommRingCat.ofHom k ≫ CommRingCat.ofHom ν =
        CommRingCat.ofHom (sectionsStructureHom h' (Z'.basicOpen (e.app U g))) := by
      rw [← CommRingCat.ofHom_comp]
      congr 1
      simp only [ν]
      rw [RingHom.comp_assoc, hMk]
      exact restrict_comp_structureMap h' _
    rw [e3]
    exact hQ
  have bot := IsPushout.of_top outer p hkm
  exact isLocalization_of_isPushout b₀ m ν fmF bot
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
theorem generic_iso_of_flatBaseChange_depth_hartogs (hFbc : FlatBaseChangeSections) (hLe : GLe) (hAff : AffineOpenOnGenericFibres) (hRegularElementsStayRegular : RegularElementsStayRegular) (hDepth : RDepth) (hH1 : HartogsDepthOfQuasiAffineRing)
    (hH2 : HartogsExtension) (hGA : GIsoAff) : SectionsCommuteWithGenericBaseChange :=
  generic_iso_of_complex_of_fibre (generic_iso_complex_of_flatBaseChange hFbc) (generic_fibre_iso_of_hartogs (generic_fibre_cover_of_le hLe)
    (generic_fibre_depth_of_descent hH1 (depthDesc_of faithfullyFlatOverGenericFibre_holds pushoutQuotient_holds hDepth hRegularElementsStayRegular)) (genericFibreBasicOpenAffine_of_generic_affine hAff) (genericFibreBasicOpenRing_of_affine hGA) hH2)
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericBijectivity
theorem sections_isRingBaseChange {P T : Type} [CommRing P] [CommRing T] (ψ : P →+* T) {Y Y' : SmallScheme₂} (h₁ : Y ⟶ Sp P) (h' : Y' ⟶ Sp T)
    (e : Y' ⟶ Y) (hp : IsPullback e h' h₁ (specMapOfRingHom₂ ψ)) (V : Y.Opens) (hV : IsAffineOpen V) (V' : Y'.Opens)
    (le : V' ≤ e ⁻¹ᵁ V) (ge : e ⁻¹ᵁ V ≤ V') :
    IsRingBaseChange ψ (sectionsStructureHom h₁ V) (sectionsStructureHom h' V') (e.appLE V V' le).hom := by
  obtain rfl : V' = e ⁻¹ᵁ V := le_antisymm le ge
  have key := isIso_pushoutSection_of_isAffineOpen hp (US := ⊤) (UT := ⊤) (UX := V) (UY := e ⁻¹ᵁ V) le_top le_top
    (by simp) (isAffineOpen_top _) (isAffineOpen_top _) hV
  have k2 := ((isIso_pushoutSection_iff ..).mp key).flip
  refine IsPushout.of_iso k2 (Scheme.ΓSpecIso (CommRingCat.of P)) (Scheme.ΓSpecIso (CommRingCat.of T))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · have e1 : Scheme.Hom.appLE (specMapOfRingHom₂ ψ) ⊤ ⊤ le_top = (specMapOfRingHom₂ ψ).appTop :=
      (Scheme.Hom.app_eq_appLE ..).symm
    rw [e1]
    exact Scheme.ΓSpecIso_naturality _
  · simp [sectionsStructureHom]
  · simp [sectionsStructureHom]
  · simp
theorem structureMap_finiteType {P : Type} [CommRing P] {Y : SmallScheme₂} (h : Y ⟶ Sp P) [LocallyOfFiniteType h] (V : Y.Opens)
    (hV : IsAffineOpen V) : (sectionsStructureHom h V).FiniteType := by
  have hft := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) h ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of P)).inv ≫ h.appLE ⊤ V le_top).hom.FiniteType := by
    rw [CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp hft (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of P)).inv).2)
  exact h2
theorem exists_lift_pullback_isPullback {S P T : Type} [CommRing S] [CommRing P] [CommRing T] {Z : SmallScheme₂} (h : Z ⟶ Sp S) (ι : S →+* P)
    (ψ : P →+* T) (φ : S →+* T) (hψ : ψ.comp ι = φ) {Y : SmallScheme₂} (h' : Y ⟶ Sp T) (e : Y ⟶ Z)
    (hp : IsPullback e h' h (specMapOfRingHom₂ φ)) :
    ∃ l : Y ⟶ pullback h (specMapOfRingHom₂ ι), l ≫ pullback.fst h (specMapOfRingHom₂ ι) = e ∧
      IsPullback l h' (pullback.snd h (specMapOfRingHom₂ ι)) (specMapOfRingHom₂ ψ) := by
  have R := IsPullback.of_hasPullback h (specMapOfRingHom₂ ι)
  have wψ : specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ ι = specMapOfRingHom₂ φ := by
    rw [← hψ]; exact (Spec.map_comp _ _).symm
  let l : Y ⟶ pullback h (specMapOfRingHom₂ ι) := pullback.lift e (h' ≫ specMapOfRingHom₂ ψ) (by
    rw [Category.assoc, wψ, hp.w])
  have le : l ≫ pullback.fst h (specMapOfRingHom₂ ι) = e := pullback.lift_fst _ _ _
  exact ⟨l, le, IsPullback.of_right (by rw [le, wψ]; exact hp) (pullback.lift_snd _ _ _) R⟩
theorem appLE_tr {X Y Z : SmallScheme₂} (l : X ⟶ Y) (e₁ : Y ⟶ Z) (e : X ⟶ Z) (w : l ≫ e₁ = e) (W : Z.Opens) (W₁ : Y.Opens)
    (V : X.Opens) (a : W₁ ≤ e₁ ⁻¹ᵁ W) (b : V ≤ l ⁻¹ᵁ W₁) (c : V ≤ e ⁻¹ᵁ W) :
    (l.appLE W₁ V b).hom.comp (e₁.appLE W W₁ a).hom = (e.appLE W V c).hom := by
  subst w
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE l e₁ W W₁ V a b)
theorem core (hR : ChevalleyPointsOverGenericPoints) (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ]
    (Z ZC : SmallScheme₂) [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp S) [LocallyOfFiniteType h] (hC : ZC ⟶ Sp ℂ) (eC : ZC ⟶ Z)
    (hpb : IsPullback eC hC h (specMapOfRingHom₂ (algebraMap S ℂ))) (W : Z.Opens) (A : Type) [CommRing A] (jA : S →+* A)
    (la : A →+* Γ(Z, W)) (hla : la.comp jA = sectionsStructureHom h W) (hjf : jA.FiniteType) (VC : ZC.Opens) (hVC : VC = eC ⁻¹ᵁ W)
    (hAff : IsAffineOpen VC)
    (hbc : IsRingBaseChange (algebraMap S ℂ) jA (sectionsStructureHom hC VC) ((eC.appLE W VC hVC.le).hom.comp la)) :
    ∃ s : S, s ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : S →+* κ), φ s ≠ 0 →
      ∀ (Z' : SmallScheme₂) (h' : Z' ⟶ Sp κ) (e : Z' ⟶ Z), IsPullback e h' h (specMapOfRingHom₂ φ) → ∀ (V : Z'.Opens) (hV : V = e ⁻¹ᵁ W),
        IsRingBaseChange φ jA (sectionsStructureHom h' V) ((e.appLE W V hV.le).hom.comp la) := by
  obtain ⟨S', hfg, H⟩ := isAffineOpen_over_fg_subalgebra S Z ZC h hC eC hpb W (hVC ▸ hAff)
  have : FaithfulSMul S S' := (faithfulSMul_iff_algebraMap_injective S S').mpr fun x y hxy =>
    FaithfulSMul.algebraMap_injective S ℂ (congrArg Subtype.val hxy)
  have : Algebra.FiniteType S S' := S'.fg_iff_finiteType.mp hfg
  have : IsNoetherianRing S' := Algebra.FiniteType.isNoetherianRing S S'
  have : FaithfulSMul S' ℂ := (faithfulSMul_iff_algebraMap_injective S' ℂ).mpr Subtype.val_injective
  have : Module.Flat S' ℂ := SpreadingOutAffineOpens.flatC S'
  let ι := algebraMap S S'
  have R := IsPullback.of_hasPullback h (specMapOfRingHom₂ ι)
  let e₁ := pullback.fst h (specMapOfRingHom₂ ι)
  let h₁ := pullback.snd h (specMapOfRingHom₂ ι)
  let W₁ : (pullback h (specMapOfRingHom₂ ι)).Opens := e₁ ⁻¹ᵁ W
  have H₁ : IsAffineOpen W₁ := H _ h₁ e₁ R
  obtain ⟨lC, hlC, sqC⟩ := exists_lift_pullback_isPullback h ι (algebraMap S' ℂ) (algebraMap S ℂ) (IsScalarTower.algebraMap_eq S S' ℂ).symm hC eC hpb
  have pre : ∀ {Y : SmallScheme₂} (l : Y ⟶ pullback h (specMapOfRingHom₂ ι)) (e : Y ⟶ Z), l ≫ e₁ = e → l ⁻¹ᵁ W₁ = e ⁻¹ᵁ W :=
    fun l e w => by subst w; rfl
  have lC₁ : VC ≤ lC ⁻¹ᵁ W₁ := by rw [pre lC eC hlC]; exact hVC.le
  have lC₂ : lC ⁻¹ᵁ W₁ ≤ VC := by rw [pre lC eC hlC]; exact hVC.ge
  let la₁ : A →+* Γ(pullback h (specMapOfRingHom₂ ι), W₁) := (e₁.appLE W W₁ le_rfl).hom.comp la
  have w : la₁.comp jA = (sectionsStructureHom h₁ W₁).comp ι := by
    change ((e₁.appLE W W₁ le_rfl).hom.comp la).comp jA = _
    rw [RingHom.comp_assoc, hla]
    exact GenericPropertiesOfModels.appLE_comp_structureMap_baseChange R.w W W₁ le_rfl
  have P2 := sections_isRingBaseChange (algebraMap S' ℂ) h₁ hC lC sqC W₁ H₁ VC lC₁ lC₂
  have P1 : IsRingBaseChange (algebraMap S ℂ) jA (sectionsStructureHom hC VC) ((lC.appLE W₁ VC lC₁).hom.comp la₁) := by
    have := appLE_tr lC e₁ eC hlC W W₁ VC le_rfl lC₁ hVC.le
    change IsRingBaseChange _ _ _ (((lC.appLE W₁ VC lC₁).hom.comp (e₁.appLE W W₁ le_rfl).hom).comp la)
    rw [this]
    exact hbc
  obtain ⟨s', hs', G⟩ := ring_final jA hjf (sectionsStructureHom h₁ W₁) (structureMap_finiteType h₁ W₁ H₁) la₁ w _ _ P2 P1
  obtain ⟨r, hr, hk⟩ := hR S S' s' hs'
  refine ⟨r, hr, fun κ _ _ φ hφ Z' h' e hp V hV => ?_⟩
  obtain ⟨ψ, hψ0, hψ⟩ := hk κ φ hφ
  obtain ⟨l, hl, sq⟩ := exists_lift_pullback_isPullback h ι ψ φ hψ h' e hp
  have l₁ : V ≤ l ⁻¹ᵁ W₁ := by rw [pre l e hl]; exact hV.le
  have l₂ : l ⁻¹ᵁ W₁ ≤ V := by rw [pre l e hl]; exact hV.ge
  have Q := G κ Γ(Z', V) ψ (IsUnit.mk0 _ hψ0) _ _ (sections_isRingBaseChange ψ h₁ h' l sq W₁ H₁ V l₁ l₂)
  rw [hψ] at Q
  have := appLE_tr l e₁ e hl W W₁ V le_rfl l₁ hV.le
  change IsRingBaseChange _ _ _ (((l.appLE W₁ V l₁).hom.comp (e₁.appLE W W₁ le_rfl).hom).comp la) at Q
  rw [this] at Q
  exact Q
end GenericBijectivity
theorem generic_iso_affine_of_chevalley (hR : ChevalleyPointsOverGenericPoints) : GIsoAff := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U g A _ jA la hla hjf hAff hbc
  obtain ⟨s, hs, H⟩ := GenericBijectivity.core hR S Z ZC h hC eC hpb (Z.basicOpen g) A jA la hla hjf _
    (Scheme.preimage_basicOpen eC g).symm hAff hbc
  exact ⟨s, hs, fun κ _ _ φ hφ Z' h' e hp => H κ φ hφ Z' h' e hp _ (Scheme.preimage_basicOpen e g).symm⟩
end UniformisedCompactification
end
end
