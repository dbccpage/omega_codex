import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.DerivedTensor

namespace ArtinSoluble.R.T2
open TensorProduct LinearMap Function
variable {A : Type} [CommRing A] {u : A}

theorem ProjMod.of_projective (A' M : Type) [CommRing A'] [Algebra A A'] [AddCommGroup M] [Module A M] [Module A' M]
    [IsScalarTower A A' M] [Module.Projective A' M] (hs : Surjective (algebraMap A A'))
    (hk : ∀ a, algebraMap A A' a = 0 → u ∣ a) : ProjMod u M := by
  intro V W _ _ _ _ π f hV h
  choose v hv using h
  have (x : M) : ∃ l : A' →ₗ[A] V, ∀ a, π (l a) = f (a • x) := by
    have hl : ker (Algebra.linearMap A A') ≤ ker (toSpanSingleton A V (v x)) := fun a ha => by
      obtain ⟨b, rfl⟩ := hk a ha
      simp [mul_smul, hV]
    let e := (Algebra.linearMap A A').quotKerEquivOfSurjective hs
    refine ⟨Submodule.liftQ _ _ hl ∘ₗ e.symm.toLinearMap, hs.forall.2 fun a => ?_⟩
    have : e.symm (algebraMap A A' a) = Submodule.Quotient.mk a := e.symm_apply_eq.2 rfl
    simp only [coe_comp, Function.comp, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
    simp [hv]
  choose l hl using this
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective A' M›
  refine ⟨Finsupp.lsum A l ∘ₗ s.restrictScalars A, fun x => ?_⟩
  conv_rhs => rw [← hs x]
  simp [Finsupp.linearCombination_apply, map_finsuppSum, hl]

structure Res.IsModel (u : A) {N : T2 A} (R : N.Res) : Prop where
  kill1 : ∀ x : R.P1, u • x = 0
  kill2 : ∀ x : R.P2, u • x = 0
  proj1 : ProjMod u R.P1
  proj2 : ProjMod u R.P2

namespace Red
variable (u) {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

def mk : M →ₗ[A] QuotSMulTop u M := Submodule.mkQ _
theorem mk_surj : Surjective (mk u (M := M)) := Submodule.mkQ_surjective _
theorem mk_eq_zero (x : M) : mk u x = 0 ↔ ∃ y, u • y = x := by simp [mk, Submodule.mem_smul_pointwise_iff_exists]
theorem kill (x : QuotSMulTop u M) : u • x = 0 := by
  obtain ⟨x, rfl⟩ := mk_surj u x
  rw [← map_smul]; exact (mk_eq_zero u _).2 ⟨x, rfl⟩
def lift (f : M →ₗ[A] M') (h : ∀ x : M', u • x = 0) : QuotSMulTop u M →ₗ[A] M' :=
  Submodule.liftQ _ f (by rintro _ ⟨x, -, rfl⟩; simp [h])
@[simp] theorem lift_mk (f : M →ₗ[A] M') (h x) : lift u f h (mk u x) = f x := rfl

theorem proj [Module.Projective A M] : ProjMod u (QuotSMulTop u M) := fun V W _ _ _ _ π f hV h => by
  obtain ⟨g, hg⟩ := projMod u M V W π (f ∘ₗ mk u) hV fun _ => h _
  exact ⟨lift u g hV, (mk_surj u).forall.2 hg⟩

theorem mk_tensor (E : Type) [AddCommGroup E] [Module A E] (hE : ∀ e : E, u • e = 0) :
    Bijective ((mk u (M := M)).rTensor E) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, rTensor_surjective E (mk_surj u)⟩
  obtain ⟨y, rfl⟩ := (rTensor_exact E (f := lsmul A M u) (mk_eq_zero u) (mk_surj u) x).1 hx
  clear hx
  induction y <;> simp [smul_tmul, *]

variable {u} {N N' : T2 A} {f : N.Hom N'} (hf : f.IsRed u)
include hf

theorem smul_cochain_eq_zero : ∀ x : N'.C, u • x = 0 := hf.surjC.forall.2 fun x => by rw [← map_smul, hf.kerC]; exact ⟨x, rfl⟩
theorem smul_cocycle_eq_zero : ∀ x : N'.Z, u • x = 0 := hf.surjZ.forall.2 fun x => by rw [← map_smul, hf.kerZ]; exact ⟨x, rfl⟩

@[reducible] def res (P : N.Res) (h2 : ∀ x : P.P2, u • x = 0 → x = 0) : N'.Res where
  P0 := QuotSMulTop u P.P0
  P1 := QuotSMulTop u P.P1
  P2 := QuotSMulTop u P.P2
  d0 := lift u (mk u ∘ₗ P.d0) (kill u)
  d1 := lift u (mk u ∘ₗ P.d1) (kill u)
  a1 := lift u (f.c ∘ₗ P.a1) (smul_cochain_eq_zero hf)
  a2 := lift u (f.z ∘ₗ P.a2) (smul_cocycle_eq_zero hf)
  dd := (mk_surj u).forall.2 fun x => by simp [P.dd]
  a1_d0 := (mk_surj u).forall.2 fun x => by simp [P.a1_d0]
  comm := (mk_surj u).forall.2 fun x => by simp [P.comm, f.comm]
  inj := (injective_iff_map_eq_zero _).2 <| (mk_surj u).forall.2 fun x h => by
    obtain ⟨y, hy⟩ := (mk_eq_zero u (P.d0 x)).1 h
    obtain ⟨z, rfl⟩ := P.ex1 y (h2 _ (by rw [← map_smul, hy, P.dd])) (hf.tfC _ (by rw [← map_smul, hy, P.a1_d0]))
    exact (mk_eq_zero u _).2 ⟨z, P.inj (by simpa)⟩
  ex1 := (mk_surj u).forall.2 fun x h h' => by
    obtain ⟨y, hy⟩ := (mk_eq_zero u (P.d1 x)).1 h
    obtain ⟨c, hc⟩ := (hf.kerC (P.a1 x)).1 h'
    obtain ⟨z, rfl, rfl⟩ := P.ex2 y c (sub_eq_zero.1 <| hf.tfZ _ <| by
      rw [smul_sub, ← map_smul, ← map_smul, hy, hc, P.comm, sub_self])
    obtain ⟨w, hw⟩ := P.ex1 (x - u • z) (by simp [hy]) (by simp [hc])
    exact ⟨mk u w, by simp [hw, kill]⟩
  ex2 := (mk_surj u).forall.2 fun x => hf.surjC.forall.2 fun c h => by
    obtain ⟨z, hz⟩ := (hf.kerZ (P.a2 x - N.d c)).1 (by simpa [f.comm, sub_eq_zero] using h)
    obtain ⟨y, c', hy⟩ := P.surj z
    obtain ⟨w, hw⟩ := P.ex2 (x - u • y) (c - u • c') (by simp [hy, hz]; abel)
    exact ⟨mk u w, by simp [hw, kill, smul_cochain_eq_zero hf]⟩
  surj := hf.surjZ.forall.2 fun z => by
    obtain ⟨y, c, hy⟩ := P.surj z
    exact ⟨mk u y, f.c c, by simp [hy, f.comm]⟩

end Red

variable {N N' M M' : T2 A} {f : N.Hom N'} {g : M.Hom M'} {R : N'.Res} {R' : M'.Res} (i : Bool) {E : Type}
  [AddCommGroup E] [Module A E]

theorem Chain.H_bijective (φ : Chain R R') (h0 : Bijective (φ.φ0.rTensor E)) (h1 : Bijective (φ.φ1.rTensor E))
    (h2 : Injective (φ.φ2.rTensor E)) : Bijective (φ.H i E) := by
  cases i
  · show Bijective (φ.z0 E)
    refine ⟨fun x y h => Subtype.ext (h0.1 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := h0.2 y
    exact ⟨⟨x, h1.1 (by simp [← φ.d0_rTensor_comm E, hx])⟩, Subtype.ext hx⟩
  · refine ⟨(injective_iff_map_eq_zero _).2 <| (R.cl1_surjective E).forall.2 fun x h => ?_,
      (R'.cl1_surjective E).forall.2 fun y => ?_⟩
    · obtain ⟨y, hy⟩ := h0.2.exists.1 ((R'.cl1_eq_zero_iff E _).1 h)
      exact (R.cl1_eq_zero_iff E _).2 ⟨y, h1.1 ((φ.d0_rTensor_comm E y).symm.trans hy)⟩
    · obtain ⟨x, hx⟩ := h1.2 y
      exact ⟨R.cl1 E ⟨x, h2 (by simp [← φ.comm1_tensor E, hx])⟩, congrArg (R'.cl1 E) (Subtype.ext hx)⟩

namespace Hom.IsRed
variable (hf : f.IsRed u) (hu : IsSMulRegular A u) (hR : R.IsModel u)
include hf hu hR

theorem bijective (hE : ∀ e : E, u • e = 0) (φ : Over f N.free R) : Bijective (φ.H i E) := by
  have h2 (x : N.free.P2) (h : u • x = 0) : x = 0 :=
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.1 hu) (h.trans (smul_zero u).symm)
  let P := Red.res hf N.free h2
  let π : Over f N.free P := ⟨⟨Red.mk u, Red.mk u, Red.mk u, fun _ => rfl, fun _ => rfl⟩, 0, by simp [P], by simp [P]⟩
  obtain ⟨α⟩ := Over.nonempty_mod (P := P) (X := R) (.id _) (Red.proj u) (Red.proj u) hR.kill1 hR.kill2 (Red.smul_cochain_eq_zero hf)
  obtain ⟨β⟩ := Over.nonempty_mod (P := R) (X := P) (.id _) hR.proj1 hR.proj2 (Red.kill u) (Red.kill u) (Red.smul_cochain_eq_zero hf)
  have hα : Bijective (α.H i E) := bijective_iff_has_inverse.2 ⟨β.H i E,
    fun x => by rw [← Over.H_comp]; exact ((β.comp α).H_unique_mod (.id P) rfl (Red.proj u) (Red.kill u) x).trans (Over.H_id x),
    fun x => by rw [← Over.H_comp]; exact ((α.comp β).H_unique_mod (.id R) rfl hR.proj2 hR.kill1 x).trans (Over.H_id x)⟩
  rw [show ⇑(φ.H i E) = α.H i E ∘ π.H i E from funext fun x => (φ.H_unique (α.comp π) rfl x).trans (Over.H_comp _ _ x)]
  exact hα.comp (π.H_bijective i (Red.mk_tensor u E hE) (Red.mk_tensor u E hE) (Red.mk_tensor u E hE).1)

noncomputable def equiv (hE : ∀ e : E, u • e = 0) : (tor A i E).obj N ≃ₗ[A] R.H i E :=
  LinearEquiv.ofBijective _ (hf.bijective i hu hR hE (Over.some f _ _))

theorem equiv_map (hg : g.IsRed u) (hR' : R'.IsModel u) (hE : ∀ e : E, u • e = 0) {a : N.Hom M} {b : N'.Hom M'}
    (h : g.comp a = b.comp f) (φ : Over b R R') (x) :
    hg.equiv i hu hR' hE ((tor A i E).map a x) = φ.H i E (hf.equiv i hu hR hE x) :=
  (Over.H_comp (Over.some g M.free R') (Over.some a N.free _) x).symm.trans
    ((Over.H_unique _ _ h x).trans (Over.H_comp φ (Over.some f N.free R) x))

theorem spans {𝔫 : Ideal A} (h𝔫 : u ∈ 𝔫) (h : R.Spans 𝔫) : N.free.Spans 𝔫 :=
  (Chain.spans_iff _ fun _ _ _ hE => hf.bijective true hu hR (fun e => @hE e ⟨u, h𝔫⟩) (Over.some f _ _)).2 h

end Hom.IsRed
end ArtinSoluble.R.T2
