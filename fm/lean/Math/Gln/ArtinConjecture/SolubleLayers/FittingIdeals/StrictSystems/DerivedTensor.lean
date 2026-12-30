import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Stages
import Gln.ForMathlib.Compatibility.MemLp

namespace ArtinSoluble.R.T2
open TensorProduct LinearMap Function
variable {A : Type} [CommRing A]

section
variable {K M Q T : Type} [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M] [AddCommGroup Q] [Module A Q]
  [AddCommGroup T] [Module A T] {α : K →ₗ[A] M} {β : M →ₗ[A] Q} {γ : Q →ₗ[A] T}

theorem pure_of_flat [Module.Flat A Q] (hα : Injective α) (h : Exact α β) (hβ : Surjective β) (E : Type)
    [AddCommGroup E] [Module A E] : Injective (α.rTensor E) :=
  (lTensor_inj_iff_rTensor_inj _ _).1 (lTensor_injective_of_exact_of_flat β hβ α hα h E)

theorem rTensor_lTensor {E E' : Type} [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E'] (α : K →ₗ[A] M)
    (e : E →ₗ[A] E') (x) : α.rTensor E' (e.lTensor K x) = e.lTensor M (α.rTensor E x) := by
  induction x <;> simp [*]

theorem flat_iff [Module.Flat A Q] (hα : Injective α) (h : Exact α β) (hβ : Surjective β) :
    Module.Flat A K ↔ Module.Flat A M := by
  simp only [Module.Flat.iff_lTensor_injective', injective_iff_map_eq_zero]
  refine forall_congr' fun I => ⟨fun H x hx => ?_, fun H x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := (rTensor_exact I h hβ x).1 <|
      Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype
        (by rw [← rTensor_lTensor, hx]; simp)
    rw [H y (pure_of_flat hα h hβ A (by rw [rTensor_lTensor, hx]; simp))]; simp
  · exact pure_of_flat hα h hβ I ((H _ (by rw [← rTensor_lTensor, hx]; simp)).trans (by simp))

theorem four [Module.Flat A Q] [Module.Flat A T] (hα : Injective α) (h : Exact α β) (h' : Exact β γ) (hγ : Surjective γ) :
    (Module.Flat A K ↔ Module.Flat A M) ∧ ∀ (E : Type) [AddCommGroup E] [Module A E], Injective (α.rTensor E) ∧
      ∀ x, β.rTensor E x = 0 → ∃ y, α.rTensor E y = x := by
  have e1 : Exact (range β).subtype γ := fun x => by simp [h' x]
  have e2 : Exact α β.rangeRestrict := fun x => Subtype.ext_iff.trans (h x)
  have := (flat_iff (range β).injective_subtype e1 hγ).2 ‹_›
  refine ⟨flat_iff hα e2 β.surjective_rangeRestrict, fun E _ _ => ⟨pure_of_flat hα e2 β.surjective_rangeRestrict E,
    fun x hx => (rTensor_exact E e2 β.surjective_rangeRestrict x).1 (pure_of_flat (range β).injective_subtype e1 hγ E ?_)⟩⟩
  rw [← rTensor_comp_apply, map_zero]; exact hx

theorem flat_prod_iff [Module.Flat A Q] : Module.Flat A K ↔ Module.Flat A (Q × K) :=
  flat_iff inr_injective Exact.inr_fst fst_surjective

end

variable {N N' : T2 A} {P : N.Res} {X : N'.Res} {f : N.Hom N'}

theorem Hom.id_quasiIso : (Hom.id N).IsQuasiIso := ⟨fun _ _ h => h, fun _ c h => ⟨c, h.symm, rfl⟩, fun z => ⟨z, 0, by simp⟩⟩

section
variable [Module.Flat A P.P1] [Module.Flat A P.P2] [Module.Flat A X.P1] [Module.Flat A X.P2]

theorem Over.cone (φ : Over f P X) (hf : f.IsQuasiIso) : (Module.Flat A P.P0 ↔ Module.Flat A X.P0) ∧
    ∀ i (E : Type) [AddCommGroup E] [Module A E], Bijective (φ.H i E) := by
  let α : P.P0 →ₗ[A] P.P1 × X.P0 := P.d0.prod φ.φ0
  let β : P.P1 × X.P0 →ₗ[A] P.P2 × X.P1 := (P.d1 ∘ₗ fst _ _ _).prod (φ.φ1 ∘ₗ fst _ _ _ - X.d0 ∘ₗ snd _ _ _)
  let γ : P.P2 × X.P1 →ₗ[A] X.P2 := φ.φ2 ∘ₗ fst _ _ _ - X.d1 ∘ₗ snd _ _ _
  have hα : Injective α := fun a b h => P.inj (congrArg Prod.fst h)
  have h1 : Exact α β := fun ⟨x, y⟩ => by
    refine ⟨fun h => ?_, by rintro ⟨z, h⟩; rw [← h]; simp [α, β, P.dd, φ.comm0]⟩
    simp [β, sub_eq_zero] at h
    obtain ⟨z, rfl⟩ := P.ex1 x h.1 (hf.inj _ (by simp [← P.comm, h]) (by simpa [h, X.a1_d0] using (φ.e1 x).symm))
    exact ⟨z, Prod.ext rfl (X.inj ((φ.comm0 z).trans h.2))⟩
  have h2 : Exact β γ := fun ⟨x, y⟩ => by
    refine ⟨fun h => ?_, by rintro ⟨z, h⟩; rw [← h]; simp [γ, β, X.dd, φ.comm1]⟩
    simp [γ, sub_eq_zero] at h
    obtain ⟨c, hc, hc'⟩ := hf.mid (P.a2 x) (X.a1 y - φ.h x) (by simp [← X.comm, ← h, φ.e2])
    obtain ⟨z, rfl, rfl⟩ := P.ex2 x c hc.symm
    obtain ⟨w, hw⟩ := X.ex1 (φ.φ1 z - y) (by simp [φ.comm1, h]) (by simp [φ.e1, hc'])
    exact ⟨(z, w), by simp [β, hw]⟩
  have hγ : Surjective γ := fun x => by
    obtain ⟨z, c, h⟩ := hf.surj (X.a2 x)
    obtain ⟨y, c', h'⟩ := P.surj z
    obtain ⟨w, hw, -⟩ := X.ex2 (φ.φ2 y - x) (c + f.c c' + φ.h y) (by simp [φ.e2, h', h, f.comm]; abel)
    exact ⟨(y, w), by simp [γ, hw]⟩
  have : Module.Flat A (P.P2 × X.P1) := flat_prod_iff.1 ‹_›
  obtain ⟨hfl, H⟩ := four hα h1 h2 hγ
  refine ⟨hfl.trans flat_prod_iff.symm, fun i E _ _ => ?_⟩
  let e := prodLeft A A P.P1 X.P0 E
  let e' := prodLeft A A P.P2 X.P1 E
  have eα x : e (α.rTensor E x) = (P.d0.rTensor E x, φ.φ0.rTensor E x) := by
    induction x with
    | tmul x y => rfl
    | _ => simp [*, Prod.ext_iff]
  have eβ x : e' (β.rTensor E x) = (P.d1.rTensor E (e x).1, φ.φ1.rTensor E (e x).1 - X.d0.rTensor E (e x).2) := by
    induction x with
    | tmul x y => cases x; simp [e, e', β, sub_tmul]
    | zero => simp [Prod.ext_iff]
    | add x y hx hy => simp [hx, hy]; abel
  have eγ x : γ.rTensor E x = φ.φ2.rTensor E (e' x).1 - X.d1.rTensor E (e' x).2 := by
    induction x with
    | tmul x y => cases x; simp [e', γ]
    | zero => simp
    | add x y hx hy => simp [hx, hy]; abel
  have mid x y (hx : P.d1.rTensor E x = 0) (hy : X.d0.rTensor E y = φ.φ1.rTensor E x) :
      ∃ z, P.d0.rTensor E z = x ∧ φ.φ0.rTensor E z = y := by
    obtain ⟨z, hz⟩ := (H E).2 (e.symm (x, y)) (e'.injective (by simp [eβ, hx, hy]))
    exact ⟨z, by simpa [eα] using congrArg e hz⟩
  cases i
  · show Bijective (φ.z0 E)
    refine ⟨fun x y h => Subtype.ext <| (H E).1 <| e.injective ?_, fun y => ?_⟩
    · simpa [eα] using congrArg Subtype.val h
    · obtain ⟨z, h, h'⟩ := mid 0 y (by simp) (by simp)
      exact ⟨⟨z, h⟩, Subtype.ext h'⟩
  · refine ⟨(injective_iff_map_eq_zero _).2 <| (P.cl1_surjective E).forall.2 fun x h => ?_,
      (X.cl1_surjective E).forall.2 fun y => ?_⟩
    · obtain ⟨y, hy⟩ := (X.cl1_eq_zero_iff E _).1 h
      exact (P.cl1_eq_zero_iff E _).2 ((mid x y x.2 hy).imp fun _ h => h.1)
    · obtain ⟨z, hz⟩ := (rTensor_exact E h2 hγ (e'.symm (0, y))).1 (by simp [eγ])
      have := congrArg e' hz
      simp [eβ] at this
      exact ⟨P.cl1 E ⟨_, this.1⟩, (X.cl1_eq_iff E _ _).2 ⟨(e z).2, show _ = φ.φ1.rTensor E (e z).1 - y.1 by rw [← this.2]; simp⟩⟩

variable (i : Bool) (E : Type) [AddCommGroup E] [Module A E]

variable (P) in
theorem Res.cmp_bijective : Bijective (P.cmp i E) := ((Over.some _ N.free P).cone Hom.id_quasiIso).2 i E

theorem Hom.IsQuasiIso.tor (hf : f.IsQuasiIso) : Bijective ((tor A i E).map f) := ((Over.some f N.free N'.free).cone hf).2 i E

variable (P X) in
theorem Hom.IsQuasiIso.flat_iff (hf : f.IsQuasiIso) : Module.Flat A P.P0 ↔ Module.Flat A X.P0 :=
  ((Over.some _ N.free P).cone Hom.id_quasiIso).1.symm.trans ((Over.some f N.free X).cone hf).1

end

theorem Chain.spans_iff (φ : Chain P X) {𝔫 : Ideal A}
    (h : ∀ (E : Type) [AddCommGroup E] [Module A E], Module.IsTorsionBySet A E 𝔫 → Bijective (φ.H true E)) :
    P.Spans 𝔫 ↔ X.Spans 𝔫 := by
  refine forall₄_congr fun E _ _ hE => ?_
  have hk : Module.IsTorsionBySet A (A ⧸ 𝔫) 𝔫 :=
    (Module.isTorsionBySet_quotient_iff _ _).2 fun x r hr => 𝔫.mul_mem_right x hr
  let S {N : T2 A} (R : N.Res) := ⨆ e : (A ⧸ 𝔫) →ₗ[A] E, (ker (R.d1.rTensor (A ⧸ 𝔫))).map (e.lTensor _)
  have mem {N : T2 A} (R : N.Res) (e : (A ⧸ 𝔫) →ₗ[A] E) x (hx : R.d1.rTensor _ x = 0) : e.lTensor _ x ∈ S R :=
    Submodule.mem_iSup_of_mem e ⟨x, hx, rfl⟩
  have bd {N : T2 A} (R : N.Res) x : R.d0.rTensor E x ∈ S R := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y =>
      have : R.d0 x ⊗ₜ ((1 : A) • y) ∈ S R := mem R (𝔫.liftQ (toSpanSingleton A E y) fun a ha => @hE y ⟨a, ha⟩) (R.d0 x ⊗ₜ Submodule.Quotient.mk 1)
        (by simp [R.dd])
      rwa [one_smul] at this
  have sur (E : Type) [AddCommGroup E] [Module A E] (hE : Module.IsTorsionBySet A E 𝔫) z (hz : X.d1.rTensor E z = 0) :
      ∃ x y, P.d1.rTensor E x = 0 ∧ φ.φ1.rTensor E x - X.d0.rTensor E y = z := by
    obtain ⟨x, hx⟩ := (h E hE).2.comp (P.cl1_surjective E) (X.cl1 E ⟨z, hz⟩)
    obtain ⟨y, hy⟩ := (X.cl1_eq_iff E _ _).1 hx
    exact ⟨x, y, x.2, by simp [hy]⟩
  show _ ≤ S P ↔ _ ≤ S X
  refine ⟨fun H z hz => ?_, fun H z hz => ?_⟩
  · obtain ⟨x, y, hx, rfl⟩ := sur E hE z hz
    have : S P ≤ (S X).comap (φ.φ1.rTensor E) := iSup_le fun e => by
      rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap, rTensor_lTensor]
      exact mem X e _ (φ.z1 _ ⟨x, hx⟩).2
    exact sub_mem (this (H hx)) (bd X y)
  · have : S X ≤ (S P ⊓ ker (P.d1.rTensor E)).map (φ.φ1.rTensor E) ⊔ range (X.d0.rTensor E) := iSup_le fun e => by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, y, hx, rfl⟩ := sur _ hk w hw
      rw [map_sub, ← rTensor_lTensor, ← rTensor_lTensor]
      exact sub_mem (Submodule.mem_sup_left ⟨_, ⟨mem P e x hx, by simp [rTensor_lTensor, hx]⟩, rfl⟩)
        (Submodule.mem_sup_right ⟨_, rfl⟩)
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 (this (H (φ.z1 E ⟨z, hz⟩).2))
    obtain ⟨w, hw⟩ := (P.cl1_eq_iff E ⟨z, hz⟩ ⟨x, hx.2⟩).1 ((h E hE).1 ((X.cl1_eq_iff E _ _).2 ⟨y, eq_sub_of_add_eq' e⟩))
    simpa [hw] using add_mem (bd P w) hx.1

variable (P X) in
theorem Hom.IsQuasiIso.spans_iff [Module.Flat A P.P1] [Module.Flat A P.P2] [Module.Flat A X.P1] [Module.Flat A X.P2]
    (hf : f.IsQuasiIso) (𝔫 : Ideal A) : P.Spans 𝔫 ↔ X.Spans 𝔫 :=
  (Chain.spans_iff _ fun E _ _ _ => ((Over.some _ N.free P).cone Hom.id_quasiIso).2 _ E).symm.trans
    (Chain.spans_iff _ fun E _ _ _ => ((Over.some f N.free X).cone hf).2 _ E)

end ArtinSoluble.R.T2
