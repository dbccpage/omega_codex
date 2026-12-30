import Mathlib
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section

open Module IsLocalRing TensorProduct

namespace DerivedPatching.MinimalModelAnnihilator

section free
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

theorem top_le_of_nil {r : ℕ} (h : maximalIdeal R ^ r = ⊥) (N : Submodule R M)
    (hN : ⊤ ≤ N ⊔ maximalIdeal R • ⊤) : N = ⊤ := by
  have key : ∀ k : ℕ, ⊤ ≤ N ⊔ (maximalIdeal R ^ k • ⊤ : Submodule R M) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      calc (maximalIdeal R ^ k • ⊤ : Submodule R M)
          ≤ maximalIdeal R ^ k • (N ⊔ maximalIdeal R • ⊤) := Submodule.smul_mono le_rfl hN
        _ ≤ N ⊔ maximalIdeal R ^ (k + 1) • ⊤ := by
          rw [Submodule.smul_sup, smul_smul, pow_succ]
          exact sup_le_sup_right (Submodule.smul_le.2 fun a _ n hn => N.smul_mem a hn) _
  have := key r
  rw [h, Submodule.bot_smul, sup_bot_eq] at this
  exact top_le_iff.1 this

theorem free_of_nil [Flat R M] {r : ℕ} (h : maximalIdeal R ^ r = ⊥) : Free R M := by
  let w := Free.chooseBasis (ResidueField R) (ResidueField R ⊗[R] M)
  have ⟨v, eq⟩ := (TensorProduct.mk_surjective R M (ResidueField R)
    Ideal.Quotient.mk_surjective).comp_left w
  refine .of_basis (.mk (IsLocalRing.linearIndependent_of_flat _ (eq ▸ w.linearIndependent)) ?_)
  have hs : ∀ y : ResidueField R ⊗[R] M, ∃ x ∈ Submodule.span R (Set.range v),
      TensorProduct.mk R (ResidueField R) M 1 x = y := by
    intro y
    have hy : y ∈ Submodule.span (ResidueField R) (Set.range w) := by simp [w.span_eq]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨v i, Submodule.subset_span ⟨i, rfl⟩, congr_fun eq i⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := hb
      exact ⟨x + z, add_mem hx hz, by simp [TensorProduct.tmul_add]⟩
    | smul c a _ ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨c • x, Submodule.smul_mem _ _ hx, ?_⟩
      show (1 : ResidueField R) ⊗ₜ[R] (c • x) = residue R c • (1 : ResidueField R) ⊗ₜ[R] x
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
  refine (top_le_of_nil h _ fun x _ => ?_).ge
  obtain ⟨y, hy, e⟩ := hs (TensorProduct.mk R (ResidueField R) M 1 x)
  have e' := congrArg (TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)) e
  have h1 : ∀ z : M, TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)
      (TensorProduct.mk R (ResidueField R) M 1 z) = Submodule.Quotient.mk z := fun z => by
    have := TensorProduct.quotTensorEquivQuotSMul_mk_tmul (M := M) (maximalIdeal R) 1 z
    rw [map_one, one_smul] at this
    exact this
  rw [h1, h1, eq_comm, Submodule.Quotient.eq] at e'
  have : x = y + (x - y) := by abel
  rw [this]
  exact Submodule.add_mem_sup hy e'
end free

theorem pi_triv {R ι : Type} [CommRing R] [Finite R] {l : ℕ} {f : Fin l → R} {x : Fin l → ι → R}
    (h : ∑ i, f i • x i = 0) : Module.IsTrivialRelation f x := by
  classical
  have := Fintype.ofFinite R
  let K := {a : Fin l → R // ∑ i, f i * a i = 0}
  let e := Fintype.equivFin K
  refine ⟨Fintype.card K, fun i j => (e.symm j).1 i,
    fun j c => if (fun i => x i c) = (e.symm j).1 then 1 else 0, fun i => ?_, fun j => (e.symm j).2⟩
  ext c
  have hc : ∑ i, f i * x i c = 0 := by simpa using congr_fun h c
  let a : K := ⟨fun i => x i c, hc⟩
  rw [Finset.sum_apply, Finset.sum_eq_single (e a)]
  · simp [a]
  · intro b _ hb
    have : (fun i => x i c) ≠ (e.symm b).1 := fun hh => hb (by
      rw [show a = e.symm b from Subtype.ext hh]; simp)
    simp [this]
  · simp

theorem pow_kill {T H : Type} [CommRing T] [AddCommGroup H] [Module T H] [Finite H] {f : T}
    (hf : f ∈ Ideal.jacobson (⊥ : Ideal T)) : ∃ r, ∀ x : H, f ^ r • x = 0 := by
  have : Finite (H → H) := inferInstance
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => fun x : H => f ^ n • x)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm e.symm (by omega)
  refine ⟨a, fun x => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hu : IsUnit (f * (-f ^ c) + 1) := Ideal.mem_jacobson_bot.1 hf _
  have h0 : (f * (-f ^ c) + 1) • (f ^ a • x) = 0 := by
    have : f ^ a • x = f ^ (a + c + 1) • x := congr_fun e x
    have h2 : (f * (-f ^ c) + 1) * f ^ a = f ^ a - f ^ (a + c + 1) := by ring
    rw [smul_smul, h2, sub_smul, ← this, sub_self]
  exact (hu.smul_eq_zero).1 h0

section loc
variable {T T' : Type} [CommRing T] [CommRing T'] (S : Submonoid T) (π : T →+* T')
  {M : Type} [AddCommGroup M] [Module T M]

theorem smul_cancel_of_isUnit {Y : Type} [AddCommGroup Y] [Module T' Y] {c : T'} (h : IsUnit c) {y z : Y}
    (e : c • y = c • z) : y = z := by
  obtain ⟨u, rfl⟩ := h
  simpa [smul_smul] using congrArg (fun q => (↑u⁻¹ : T') • q) e

theorem isLoc {Y : Type} [AddCommGroup Y] [Module T' Y] [Module T Y] (hsm : ∀ (t : T) (y : Y), t • y = π t • y)
    (hu : ∀ t ∈ S, IsUnit (π t)) (g : M →ₗ[T] Y) (surj : ∀ y, ∃ t ∈ S, ∃ m, t • y = g m)
    (ker : ∀ m, g m = 0 → ∃ t ∈ S, t • m = 0) : IsLocalizedModule S g := by
  refine ⟨fun t => ?_, fun y => ?_, fun {a b} e => ?_⟩
  · obtain ⟨u, hu⟩ := hu t t.2
    refine (Module.End.isUnit_iff _).2 ⟨fun a b e => ?_, fun y => ?_⟩
    · have e' : π t • a = π t • b := by simpa [Algebra.algebraMap_eq_smul_one, hsm] using e
      exact smul_cancel_of_isUnit ⟨u, hu⟩ e'
    · refine ⟨(↑u⁻¹ : T') • y, ?_⟩
      simp [Algebra.algebraMap_eq_smul_one, hsm, ← hu, smul_smul]
  · obtain ⟨t, ht, m, e⟩ := surj y
    exact ⟨(m, ⟨t, ht⟩), e⟩
  · obtain ⟨t, ht, e'⟩ := ker (a - b) (by simp [e])
    exact ⟨⟨t, ht⟩, by simpa [smul_sub, sub_eq_zero] using e'⟩

theorem locCard {Y : Type} [AddCommGroup Y] [Module T' Y] (hu : ∀ t ∈ S, IsUnit (π t)) (g : M →ₛₗ[π] Y)
    (surj : ∀ y, ∃ t ∈ S, ∃ m, π t • y = g m) (ker : ∀ m, g m = 0 → ∃ t ∈ S, t • m = 0) :
    Nonempty (LocalizedModule S M ≃ Y) := by
  let _ : Module T Y := Module.compHom Y π
  let g' : M →ₗ[T] Y := { toFun := g, map_add' := g.map_add, map_smul' := fun t m => g.map_smulₛₗ t m }
  have := isLoc S π (fun _ _ => rfl) hu g' surj ker
  exact ⟨(IsLocalizedModule.iso S g').toEquiv⟩

theorem locEqv {M₂ Y₁ Y₂ : Type} [AddCommGroup M₂] [Module T M₂] [AddCommGroup Y₁] [Module T' Y₁]
    [AddCommGroup Y₂] [Module T' Y₂] (hu : ∀ t ∈ S, IsUnit (π t))
    (den : ∀ c : T', ∃ t ∈ S, ∃ a, π t * c = π a) (g₁ : M →ₛₗ[π] Y₁) (g₂ : M₂ →ₛₗ[π] Y₂)
    (s₁ : ∀ y, ∃ t ∈ S, ∃ m, π t • y = g₁ m) (k₁ : ∀ m, g₁ m = 0 → ∃ t ∈ S, t • m = 0)
    (s₂ : ∀ y, ∃ t ∈ S, ∃ m, π t • y = g₂ m) (k₂ : ∀ m, g₂ m = 0 → ∃ t ∈ S, t • m = 0)
    (u : M ≃ₗ[T] M₂) : ∃ e : Y₁ ≃ₗ[T'] Y₂, ∀ m, e (g₁ m) = g₂ (u m) := by
  let _ : Module T Y₁ := Module.compHom Y₁ π
  let _ : Module T Y₂ := Module.compHom Y₂ π
  let a₁ : M →ₗ[T] Y₁ := { toFun := g₁, map_add' := g₁.map_add, map_smul' := fun t m => g₁.map_smulₛₗ t m }
  let a₂ : M₂ →ₗ[T] Y₂ := { toFun := g₂, map_add' := g₂.map_add, map_smul' := fun t m => g₂.map_smulₛₗ t m }
  have := isLoc S π (fun _ _ => rfl) hu a₁ s₁ k₁
  have := isLoc S π (fun _ _ => rfl) hu a₂ s₂ k₂
  let a₃ : M →ₗ[T] Y₂ := a₂ ∘ₗ u.toLinearMap
  have : IsLocalizedModule S a₃ := IsLocalizedModule.of_linearEquiv_right S a₂ u
  let e₀ := IsLocalizedModule.linearEquiv S a₁ a₃
  have hl : ∀ (t : T) (y : Y₁), e₀ (π t • y) = π t • e₀ y := fun t y => e₀.map_smul t y
  refine ⟨{ e₀ with
    map_smul' := fun c y => ?_ }, fun m => IsLocalizedModule.linearEquiv_apply S a₁ a₃ m⟩
  obtain ⟨t, ht, a, e⟩ := den c
  show e₀ (c • y) = c • e₀ y
  refine smul_cancel_of_isUnit (hu t ht) ?_
  rw [← hl, smul_smul, e, hl, smul_smul, e]
end loc
end DerivedPatching.MinimalModelAnnihilator
end
section

namespace DerivedPatching.MinimalModelAnnihilator
variable {T T' : Type} [CommRing T] [CommRing T'] {S : Submonoid T} {π : T →+* T'} {I J : Ideal T}

structure IsLocalisedQuotientComplex (S : Submonoid T) (π : T →+* T') (I : Ideal T) (C : Cx T) (D : Cx T')
    (φ : ∀ j, C.X j →ₛₗ[π] D.X j) : Prop where
  unit : ∀ t ∈ S, IsUnit (π t)
  den : ∀ c : T', ∃ t ∈ S, ∃ a, π t * c = π a
  mapIdealEqZero₂ : ∀ r ∈ I, π r = 0
  comm : ∀ j v, φ (j + 1) (C.d j v) = D.d j (φ j v)
  surj : ∀ j w, ∃ t ∈ S, ∃ v, π t • w = φ j v
  ker : ∀ j v, φ j v = 0 → ∃ t ∈ S, t • v ∈ (I • ⊤ : Submodule T (C.X j))

variable {C : Cx T} {D : Cx T'} {φ : ∀ j, C.X j →ₛₗ[π] D.X j}

theorem unit_mem {Y : Type} [AddCommGroup Y] [Module T' Y] (N : Submodule T' Y) {c : T'} (hc : IsUnit c)
    {w : Y} (h : c • w ∈ N) : w ∈ N := by
  obtain ⟨u, rfl⟩ := hc
  simpa [smul_smul] using N.smul_mem (↑u⁻¹ : T') h

def SaturatedImage₂ (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) (N : Submodule T (C.X j)) : Submodule T' (D.X j) where
  carrier := {w | ∃ t ∈ S, ∃ v ∈ N, π t • w = φ j v}
  zero_mem' := ⟨1, S.one_mem, 0, N.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨t, ht, v, hv, e⟩ ⟨t', ht', v', hv', e'⟩
    refine ⟨t * t', S.mul_mem ht ht', t' • v + t • v', add_mem (N.smul_mem _ hv) (N.smul_mem _ hv'), ?_⟩
    simp only [map_add, map_smulₛₗ, ← e, ← e', smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro c w ⟨t, ht, v, hv, e⟩
    obtain ⟨t', ht', a, e'⟩ := h.den c
    refine ⟨t' * t, S.mul_mem ht' ht, a • v, N.smul_mem _ hv, ?_⟩
    rw [map_smulₛₗ, ← e, smul_smul, smul_smul, ← e', map_mul]
    congr 1
    ring

theorem map_mem_map_ideal_smul_top (j : ℕ) {v : C.X j} (hv : v ∈ (J • ⊤ : Submodule T (C.X j))) :
    φ j v ∈ ((J.map π) • ⊤ : Submodule T' (D.X j)) := by
  induction hv using Submodule.smul_induction_on' with
  | smul a ha x _ =>
    rw [map_smulₛₗ]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem π ha) trivial
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

theorem map_mem_boundaries₂ (h : IsLocalisedQuotientComplex S π I C D φ) : ∀ j {v : C.X j}, v ∈ C.B j → φ j v ∈ D.B j
  | 0, v, hv => by
    have : v = 0 := hv
    subst this
    simp [Cx.B]
  | j + 1, _, ⟨u, rfl⟩ => ⟨φ j u, (h.comm j u).symm⟩

theorem map_mem_boundaries_sup_smul_top (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) {v : C.X j} (hv : v ∈ C.B j ⊔ J • ⊤) :
    φ j v ∈ D.B j ⊔ (J.map π) • ⊤ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (map_mem_boundaries₂ h j ha)) (Submodule.mem_sup_right (map_mem_map_ideal_smul_top j hb))

theorem map_ideal_smul_top_le_saturatedImage (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) (N : Submodule T (C.X j)) (hN : J • ⊤ ≤ N) :
    ((J.map π) • ⊤ : Submodule T' (D.X j)) ≤ SaturatedImage₂ h j N := by
  refine Submodule.smul_le.2 fun r hr w _ => ?_
  induction hr using Submodule.span_induction generalizing w with
  | mem r hr =>
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨t, ht, v, e⟩ := h.surj j w
    refine ⟨t, ht, a • v, hN (Submodule.smul_mem_smul ha trivial), ?_⟩
    rw [map_smulₛₗ, ← e, smul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem (hx w trivial) (hy w trivial)
  | smul a x _ hx => rw [smul_eq_mul, mul_comm, mul_smul]; exact hx _ trivial

theorem boundaries_le_saturatedImage (h : IsLocalisedQuotientComplex S π I C D φ) : ∀ j (N : Submodule T (C.X j)), C.B j ≤ N → D.B j ≤ SaturatedImage₂ h j N
  | 0, _, _ => bot_le
  | j + 1, N, hN => by
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, ht, v, e⟩ := h.surj j w
    refine ⟨t, ht, C.d j v, hN ⟨v, rfl⟩, ?_⟩
    rw [h.comm, ← e, map_smul]

theorem exists_smul_mem_of_mem_saturatedImage (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) {N : Submodule T (C.X j)} (hN : I • ⊤ ≤ N) {v : C.X j}
    (hv : φ j v ∈ SaturatedImage₂ h j N) : ∃ t ∈ S, t • v ∈ N := by
  obtain ⟨t, ht, v₁, h₁, e⟩ := hv
  obtain ⟨t', ht', e'⟩ := h.ker j (t • v - v₁) (by simp [e])
  refine ⟨t' * t, S.mul_mem ht' ht, ?_⟩
  have : (t' * t) • v = t' • (t • v - v₁) + t' • v₁ := by simp [smul_sub, smul_smul]
  rw [this]
  exact add_mem (hN e') (N.smul_mem _ h₁)

theorem smul_le_J (j : ℕ) (hJ : I ≤ J) : (I • ⊤ : Submodule T (C.X j)) ≤ J • ⊤ :=
  Submodule.smul_mono_left hJ

theorem of_N (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) (hJ : I ≤ J) {v : C.X j}
    (hv : φ j v ∈ D.B j ⊔ (J.map π) • ⊤) : ∃ t ∈ S, t • v ∈ C.B j ⊔ J • ⊤ :=
  exists_smul_mem_of_mem_saturatedImage h j ((smul_le_J j hJ).trans le_sup_right)
    (sup_le (boundaries_le_saturatedImage h j _ le_sup_left) (map_ideal_smul_top_le_saturatedImage h j _ le_sup_right) hv)

theorem of_J (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) (hJ : I ≤ J) {v : C.X j}
    (hv : φ j v ∈ ((J.map π) • ⊤ : Submodule T' (D.X j))) : ∃ t ∈ S, t • v ∈ (J • ⊤ : Submodule T (C.X j)) :=
  exists_smul_mem_of_mem_saturatedImage h j (smul_le_J j hJ) (map_ideal_smul_top_le_saturatedImage h j _ le_rfl hv)

theorem map_mem_cycles_mod_ideal (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) {v : C.X j} (hv : v ∈ C.Z J j) : φ j v ∈ D.Z (J.map π) j := by
  show D.d j (φ j v) ∈ ((J.map π) • ⊤ : Submodule T' (D.X (j + 1)))
  rw [← h.comm]
  exact map_mem_map_ideal_smul_top _ hv

theorem lift_Z (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) (hJ : I ≤ J) {w : D.X j} (hw : w ∈ D.Z (J.map π) j) :
    ∃ t ∈ S, ∃ v ∈ C.Z J j, π t • w = φ j v := by
  obtain ⟨t, ht, v, e⟩ := h.surj j w
  have h1 : φ (j + 1) (C.d j v) ∈ ((J.map π) • ⊤ : Submodule T' (D.X (j + 1))) := by
    rw [h.comm, ← e, map_smul]
    exact Submodule.smul_mem _ _ hw
  obtain ⟨t', ht', e'⟩ := of_J h (j + 1) hJ h1
  refine ⟨t' * t, S.mul_mem ht' ht, t' • v, ?_, ?_⟩
  · show C.d j (t' • v) ∈ (J • ⊤ : Submodule T (C.X (j + 1)))
    rwa [map_smul]
  · rw [map_smulₛₗ, ← e, map_mul, mul_smul]

theorem ann_iff {𝔪 : Ideal T} [𝔪.IsPrime] (h : IsLocalisedQuotientComplex 𝔪.primeCompl π I C D φ) (j : ℕ) (hJ : I ≤ J) (f : T) :
    f ∈ C.Ann 𝔪 J j ↔ π f ∈ D.QuotientCohomologyAnnihilator (J.map π) j := by
  constructor
  · intro hf w hw
    obtain ⟨t, ht, v, hv, e⟩ := lift_Z h j hJ hw
    obtain ⟨s₁, hs₁, h₁⟩ := hf v hv
    refine unit_mem _ ((h.unit _ hs₁).mul (h.unit _ ht)) ?_
    have := map_mem_boundaries_sup_smul_top h j h₁
    rw [map_smulₛₗ, ← e, smul_smul] at this
    rw [smul_smul]
    convert this using 2
    simp only [map_mul]
    ring
  · intro hf v hv
    have := hf _ (map_mem_cycles_mod_ideal h j hv)
    rw [show π f • φ j v = φ j (f • v) by simp [map_smulₛₗ]] at this
    obtain ⟨t, ht, e⟩ := of_N h j hJ this
    exact ⟨t, ht, by rwa [mul_smul]⟩
end DerivedPatching.MinimalModelAnnihilator
end
section

open Module

namespace DerivedPatching.MinimalModelAnnihilator
variable {T T' : Type} [CommRing T] [CommRing T'] {S : Submonoid T} {π : T →+* T'} {I J : Ideal T}
variable {C : Cx T} {D : Cx T'} {φ : ∀ j, C.X j →ₛₗ[π] D.X j}

def gq (φ : ∀ j, C.X j →ₛₗ[π] D.X j) (J : Ideal T) (j : ℕ) :
    (C.X j ⧸ (J • ⊤ : Submodule T (C.X j))) →ₛₗ[π] (D.X j ⧸ ((J.map π) • ⊤ : Submodule T' (D.X j))) :=
  Submodule.mapQ _ _ (φ j) fun _ hv => map_mem_map_ideal_smul_top j hv

theorem quotient_map_surjective_up_to_localisation (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) (y : D.X j ⧸ ((J.map π) • ⊤ : Submodule T' (D.X j))) :
    ∃ t ∈ S, ∃ m, π t • y = gq φ J j m := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨t, ht, v, e⟩ := h.surj j w
  exact ⟨t, ht, Submodule.Quotient.mk v, by rw [← Submodule.Quotient.mk_smul, e]; rfl⟩

theorem exists_smul_eq_zero_of_gq_eq_zero (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) (hJ : I ≤ J) (m : C.X j ⧸ (J • ⊤ : Submodule T (C.X j)))
    (hm : gq φ J j m = 0) : ∃ t ∈ S, t • m = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨t, ht, e⟩ := of_J h j hJ ((Submodule.Quotient.mk_eq_zero _).1 hm)
  exact ⟨t, ht, by rw [← Submodule.Quotient.mk_smul]; exact (Submodule.Quotient.mk_eq_zero _).2 e⟩

theorem d_J {j : ℕ} {x : D.X j} {K : Ideal T'} (hx : x ∈ (K • ⊤ : Submodule T' (D.X j))) :
    D.d j x ∈ (K • ⊤ : Submodule T' (D.X (j + 1))) := by
  induction hx using Submodule.smul_induction_on' with
  | smul a ha x _ =>
    rw [map_smul]
    exact Submodule.smul_mem_smul ha trivial
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

theorem eqv {C₂ : Cx T} {D₂ : Cx T'} {φ₂ : ∀ j, C₂.X j →ₛₗ[π] D₂.X j} (h : IsLocalisedQuotientComplex S π I C D φ)
    (h₂ : IsLocalisedQuotientComplex S π I C₂ D₂ φ₂) (hJ : I ≤ J) (hE : C.Eqv C₂ J) : D.Eqv D₂ (J.map π) := by
  obtain ⟨u, hu⟩ := hE
  have ex := fun j => locEqv S π h.unit h.den (gq φ J j) (gq φ₂ J j) (quotient_map_surjective_up_to_localisation h j)
    (exists_smul_eq_zero_of_gq_eq_zero h j hJ) (quotient_map_surjective_up_to_localisation h₂ j) (exists_smul_eq_zero_of_gq_eq_zero h₂ j hJ) (u j)
  choose e he using ex
  refine ⟨e, fun j w w' hw => ?_⟩
  obtain ⟨t, ht, v, hv⟩ := h.surj j w
  obtain ⟨v', hv'⟩ := Submodule.Quotient.mk_surjective _ (u j (Submodule.Quotient.mk v))
  have h1 : (Submodule.Quotient.mk (φ₂ j v') : D₂.X j ⧸ ((J.map π) • ⊤ : Submodule T' (D₂.X j))) =
      Submodule.Quotient.mk (π t • w') := by
    rw [Submodule.Quotient.mk_smul, ← hw, ← map_smul, ← Submodule.Quotient.mk_smul, hv]
    exact ((he j _).trans (by rw [← hv'])).symm
  have h2 := d_J ((Submodule.Quotient.eq _).1 h1)
  rw [map_sub] at h2
  refine smul_cancel_of_isUnit (h.unit t ht) ?_
  have h3 : (e (j + 1)) (Submodule.Quotient.mk (φ (j + 1) (C.d j v))) =
      Submodule.Quotient.mk (φ₂ (j + 1) (C₂.d j v')) :=
    (he (j + 1) (Submodule.Quotient.mk (C.d j v))).trans (by rw [hu j v v' hv'.symm]; rfl)
  have h7 : π t • (Submodule.Quotient.mk (D₂.d j w') :
      D₂.X (j + 1) ⧸ ((J.map π) • ⊤ : Submodule T' (D₂.X (j + 1)))) =
      Submodule.Quotient.mk (D₂.d j (φ₂ j v')) := by
    rw [← Submodule.Quotient.mk_smul, ← map_smul]
    exact ((Submodule.Quotient.eq _).2 h2).symm
  rw [← map_smul, ← Submodule.Quotient.mk_smul, ← map_smul, hv, ← h.comm, h3, h₂.comm, h7]

def gH (h : IsLocalisedQuotientComplex S π I C D φ) (J : Ideal T) (j : ℕ) : C.H J j →ₛₗ[π] D.H (J.map π) j :=
  Submodule.mapQ _ _ (((φ j).domRestrict (C.Z J j)).codRestrict (D.Z (J.map π) j)
    fun v => map_mem_cycles_mod_ideal h j v.2) fun _ hv => map_mem_boundaries_sup_smul_top h j hv

theorem H_card {𝔪 : Ideal T} [𝔪.IsPrime] (h : IsLocalisedQuotientComplex 𝔪.primeCompl π I C D φ) (j : ℕ) (hJ : I ≤ J) :
    Nonempty (C.LocalizedQuotientCohomology 𝔪 J j ≃ D.H (J.map π) j) := by
  refine locCard _ π h.unit (gH h J j) (fun y => ?_) fun m hm => ?_
  · obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨t, ht, v, hv, e⟩ := lift_Z h j hJ hw
    refine ⟨t, ht, Submodule.Quotient.mk ⟨v, hv⟩, ?_⟩
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext e)
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hm' : (⟨φ j v, map_mem_cycles_mod_ideal h j hv⟩ : D.Z (J.map π) j) ∈
        (D.B j ⊔ (J.map π) • ⊤).submoduleOf (D.Z (J.map π) j) := (Submodule.Quotient.mk_eq_zero _).1 hm
    obtain ⟨t, ht, e⟩ := of_N h j hJ hm'
    exact ⟨t, ht, by
      rw [← Submodule.Quotient.mk_smul]; exact (Submodule.Quotient.mk_eq_zero _).2 e⟩

theorem exists_common_denominator₂ (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) {l : ℕ} (w : Fin l → D.X j) :
    ∃ t ∈ S, ∃ v : Fin l → C.X j, ∀ i, π t • w i = φ j (v i) := by
  choose t ht v e using fun i => h.surj j (w i)
  refine ⟨∏ i, t i, prod_mem fun i _ => ht i, fun i => (∏ k ∈ Finset.univ.erase i, t k) • v i, fun i => ?_⟩
  rw [map_smulₛₗ, ← e, smul_smul, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem phi_I (h : IsLocalisedQuotientComplex S π I C D φ) (j : ℕ) {v : C.X j} (hv : v ∈ (I • ⊤ : Submodule T (C.X j))) :
    φ j v = 0 := by
  have h0 : I.map π = ⊥ := (Ideal.map_eq_bot_iff_le_ker π).2 fun r hr => h.mapIdealEqZero₂ r hr
  have := map_mem_map_ideal_smul_top (φ := φ) j hv
  rw [h0, Submodule.bot_smul] at this
  exact this

section free
variable {A X ι : Type} [CommRing A] [AddCommGroup X] [Module T X] {s : A →+* T} {𝔫 : Ideal A}

theorem memI (h𝔫 : 𝔫.FG) (u : X ≃+ (ι → A)) (hu : ∀ a v, u (s a • v) = a • u v) {v : X}
    (hv : ∀ c, u v c ∈ 𝔫) : v ∈ ((𝔫.map s) • ⊤ : Submodule T X) := by
  classical
  obtain ⟨F, hF⟩ := h𝔫
  have ex : ∀ c, ∃ b : A → A, Function.support b ⊆ ↑F ∧ ∑ g ∈ F, b g • g = u v c := fun c =>
    Submodule.mem_span_finset.1 (show u v c ∈ Ideal.span (↑F : Set A) from hF.symm ▸ hv c)
  choose b _ hb using ex
  have e : v = ∑ g ∈ F, s g • u.symm (fun c => b c g) := u.injective (by
    ext c
    simp [map_sum, hu, ← hb c, mul_comm])
  rw [e]
  exact sum_mem fun g hg => Submodule.smul_mem_smul
    (Ideal.mem_map_of_mem s (hF ▸ Ideal.subset_span hg : g ∈ 𝔫)) trivial

theorem coord_mem_of_mem_map_smul_top (u : X ≃+ (ι → A)) (hu : ∀ a v, u (s a • v) = a • u v) {v : X}
    (hv : v ∈ ((𝔫.map s) • ⊤ : Submodule T X)) (c : ι) : u v c ∈ 𝔫 := by
  induction hv using Submodule.smul_induction_on' with
  | smul r hr x _ =>
    induction hr using Submodule.span_induction generalizing x with
    | mem r hr =>
      obtain ⟨a, ha, rfl⟩ := hr
      rw [hu]
      exact Ideal.mul_mem_right _ _ ha
    | zero => simp
    | add p q _ _ hp hq => rw [add_smul, map_add]; exact add_mem (hp x trivial) (hq x trivial)
    | smul a p _ hp => rw [smul_eq_mul, mul_comm, mul_smul]; exact hp _ trivial
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

variable [Finite (A ⧸ 𝔫)] {s' : A ⧸ 𝔫 →+* T'}

theorem flat_rel (h : IsLocalisedQuotientComplex S π (𝔫.map s) C D φ) (h𝔫 : 𝔫.FG) (hs : ∀ a, s' (Ideal.Quotient.mk 𝔫 a) = π (s a))
    (j : ℕ) {ι : Type} (u : C.X j ≃+ (ι → A)) (hu : ∀ a v, u (s a • v) = a • u v) {l : ℕ}
    (f : Fin l → A ⧸ 𝔫) (w : Fin l → D.X j) (e : ∑ i, s' (f i) • w i = 0) :
    ∃ (k : ℕ) (a : Fin l → Fin k → A ⧸ 𝔫) (y : Fin k → D.X j),
      (∀ i, w i = ∑ m, s' (a i m) • y m) ∧ ∀ m, ∑ i, f i * a i m = 0 := by
  obtain ⟨t, ht, v, hv⟩ := exists_common_denominator₂ h j w
  choose f₀ hf₀ using fun i => Ideal.Quotient.mk_surjective (f i)
  have hz : φ j (∑ i, s (f₀ i) • v i) = 0 := by
    have : π t • ∑ i, s' (f i) • w i = φ j (∑ i, s (f₀ i) • v i) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, ← hv, ← hs, hf₀, smul_comm]
    rw [← this, e, smul_zero]
  obtain ⟨t', ht', e'⟩ := h.ker j _ hz
  let x : Fin l → ι → A ⧸ 𝔫 := fun i c => Ideal.Quotient.mk 𝔫 (u (t' • v i) c)
  have hx : ∑ i, f i • x i = 0 := by
    ext c
    have := coord_mem_of_mem_map_smul_top u hu e' c
    rw [Finset.smul_sum, map_sum, Finset.sum_apply] at this
    have h2 := Ideal.Quotient.eq_zero_iff_mem.2 this
    rw [map_sum] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, x]
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, hu, Pi.smul_apply, smul_eq_mul, map_mul, hf₀]
  obtain ⟨k, a, y, h1, h2⟩ := pi_triv hx
  choose a₀ ha₀ using fun i m => Ideal.Quotient.mk_surjective (a i m)
  choose y₀ hy₀ using fun m c => Ideal.Quotient.mk_surjective (y m c)
  have h3 : ∀ i, φ j (t' • v i) = ∑ m, s' (a i m) • φ j (u.symm (y₀ m)) := by
    intro i
    have h4 : t' • v i - ∑ m, s (a₀ i m) • u.symm (y₀ m) ∈ ((𝔫.map s) • ⊤ : Submodule T (C.X j)) := by
      refine memI h𝔫 u hu fun c => Ideal.Quotient.eq_zero_iff_mem.1 ?_
      have := congr_fun (h1 i) c
      simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp [map_sum, hu, this, ha₀, hy₀]
    have := phi_I h j h4
    rw [map_sub, map_sum, sub_eq_zero] at this
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smulₛₗ, ← hs, ha₀]
  obtain ⟨c, hc⟩ := h.unit _ (S.mul_mem ht ht')
  refine ⟨k, a, fun m => (↑c⁻¹ : T') • φ j (u.symm (y₀ m)), fun i => ?_, h2⟩
  have h5 : (c : T') • w i = ∑ m, s' (a i m) • φ j (u.symm (y₀ m)) := by
    rw [← h3, hc, map_mul, mul_comm, mul_smul, hv, map_smulₛₗ]
  have h6 : w i = (↑c⁻¹ : T') • (c : T') • w i := by simp [smul_smul]
  rw [h6, h5, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

theorem fr_D (h : IsLocalisedQuotientComplex S π (𝔫.map s) C D φ) (h𝔫 : 𝔫.FG) (hs : ∀ a, s' (Ideal.Quotient.mk 𝔫 a) = π (s a))
    [IsLocalRing (A ⧸ 𝔫)] {r : ℕ} (hr : IsLocalRing.maximalIdeal (A ⧸ 𝔫) ^ r = ⊥) (hP : C.HasProductTerms s) : D.Fr s' := by
  intro j
  obtain ⟨ι, u, hu⟩ := hP j
  let _ : Module (A ⧸ 𝔫) (D.X j) := Module.compHom _ s'
  have : Flat (A ⧸ 𝔫) (D.X j) := Flat.iff_forall_isTrivialRelation.2 fun {l f x} e =>
    flat_rel h h𝔫 hs j u hu f x e
  have : Free (A ⧸ 𝔫) (D.X j) := free_of_nil hr
  exact ⟨_, (Free.chooseBasis (A ⧸ 𝔫) (D.X j)).repr.toAddEquiv, fun a v =>
    (Free.chooseBasis (A ⧸ 𝔫) (D.X j)).repr.map_smul a v⟩
end free
end DerivedPatching.MinimalModelAnnihilator
end
section

namespace DerivedPatching.MinimalModelAnnihilator
variable {T : Type} [CommRing T] (𝔪 I : Ideal T) [𝔪.IsPrime]

abbrev Rl : Type := Localization.AtPrime 𝔪
abbrev LocalizedIdeal : Ideal (Rl 𝔪) := I.map (algebraMap T (Rl 𝔪))
abbrev Tq : Type := Rl 𝔪 ⧸ LocalizedIdeal 𝔪 I
noncomputable abbrev pq : T →+* Tq 𝔪 I := (Ideal.Quotient.mk (LocalizedIdeal 𝔪 I)).comp (algebraMap T (Rl 𝔪))
abbrev Tm (X : Type) [AddCommGroup X] [Module T X] : Type :=
  LocalizedModule 𝔪.primeCompl X ⧸ (LocalizedIdeal 𝔪 I • ⊤ : Submodule (Rl 𝔪) (LocalizedModule 𝔪.primeCompl X))

variable {X Y : Type} [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]

noncomputable def ph : X →ₛₗ[pq 𝔪 I] Tm 𝔪 I X where
  toFun v := Submodule.Quotient.mk (LocalizedModule.mk v 1)
  map_add' a b := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    simp
  map_smul' t v := by
    show _ = Ideal.Quotient.mk (LocalizedIdeal 𝔪 I) (algebraMap T (Rl 𝔪) t) • _
    rw [Module.Quotient.mk_smul_mk]
    congr 1
    rw [algebraMap_smul, LocalizedModule.smul'_mk]

noncomputable def dq (f : X →ₗ[T] Y) : Tm 𝔪 I X →ₗ[Tq 𝔪 I] Tm 𝔪 I Y where
  toFun := Submodule.mapQ _ _ (LocalizedModule.map 𝔪.primeCompl f) (Submodule.smul_top_le_comap_smul_top _ _)
  map_add' := map_add _
  map_smul' c x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Module.Quotient.mk_smul_mk, RingHom.id_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      map_smul, Module.Quotient.mk_smul_mk]

theorem localized_quotient_map_mk (f : X →ₗ[T] Y) (v : X) (t : 𝔪.primeCompl) :
    dq 𝔪 I f (Submodule.Quotient.mk (LocalizedModule.mk v t)) =
      Submodule.Quotient.mk (LocalizedModule.mk (f v) t) := by
  show Submodule.Quotient.mk (LocalizedModule.map 𝔪.primeCompl f (LocalizedModule.mk v t)) = _
  rw [LocalizedModule.map_mk]

noncomputable def cx (C : Cx T) : Cx (Tq 𝔪 I) where
  X j := Tm 𝔪 I (C.X j)
  d j := dq 𝔪 I (C.d j)
  sq j w := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    induction y using LocalizedModule.induction_on with
    | h v t =>
      rw [localized_quotient_map_mk, localized_quotient_map_mk, C.sq, LocalizedModule.zero_mk]
      rfl

theorem exists_smul_mem_of_localized_class_eq_zero (v : X) (h : ph 𝔪 I v = 0) : ∃ t ∈ 𝔪.primeCompl, t • v ∈ (I • ⊤ : Submodule T X) := by
  have e : (LocalizedIdeal 𝔪 I • ⊤ : Submodule (Rl 𝔪) (LocalizedModule 𝔪.primeCompl X)) =
      (I • ⊤ : Submodule T X).localized' (Rl 𝔪) 𝔪.primeCompl (LocalizedModule.mkLinearMap 𝔪.primeCompl X) := by
    rw [Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top]
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h
  rw [e] at h1
  obtain ⟨m, hm, t, e'⟩ := h1
  rw [IsLocalizedModule.mk'_eq_iff] at e'
  have e2 : LocalizedModule.mkLinearMap 𝔪.primeCompl X m =
      LocalizedModule.mkLinearMap 𝔪.primeCompl X (t • v) := by
    rw [e', Submonoid.smul_def, LocalizedModule.smul'_mk]
    rfl
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists 𝔪.primeCompl _).1 e2
  refine ⟨c * t, mul_mem c.2 t.2, ?_⟩
  have : ((c : T) * t) • v = c • m := by rw [hc, Submonoid.smul_def, Submonoid.smul_def, mul_smul]
  rw [this]
  exact Submodule.smul_of_tower_mem _ _ hm

theorem pq_smul_mk_localizedModule_mk (v : X) (t : 𝔪.primeCompl) : pq 𝔪 I t •
    (Submodule.Quotient.mk (LocalizedModule.mk v t) : Tm 𝔪 I X) = ph 𝔪 I v := by
  show Ideal.Quotient.mk (LocalizedIdeal 𝔪 I) (algebraMap T (Rl 𝔪) t) • _ = _
  rw [Module.Quotient.mk_smul_mk, algebraMap_smul, LocalizedModule.smul'_mk]
  show Submodule.Quotient.mk (LocalizedModule.mk ((t : T) • v) t) = _
  rw [← Submonoid.smul_def, LocalizedModule.mk_cancel]
  rfl

theorem isLocalisedQuotientComplex_primeCompl (C : Cx T) : IsLocalisedQuotientComplex 𝔪.primeCompl (pq 𝔪 I) I C (cx 𝔪 I C) (fun _ => ph 𝔪 I) where
  unit t ht := (IsLocalization.map_units (Rl 𝔪) (⟨t, ht⟩ : 𝔪.primeCompl)).map (Ideal.Quotient.mk _)
  den c := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨⟨a, t⟩, e⟩ := IsLocalization.surj 𝔪.primeCompl r
    refine ⟨t, t.2, a, ?_⟩
    simp only [RingHom.comp_apply, ← map_mul, ← e, mul_comm]
  mapIdealEqZero₂ r hr := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)
  comm j v := (localized_quotient_map_mk 𝔪 I (C.d j) v 1).symm
  surj j w := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    induction y using LocalizedModule.induction_on with
    | h v t =>
      exact ⟨t, t.2, v, pq_smul_mk_localizedModule_mk 𝔪 I v t⟩
  ker _ v h := exists_smul_mem_of_localized_class_eq_zero 𝔪 I v h
end DerivedPatching.MinimalModelAnnihilator
end
section

open scoped Matrix
open DerivedPatching DerivedPatching.MinimalModelAnnihilator

namespace DerivedPatching.MinimalModelAnnihilator
variable {A T T' : Type} [CommRing A] [CommRing T] [CommRing T'] {n : ℕ} {dg : Fin n → ℕ}

theorem local_of_nil {R : Type} [CommRing R] {M : Ideal R} [hM : M.IsMaximal] {r : ℕ} (hr : M ^ r = ⊥) :
    IsLocalRing R := by
  refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun K hK => ?_⟩
  exact (hM.eq_of_le hK.ne_top (hK.isPrime.le_of_pow_le (by rw [hr]; exact bot_le))).symm

theorem act_pull {𝔫 : Ideal A} {s : A →+* T} {s' : A ⧸ 𝔫 →+* T'} {π : T →+* T'}
    (hs : ∀ a, s' (Ideal.Quotient.mk 𝔫 a) = π (s a)) {d : SquareMatrix₉ n (A ⧸ 𝔫)} {τ : T' → SquareMatrix₉ n (A ⧸ 𝔫)}
    (h : Act s' (RingHom.id _) dg d τ) : Act s (Ideal.Quotient.mk 𝔫) dg d (fun f => τ (π f)) :=
  ⟨h.dif, fun _ => h.chn _, fun f g => by simpa using h.add (π f) (π g),
    fun f g => by simpa using h.mul (π f) (π g), fun b => by simpa [hs] using h.sc (Ideal.Quotient.mk 𝔫 b)⟩

theorem jac {𝔪 I : Ideal T} [𝔪.IsPrime] {f : T} (hf : f ∈ 𝔪) :
    pq 𝔪 I f ∈ Ideal.jacobson (⊥ : Ideal (Tq 𝔪 I)) := by
  refine Ideal.mem_jacobson_bot.2 fun y => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h1 : algebraMap T (Rl 𝔪) f ∈ Ideal.jacobson (⊥ : Ideal (Rl 𝔪)) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Rl 𝔪) 𝔪 f).2 hf
  have := (Ideal.mem_jacobson_bot.1 h1 y).map (Ideal.Quotient.mk (LocalizedIdeal 𝔪 I))
  simpa using this

theorem pow_all {T' : Type} [CommRing T'] (D : Cx T') (K : Ideal T') (g : T') (hg : g ∈ Ideal.jacobson (⊥ : Ideal T'))
    (hf : ∀ j, Finite (D.H K j)) : ∃ r, ∀ i : Fin n, g ^ r ∈ D.QuotientCohomologyAnnihilator K (dg i) := by
  choose r hr using fun j => (have := hf j; pow_kill (H := D.H K j) hg)
  refine ⟨∑ i, r (dg i), fun i v hv => ?_⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := fun i => r (dg i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have h0 := hr (dg i) (Submodule.Quotient.mk ⟨v, hv⟩)
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 ((Submodule.Quotient.mk_smul _ _ _).symm.trans h0)
  have h2 : g ^ r (dg i) • v ∈ D.B (dg i) ⊔ K • ⊤ := h1
  rw [hc, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ h2
end DerivedPatching.MinimalModelAnnihilator

theorem DerivedPatching.C.minimal_models_exist (hB : DerivedPatching.C.MinimalComplexGaussianElimination) : DerivedPatching.C.Min := by
  intro A T _ _ s 𝔫 𝔩 𝔪A 𝔪 _ C n dg hN hmax hfin h𝔫𝔩 h𝔩𝔪 ⟨r, hr⟩ hmap hPF hE hH
  have h𝔫𝔪 : 𝔫 ≤ 𝔪A := h𝔫𝔩.trans h𝔩𝔪
  let I := 𝔫.map s
  let π := pq 𝔪 I
  have hM := fun k => isLocalisedQuotientComplex_primeCompl 𝔪 I (C k)
  let s' : A ⧸ 𝔫 →+* Tq 𝔪 I := Ideal.Quotient.lift 𝔫 (π.comp s) fun a ha =>
    (hM true).mapIdealEqZero₂ _ (Ideal.mem_map_of_mem s ha)
  have hs : ∀ a, s' (Ideal.Quotient.mk 𝔫 a) = π (s a) := fun a => rfl
  have hmp : ∀ 𝔟 : Ideal A, (𝔟.map (Ideal.Quotient.mk 𝔫)).map s' = (𝔟.map s).map π := fun 𝔟 => by
    rw [Ideal.map_map, Ideal.map_map]
    rfl
  let m' := 𝔪A.map (Ideal.Quotient.mk 𝔫)
  have hmax' : m'.IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hmax).resolve_left
      fun e => hmax.ne_top ?_
    have : (Ideal.Quotient.mk 𝔫 1) ∈ m' := by simp [m', e]
    exact (Ideal.eq_top_iff_one _).2 ((Ideal.mem_quotient_iff_mem h𝔫𝔪).1 this)
  have hr' : m' ^ r = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hr
  have _ : IsLocalRing (A ⧸ 𝔫) := local_of_nil hr'
  have hr'' : IsLocalRing.maximalIdeal (A ⧸ 𝔫) ^ r = ⊥ := by rwa [← IsLocalRing.eq_maximalIdeal hmax']
  have hIJ : ∀ 𝔟 : Ideal A, 𝔫 ≤ 𝔟 → I ≤ 𝔟.map s := fun 𝔟 h => Ideal.map_mono h
  have hcard : Nat.card ((A ⧸ 𝔫) ⧸ m') = Nat.card (A ⧸ 𝔪A) :=
    Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE h𝔫𝔪).toEquiv
  have hHt : ∀ j, Nonempty ((C true).LocalizedQuotientCohomology 𝔪 (𝔪A.map s) j ≃ (cx 𝔪 I (C true)).H (m'.map s') j) := fun j => by
    rw [hmp]
    exact H_card (hM true) j (hIJ _ h𝔫𝔪)
  obtain ⟨d, τ, hA, hC, hd, hAnn⟩ := hB (A ⧸ 𝔫) (Tq 𝔪 I) s' (𝔩.map (Ideal.Quotient.mk 𝔫)) m'
    (fun k => cx 𝔪 I (C k)) n dg hmax' hfin (Ideal.map_mono h𝔩𝔪) ⟨r, hr'⟩
    (fun k => fr_D (hM k) (hN.noetherian 𝔫) hs hr'' (hPF k))
    (by rw [hmp]; exact eqv (hM true) (hM false) (hIJ _ h𝔫𝔩) hE)
    (fun j => by
      obtain ⟨e⟩ := hHt j
      have := (hH j).1
      exact ⟨Finite.of_equiv _ e, by rw [← Nat.card_congr e, (hH j).2, hcard]⟩)
  refine ⟨d, fun k f => τ k (π f), fun k => act_pull hs (hA k), ⟨hC.1, fun f => hC.2 _⟩, ?_, ?_⟩
  · intro k f hf
    have hfin' : ∀ j, Finite ((cx 𝔪 I (C true)).H (m'.map s') j) := fun j => by
      obtain ⟨e⟩ := hHt j
      have := (hH j).1
      exact Finite.of_equiv _ e
    obtain ⟨q, hq⟩ := pow_all (dg := dg) _ _ _ (jac (I := I) hf) hfin'
    have ht : ∀ a b, τ true (π f ^ q) a b ∈ m' := entry_mem_ideal_of_zero_on_cohomology (hd true) fun i => by
      have := hq i
      rw [← hAnn true m' (dg i)] at this
      exact this
    have hk : ∀ a b, τ k (π f ^ q) a b ∈ m' := by
      cases k with
      | true => exact ht
      | false =>
        intro a b
        have := cong_entries (Ideal.map_mono h𝔩𝔪) (hd true) hC (π f ^ q) a b
        have e : τ false (π f ^ q) a b =
          τ true (π f ^ q) a b - (τ true (π f ^ q) - τ false (π f ^ q)) a b := by simp
        rw [e]
        exact sub_mem (ht a b) this
    have hQ : ∀ a b, (τ k (π f) ^ q) a b ∈ m' := fun a b => by
      have := entry_mem_of_isMatrixNullHomotopic (hd k) (GradedMatrixComplexes.act_pow (hA k) (π f) q) a b
      have e : (τ k (π f) ^ q) a b = τ k (π f ^ q) a b - (τ k (π f ^ q) - τ k (π f) ^ q) a b := by simp
      rw [e]
      exact sub_mem (hk a b) this
    have hr1 : m' ^ (r + 1) = ⊥ := by rw [pow_succ, hr']; simp
    exact ⟨q * (r + 1), by rw [pow_mul, zero_of_entries hr1 hQ]; exact GradedMatrixComplexes.isMatrixNullHomotopic_zero⟩
  · intro k 𝔟 h𝔟 j
    ext f
    have h1 := ann_iff (J := 𝔟.map s) (hM k) j (hIJ _ h𝔟) f
    rw [← hmp, ← hAnn k] at h1
    rw [show (f ∈ (C k).Ann 𝔪 (𝔟.map s) j) ↔ _ from h1]
    let E := DoubleQuot.quotQuotEquivQuotOfLE h𝔟
    have hE' : ∀ x : A ⧸ 𝔫, Ideal.Quotient.factor h𝔟 x = E (Ideal.Quotient.mk _ x) := fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    show KillsCohomology₃ dg _ _ j ↔ KillsCohomology₃ dg _ _ j
    rw [← killsCohomology_map_ringEquiv_iff E]
    have e : ∀ Y : SquareMatrix₉ n (A ⧸ 𝔫), Y.map (Ideal.Quotient.factor h𝔟) =
        (Y.map (Ideal.Quotient.mk (𝔟.map (Ideal.Quotient.mk 𝔫)))).map E := fun Y => by
      ext a b
      exact hE' _
    rw [e, e]

end
section

open CategoryTheory

noncomputable section
namespace DerivedPatching.PrimaryPartComplex
def complexOfCochainComplex {T : Type} [CommRing T] (K : CochainComplex (ModuleCat.{0} T) ℕ) : Cx T where
  X j := K.X j
  d j := (K.d j (j + 1)).hom
  sq j v := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]; rfl

variable {T T' : Type} [CommRing T] [CommRing T']

theorem mem_Z_bot (C : Cx T) (j : ℕ) (v : C.X j) : v ∈ C.Z ⊥ j ↔ C.d j v = 0 := by
  simp [Cx.Z, Submodule.bot_smul]

theorem mk_eq_zero_bot (C : Cx T) (j : ℕ) (z : C.Z ⊥ j) :
    (Submodule.Quotient.mk z : C.H ⊥ j) = 0 ↔ z.1 ∈ C.B j := by
  rw [Submodule.Quotient.mk_eq_zero]
  simp [Submodule.submoduleOf, Submodule.bot_smul]

def homAux (K : CochainComplex (ModuleCat.{0} T) ℕ) (i j : ℕ) (hi : (ComplexShape.up ℕ).prev j = i)
    (hB : (complexOfCochainComplex K).B j = LinearMap.range (K.d i j).hom) : K.homology j ≃ₗ[T] (complexOfCochainComplex K).H ⊥ j :=
  ((K.homologyIsoSc' i j (j + 1) hi (CochainComplex.next ℕ j)) ≪≫
    (K.sc' i j (j + 1)).moduleCatHomologyIso).toLinearEquiv.trans
  (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (LinearMap.ker (K.sc' i j (j + 1)).g.hom) ((complexOfCochainComplex K).Z ⊥ j) (by
    ext v; exact ((mem_Z_bot (complexOfCochainComplex K) j v).symm))) (by
    ext ⟨x, hx⟩
    have hw : x ∈ (complexOfCochainComplex K).B j ⊔ ((⊥ : Ideal T) • (⊤ : Submodule T ((complexOfCochainComplex K).X j))) ↔ ∃ y, (K.d i j).hom y = x := by
      rw [Submodule.bot_smul, sup_bot_eq, hB]; rfl
    refine Iff.trans ?_ hw.symm
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, h⟩
      exact ⟨y, congrArg Subtype.val h⟩
    · rintro ⟨y, h⟩
      exact ⟨⟨_, _⟩, ⟨y, rfl⟩, Subtype.ext h⟩))

theorem homEquiv (K : CochainComplex (ModuleCat.{0} T) ℕ) (j : ℕ) :
    Nonempty (K.homology j ≃ₗ[T] (complexOfCochainComplex K).H ⊥ j) := by
  cases j with
  | zero =>
    refine ⟨homAux K 0 0 CochainComplex.prev_nat_zero ?_⟩
    have : K.d 0 0 = 0 := K.shape _ _ (by simp)
    rw [this]
    simp [Cx.B]
    rfl
  | succ j => exact ⟨homAux K j (j + 1) ((ComplexShape.up ℕ).prev_eq' (by simp)) rfl⟩

section maps
variable {C : Cx T} {C' : Cx T'} {θ : T →+* T'} {𝔟 : Ideal T} {p : ∀ j, C.X j →+ C'.X j}

theorem p_B (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v)) {j : ℕ} {b : C.X j} (hb : b ∈ C.B j) :
    p j b ∈ C'.B j := by
  cases j with
  | zero => rw [show b = 0 from hb, map_zero]; exact Submodule.zero_mem _
  | succ j => obtain ⟨y, rfl⟩ := hb; exact ⟨_, (hd j y).symm⟩

theorem p_B' (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v)) {j : ℕ} {x : C.X j} (hb : p j x ∈ C'.B j)
    (hs : ∀ j, Function.Surjective (p j)) : ∃ b ∈ C.B j, p j x = p j b := by
  cases j with
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact hb⟩
  | succ j =>
    obtain ⟨y, hy⟩ := hb
    obtain ⟨z, rfl⟩ := hs j y
    exact ⟨_, ⟨z, rfl⟩, by rw [hd, ← hy]⟩

def pZ (θ : T →+* T') (p : ∀ j, C.X j →+ C'.X j) (hs : ∀ j t v, p j (t • v) = θ t • p j v)
    (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v))
    (hk : ∀ j v, v ∈ (𝔟 • ⊤ : Submodule T (C.X j)) → p j v = 0) (j : ℕ) :
    C.Z 𝔟 j →ₛₗ[θ] C'.H ⊥ j where
  toFun z := Submodule.Quotient.mk ⟨p j z.1, (mem_Z_bot _ _ _).2 (by rw [← hd]; exact hk _ _ z.2)⟩
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ _ _)
  map_smul' t x := by
    rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (hs _ _ _)

theorem hLem (hs : ∀ j t v, p j (t • v) = θ t • p j v) (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v))
    (hu : ∀ j, Function.Surjective (p j)) (hk : ∀ j v, p j v = 0 ↔ v ∈ (𝔟 • ⊤ : Submodule T (C.X j))) (j : ℕ) :
    ∃ e : C.H 𝔟 j ≃+ C'.H ⊥ j, ∀ f x, e (f • x) = θ f • e x := by
  have hk' := fun j v => (hk j v).2
  have hW : (C.B j ⊔ 𝔟 • ⊤).submoduleOf (C.Z 𝔟 j) ≤ LinearMap.ker (pZ θ p hs hd hk' j) := by
    rintro ⟨z, hz⟩ hw
    obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 (show z ∈ C.B j ⊔ 𝔟 • ⊤ from hw)
    refine LinearMap.mem_ker.2 ((mk_eq_zero_bot C' j _).2 ?_)
    show p j (b + t) ∈ _
    rw [map_add, hk' _ _ ht, add_zero]
    exact p_B hd hb
  let g := Submodule.liftQ _ (pZ θ p hs hd hk' j) hW
  refine ⟨AddEquiv.ofBijective g.toAddMonoidHom ⟨?_, ?_⟩, fun f x => map_smulₛₗ g f x⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb, e⟩ := p_B' hd ((mk_eq_zero_bot C' j _).1 hx) hu
    refine (Submodule.Quotient.mk_eq_zero _).2 (show z ∈ C.B j ⊔ 𝔟 • ⊤ from ?_)
    have : z - b ∈ (𝔟 • ⊤ : Submodule T (C.X j)) := (hk _ _).1 (by rw [map_sub, e, sub_self])
    rw [show z = b + (z - b) by abel]
    exact Submodule.add_mem_sup hb this
  · intro x
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := hu j z
    have hy : y ∈ C.Z 𝔟 j := (hk _ _).1 (by rw [hd]; exact (mem_Z_bot _ _ _).1 hz)
    exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩

theorem eqvOf {C C' E : Cx T} (p : ∀ j, C.X j →ₗ[T] E.X j) (p' : ∀ j, C'.X j →ₗ[T] E.X j)
    (hu : ∀ j, Function.Surjective (p j)) (hu' : ∀ j, Function.Surjective (p' j))
    (hk : ∀ j v, p j v = 0 ↔ v ∈ (𝔟 • ⊤ : Submodule T (C.X j)))
    (hk' : ∀ j v, p' j v = 0 ↔ v ∈ (𝔟 • ⊤ : Submodule T (C'.X j)))
    (hd : ∀ j v, p (j + 1) (C.d j v) = E.d j (p j v)) (hd' : ∀ j v, p' (j + 1) (C'.d j v) = E.d j (p' j v)) :
    C.Eqv C' 𝔟 := by
  have e1 : ∀ j, (𝔟 • ⊤ : Submodule T (C.X j)) = LinearMap.ker (p j) := fun j => by
    ext v; rw [LinearMap.mem_ker, hk]
  have e2 : ∀ j, (𝔟 • ⊤ : Submodule T (C'.X j)) = LinearMap.ker (p' j) := fun j => by
    ext v; rw [LinearMap.mem_ker, hk']
  let q := fun j => (Submodule.quotEquivOfEq _ _ (e1 j)).trans ((p j).quotKerEquivOfSurjective (hu j))
  let q' := fun j => (Submodule.quotEquivOfEq _ _ (e2 j)).trans ((p' j).quotKerEquivOfSurjective (hu' j))
  have hq : ∀ j v, q j (Submodule.Quotient.mk v) = p j v := fun _ _ => rfl
  have hq' : ∀ j v, q' j (Submodule.Quotient.mk v) = p' j v := fun _ _ => rfl
  refine ⟨fun j => (q j).trans (q' j).symm, fun j v v' h => ?_⟩
  have h1 : p j v = p' j v' := by
    rw [← hq, ← hq']
    exact (LinearEquiv.symm_apply_eq _).1 h
  show (q' (j + 1)).symm (q (j + 1) _) = _
  rw [LinearEquiv.symm_apply_eq, hq, hq', hd, hd', h1]
end maps
end DerivedPatching.PrimaryPartComplex
end
end
section

open ArithmeticGroupCohomology

noncomputable section
namespace DerivedPatching.PrimaryPartComplex
section ev
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {N : Type} [AddCommGroup N] [Module S N]
def outK (g : 𝒢) : L.K :=
  ⟨(Quotient.out (g : 𝒢 ⧸ L.K))⁻¹ * g, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩

theorem out_mul_coset_correction (g : 𝒢) : Quotient.out (g : 𝒢 ⧸ L.K) * (outK L g).1 = g := by simp [outK]

def extendFromCosetReps (f : 𝒢 ⧸ L.K → N) : L.sub N :=
  ⟨fun g => (L.χ (outK L g)).val • f g, fun k g => by
    have e : ((g * k.1 : 𝒢) : 𝒢 ⧸ L.K) = g := QuotientGroup.mk_mul_of_mem g k.2
    have h : outK L (g * k.1) = outK L g * k := Subtype.ext (by simp [outK, e, mul_assoc])
    show (L.χ (outK L (g * k.1))).val • f ((g * k.1 : 𝒢) : 𝒢 ⧸ L.K) = _
    rw [h, e, map_mul, Units.val_mul, mul_comm, mul_smul]⟩

variable {L}
theorem sub_eq {f : 𝒢 → N} (hf : f ∈ L.sub N) (g : 𝒢) :
    f g = (L.χ (outK L g)).val • f (Quotient.out (g : 𝒢 ⧸ L.K)) := by
  have := hf (outK L g) (Quotient.out (g : 𝒢 ⧸ L.K))
  rwa [out_mul_coset_correction] at this

theorem extendFromCosetReps_out (f : 𝒢 ⧸ L.K → N) (x : 𝒢 ⧸ L.K) : (extendFromCosetReps L f).1 (Quotient.out x) = f x := by
  have e : ((Quotient.out x : 𝒢) : 𝒢 ⧸ L.K) = x := QuotientGroup.out_eq' x
  have h : outK L (Quotient.out x) = 1 := Subtype.ext (by simp [outK, e])
  show (L.χ (outK L (Quotient.out x))).val • f ((Quotient.out x : 𝒢) : 𝒢 ⧸ L.K) = _
  rw [h, e, map_one, Units.val_one, one_smul]

theorem extendFromCosetReps_restrict (f : L.sub N) : extendFromCosetReps L (fun x => f.1 (Quotient.out x)) = f :=
  Subtype.ext (funext fun g => (sub_eq f.2 g).symm)
end ev

variable {S S' 𝒢 Γ T T' : Type} [CommRing S] [CommRing S'] [Group 𝒢] [Group Γ] [CommRing T] [CommRing T']
  [Algebra S T] [Algebra S' T'] {L : Level S 𝒢} {L' : Level S' 𝒢} {N N' : Type} [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S' N']

structure Cmp (a : L.Act T) (a' : L'.Act T') (θ : T →+* T') (q : N →+ N') : Prop where
  hK : L.K = L'.K
  hχ : ∀ (k : L.K) (k' : L'.K), k.1 = k'.1 → ∀ x, q ((L.χ k).val • x) = (L'.χ k').val • q x
  hT : ∀ t (f : 𝒢 → N), f ∈ L.sub N → ∀ g,
    q (transl N (a.op t) f g) = transl N' (a'.op (θ t)) (fun y => q (f y)) g

variable {a : L.Act T} {a' : L'.Act T'} {θ : T →+* T'} {q : N →+ N'}

def Cmp.pF (h : Cmp a a' θ q) : Fn a N →+ Fn a' N' where
  toFun f := ⟨fun g => q (f.val g), fun k g => by
    have hk : k.1 ∈ L.K := by rw [h.hK]; exact k.2
    show q (f.val _) = _
    rw [show f.val (g * k.1) = (L.χ ⟨k.1, hk⟩).val • f.val g from f.2 ⟨k.1, hk⟩ g, h.hχ _ k rfl]⟩
  map_zero' := Fn.ext fun _ => map_zero q
  map_add' f f' := Fn.ext fun _ => map_add q _ _

theorem Cmp.compatible_function_map_val (h : Cmp a a' θ q) (f : Fn a N) (g : 𝒢) : (h.pF f).val g = q (f.val g) := rfl

theorem Cmp.pF_map_smul (h : Cmp a a' θ q) (t : T) (f : Fn a N) : h.pF (t • f) = θ t • h.pF f :=
  Fn.ext fun g => h.hT t f.val f.2 g

theorem Cmp.pF_surjective (h : Cmp a a' θ q) (hq : Function.Surjective q) : Function.Surjective h.pF := by
  intro f'
  choose l hl using hq
  refine ⟨extendFromCosetReps L fun x => l (f'.val (Quotient.out x)), Fn.ext fun g => ?_⟩
  have hk' : (outK L g).1 ∈ L'.K := h.hK ▸ (outK L g).2
  have e := f'.2 ⟨_, hk'⟩ (Quotient.out (g : 𝒢 ⧸ L.K))
  rw [show Quotient.out (g : 𝒢 ⧸ L.K) * (outK L g).1 = g from out_mul_coset_correction L g] at e
  show q ((L.χ (outK L g)).val • l _) = _
  rw [h.hχ _ ⟨_, hk'⟩ rfl, hl]
  exact e.symm

variable (ι : Γ →* 𝒢)
def Cmp.pX (h : Cmp a a' θ q) (j : ℕ) : (complexOfCochainComplex (cochains a N ι)).X j →+ (complexOfCochainComplex (cochains a' N' ι)).X j where
  toFun v := fun c => h.pF (v c)
  map_zero' := funext fun _ => map_zero h.pF
  map_add' v v' := funext fun c => map_add h.pF (v c) (v' c)

theorem Cmp.pX_map_smul (h : Cmp a a' θ q) (j : ℕ) (t : T) (v : (complexOfCochainComplex (cochains a N ι)).X j) :
    h.pX ι j (t • v) = θ t • h.pX ι j v := funext fun c => h.pF_map_smul t (v c)

theorem Cmp.pX_surjective (h : Cmp a a' θ q) (hq : Function.Surjective q) (j : ℕ) :
    Function.Surjective (h.pX ι j) := (h.pF_surjective hq).comp_left

theorem dX {A : Type} [CommRing A] (R : Rep A Γ) (j : ℕ) (v : (Fin j → Γ) → R.V) (g : Fin (j + 1) → Γ) :
    ((groupCohomology.inhomogeneousCochains R).d j (j + 1)).hom v g = R.ρ (g 0) (v fun i => g i.succ) +
      Finset.univ.sum fun i : Fin (j + 1) => (-1 : A) ^ ((i : ℕ) + 1) • v (Fin.contractNth i (· * ·) g) := by
  rw [groupCohomology.inhomogeneousCochains.d_def]; rfl

theorem Cmp.compatible_cochain_map_d (h : Cmp a a' θ q) (j : ℕ) (v : (complexOfCochainComplex (cochains a N ι)).X j) :
    h.pX ι (j + 1) ((complexOfCochainComplex (cochains a N ι)).d j v) = (complexOfCochainComplex (cochains a' N' ι)).d j (h.pX ι j v) := by
  funext g
  refine (congrArg h.pF (dX (coef a N ι) j v g)).trans (Eq.trans ?_ (dX (coef a' N' ι) j (h.pX ι j v) g).symm)
  rw [map_add, map_sum]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [h.pF_map_smul, map_pow, map_neg, map_one]
  rfl

def evX (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) :
    (complexOfCochainComplex (cochains a N ι)).X j ≃+ ((Fin j → Γ) × 𝒢 ⧸ L.K → N) where
  toFun v p := Fn.val (a := a) (N := N) (v p.1) (Quotient.out p.2)
  invFun w c := extendFromCosetReps L fun x => w (c, x)
  left_inv v := funext fun c => extendFromCosetReps_restrict (v c)
  right_inv w := funext fun p => extendFromCosetReps_out _ p.2
  map_add' _ _ := rfl

theorem cochain_eval_smul (j : ℕ) (s : S) (v : (complexOfCochainComplex (cochains a N ι)).X j) :
    evX ι a N j (algebraMap S T s • v) = s • evX ι a N j v := by
  funext p
  have : (algebraMap S T s • v) p.1 = s • v p.1 := algebraMap_smul T s (show Fn a N from v p.1)
  show Fn.val (a := a) (N := N) ((algebraMap S T s • v) p.1) _ = _
  rw [this]; rfl

theorem ker_mem {A P : Type} [CommRing A] [CommRing P] {X₀ ι₀ : Type} [AddCommGroup X₀] [Module P X₀] (s : A →+* P)
    (u : X₀ ≃+ (ι₀ → A)) (hu : ∀ a v, u (s a • v) = a • u v) {𝔟 : Ideal A} (hb : 𝔟.FG) {v : X₀}
    (hv : ∀ i, u v i ∈ 𝔟) : v ∈ (𝔟.map s • ⊤ : Submodule P X₀) := by
  classical
  obtain ⟨B, rfl⟩ := hb
  have h := fun i => (Submodule.mem_span_finset.1 (hv i))
  choose F _ hF using h
  have e : v = ∑ b ∈ B, s b • u.symm (fun i => F i b) := by
    apply u.injective
    rw [map_sum]
    funext i
    simp only [hu, AddEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hF i]; exact Finset.sum_congr rfl fun b _ => by simp [mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem_smul
    (Ideal.mem_map_of_mem _ (Ideal.subset_span hb)) trivial

theorem map_ann {A P : Type} [CommRing A] [CommRing P] {X₀ : Type} [AddCommGroup X₀] [Module P X₀] (s : A →+* P)
    {𝔟 : Ideal A} (h : ∀ b ∈ 𝔟, ∀ v : X₀, s b • v = 0) : ∀ r ∈ 𝔟.map s, ∀ v : X₀, r • v = 0 :=
  fun r hr => Module.mem_annihilator.1
    ((Ideal.map_le_iff_le_comap (K := Module.annihilator P X₀)).2 (fun b hb => Module.mem_annihilator.2 (h b hb)) hr)

theorem Cmp.ker_pX_reduction_modulo_ideal {𝔟 : Ideal S} (hb : 𝔟.FG) {L₂ : Level S 𝒢} {a₂ : L₂.Act T}
    (h : Cmp a a₂ (RingHom.id T) (N := S) (N' := S ⧸ 𝔟) (Ideal.Quotient.mk 𝔟 : S →+* S ⧸ 𝔟).toAddMonoidHom)
    (j : ℕ) (v : (complexOfCochainComplex (cochains a S ι)).X j) :
    h.pX ι j v = 0 ↔ v ∈ (𝔟.map (algebraMap S T) • ⊤ : Submodule T ((complexOfCochainComplex (cochains a S ι)).X j)) := by
  constructor
  · intro hv
    refine ker_mem (algebraMap S T) (evX ι a S j) (cochain_eval_smul ι j) hb fun p => Ideal.Quotient.eq_zero_iff_mem.1 ?_
    exact congrArg (fun f : Fn a₂ (S ⧸ 𝔟) => f.val (Quotient.out p.2)) (congrFun hv p.1)
  · intro hv
    refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => ?_)
    · rw [h.pX_map_smul]
      refine map_ann (algebraMap S T) (fun b hb w => funext fun c => ?_) r hr _
      refine (algebraMap_smul T b (show Fn a₂ (S ⧸ 𝔟) from w c)).trans (Fn.ext fun g => ?_)
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Fn.val (a := a₂) (N := S ⧸ 𝔟) (w c) g)
      show b • Fn.val (a := a₂) (N := S ⧸ 𝔟) (w c) g = 0
      rw [← hy, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (𝔟.mul_mem_right y hb)
    · rw [map_add, hx, hy, add_zero]
end DerivedPatching.PrimaryPartComplex
end
end
