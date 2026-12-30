import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Defs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack
open IsLocalRing

namespace ModXAux

variable {A : Type} [CommRing A] (x : A) {N : Type} [AddCommGroup N] [Module A N]

noncomputable def red {r : ℕ} (f : (Fin r → A) →ₗ[A] N) :
    (Fin r → A ⧸ Ideal.span {x}) →ₗ[A ⧸ Ideal.span {x}] N ⧸ (Ideal.span {x} • ⊤ : Submodule A N) :=
  Fintype.linearCombination (A ⧸ Ideal.span {x}) fun i => Submodule.Quotient.mk (f (Pi.single i 1))

theorem red_mk {r : ℕ} (f : (Fin r → A) →ₗ[A] N) (w : Fin r → A) :
    red x f (fun i => Ideal.Quotient.mk _ (w i)) = Submodule.Quotient.mk (f w) := by
  rw [red, Fintype.linearCombination_apply]
  conv_rhs => rw [← Finset.univ_sum_single w, map_sum]
  rw [← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (Pi.single i (w i) : Fin r → A) = w i • (Pi.single i 1 : Fin r → A) := by
    ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [h1, map_smul, map_smul, Submodule.mkQ_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]

theorem red_surjective {r : ℕ} (f : (Fin r → A) →ₗ[A] N) (hf : Function.Surjective f) :
    Function.Surjective (red x f) := by
  intro z
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨w, rfl⟩ := hf n
  exact ⟨_, red_mk x f w⟩

theorem regPi (reg : IsSMulRegular A x) (r : ℕ) : IsSMulRegular (Fin r → A) x := fun a b h =>
  funext fun i => reg (congrFun h i)

theorem regSub {M : Type} [AddCommGroup M] [Module A M] (hM : IsSMulRegular M x) (p : Submodule A M) :
    IsSMulRegular p x :=
  fun a b h => Subtype.ext (hM (congrArg Subtype.val h))

noncomputable def kerMap {r : ℕ} (f : (Fin r → A) →ₗ[A] N) :
    LinearMap.ker f →ₗ[A] LinearMap.ker (red x f) where
  toFun k := ⟨fun i => Ideal.Quotient.mk _ (k.1 i), by
    rw [LinearMap.mem_ker, red_mk, LinearMap.mem_ker.1 k.2, Submodule.Quotient.mk_zero]⟩
  map_add' a b := by apply Subtype.ext; funext i; simp
  map_smul' c a := by
    apply Subtype.ext; funext i
    simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

theorem smul_le_ker {r : ℕ} (f : (Fin r → A) →ₗ[A] N) :
    (Ideal.span {x} • ⊤ : Submodule A (LinearMap.ker f)) ≤ LinearMap.ker (kerMap x f) := by
  rw [Submodule.ideal_span_singleton_smul]
  intro y hy
  obtain ⟨b, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  rw [LinearMap.mem_ker]
  apply Subtype.ext; funext i
  simp [kerMap, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x)]

theorem liftQ_injective (hN : IsSMulRegular N x) {r : ℕ} (f : (Fin r → A) →ₗ[A] N) :
    Function.Injective ((Ideal.span {x} • ⊤ : Submodule A (LinearMap.ker f)).liftQ (kerMap x f)
      (smul_le_ker x f)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Submodule.liftQ_apply] at hz
  have hk : ∀ i, k.1 i ∈ Ideal.span {x} := fun i => by
    have := congrArg (fun v : LinearMap.ker (red x f) => (v : Fin r → A ⧸ Ideal.span {x}) i) hz
    simpa [kerMap, Ideal.Quotient.eq_zero_iff_mem] using this
  choose v hv using fun i => Ideal.mem_span_singleton'.1 (hk i)
  have hkv : k.1 = x • v := funext fun i => by simp [← hv i, mul_comm]
  have hfv : f v = 0 := hN (show x • f v = x • (0 : N) by
    rw [smul_zero, ← map_smul, ← hkv]; exact LinearMap.mem_ker.1 k.2)
  rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨⟨v, hfv⟩, trivial, Subtype.ext hkv.symm⟩

theorem liftQ_surjective {r : ℕ} (f : (Fin r → A) →ₗ[A] N) (hf : Function.Surjective f) :
    Function.Surjective ((Ideal.span {x} • ⊤ : Submodule A (LinearMap.ker f)).liftQ (kerMap x f)
      (smul_le_ker x f)) := by
  rintro ⟨w, hw⟩
  choose u hu using fun i => Ideal.Quotient.mk_surjective (w i)
  have hw' : w = fun i => Ideal.Quotient.mk _ (u i) := funext fun i => (hu i).symm
  subst hw'
  rw [LinearMap.mem_ker, red_mk, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul] at hw
  obtain ⟨n, -, hn⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  obtain ⟨v, rfl⟩ := hf n
  refine ⟨Submodule.Quotient.mk ⟨u - x • v, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, map_smul, hn, sub_self]
  · rw [Submodule.liftQ_apply]
    apply Subtype.ext; funext i
    simp [kerMap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x)]

noncomputable def kerEquiv (hN : IsSMulRegular N x) {r : ℕ} (f : (Fin r → A) →ₗ[A] N)
    (hf : Function.Surjective f) :
    (LinearMap.ker f ⧸ (Ideal.span {x} • ⊤ : Submodule A (LinearMap.ker f))) ≃ₗ[A ⧸ Ideal.span {x}]
      LinearMap.ker (red x f) :=
  LinearEquiv.extendScalarsOfSurjective
    (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
    (LinearEquiv.ofBijective _ ⟨liftQ_injective x hN f, liftQ_surjective x f hf⟩)

theorem jac [IsLocalRing A] (hx : x ∈ maximalIdeal A) : Ideal.span {x} ≤ (⊥ : Ideal A).jacobson :=
  (Ideal.span_le.2 (Set.singleton_subset_iff.2 hx)).trans (maximalIdeal_le_jacobson ⊥)

theorem surjective_of_red [IsLocalRing A] [Module.Finite A N] (hx : x ∈ maximalIdeal A) {r : ℕ}
    (f : (Fin r → A) →ₗ[A] N) (h : Function.Surjective (red x f)) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {x}) Module.Finite.fg_top (jac x hx) ?_
  intro n _
  obtain ⟨w', hw'⟩ := h (Submodule.Quotient.mk n)
  choose u hu using fun i => Ideal.Quotient.mk_surjective (w' i)
  have hw'' : w' = fun i => Ideal.Quotient.mk _ (u i) := funext fun i => (hu i).symm
  rw [hw'', red_mk, Submodule.Quotient.eq] at hw'
  have e : n = f u - (f u - n) := by abel
  rw [e]
  exact Submodule.sub_mem_sup (LinearMap.mem_range_self f u) hw'

theorem exists_equiv_of_free {B : Type} [CommRing B] {M : Type} [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.Free B M] : ∃ r : ℕ, Nonempty ((Fin r → B) ≃ₗ[B] M) := by
  let b := Module.Free.chooseBasis B M
  have : Fintype (Module.Free.ChooseBasisIndex B M) := Fintype.ofFinite _
  exact ⟨_, ⟨(LinearEquiv.funCongrLeft B B (Fintype.equivFin _)).trans b.equivFun.symm⟩⟩

theorem exists_lift {r : ℕ}
    (g : (Fin r → A ⧸ Ideal.span {x}) →ₗ[A ⧸ Ideal.span {x}] N ⧸ (Ideal.span {x} • ⊤ : Submodule A N)) :
    ∃ f : (Fin r → A) →ₗ[A] N, red x f = g := by
  choose m hm using fun i => Submodule.Quotient.mk_surjective _ (g (Pi.single i 1))
  refine ⟨Fintype.linearCombination A m, ?_⟩
  apply LinearMap.pi_ext
  intro i (c : A ⧸ Ideal.span {x})
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {x}) c
  have h1 : (Pi.single i (Ideal.Quotient.mk (Ideal.span {x}) c) : Fin r → A ⧸ Ideal.span {x}) =
      fun j => Ideal.Quotient.mk (Ideal.span {x}) ((Pi.single i c : Fin r → A) j) := by
    ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  have h2 : (Pi.single i (Ideal.Quotient.mk (Ideal.span {x}) c) : Fin r → A ⧸ Ideal.span {x}) =
      (Ideal.Quotient.mk (Ideal.span {x}) c) • (Pi.single i 1 : Fin r → A ⧸ Ideal.span {x}) := by
    ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [h1, red_mk, ← h1, h2, map_smul, ← hm i]
  have h3 : (Pi.single i c : Fin r → A) = c • (Pi.single i 1 : Fin r → A) := by
    ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [h3, map_smul, Submodule.Quotient.mk_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  congr 2
  simp [Fintype.linearCombination_apply, Pi.single_apply]

end ModXAux

open ModXAux

variable {A : Type} [CommRing A]

theorem HasFiniteFreeResolution₂.hasFiniteFreeResolution_quotient_regular [IsNoetherianRing A] [IsLocalRing A] {x : A} (hx : x ∈ maximalIdeal A)
    (reg : IsSMulRegular A x) {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : IsSMulRegular N x) {n : ℕ} (h : HasFiniteFreeResolution₂ A N n) :
    HasFiniteFreeResolution₂ (A ⧸ Ideal.span {x}) (N ⧸ (Ideal.span {x} • ⊤ : Submodule A N)) n := by
  induction n generalizing N with
  | zero =>
    obtain ⟨hfin, hfree⟩ := h
    obtain ⟨r, ⟨e⟩⟩ := exists_equiv_of_free (B := A) (M := N)
    have hK : Subsingleton (LinearMap.ker e.toLinearMap) :=
      ⟨fun a b => Subtype.ext (e.injective ((LinearMap.mem_ker.1 a.2).trans (LinearMap.mem_ker.1 b.2).symm))⟩
    have hK' : Subsingleton (LinearMap.ker e.toLinearMap ⧸
        (Ideal.span {x} • ⊤ : Submodule A (LinearMap.ker e.toLinearMap))) :=
      ⟨fun a b => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [Subsingleton.elim a b]⟩
    have hsub : Subsingleton (LinearMap.ker (red x e.toLinearMap)) :=
      (kerEquiv x hN e.toLinearMap e.surjective).symm.toEquiv.subsingleton
    have hinj : Function.Injective (red x e.toLinearMap) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      have := Subsingleton.elim (⟨v, hv⟩ : LinearMap.ker (red x e.toLinearMap)) 0
      simpa using congrArg Subtype.val this
    let e' := LinearEquiv.ofBijective _ ⟨hinj, red_surjective x _ e.surjective⟩
    exact ⟨Module.Finite.equiv e', Module.Free.of_equiv e'⟩
  | succ n ih =>
    obtain ⟨hfin, r, f, hs, hk⟩ := h
    have : Module.Finite A (LinearMap.ker f) := HasFiniteFreeResolution₂.finite (n := n) (A := A) (M := LinearMap.ker f) hk
    have hK := regSub x (regPi x reg r) (LinearMap.ker f)
    have h1 := ih hK hk
    refine ⟨?_, r, red x f, red_surjective x f hs, h1.of_linearEquiv (kerEquiv x hN f hs)⟩
    exact Module.Finite.of_restrictScalars_finite A _ _

theorem HasFiniteFreeResolution₂.hasFiniteFreeResolution_of_quotient_regular [IsNoetherianRing A] [IsLocalRing A] {x : A} (hx : x ∈ maximalIdeal A)
    (reg : IsSMulRegular A x) {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : IsSMulRegular N x) {n : ℕ}
    (h : HasFiniteFreeResolution₂ (A ⧸ Ideal.span {x}) (N ⧸ (Ideal.span {x} • ⊤ : Submodule A N)) n) : HasFiniteFreeResolution₂ A N n := by
  induction n generalizing N with
  | zero =>
    obtain ⟨hfin, hfree⟩ := h
    obtain ⟨r, ⟨e⟩⟩ := exists_equiv_of_free (B := A ⧸ Ideal.span {x})
      (M := N ⧸ (Ideal.span {x} • ⊤ : Submodule A N))
    obtain ⟨f, hf⟩ := exists_lift x e.toLinearMap
    have hs : Function.Surjective f := surjective_of_red x hx f (hf ▸ e.surjective)
    have hsub : Subsingleton (LinearMap.ker (red x f)) := by
      rw [hf]
      exact ⟨fun a b => Subtype.ext (e.injective
        ((LinearMap.mem_ker.1 a.2).trans (LinearMap.mem_ker.1 b.2).symm))⟩
    have hK' : Subsingleton (LinearMap.ker f ⧸ (Ideal.span {x} • ⊤ : Submodule A (LinearMap.ker f))) :=
      (kerEquiv x hN f hs).toEquiv.subsingleton
    have htop : (Ideal.span {x} • ⊤ : Submodule A (LinearMap.ker f)) = ⊤ := by
      rw [eq_top_iff]
      intro k _
      rw [← Submodule.Quotient.mk_eq_zero]
      exact Subsingleton.elim _ _
    have hbot : (⊤ : Submodule A (LinearMap.ker f)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) ⊤ Module.Finite.fg_top htop.ge (jac x hx)
    have hK : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have h2 : (⟨v, hv⟩ : LinearMap.ker f) ∈ (⊥ : Submodule A (LinearMap.ker f)) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h2
      simpa using congrArg Subtype.val h2
    let eN := LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.1 hK, hs⟩
    exact ⟨inferInstance, Module.Free.of_equiv eN⟩
  | succ n ih =>
    obtain ⟨hfin, r, g, hs, hk⟩ := h
    obtain ⟨f, hf⟩ := exists_lift x g
    have hfs : Function.Surjective f := surjective_of_red x hx f (hf ▸ hs)
    have hK := regSub x (regPi x reg r) (LinearMap.ker f)
    have h1 : HasFiniteFreeResolution₂ (A ⧸ Ideal.span {x}) (LinearMap.ker (red x f)) n := by rw [hf]; exact hk
    exact ⟨inferInstance, r, f, hfs, ih hK (h1.of_linearEquiv (kerEquiv x hN f hfs).symm)⟩

end ArtinAllFieldsProofs.HomStack
