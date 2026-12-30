import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.PatchingTowers
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.MinimalModels
section

noncomputable section
namespace DerivedPatching.UniversalCoefficients
variable {R : Type} [CommRing R]
variable {A C N P : Type} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

theorem inj_of_div [IsDomain R] [IsPrincipalIdealRing R] (h : ∀ r : R, r ≠ 0 → ∀ x : N, ∃ y, r • y = x) :
    Module.Injective R N := Module.Baer.injective fun I g => by
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal I).principal
  have hb' : I = Ideal.span {b} := hb
  have hbI : b ∈ I := by rw [hb']; exact Ideal.mem_span_singleton_self b
  by_cases h0 : b = 0
  · refine ⟨0, fun x hx => ?_⟩
    rw [hb', h0, Ideal.span_singleton_eq_bot.2 rfl] at hx
    have hx0 : x = 0 := hx
    subst hx0
    exact (map_zero g).symm.trans rfl |>.symm ▸ by simp
  · obtain ⟨y, hy⟩ := h b h0 (g ⟨b, hbI⟩)
    refine ⟨LinearMap.toSpanSingleton R N y, fun x hx => ?_⟩
    have hx' := hx
    rw [hb'] at hx'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx'
    have e : (⟨c * b, hx⟩ : I) = c • ⟨b, hbI⟩ := rfl
    rw [e, map_smul, ← hy, LinearMap.toSpanSingleton_apply, mul_smul]

theorem inj_ext [Module.Injective R N] (Z : Submodule R A) (g : Z →ₗ[R] N) :
    ∃ h : A →ₗ[R] N, ∀ z : Z, h z = g z :=
  Module.Injective.out Z.subtype Subtype.val_injective g

theorem fac [Module.Injective R N] (d : A →ₗ[R] C) (f : A →ₗ[R] N) (h : ∀ x, d x = 0 → f x = 0) :
    ∃ g : C →ₗ[R] N, ∀ x, g (d x) = f x := by
  obtain ⟨g, hg⟩ := Module.Injective.out ((LinearMap.ker d).liftQ d le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) ((LinearMap.ker d).liftQ f h)
  exact ⟨g, fun x => hg (Submodule.Quotient.mk x)⟩

theorem fac_surj (d : A →ₗ[R] C) (hd : Function.Surjective d) (f : A →ₗ[R] N) (h : ∀ x, d x = 0 → f x = 0) :
    ∃ g : C →ₗ[R] N, ∀ x, g (d x) = f x := by
  refine ⟨(LinearMap.ker d).liftQ f h ∘ₗ (d.quotKerEquivOfSurjective hd).symm.toLinearMap, fun x => ?_⟩
  have e : (d.quotKerEquivOfSurjective hd).symm (d x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  rfl

theorem lift_inj (i : P →ₗ[R] N) (hi : Function.Injective i) (v : A →ₗ[R] N) (hv : ∀ x, v x ∈ LinearMap.range i) :
    ∃ u : A →ₗ[R] P, ∀ x, i (u x) = v x := by
  refine ⟨(LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ v.codRestrict _ hv, fun x => ?_⟩
  have := (LinearEquiv.ofInjective i hi).apply_symm_apply (v.codRestrict _ hv x)
  exact congrArg Subtype.val this

section field
variable [IsDomain R] [IsPrincipalIdealRing R] {K : Type} [Field K] [Algebra R K]

theorem inj_K (hφ : Function.Injective (algebraMap R K)) : Module.Injective R K :=
  inj_of_div fun r hr x => ⟨x / algebraMap R K r, by
    rw [Algebra.smul_def, mul_div_cancel₀ _ ((map_ne_zero_iff _ hφ).2 hr)]⟩

theorem inj_Q (hφ : Function.Injective (algebraMap R K)) :
    Module.Injective R (K ⧸ LinearMap.range (Algebra.linearMap R K)) :=
  inj_of_div fun r hr x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk (x / algebraMap R K r), by
      rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, mul_div_cancel₀ _ ((map_ne_zero_iff _ hφ).2 hr)]⟩

theorem ext_R (hφ : Function.Injective (algebraMap R K)) (d : A →ₗ[R] C) [Module.Projective R C]
    (g : LinearMap.ker d →ₗ[R] R) : ∃ g' : A →ₗ[R] R, ∀ z : LinearMap.ker d, g' z = g z := by
  have := inj_K hφ
  have := inj_Q hφ
  let lin := Algebra.linearMap R K
  obtain ⟨h, hh⟩ := inj_ext (LinearMap.ker d) (lin ∘ₗ g)
  let q := (LinearMap.range lin).mkQ
  obtain ⟨l, hl⟩ := fac d (q ∘ₗ h) fun x hx => by
    have := hh ⟨x, hx⟩
    simp only [LinearMap.comp_apply] at this ⊢
    rw [this]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ := Module.projective_lifting_property q l (Submodule.mkQ_surjective _)
  obtain ⟨u, hu⟩ := lift_inj lin hφ (h - l' ∘ₗ d) fun x => by
    have e : q ((h - l' ∘ₗ d) x) = 0 := by
      have := LinearMap.congr_fun hl' (d x)
      simp only [LinearMap.comp_apply] at this
      rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, this, hl x]
      simp
    exact (Submodule.Quotient.mk_eq_zero _).1 e
  refine ⟨u, fun z => hφ ?_⟩
  have e := hu z
  rw [LinearMap.sub_apply, LinearMap.comp_apply, show d z.1 = 0 from z.2, map_zero, sub_zero, hh] at e
  exact e
end field

theorem split [IsDomain R] [IsPrincipalIdealRing R] {Z : Type} [AddCommGroup Z] [Module R Z] (B : Submodule R Z)
    [Module.Finite R (Z ⧸ B)] : ∃ (a : R) (r n : ℕ) (e : Z →ₗ[R] (Fin r → R)) (y : Fin r → Z) (z : Fin n → Z),
      a ≠ 0 ∧ (∀ b ∈ B, e b = 0) ∧ (∀ x, e x = 0 → a • x ∈ B) ∧ (∀ i, e (y i) = Pi.single i 1) ∧
      (∀ i, e (z i) = 0) ∧ ∀ x, e x = 0 → ∃ c : Fin n → R, x - ∑ i, c i • z i ∈ B := by
  let M := Z ⧸ B
  let Tor := Submodule.torsion R M
  let F := M ⧸ Tor
  have : Module.Free R F := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis R F
  let e0 : Z →ₗ[R] F := Tor.mkQ ∘ₗ B.mkQ
  have hs : Function.Surjective e0 := (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  choose y hy using fun i => hs (b i)
  obtain ⟨n, s, hsp⟩ := Module.Finite.exists_fin (R := R) (M := Tor)
  choose z hz using fun i => Submodule.mkQ_surjective B (s i).1
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := R) (M := Tor)
    (Submodule.torsion_isTorsion)
  have ha' : a ≠ 0 := nonZeroDivisors.ne_zero ha0
  have hker : ∀ x, b.equivFun (e0 x) = 0 → B.mkQ x ∈ Tor := fun x h => by
    have : e0 x = 0 := by simpa using h
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  refine ⟨a, _, n, b.equivFun.toLinearMap ∘ₗ e0, y, z, ha', fun x hx => ?_, fun x hx => ?_, fun i => ?_, fun i => ?_,
    fun x hx => ?_⟩
  · have : B.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
    simp [e0, this]
  · have h1 := (Submodule.mem_annihilator.1 ha) ⟨_, hker x hx⟩ trivial
    have h2 : a • B.mkQ x = 0 := congrArg Subtype.val h1
    rw [← map_smul] at h2
    exact (Submodule.Quotient.mk_eq_zero _).1 h2
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hy i]
    funext k
    rw [Module.Basis.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  · have : e0 (z i) = 0 := by
      show Tor.mkQ (B.mkQ (z i)) = 0
      rw [hz i]
      exact (Submodule.Quotient.mk_eq_zero _).2 (s i).2
    simp [this]
  · have hm : (⟨_, hker x hx⟩ : Tor) ∈ Submodule.span R (Set.range s) := by rw [hsp]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hm
    refine ⟨c, (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
    have h1 := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    show B.mkQ _ = 0
    rw [map_sub, map_sum, ← h1, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hz]
end DerivedPatching.UniversalCoefficients
end
end
section

set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.UniversalCoefficients
variable {R K : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
  {C3 C2 C1 C0 Hm W : Type} [AddCommGroup C3] [Module R C3] [AddCommGroup C2] [Module R C2] [AddCommGroup C1]
  [Module R C1] [AddCommGroup C0] [Module R C0] [AddCommGroup Hm] [Module R Hm] [AddCommGroup W] [Module K W]

def HomCocycles (d2 : C3 →ₗ[R] C2) (S N : Type) [Semiring S] [AddCommGroup N] [Module R N] [Module S N]
    [SMulCommClass R S N] : Submodule S (C2 →ₗ[R] N) where
  carrier := {f | ∀ x, f (d2 x) = 0}
  add_mem' ha hb x := by simp [ha x, hb x]
  zero_mem' _ := rfl
  smul_mem' c f hf x := by simp [hf x]

theorem lc_e {Z : Type} [AddCommGroup Z] [Module R Z] {r : ℕ} {e : Z →ₗ[R] (Fin r → R)} {y : Fin r → Z}
    (hy : ∀ i, e (y i) = Pi.single i 1) (v : Fin r → R) : e (Fintype.linearCombination R y v) = v := by
  rw [Fintype.linearCombination_apply, map_sum]
  funext k
  simp [hy, Finset.sum_apply, Pi.single_apply]

theorem lc_y {N : Type} [AddCommGroup N] [Module R N] {r : ℕ} (k : Fin r → N) (i : Fin r) :
    Fintype.linearCombination R k (Pi.single i 1) = k i := by
  simp [Fintype.linearCombination_apply, Pi.single_apply]

theorem exists_cohomology_linearEquiv_pi (hφ : Function.Injective (algebraMap R K)) (d2 : C3 →ₗ[R] C2) (d1 : C2 →ₗ[R] C1)
    (h21 : ∀ x, d1 (d2 x) = 0) (π' : HomCocycles d2 K K →ₗ[K] W) (hs : Function.Surjective π')
    (hπ : ∀ f, π' f = 0 ↔ ∃ g : C1 →ₗ[R] K, ∀ x, f.1 x = g (d1 x)) {a : R} {r : ℕ}
    {e : LinearMap.ker d1 →ₗ[R] (Fin r → R)} {y : Fin r → LinearMap.ker d1} (ha : a ≠ 0)
    (h1 : ∀ b ∈ (LinearMap.range d2).submoduleOf (LinearMap.ker d1), e b = 0)
    (h2 : ∀ x, e x = 0 → a • x ∈ (LinearMap.range d2).submoduleOf (LinearMap.ker d1))
    (h3 : ∀ i, e (y i) = Pi.single i 1) :
    ∃ E : W ≃ₗ[K] (Fin r → K), ∀ f i, E (π' f) i = f.1 (y i).1 := by
  have := inj_K hφ
  let ev : HomCocycles d2 K K →ₗ[K] (Fin r → K) :=
    { toFun := fun f i => f.1 (y i).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hk : LinearMap.ker π' = LinearMap.ker ev := by
    ext f
    simp only [LinearMap.mem_ker]
    rw [hπ]
    constructor
    · rintro ⟨g, hg⟩
      funext i
      show f.1 (y i).1 = 0
      rw [hg, show d1 (y i).1 = 0 from (y i).2, map_zero]
    · intro h0
      have hy : ∀ i, f.1 (y i).1 = 0 := fun i => congrFun h0 i
      refine (fac d1 f.1 fun x hx => ?_).imp fun g hg x => (hg x).symm
      let w : LinearMap.ker d1 := ⟨x, hx⟩
      let u := Fintype.linearCombination R y (e w)
      have h4 : a • (w - u) ∈ (LinearMap.range d2).submoduleOf (LinearMap.ker d1) :=
        h2 _ (by rw [map_sub, lc_e h3, sub_self])
      obtain ⟨c, hc⟩ := h4
      have h5 : f.1 (a • (w - u)).1 = 0 := by
        rw [show (a • (w - u)).1 = d2 c from hc.symm]; exact f.2 c
      have h6 : f.1 u.1 = 0 := by
        simp only [u, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, hy,
          smul_zero, Finset.sum_const_zero]
      have h7 : f.1 (w - u).1 = 0 := by
        rw [Submodule.coe_smul, map_smul, Algebra.smul_def] at h5
        exact (mul_eq_zero.1 h5).resolve_left ((map_ne_zero_iff _ hφ).2 ha)
      rw [Submodule.coe_sub, map_sub, h6, sub_zero] at h7
      exact h7
  have hv : Function.Surjective ev := fun k => by
    obtain ⟨h, hh⟩ := inj_ext (LinearMap.ker d1) (Fintype.linearCombination R k ∘ₗ e)
    have hc : ∀ x, h (d2 x) = 0 := fun x => by
      rw [hh ⟨d2 x, h21 x⟩, LinearMap.comp_apply, h1 _ ⟨x, rfl⟩, map_zero]
    refine ⟨⟨h, hc⟩, funext fun i => ?_⟩
    show h (y i).1 = k i
    rw [hh, LinearMap.comp_apply, h3, lc_y]
  let E2 := LinearMap.quotKerEquivOfSurjective (R := K) (M := HomCocycles d2 K K) (M₂ := Fin r → K) ev hv
  refine ⟨(π'.quotKerEquivOfSurjective hs).symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans E2), fun f i => ?_⟩
  have e1 : (π'.quotKerEquivOfSurjective hs).symm (π' f) = Submodule.Quotient.mk f :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [LinearEquiv.trans_apply, e1]
  rfl

theorem kerFin (hφ : Function.Injective (algebraMap R K)) (d2 : C3 →ₗ[R] C2) (d1 : C2 →ₗ[R] C1) (d0 : C1 →ₗ[R] C0)
    (h21 : ∀ x, d1 (d2 x) = 0) (h10 : ∀ x, d0 (d1 x) = 0) [Module.Projective R C0]
    [Module.Finite R (LinearMap.ker d0 ⧸ (LinearMap.range d1).submoduleOf (LinearMap.ker d0))]
    (π : HomCocycles d2 R R →ₗ[R] Hm) (hπ : ∀ f, π f = 0 ↔ ∃ g : C1 →ₗ[R] R, ∀ x, f.1 x = g (d1 x)) :
    ∃ (a : R) (S : Submodule R Hm), a ≠ 0 ∧ S.FG ∧ (∀ x ∈ S, a • x = 0) ∧ ∀ f : HomCocycles d2 R R,
      (∃ g : C1 →ₗ[R] K, ∀ x, algebraMap R K (f.1 x) = g (d1 x)) → π f ∈ S := by
  let B1 := (LinearMap.range d1).submoduleOf (LinearMap.ker d0)
  let δ : C2 →ₗ[R] B1 := (d1.codRestrict (LinearMap.ker d0) h10).codRestrict B1 fun x => ⟨x, rfl⟩
  have hδ : Function.Surjective δ := by
    rintro ⟨⟨v, hv⟩, ⟨x, h⟩⟩
    exact ⟨x, Subtype.ext (Subtype.ext h)⟩
  let κ0 : (B1 →ₗ[R] R) →ₗ[R] HomCocycles d2 R R :=
    { toFun := fun g => ⟨g ∘ₗ δ, fun x => by
        have : δ (d2 x) = 0 := Subtype.ext (Subtype.ext (h21 x))
        rw [LinearMap.comp_apply, this, map_zero]⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let κ := π ∘ₗ κ0
  have hk2 : ∀ (g : B1 →ₗ[R] R) (g0 : LinearMap.ker d0 →ₗ[R] R), (∀ b : B1, g0 b.1 = g b) → κ g = 0 := fun g g0 h => by
    obtain ⟨g', hg'⟩ := ext_R hφ d0 g0
    refine (hπ _).2 ⟨g', fun x => ?_⟩
    show g (δ x) = _
    rw [← h, ← hg']
    rfl
  obtain ⟨a, r, n, e, y, z, ha, hB, hA, hy, hz, hgen⟩ := split B1
  let ρ : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0 := LinearMap.id - Fintype.linearCombination R y ∘ₗ e
  have hρ : ∀ w, e (ρ w) = 0 := fun w => by simp [ρ, lc_e hy]
  let t : LinearMap.ker d0 →ₗ[R] B1 := (a • ρ).codRestrict B1 fun w => hA _ (hρ w)
  have ht : ∀ b : B1, t b.1 = a • b := fun b => Subtype.ext (by
    show a • ρ b.1 = a • b.1
    simp [ρ, hB _ b.2])
  have hk3 : ∀ g, κ (a • g) = 0 := fun g => hk2 _ (g ∘ₗ t) fun b => by
    rw [LinearMap.comp_apply, ht, map_smul]; rfl
  let zB : Fin n → B1 := fun i => ⟨a • z i, hA _ (hz i)⟩
  let Φ : (B1 →ₗ[R] R) →ₗ[R] (Fin n → R ⧸ (Ideal.span {a} : Submodule R R)) :=
    LinearMap.pi fun i => (Ideal.span {a} : Submodule R R).mkQ ∘ₗ LinearMap.applyₗ (zB i)
  have hk4 : ∀ g, Φ g = 0 → κ g = 0 := fun g h0 => by
    have h1 : ∀ i, ∃ c, c * a = g (zB i) := fun i =>
      Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun h0 i))
    choose c hc using h1
    obtain ⟨u, hu⟩ := lift_inj (a • LinearMap.id : R →ₗ[R] R)
      (fun x y h => mul_left_cancel₀ ha h) (g ∘ₗ t) fun w => by
      obtain ⟨c', hc'⟩ := hgen _ (hρ w)
      have e1 : t w = ∑ i, c' i • zB i + a • ⟨_, hc'⟩ := Subtype.ext (by
        show a • ρ w = _
        simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, zB]
        have h3 : ∀ x, c' x • a • z x = a • c' x • z x := fun x => smul_comm _ _ _
        rw [smul_sub, Finset.smul_sum]
        simp only [h3]
        abel)
      refine ⟨∑ i, c' i * c i + g ⟨_, hc'⟩, ?_⟩
      have h4 : ∀ i, g (c' i • zB i) = a • (c' i * c i) := fun i => by
        rw [map_smul, ← hc, smul_eq_mul, smul_eq_mul]; ring
      have e2 : g (t w) = a • (∑ i, c' i * c i + g ⟨_, hc'⟩) := by
        rw [e1, map_add, map_sum, map_smul, smul_add, Finset.smul_sum]
        simp only [h4]
      exact e2.symm
    refine hk2 g u fun b => mul_left_cancel₀ ha ?_
    have := hu b.1
    rw [LinearMap.comp_apply, ht, map_smul] at this
    exact this
  have hle : LinearMap.ker Φ ≤ LinearMap.ker κ := fun g hg => hk4 g hg
  have hf : Module.Finite R ((B1 →ₗ[R] R) ⧸ LinearMap.ker Φ) := Module.Finite.equiv Φ.quotKerEquivRange.symm
  refine ⟨a, LinearMap.range κ, ha, ?_, ?_, fun f ⟨g, hg⟩ => ?_⟩
  · rw [← Submodule.range_liftQ _ κ hle]
    exact Module.Finite.iff_fg.1 (Module.Finite.range _)
  · rintro _ ⟨g, rfl⟩
    rw [← map_smul, hk3]
  · obtain ⟨g', hg'⟩ := fac_surj δ hδ f.1 fun x hx => hφ (by
      have h0 : d1 x = 0 := congrArg (fun v : B1 => v.1.1) hx
      rw [hg, h0, map_zero, map_zero])
    refine ⟨g', ?_⟩
    show π (κ0 g') = _
    congr 1
    exact Subtype.ext (LinearMap.ext hg')

theorem main (hφ : Function.Injective (algebraMap R K)) (d2 : C3 →ₗ[R] C2) (d1 : C2 →ₗ[R] C1) (d0 : C1 →ₗ[R] C0)
    (h21 : ∀ x, d1 (d2 x) = 0) (h10 : ∀ x, d0 (d1 x) = 0) [Module.Projective R C1] [Module.Projective R C0]
    [Module.Finite R (LinearMap.ker d1 ⧸ (LinearMap.range d2).submoduleOf (LinearMap.ker d1))]
    [Module.Finite R (LinearMap.ker d0 ⧸ (LinearMap.range d1).submoduleOf (LinearMap.ker d0))]
    (π : HomCocycles d2 R R →ₗ[R] Hm) (hs : Function.Surjective π) (hπ : ∀ f, π f = 0 ↔ ∃ g : C1 →ₗ[R] R, ∀ x, f.1 x = g (d1 x))
    (π' : HomCocycles d2 K K →ₗ[K] W) (hs' : Function.Surjective π')
    (hπ' : ∀ f, π' f = 0 ↔ ∃ g : C1 →ₗ[R] K, ∀ x, f.1 x = g (d1 x)) (pm : Hm →+ W)
    (hp : ∀ f f', (∀ x, f'.1 x = algebraMap R K (f.1 x)) → pm (π f) = π' f') :
    ∃ (r : ℕ) (E : W ≃ₗ[K] (Fin r → K)) (a : R), a ≠ 0 ∧ Module.Finite R Hm ∧
      (∀ x i, E (pm x) i ∈ (algebraMap R K).range) ∧
      (∀ ρ : Fin r → R, ∃ x, ∀ i, E (pm x) i = algebraMap R K (ρ i)) ∧ ∀ x, pm x = 0 → a • x = 0 := by
  obtain ⟨a2, r, n2, e, y, z2, ha2, hB, hA, hy, -, -⟩ := split ((LinearMap.range d2).submoduleOf (LinearMap.ker d1))
  obtain ⟨E, hE⟩ := exists_cohomology_linearEquiv_pi hφ d2 d1 h21 π' hs' hπ' ha2 hB hA hy
  obtain ⟨a, S, ha, hfg, hS, hS'⟩ := kerFin (K := K) hφ d2 d1 d0 h21 h10 π hπ
  let tk : HomCocycles d2 R R → HomCocycles d2 K K := fun f => ⟨Algebra.linearMap R K ∘ₗ f.1, fun x => by
    rw [LinearMap.comp_apply, f.2 x, map_zero]⟩
  have htk : ∀ f, pm (π f) = π' (tk f) := fun f => hp f _ fun _ => rfl
  have hker : ∀ x, pm x = 0 → x ∈ S := fun x h0 => by
    obtain ⟨f, rfl⟩ := hs x
    rw [htk] at h0
    obtain ⟨g, hg⟩ := (hπ' _).1 h0
    exact hS' f ⟨g, hg⟩
  have hb : ∀ ρ : Fin r → R, ∃ x, ∀ i, E (pm x) i = algebraMap R K (ρ i) := fun ρ => by
    obtain ⟨f, hf⟩ := ext_R hφ d1 (Fintype.linearCombination R ρ ∘ₗ e)
    have hc : ∀ x, f (d2 x) = 0 := fun x => by
      have e1 := hf ⟨d2 x, h21 x⟩
      rw [LinearMap.comp_apply, hB _ ⟨x, rfl⟩, map_zero] at e1
      exact e1
    refine ⟨π ⟨f, hc⟩, fun i => ?_⟩
    rw [htk, hE]
    show algebraMap R K (f (y i).1) = _
    rw [hf, LinearMap.comp_apply, hy, lc_y]
  have hlin : ∀ (c : R) x, pm (c • x) = algebraMap R K c • pm x := fun c x => by
    obtain ⟨f, rfl⟩ := hs x
    rw [← map_smul, htk, htk, ← map_smul]
    congr 1
    exact Subtype.ext (LinearMap.ext fun v => by
      show algebraMap R K (c * f.1 v) = algebraMap R K c * algebraMap R K (f.1 v)
      rw [map_mul])
  have ha' : ∀ x i, E (pm x) i ∈ (algebraMap R K).range := fun x i => by
    obtain ⟨f, rfl⟩ := hs x
    rw [htk, hE]
    exact ⟨f.1 (y i).1, rfl⟩
  refine ⟨r, E, a, ha, ?_, ha', hb, fun x h => hS x (hker x h)⟩
  choose gen hgen using fun i : Fin r => hb (Pi.single i 1)
  have htop : S ⊔ Submodule.span R (Set.range gen) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    choose c hc using ha' x
    let u := ∑ i, c i • gen i
    have h0 : pm (x - u) = 0 := by
      refine E.injective ?_
      rw [map_zero]
      funext i
      simp only [u, map_sub, map_sum, hlin, Pi.zero_apply, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        hgen, smul_eq_mul]
      rw [← hc i, sub_eq_zero]
      simp [Pi.single_apply]
    rw [show x = (x - u) + u by abel]
    exact Submodule.add_mem_sup (hker _ h0) (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨htop ▸ hfg.sup (Submodule.fg_span (Set.finite_range gen))⟩
end DerivedPatching.UniversalCoefficients
end
end
section

open MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.UniversalCoefficients

theorem vec {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] [IsArtinian T M] [IsNoetherian T M] (m : Ideal T)
    [m.IsMaximal] (hm : ∀ t, (∀ x : M, t • x = 0) → t ∈ m) : ∃ x : M, x ≠ 0 ∧ ∀ t ∈ m, t • x = 0 := by
  classical
  let f : ℕ →o (Submodule T M)ᵒᵈ := ⟨fun n => OrderDual.toDual (m ^ n • ⊤), fun a b h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  have h1 : (m ^ n • ⊤ : Submodule T M) = m ^ (n + 1) • ⊤ := hn (n + 1) (Nat.le_succ n)
  have hfg : (m ^ n • ⊤ : Submodule T M).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hk⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m _ hfg (by
    rw [← Submodule.mul_smul, ← pow_succ']; exact h1.le)
  have hsm : s ∉ m := fun h =>
    (Ideal.ne_top_iff_one m).1 (Ideal.IsPrime.ne_top inferInstance) (by simpa using m.sub_mem h hs)
  have hex : ∃ k, ∀ y ∈ (m ^ k • ⊤ : Submodule T M), s • y = 0 := ⟨n, hk⟩
  have hk0 := Nat.find_spec hex
  obtain ⟨k, hk1⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hsm (hm s fun x => ?_)
    rw [h0] at hk0
    exact hk0 x (by simp)
  have hmin := Nat.find_min hex (m := k) (by omega)
  simp only [not_forall] at hmin
  obtain ⟨y, hy, hy0⟩ := hmin
  refine ⟨s • y, hy0, fun t ht => ?_⟩
  rw [smul_comm]
  rw [hk1] at hk0
  refine hk0 _ ?_
  rw [pow_succ', Submodule.mul_smul]
  exact Submodule.smul_mem_smul ht hy

variable {R K I Hm W : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
  [AddCommGroup Hm] [Module (MvPolynomial I R) Hm] [AddCommGroup W] [Module (MvPolynomial I K) W]

theorem eig_eval {x : W} {u : I → K} (hx : ∀ w : I, (X w : MvPolynomial I K) • x = (C (u w) : MvPolynomial I K) • x) (g : MvPolynomial I K) :
    g • x = (C (eval u g) : MvPolynomial I K) • x := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
  | mul_X p w hp =>
    rw [mul_comm, mul_smul, hp, smul_comm, hx, map_mul, eval_X, map_mul, mul_smul, smul_comm]

section
variable (pm : Hm →+ W) (hp : ∀ (t : MvPolynomial I R) x, pm (t • x) = map (algebraMap R K) t • pm x) {r : ℕ}
  (E : W ≃+ (Fin r → K)) (hE : ∀ k w, E ((C k : MvPolynomial I K) • w) = k • E w)
  (hB : ∀ ρ : Fin r → R, ∃ x, ∀ i, E (pm x) i = algebraMap R K (ρ i))
include hE hB

theorem ex_b (i : Fin r) : ∃ h, pm h = E.symm (Pi.single i 1) := by
  obtain ⟨x, hx⟩ := hB (Pi.single i 1)
  refine ⟨x, (AddEquiv.eq_symm_apply _).2 (funext fun k => ?_)⟩
  rw [hx, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

omit hB in
theorem kill_all {g : MvPolynomial I K} (h : ∀ i : Fin r, g • E.symm (Pi.single i 1) = 0) (w : W) : g • w = 0 := by
  have e : w = ∑ i, (C (E w i) : MvPolynomial I K) • E.symm (Pi.single i 1) := E.injective (by
    rw [map_sum]
    simp only [hE, AddEquiv.apply_symm_apply]
    funext k
    simp [Finset.sum_apply, Pi.single_apply])
  rw [e, Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, h, smul_zero]

include hp in
theorem fwd {f : MvPolynomial I R} (hf : ∀ x : Hm, f • x = 0) {x : W} (hx0 : x ≠ 0) {u : I → K}
    (hx : ∀ w : I, (X w : MvPolynomial I K) • x = (C (u w) : MvPolynomial I K) • x) :
    eval₂ (algebraMap R K) u f = 0 := by
  have h1 : map (algebraMap R K) f • x = 0 := kill_all E hE (fun i => by
    obtain ⟨h, e⟩ := ex_b pm E hE hB i
    rw [← e, ← hp, hf, map_zero]) x
  rw [eig_eval hx, eval_map] at h1
  by_contra hc
  refine hx0 ?_
  have h2 := congrArg (fun v => (C (eval₂ (algebraMap R K) u f)⁻¹ : MvPolynomial I K) • v) h1
  simp only [smul_smul, ← C_mul, smul_zero, inv_mul_cancel₀ hc, C_1, one_smul] at h2
  exact h2

include hp in
theorem ann_le (hφ : Function.Injective (algebraMap R K))
    (hA : ∀ x i, E (pm x) i ∈ (algebraMap R K).range) {a : R} (ha : a ≠ 0)
    (hker : ∀ x, pm x = 0 → (C a : MvPolynomial I R) • x = 0) (u : I → K)
    (hf : ∀ f : MvPolynomial I R, (∀ x : Hm, f • x = 0) → eval₂ (algebraMap R K) u f = 0)
    (g : MvPolynomial I K) (hg : ∀ w : W, g • w = 0) : eval u g = 0 := by
  have := inj_K (R := R) (K := K) hφ
  let b : Fin r → W := fun i => E.symm (Pi.single i 1)
  let μK : MvPolynomial I K →ₗ[K] (Fin r × Fin r → K) :=
    { toFun := fun g p => E (g • b p.1) p.2
      map_add' := fun p q => funext fun i => by simp only [add_smul, map_add, Pi.add_apply]
      map_smul' := fun c p => funext fun i => by
        simp only [smul_eq_C_mul, mul_smul, hE, RingHom.id_apply, Pi.smul_apply] }
  have hmap : ∀ (c : R) (t : MvPolynomial I R), map (algebraMap R K) (c • t) = algebraMap R K c • map (algebraMap R K) t :=
    fun c t => by rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  let μ : MvPolynomial I R →ₗ[R] (Fin r × Fin r → K) :=
    { toFun := fun t => μK (map (algebraMap R K) t)
      map_add' := fun p q => by rw [map_add, map_add]
      map_smul' := fun c p => by
        rw [hmap, map_smul, RingHom.id_apply, algebraMap_smul] }
  have hμ : ∀ t, μ t = 0 → (aeval u : MvPolynomial I R →ₐ[R] K).toLinearMap t = 0 := fun t h0 => by
    have h1 : ∀ w : W, map (algebraMap R K) t • w = 0 := kill_all E hE fun i =>
      E.injective (by rw [map_zero]; exact funext fun k => congrFun h0 (i, k))
    have h2 := hf (C a * t) fun x => by
      rw [mul_smul]
      exact hker _ (by rw [hp, h1])
    rw [eval₂_mul, eval₂_C] at h2
    exact (mul_eq_zero.1 h2).resolve_left ((map_ne_zero_iff _ hφ).2 ha)
  obtain ⟨ψ, hψ⟩ := fac μ _ hμ
  let c : Fin r × Fin r → K := fun p => ψ (Pi.single p 1)
  let ψK : (Fin r × Fin r → K) →ₗ[K] K :=
    { toFun := fun A => ∑ p, A p * c p
      map_add' := fun A B => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun e A => by simp [mul_assoc, Finset.mul_sum] }
  have hψK : ∀ t, ψK (μ t) = ψ (μ t) := fun t => by
    have h1 : ∀ p, μ t p ∈ (algebraMap R K).range := fun p => by
      obtain ⟨h, e⟩ := ex_b pm E hE hB p.1
      have e2 : μ t p = E (pm (t • h)) p.2 := by
        rw [hp, e]; rfl
      rw [e2]
      exact hA _ _
    choose A0 hA0 using h1
    have h2 : μ t = ∑ p, A0 p • (Pi.single p 1 : Fin r × Fin r → K) := by
      conv_lhs => rw [← Finset.univ_sum_single (μ t)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hA0 p]
      funext q
      by_cases hq : q = p
      · subst hq; simp [Algebra.smul_def]
      · simp [Pi.single_eq_of_ne hq]
    have h3 : ψK (μ t) = ∑ p, algebraMap R K (A0 p) * c p := Finset.sum_congr rfl fun p _ => by rw [hA0]
    rw [h3]
    conv_rhs => rw [h2]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, Algebra.smul_def]
  have hall : ∀ g : MvPolynomial I K, ψK (μK g) = eval u g := fun g => by
    induction g using MvPolynomial.induction_on' with
    | monomial m e =>
      have e1 : monomial m e = e • map (algebraMap R K) (monomial m 1 : MvPolynomial I R) := by
        rw [map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
      have e2 := (hψK (monomial m 1)).trans ((hψ (monomial m 1)).trans (aeval_def _ _))
      rw [e1, map_smul, map_smul, smul_eval, eval_map, smul_eq_mul]
      exact congrArg (e * ·) e2
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  rw [← hall]
  have : μK g = 0 := funext fun p => by
    show E (g • b p.1) p.2 = 0
    rw [hg, map_zero]
    rfl
  rw [this, map_zero]

include hp in
theorem eigensystem_iff_hecke_algebra_point (hφ : Function.Injective (algebraMap R K))
    (hA : ∀ x i, E (pm x) i ∈ (algebraMap R K).range) {a : R} (ha : a ≠ 0)
    (hker : ∀ x, pm x = 0 → (C a : MvPolynomial I R) • x = 0) (u : I → K) :
    (∃ x : W, x ≠ 0 ∧ ∀ w : I, (X w : MvPolynomial I K) • x = (C (u w) : MvPolynomial I K) • x) ↔
      ∀ f : MvPolynomial I R, (∀ x : Hm, f • x = 0) → eval₂ (algebraMap R K) u f = 0 := by
  refine ⟨fun ⟨x, h0, hx⟩ f hf => fwd pm hp E hE hB hf h0 hx, fun hf => ?_⟩
  have hJ := ann_le pm hp E hE hB hφ hA ha hker u hf
  let m : Ideal (MvPolynomial I K) := RingHom.ker (eval u)
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun k => ⟨C k, eval_C _⟩
  let _ : Module K W := Module.compHom W (C : K →+* MvPolynomial I K)
  have : IsScalarTower K (MvPolynomial I K) W := ⟨fun c t x => by
    show (c • t) • x = (C c : MvPolynomial I K) • t • x
    rw [smul_eq_C_mul, mul_smul]⟩
  let E' : W ≃ₗ[K] (Fin r → K) := { E with map_smul' := fun c w => hE c w }
  have : FiniteDimensional K W := Module.Finite.equiv E'.symm
  have : IsArtinian (MvPolynomial I K) W := isArtinian_of_tower K inferInstance
  have : IsNoetherian (MvPolynomial I K) W := isNoetherian_of_tower K inferInstance
  obtain ⟨x, h0, hx⟩ := vec m fun t ht => hJ t ht
  refine ⟨x, h0, fun w => sub_eq_zero.1 ?_⟩
  rw [← sub_smul]
  exact hx _ (by simp [m, RingHom.mem_ker])
end
end DerivedPatching.UniversalCoefficients
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
structure Rsi (F : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  cm : CM (kp F) F
  fd : FiniteDimensional ℚ_[l] E
  big : 5 < l
  reps : GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  split : ∀ P ∈ T, Spl F P
  inv : ∀ P ∈ T, ∀ s ∈ Gal (kp F), ¬ GreenbergWilesCohomology.Out F T (s • P)
  ovr : Over E (Gal F) ρb
  det : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P ρb
  irr : Irr (Gal F ⊓ Gal (cyc l)) ρb
  zeta : ∃ g ∈ Gal F, g ∉ Gal (cyc l)
  eig : ∀ g ∈ Gal F, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range
def TaylorWilesData.In {F : Fld} {q : ℕ} (Q : TaylorWilesData F E q) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (N : ℕ) : Prop :=
  Q.Ok Set.univ ρb N ∧ ∀ i, GreenbergWilesCohomology.Out F T (Q.P i) ∧ Spl F (Q.P i)
structure IsTaylorWilesLift (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) {q : ℕ} (Q : Fin q → Ideal Zb) (N : ℕ) (A : CompleteNoetherianLocalAlgebra E)
    (r : Rep 2 A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) r
  det : ∀ g ∈ Gal F, algebraMap _ A.R (integralCyclotomicChar E g) * (r g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → (∀ i, ¬ Same F (Q i) P) → Unram F P r
  com : ∀ i, ∀ g ∈ loc F (Q i), ∀ h ∈ loc F (Q i), r g * r h = r h * r g
  ord : ∀ i, ∀ g ∈ Ine (Q i) ⊓ Gal F, r g ^ l ^ N = 1
def UnG (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) {q : ℕ} (Q : Fin q → Ideal Zb) (N : ℕ) (R : CompleteNoetherianLocalAlgebra E)
    (r : Rep 2 R.R) : Prop := IsTaylorWilesLift F T ρb Q N R r ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R), IsTaylorWilesLift F T ρb Q N A σ →
  ∃! f : R.R →ₐ[OE E] A.R, ∃ β, One A β ∧ ∀ g ∈ Gal F, push (f : R.R →+* A.R) r g = cj β σ g
structure IsUnramifiedCharacterWithFrobenius (F : Fld) (P : Ideal Zb) (A : CompleteNoetherianLocalAlgebra E) (χ : G → A.Rˣ) (t : A.R) : Prop where
  hom : IsHom (loc F P) χ
  ine : ∀ g ∈ Ine P ⊓ Gal F, χ g = 1
  frob : ∀ φ, IsFrob F P φ → (χ φ : A.R) = t
  cont : ∀ n : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc F P, g ∈ Gal N → (χ g : A.R) - 1 ∈ maximalIdeal A.R ^ n
def ClassifiesUnramifiedTwist (F : Fld) (P : Ideal Zb) {Rv : CompleteNoetherianLocalAlgebra E} (ρv : Rep 2 Rv.R) (B : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 B.R) (γ : GL (Fin 2) B.R)
    (t : B.R) (f : Rv.R →ₐ[OE E] B.R) : Prop := ∃ χ, IsUnramifiedCharacterWithFrobenius F P B χ t ∧
  ∀ g ∈ loc F P, push (f : Rv.R →+* B.R) ρv g = χ g • cj γ σ g
def Frd (F : Fld) {T : Finset (Ideal Zb)} {Rv : T → CompleteNoetherianLocalAlgebra E} (ρv : ∀ P, Rep 2 (Rv P).R) (R : CompleteNoetherianLocalAlgebra E) (r : Rep 2 R.R)
    {h₀ : ℕ} (e : T × Fin 2 × Fin 2 ≃ Fin h₀) (f : ∀ P, (Rv P).R →ₐ[OE E] (psC R h₀).R) : Prop :=
  ∀ P : T, ∃ γ : GL (Fin 2) (psC R h₀).R, (γ.val = 1 + Matrix.of fun i j => MvPowerSeries.X (e (P, i, j))) ∧
    ClassifiesUnramifiedTwist F P.1 (ρv P) (psC R h₀) (push (constPowerSeriesAlgHom R h₀ : R.R →+* _) r) γ γ.val.det (f P)
abbrev sl2 (k : Type) [Field k] : Type := LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
structure AdjointTraceZero₂ (E : Cf l) (F : Fld) (ρb : Rep 2 (kl l)) : Type 1 where
  k : Type
  [fld : Field k]
  ι : k →+* kl l
  rng : ι.range = (rs E).range
  ρ : Rep 2 k
  ρ_eq : ∀ g ∈ Gal F, push ι ρ g = ρb g
  e : G → k
  e_eq : ∀ g, ι (e g) = rs E (integralCyclotomicChar E g)
  a : G → sl2 k ≃ₗ[k] sl2 k
  a' : G → sl2 k ≃ₗ[k] sl2 k
  B : sl2 k →ₗ[k] sl2 k →ₗ[k] k
  B_eq : ∀ X Y, B X Y = (X.1 * Y.1).trace
  inn : ∀ g ∈ Gal F, ∀ X, (a g X).1 = (ρ g).val * X.1 * (ρ g)⁻¹.val
  tw : ∀ g ∈ Gal F, ∀ X, a' g X = e g • a g X
attribute [instance] AdjointTraceZero₂.fld
def AdjointTraceZero₂.Prj {F : Fld} {ρb : Rep 2 (kl l)} (D : AdjointTraceZero₂ E F ρb) {q : ℕ} (Q : Fin q → Ideal Zb) (e : Ideal Zb → sl2 D.k) :
    Prop := ∀ i, (∀ g ∈ loc F (Q i), D.a g (e (Q i)) = e (Q i)) ∧
      ∀ X, (∀ g ∈ loc F (Q i), D.a g X = X) → ∃ t : D.k, X = t • e (Q i)
def HasDistinctEigenvalues {k : Type} [Field k] (x : GL (Fin 2) k) : Prop := x.val.trace ^ 2 ≠ 4 * x.val.det
def AdjointTraceZero₂.HasEnormousImage {F : Fld} {ρb : Rep 2 (kl l)} (D : AdjointTraceZero₂ E F ρb) : Prop := ∀ (N : ℕ) (s : G), ModularityOverCMFields.InducesComplexConjugation F s →
  (∃ σ ∈ Gal F ⊓ Gal (cyc (l ^ N)), HasDistinctEigenvalues (D.ρ σ) ∧ HasDistinctEigenvalues (D.ρ (s * σ * s⁻¹))) ∧
  ∀ c ∈ GreenbergWilesCohomology.Z1 F D.a', (¬ ∃ m, ∀ g : Gal F, c g = D.a' g m - m) →
    ∃ σ : Gal F, σ.1 ∈ Gal (cyc (l ^ N)) ∧ HasDistinctEigenvalues (D.ρ σ) ∧ HasDistinctEigenvalues (D.ρ (s * σ * s⁻¹)) ∧ ((D.ρ σ).val * (c σ).1).trace ≠ 0
structure GaloisCohomologySetupCM (l : ℕ) (F₀ F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
    (B : M →ₗ[k] M' →ₗ[k] k) (T : Finset (Ideal Zb)) : Prop where
  prime : l.Prime
  odd : l ≠ 2
  cm : CM F₀ F
  fin : Finite k
  char : (l : k) = 0
  fd : Module.Finite k M
  fd' : Module.Finite k M'
  hom : IsHom (Gal F) a
  hom' : IsHom (Gal F) a'
  sm : LocalLiftingRing.Sm (Gal F) a
  left : ∀ m, (∀ m', B m m' = 0) → m = 0
  right : ∀ m', (∀ m, B m m' = 0) → m' = 0
  tw : ∀ g ∈ Gal F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l = 1 → g ζ = ζ ^ n) → ∀ m m', B (a g m) (a' g m') = (n : k) * B m m'
  reps : GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  unr : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g ∈ Ine P ⊓ Gal F, a g = 1
  split : ∀ P ∈ T, loc F₀ P ≤ Gal F
  inv : ∀ P ∈ T, ∀ s ∈ Gal F₀, ¬ GreenbergWilesCohomology.Out F T (s • P)
def LcA (F : Fld) (ρb : Rep 2 (kl l)) (P : Ideal Zb) (τ : G) (c : (OE E)ˣ) (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) : Prop :=
  if (l : Zb) ∈ P then LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A σ else (σ τ).val.charpoly =
    (Polynomial.X - Polynomial.C (algebraMap (OE E) A.R c)) * (Polynomial.X - Polynomial.C (algebraMap (OE E) A.R ↑c⁻¹))
def LcP (F : Fld) (P : Ideal Zb) (τ : G) (σ : Rep 2 (Ol l)) : Prop :=
  if (l : Zb) ∈ P then TameTaylorWilesSystems.Box 2 1 F P σ else ((σ τ).val - 1) ^ 2 = 0

namespace G
def Univ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (q N : ℕ)
  (Q : Fin q → Ideal Zb), Rsi F T E ρb → (∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i)) → (∀ i, ∀ g ∈ loc F (Q i), ∀ h ∈ loc F (Q i),
    ρb g * ρb h = ρb h * ρb g) → (∃ R : CompleteNoetherianLocalAlgebra E, ∃ r, UnG F T ρb Q N R r) ∧
  ∀ (R : CompleteNoetherianLocalAlgebra E) r, UnG F T ρb Q N R r → IsTopologicallyGeneratedBy R {t | ∃ g ∈ Gal F, t = (r g).val.trace}
def Dens : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (B : Finset ℕ) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E)
  (r : Rep 2 R.R), CM (kp F) F → IsLift E (Gal F) ρb (maximalIdeal R.R) r →
  IsTopologicallyGeneratedBy R {t | ∃ g ∈ Gal F, t = (r g).val.trace} →
  IsTopologicallyGeneratedBy R {t | ∃ P φ, P.IsMaximal ∧ Off B P ∧ Spl F P ∧ IsFrob F P φ ∧ t = (r φ⁻¹).val.trace}
def FrmEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld), FiniteDimensional ℚ F → FiniteDimensional ℚ_[l] E →
  (∀ (P : Ideal Zb) (A : CompleteNoetherianLocalAlgebra E) (t : A.R), P.IsMaximal → t - 1 ∈ maximalIdeal A.R → (∃ χ, IsUnramifiedCharacterWithFrobenius F P A χ t) ∧
    ∀ χ χ', IsUnramifiedCharacterWithFrobenius F P A χ t → IsUnramifiedCharacterWithFrobenius F P A χ' t → ∀ g ∈ loc F P, χ g = χ' g) ∧
  ∀ (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (R : CompleteNoetherianLocalAlgebra E) (r : Rep 2 R.R) (h₀ : ℕ)
    (e : T × Fin 2 × Fin 2 ≃ Fin h₀), (∀ P ∈ T, P.IsMaximal) → AreUniversalLocalLifts F ρb Rv ρv →
    IsLift E (Gal F) ρb (maximalIdeal R.R) r → ∃ f, Frd F ρv R r e f
def AdEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)),
  Rsi F T E ρb → Nonempty (AdjointTraceZero₂ E F ρb) ∧ ∀ D : AdjointTraceZero₂ E F ρb, GaloisCohomologySetupCM l (kp F) F D.k _ _ D.a D.a' D.B T ∧
    finrank D.k (sl2 D.k) = 3 ∧ ∀ (q N : ℕ) (Q : TaylorWilesData F E q), Q.In T ρb N →
      GreenbergWilesCohomology.Reps (kp F) (Finset.univ.image Q.P) ∧ (Finset.univ.image Q.P).card = q ∧ ∀ i,
        loc F (Q.P i) ≤ Gal (cyc (l ^ 2)) ∧ (∀ g ∈ loc F (Q.P i), ∀ h ∈ loc F (Q.P i), ρb g * ρb h = ρb h * ρb g) ∧
        ∀ s ∈ Gal (kp F), ∀ g ∈ loc F (s • Q.P i), ∃ n : ℕ, ¬ l ∣ n ∧ D.a g ^ n = 1
def GWc : Prop := ∀ (l : ℕ) (F₀ F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
  (B : M →ₗ[k] M' →ₗ[k] k) (T Q : Finset (Ideal Zb)) (e : Ideal Zb → M),
  GaloisCohomologySetupCM l F₀ F k M M' a a' B T → GreenbergWilesCohomology.Reps F₀ Q → (∀ P ∈ Q, GreenbergWilesCohomology.Out F T P ∧ loc F₀ P ≤ Gal F) →
  (∀ P ∈ Q, loc F P ≤ Gal (cyc (l ^ 2))) → (∀ P ∈ Q, ∀ g ∈ loc F P, a g (e P) = e P) →
  (∀ P ∈ Q, ∀ s ∈ Gal F₀, ∀ g ∈ loc F (s • P), ∃ n : ℕ, ¬ l ∣ n ∧ a g ^ n = 1) →
  Module.Finite k (Submodule.span k (GreenbergWilesCohomology.FramedCocycles F a T Q e)) ∧
  Module.Finite k (Submodule.span k (GreenbergWilesCohomology.DualSelmerCocycles₃ F a' T Q fun P => B (e P))) ∧
  finrank k (Submodule.span k (GreenbergWilesCohomology.FramedCocycles F a T Q e)) + finrank ℚ F₀ * finrank k M ≤
    finrank k (Submodule.span k (GreenbergWilesCohomology.DualSelmerCocycles₃ F a' T Q fun P => B (e P))) + Q.card
def TaylorWilesDataExist₄ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l))
  (D : AdjointTraceZero₂ E F ρb) (q N : ℕ) (B : Finset ℕ), Rsi F T E ρb → D.HasEnormousImage →
  Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T ∅ fun _ => 0)) →
  finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T ∅ fun _ => 0)) ≤ q →
  ∃ (Q : TaylorWilesData F E q) (e : Ideal Zb → sl2 D.k), Q.In T ρb N ∧ (∀ i, Off B (Q.P i)) ∧ D.Prj Q.P e ∧
    finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P))) ≤ 3
def EnA : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l))
  (D : AdjointTraceZero₂ E F ρb), Rsi F T E ρb → 11 < l → ModularityOverCMFields.ImA F ρb → D.HasEnormousImage
def EnormousImage : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l))
  (D : AdjointTraceZero₂ E F ρb), Rsi F T E ρb → 11 < l → Lrg 5 l F → ModularityOverCMFields.ImB F ρb → D.HasEnormousImage
def Gen : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l))
  (D : AdjointTraceZero₂ E F ρb) (q N g h₀ : ℕ) (Q : TaylorWilesData F E q) e (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (R : CompleteNoetherianLocalAlgebra E) r
  (ε : T × Fin 2 × Fin 2 ≃ Fin h₀) f, Rsi F T E ρb → Q.In T ρb N → D.Prj Q.P e → AreUniversalLocalLifts F ρb Rv ρv →
  UnG F T ρb Q.P N R r → Frd F ρv R r ε f →
  Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.a T (Finset.univ.image Q.P) e)) →
  finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.a T (Finset.univ.image Q.P) e)) ≤ g + 3 →
  ∃ x : Fin g → (psC R h₀).R, (∀ i, x i ∈ maximalIdeal _) ∧
    maximalIdeal (psC R h₀).R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam _
def DiamondCharactersExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (φ : G) (ρb : Rep 2 (kl l)) (α β : OE E)
  (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), FiniteDimensional ℚ F → FiniteDimensional ℚ_[l] E → P.IsMaximal → (l : Zb) ∉ P →
  IsFrob F P φ → Rgl F ρb P α β → Unram F P ρb → IsLift E (loc F P) ρb (maximalIdeal A.R) r →
  ((∀ g ∈ loc F P, ∀ h ∈ loc F P, r g * r h = r h * r g) ↔ ∃ d₁ d₂, LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β A r d₁ d₂) ∧
  ∀ d₁ d₂, LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β A r d₁ d₂ →
    (∀ g ∈ Ine P ⊓ Gal F, ∀ n : ℕ, r g ^ n = 1 ↔ d₁ g ^ n = 1 ∧ d₂ g ^ n = 1) ∧
    (∀ g ∈ Ine P ⊓ Gal F, (r g).val.det = d₁ g * d₂ g) ∧
    (∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l F P τ → r τ = 1 → Unram F P r) ∧
    ∀ (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (γ : GL (Fin 2) B.R) (σ : Rep 2 B.R) d₁' d₂', One B γ →
      (∀ g ∈ loc F P, push (f : A.R →+* B.R) r g = cj γ σ g) → LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β B σ d₁' d₂' →
      ∀ g ∈ Ine P ⊓ Gal F, f (d₁ g) = d₁' g ∧ f (d₂ g) = d₂' g
def DiscreteLogarithmsExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (w : TameTaylorWilesSystems.Pl F) (P : Ideal Zb) (N : ℕ),
  TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → loc F P ≤ Gal (cyc (l ^ N)) → Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ N] ∧
  (∃ τ, TameTaylorWilesSystems.GeneratesProLInertia l F P τ) ∧ (∀ g ∈ Ine P ⊓ Gal F, Valued.v (TameTaylorWilesSystems.rc w P g) = 1) ∧
  ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l F P τ → ∃ lg : TameTaylorWilesSystems.Fv w → ZMod (l ^ N), lg (TameTaylorWilesSystems.rc w P τ) = 1 ∧
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → lg (x * y) = lg x + lg y) ∧ ∀ x, Valued.v (x - 1) < 1 → lg x = 0
def Loc : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l))
  (τ : G) (c : (OE E)ˣ) (σ₀ : Rep 2 (Ol l)), Lrg C l F → FiniteDimensional ℚ F → FiniteDimensional ℚ_[l] E →
  P.IsMaximal → ((l : Zb) ∈ P → Large E F P) → Over E (loc F P) ρb → σ₀ ∈ Lifts (loc F P) ρb → LcP F P τ σ₀ → ((l : Zb) ∉ P →
    loc F P ≤ Gal (cyc l) ∧ (∀ g ∈ loc F P, ρb g = 1) ∧ TameTaylorWilesSystems.GeneratesProLInertia l F P τ ∧ c ^ l = 1 ∧ c ≠ 1) →
  ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (I : Bool → Ideal Rv.R) (e : ℕ), IsUniv E (loc F P) ρb Rv ρv ∧
    (∀ k, quotientKrullDim Rv (I k ⊔ lam _) ≤ e) ∧ IsGeometricallyIrreducibleSet _ (V _ (I false)) ∧ quotientKrullDim Rv (van _ (V _ (I false)) ⊔ lam _) ≤ e ∧
    (∀ y ∈ V _ (I true), IharaAvoidanceHypotheses Rv (I true) (van _ (V _ (I false))) e y) ∧ (e ≤ 4 + if (l : Zb) ∈ P then 1 else 0) ∧
    (∀ (y : Pt Rv) σ, IsPt (loc F P) ρv (y : Rv.R →+* Ql l) σ → LcP F P τ σ → y ∈ V _ (I true)) ∧
    ∀ k (A B : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (j : A.R →ₐ[OE E] B.R) γ t f, IsLift E (loc F P) ρb (maximalIdeal A.R) σ →
      LcA F ρb P τ (if k then 1 else c) A σ → One B γ → t - 1 ∈ maximalIdeal B.R →
      ClassifiesUnramifiedTwist F P ρv B (push (j : A.R →+* B.R) σ) γ t f → I k ≤ RingHom.ker f
end G
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching
section
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
def PGL2IwahoriSystem.cx (Y : PGL2IwahoriSystem S D c I ϖ) : Cx (MvPolynomial I S) where
  X j := (ArithmeticGroupCohomology.cochains Y.a S (ArithmeticGroupCohomology.rationalToAdelicPGL F)).X j
  d j := ((ArithmeticGroupCohomology.cochains Y.a S (ArithmeticGroupCohomology.rationalToAdelicPGL F)).d j (j + 1)).hom
  sq j v := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]; rfl
def PGL2IwahoriSystem.PrimaryCohomologyAnnihilator₂ (Y : PGL2IwahoriSystem S D c I ϖ) (𝔪 : Ideal (MvPolynomial I S)) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) :
    Set (MvPolynomial I S) := {f | ∀ x ∈ PrimaryPart 𝔪 (Y.H N j), f • x = 0}
end
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
def EigensystemOccursBounded {W : Type} (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))) (u : W → Ql l) (j : ℕ) : Prop :=
  ∃ b < (1 : ℝ), ∀ r, ∀ f ∈ 𝔞 j r, ‖aeval u f‖ ≤ b ^ r
namespace B
def ComplexProFree : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Type) [CommRing S] [IsNoetherianRing S]
  (D : Finset (AdelicSymplecticBasics.Pl F)) c (I : Set (AdelicSymplecticBasics.Pl F)) ϖ (Y : PGL2IwahoriSystem S D c I ϖ), Y.cx.HasProductTerms (C : S →+* MvPolynomial I S) ∧
  (∀ (𝔟 : Ideal S) j, Nonempty (Y.cx.H (𝔟.map (C : S →+* MvPolynomial I S)) j ≃ₗ[MvPolynomial I S] Y.H (S ⧸ 𝔟) j)) ∧
  ∀ c' (Y' : PGL2IwahoriSystem S D c' I ϖ) (𝔟 : Ideal S), Tm D c ϖ → Tm D c' ϖ →
    (∀ w ∈ D, ∀ y, Valued.v y = 1 → c w y - c' w y ∈ 𝔟) → Y.cx.Eqv Y'.cx (𝔟.map (C : S →+* MvPolynomial I S))
def PrimaryPartLocalisation : Prop := ∀ (T : Type) [CommRing T] (K : Cx T) (𝔪 𝔟 : Ideal T) [𝔪.IsMaximal] (j : ℕ) (M : Type)
  [AddCommGroup M] [Module T M], Finite M → Nonempty (K.H 𝔟 j ≃ₗ[T] M) → Finite (K.LocalizedQuotientCohomology 𝔪 𝔟 j) ∧
  Nat.card (K.LocalizedQuotientCohomology 𝔪 𝔟 j) = Nat.card (PrimaryPart 𝔪 M) ∧ K.Ann 𝔪 𝔟 j = {f | ∀ x ∈ PrimaryPart 𝔪 M, f • x = 0}
def BCh : Prop := ∀ (F : Type) [Field F] [NumberField F] (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
  (D : Finset (AdelicSymplecticBasics.Pl F)) c c' (I I' : Set (AdelicSymplecticBasics.Pl F)) (h : I ⊆ I') ϖ (Y : PGL2IwahoriSystem S D c I ϖ) (Y' : PGL2IwahoriSystem S' D c' I' ϖ)
  (N N' : Type) [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S' N'] (u : N ≃+ N') (j : ℕ),
  Tm D c ϖ → Tm D c' ϖ → (∀ w ∈ D, ∀ y, Valued.v y = 1 → φ (c w y) = c' w y) → (∀ s x, u (s • x) = φ s • u x) →
  ∃ e : Y.H N j ≃+ Y'.H N' j, ∀ f x, e (f • x) = rename (Set.inclusion h) (map φ f) • e x
def OccurrenceTorsionToComplex : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F))
  (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (Y : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y' : PGL2IwahoriSystem ℂ D 1 I ϖ) (a : I → OE E) (u : I → Ql l) (j : ℕ),
  FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F → Lrg 5 l F → (∀ w, ‖u w - a w‖ < 1) →
  (EigensystemOccurs₂ (fun j r => Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j → Y'.Eig (fun w => ι (u w)) j) ∧
  (Y'.Eig (fun w => ι (u w)) j → EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j)
def EigenvaluesAreAlgebraicIntegers : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F))
  (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (Y' : PGL2IwahoriSystem ℂ D 1 I ϖ) (u : I → ℂ) (j : ℕ), ModularityOverCMFields.IsAdmissibleCMField F → Lrg 5 l F → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) →
  Y'.Eig u j → ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ w, ι.symm (u w) ∈ OE E
def Zpt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ : CompleteNoetherianLocalAlgebra E) (W : Type) (t : W → R₀.R) (δ j : ℕ)
  (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))) (u : W → Ql l), FiniteDimensional ℚ_[l] E → IsTopologicallyGeneratedBy R₀ (Set.range t) → (∀ w, u w ∈ E) →
  (∀ r, ∃ 𝔧 : Ideal R₀.R, Finite (R₀.R ⧸ 𝔧) ∧ ∀ f, aeval t f ∈ 𝔧 → f ^ δ ∈ 𝔞 j r) → EigensystemOccursBounded 𝔞 u j →
  EigensystemOccurs₂ 𝔞 u j ∧ ∃ z : Pt R₀, ∀ w, z (t w) = u w
def Low : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F))
  (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (q N r : ℕ) (Q : TaylorWilesData F E q) (ρb : Rep 2 (kl l)) c (a₀ a : I → OE E)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) c I ϖ) (j : ℕ), FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F →
  Lrg 5 l F → r ≤ N + 1 → (∀ w ∈ I, w ∉ D ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) → Q.Ok I ρb N → Tm (Q.lev D) c ϖ →
  Q.Ch N D I ρb 1 c a → (∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) → (∀ w : I, Trc ρb w.1 (a₀ w)) →
  ∃ e : PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
      maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
    ∀ f ∈ supported (OE E) {w : I | w.1 ∈ Q.off I}, ∀ x, e (map (algebraMap (OE E) (DiamondGroupRing E q N)) f • x) = f • e x
end B
end DerivedPatching
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace DerivedPatching.CohomologyModuloIdeal
section cx
variable {T : Type} [CommRing T] (K : Cx T)

theorem mem_span_smul {M : Type} [AddCommGroup M] [Module T M] {Q : T} {v : M} :
    v ∈ (Ideal.span {Q} : Ideal T) • (⊤ : Submodule T M) ↔ ∃ w, v = Q • w := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨w, _, e⟩ => ⟨w, e.symm⟩, fun ⟨w, e⟩ => ⟨w, trivial, e.symm⟩⟩

theorem B_d : ∀ j, ∀ b ∈ K.B j, K.d j b = 0
  | 0, b, h => by
    have : b = 0 := h
    simp [this]
  | j + 1, _, ⟨y, rfl⟩ => K.sq j y

theorem eq_zero_of_pow_smul_eq_zero_of_torsionFree₃ {P : T} {j : ℕ} (tf : ∀ v : K.X j, P • v = 0 → v = 0) (r : ℕ) (v : K.X j)
    (h : P ^ r • v = 0) : v = 0 := by
  induction r with
  | zero => simpa using h
  | succ r ih => exact ih (tf _ (by rw [smul_smul, ← pow_succ']; exact h))

theorem Z_bot {j : ℕ} {v : K.X j} : v ∈ K.Z ⊥ j ↔ K.d j v = 0 := by
  simp [Cx.Z]

theorem exists_coboundary_add_smul_cocycle {j : ℕ} {Q : T} (tf : ∀ v : K.X (j + 1), Q • v = 0 → v = 0) {v : K.X j} (hv : K.d j v = 0)
    (h : v ∈ K.B j ⊔ (Ideal.span {Q} : Ideal T) • (⊤ : Submodule T (K.X j))) :
    ∃ b ∈ K.B j, ∃ y, K.d j y = 0 ∧ v = b + Q • y := by
  obtain ⟨b, hb, q, hq, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨y, rfl⟩ := mem_span_smul.1 hq
  refine ⟨b, hb, y, tf _ ?_, rfl⟩
  rw [map_add, B_d K j b hb, zero_add, map_smul] at hv
  exact hv

theorem lift {j : ℕ} {Q g : T} (tf : ∀ v : K.X (j + 1), Q • v = 0 → v = 0)
    (h : ∀ x : K.H (Ideal.span {Q}) j, g • x = 0) (x : K.H ⊥ j) : ∃ y : K.H ⊥ j, g • x = Q • y := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hv0 := (Z_bot K).1 hv
  have hv1 : v ∈ K.Z (Ideal.span {Q}) j := by
    show K.d j v ∈ (Ideal.span {Q} : Ideal T) • (⊤ : Submodule T (K.X (j + 1)))
    rw [hv0]; exact zero_mem _
  have h1 := h (Submodule.Quotient.mk ⟨v, hv1⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨b, hb, y, hy, e⟩ := exists_coboundary_add_smul_cocycle K tf (v := g • v) (by rw [map_smul, hv0, smul_zero]) h1
  refine ⟨Submodule.Quotient.mk ⟨y, (Z_bot K).2 hy⟩, ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  show g • v - Q • y ∈ K.B j ⊔ _
  rw [e, add_sub_cancel_right]
  exact Submodule.mem_sup_left hb

theorem kill {j r c : ℕ} {P f : T} (tf : ∀ v : K.X (j + 1 + 1), P • v = 0 → v = 0)
    (hc : ∀ w, K.d (j + 1) w = 0 → P ^ r • w ∈ K.B (j + 1) → P ^ c • w ∈ K.B (j + 1))
    (hf : ∀ v, K.d j v = 0 → f • v ∈ K.B j) (x : K.H (Ideal.span {P ^ r}) j) :
    (P ^ c * f) • x = 0 := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw⟩ := mem_span_smul.1 (show K.d j v ∈ (Ideal.span {P ^ r} : Ideal T) • (⊤ : Submodule T (K.X (j + 1))) from hv)
  have hdw : K.d (j + 1) w = 0 := eq_zero_of_pow_smul_eq_zero_of_torsionFree₃ K tf r _ (by
    rw [← map_smul, ← hw]; exact K.sq j v)
  obtain ⟨y, hy⟩ := hc w hdw ⟨v, hw⟩
  have hv' : K.d j (P ^ c • v - P ^ r • y) = 0 := by
    rw [map_sub, map_smul, map_smul, hw, hy, smul_comm, sub_self]
  have h1 := hf _ hv'
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show (P ^ c * f) • v ∈ K.B j ⊔ _
  have e : (P ^ c * f) • v = f • (P ^ c • v - P ^ r • y) + P ^ r • (f • y) := by
    rw [smul_sub, sub_add, smul_comm (P ^ r) f, sub_self, sub_zero, smul_smul, mul_comm]
  rw [e]
  exact add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right (mem_span_smul.2 ⟨_, rfl⟩))
end cx

theorem bdd {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [IsNoetherian A M] (a : A) :
    ∃ c, ∀ r (x : M), a ^ r • x = 0 → a ^ c • x = 0 := by
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian A M›
    ⟨fun n => Submodule.torsionBy A M (a ^ n), monotone_nat_of_le_succ fun n x hx => by
      rw [Submodule.mem_torsionBy_iff] at hx ⊢
      rw [pow_succ', mul_smul, hx, smul_zero]⟩
  refine ⟨c, fun r x h => ?_⟩
  rcases le_total c r with hr | hr
  · have h2 : Submodule.torsionBy A M (a ^ c) = Submodule.torsionBy A M (a ^ r) := hc r hr
    exact (Submodule.mem_torsionBy_iff _ _).1 (h2 ▸ (Submodule.mem_torsionBy_iff _ _).2 h)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm, pow_add, mul_smul, h, smul_zero]

theorem exists_not_mem_smul_mem_primaryPart {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] [Finite M] {𝔪 : Ideal T} (h𝔪 : 𝔪 ≠ ⊤) :
    ∃ s ∉ 𝔪, ∀ x : M, s • x ∈ PrimaryPart 𝔪 M := by
  have : IsArtinian T M := isArtinian_of_finite
  have : IsNoetherian T M := isNoetherian_of_finite T M
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := T) (M := M)
    ⟨fun n => OrderDual.toDual (𝔪 ^ n • (⊤ : Submodule T M)), monotone_nat_of_le_succ fun n => by
      show 𝔪 ^ (n + 1) • (⊤ : Submodule T M) ≤ 𝔪 ^ n • ⊤
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ)⟩
  have e : 𝔪 ^ n • (⊤ : Submodule T M) = 𝔪 • 𝔪 ^ n • (⊤ : Submodule T M) := by
    have := hn (n + 1) n.le_succ
    rw [← Submodule.mul_smul, ← pow_succ']
    exact this
  obtain ⟨s, h1, h2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪
    (𝔪 ^ n • (⊤ : Submodule T M)) (IsNoetherian.noetherian _) e.le
  refine ⟨s, fun hs => h𝔪 ((Ideal.eq_top_iff_one _).2 ?_), fun x => ?_⟩
  · simpa using sub_mem hs h1
  · refine Submodule.mem_iInf _ |>.2 fun g => Submodule.mem_iInf _ |>.2 fun hg => ?_
    refine Submodule.mem_iSup_of_mem n ((Submodule.mem_torsionBy_iff _ _).2 ?_)
    rw [smul_comm]
    exact h2 _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hg n) trivial)
end DerivedPatching.CohomologyModuloIdeal
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing CategoryTheory

namespace DerivedPatching.CohomologyModuloIdeal
section homology
variable {T : Type} [CommRing T]

theorem sc_iso (S : ShortComplex (ModuleCat T)) (Z B : Submodule T S.X₂) (hZ : Z = LinearMap.ker S.g.hom)
    (hB : B = LinearMap.range S.f.hom) : Nonempty ((Z ⧸ B.submoduleOf Z) ≃ₗ[T] S.homology) := by
  subst hZ hB
  refine ⟨(Submodule.Quotient.equiv _ (LinearMap.range S.moduleCatToCycles) (LinearEquiv.refl T _) ?_) ≪≫ₗ
    S.moduleCatHomologyIso.symm.toLinearEquiv⟩
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.refl_apply, exists_eq_right, Submodule.submoduleOf,
    Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
  exact ⟨fun ⟨y, e⟩ => ⟨y, Subtype.ext e⟩, fun ⟨y, e⟩ => ⟨y, congrArg Subtype.val e⟩⟩

def ofCC (C : CochainComplex (ModuleCat T) ℕ) : Cx T where
  X j := C.X j
  d j := (C.d j (j + 1)).hom
  sq j v := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]; rfl

theorem ofCochainComplex_homology_equiv_of_prev (C : CochainComplex (ModuleCat T) ℕ) (i j : ℕ) (hi : (ComplexShape.up ℕ).prev j = i)
    (hB : (ofCC C).B j = LinearMap.range (C.d i j).hom) : Nonempty ((ofCC C).H ⊥ j ≃ₗ[T] C.homology j) := by
  obtain ⟨e⟩ := sc_iso (C.sc' i j (j + 1)) ((ofCC C).Z ⊥ j) ((ofCC C).B j ⊔ (⊥ : Ideal T) • (⊤ : Submodule T ((ofCC C).X j)))
    (by ext v; exact (Z_bot (ofCC C)).trans Iff.rfl) ((congrArg ((ofCC C).B j ⊔ ·) (Submodule.bot_smul _)).trans ((sup_bot_eq _).trans hB))
  exact ⟨e ≪≫ₗ (C.homologyIsoSc' i j (j + 1) hi (by simp)).symm.toLinearEquiv⟩

theorem ofCochainComplex_homology_equiv (C : CochainComplex (ModuleCat T) ℕ) : ∀ j, Nonempty ((ofCC C).H ⊥ j ≃ₗ[T] C.homology j)
  | 0 => ofCochainComplex_homology_equiv_of_prev C 0 0 (by simp) (by
      rw [C.shape 0 0 (by simp)]; simp [Cx.B]; rfl)
  | j + 1 => ofCochainComplex_homology_equiv_of_prev C j (j + 1) (by simp) rfl
end homology

theorem cxH {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
    {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    (Y : PGL2IwahoriSystem S D c I ϖ) (j : ℕ) : Nonempty (Y.cx.H ⊥ j ≃ₗ[MvPolynomial I S] Y.H S j) :=
  ofCochainComplex_homology_equiv (ArithmeticGroupCohomology.cochains Y.a S (ArithmeticGroupCohomology.rationalToAdelicPGL F)) j

section alg
open Polynomial
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_root {p : (OE E)[X]} (hp : p.Monic) {a : OE E}
    (hc : ∀ k, p.coeff k ∈ (Ideal.span {a} : Ideal (OE E)) ^ (p.natDegree - k)) {y : Ql l} (h : aeval y p = 0) :
    ‖y‖ ≤ ‖(a : Ql l)‖ := by
  by_contra hy
  push Not at hy
  have y0 : 0 < ‖y‖ := (norm_nonneg _).trans_lt hy
  have hsum : ‖∑ k ∈ Finset.range p.natDegree, p.coeff k • y ^ k‖ < ‖y‖ ^ p.natDegree := by
    refine Finset.sum_induction _ (fun x => ‖x‖ < ‖y‖ ^ p.natDegree) (fun _ _ => norm_add_lt_of_lt_of_lt₂) (by simpa using pow_pos y0 _)
      fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have h1 : ‖(p.coeff k : Ql l)‖ ≤ ‖(a : Ql l)‖ ^ (p.natDegree - k) := by
      have := hc k
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
      simpa using norm_of_dvd this
    rw [Subring.smul_def, smul_eq_mul, norm_mul, norm_pow]
    calc _ ≤ ‖(a : Ql l)‖ ^ (p.natDegree - k) * ‖y‖ ^ k := by gcongr
      _ < ‖y‖ ^ (p.natDegree - k) * ‖y‖ ^ k := by
        have := pow_lt_pow_left₀ hy (norm_nonneg _) (Nat.sub_ne_zero_of_lt hk')
        exact mul_lt_mul_of_pos_right this (pow_pos y0 _)
      _ = ‖y‖ ^ p.natDegree := by rw [← pow_add, Nat.sub_add_cancel hk'.le]
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul] at h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_pow] at hsum
  exact lt_irrefl _ hsum

theorem int_norm {y : Ql l} (h : IsIntegral (OE E) y) : ‖y‖ ≤ 1 := by
  obtain ⟨p, hp, e⟩ := h
  simpa using norm_root hp (a := 1) (fun k => by
    rw [show (Ideal.span {(1 : OE E)} : Ideal (OE E)) = ⊤ from Ideal.span_singleton_one, Ideal.top_pow]; trivial) e

theorem bound {T M : Type} [CommRing T] [Algebra (OE E) T] [AddCommGroup M] [Module (OE E) M] [Module T M]
    [IsScalarTower (OE E) T M] [Module.Finite (OE E) M] (v : T →ₐ[OE E] Ql l)
    (hv : ∀ g : T, (∀ x : M, g • x = 0) → v g = 0) {g : T} {a : OE E} (h : ∀ x : M, ∃ y : M, g • x = a • y) :
    ‖v g‖ ≤ ‖(a : Ql l)‖ := by
  let Λ := Algebra.lsmul (OE E) (OE E) M (A := T)
  obtain ⟨p, hp, -, hc, h0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
    (OE E) (Λ g) (Ideal.span {a}) (by
      rintro _ ⟨m, rfl⟩
      obtain ⟨m', hm⟩ := h m
      show g • m ∈ _
      rw [hm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) trivial)
  rw [aeval_algHom_apply] at h0
  refine norm_root hp hc ?_
  rw [aeval_algHom_apply, hv _ fun x => LinearMap.congr_fun h0 x]

theorem fin_range {O T M R : Type} [CommRing O] [IsNoetherianRing O] [CommRing T] [Algebra O T] [AddCommGroup M]
    [Module O M] [Module T M] [IsScalarTower O T M] [Module.Finite O M] [CommRing R] [Algebra O R] (v : T →ₐ[O] R)
    (hv : ∀ g : T, (∀ x : M, g • x = 0) → v g = 0) : Module.Finite O v.range := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := O) (M := M)
  let Λ : T →ₗ[O] (Fin n → M) := LinearMap.pi fun i => (LinearMap.toSpanSingleton T M (s i)).restrictScalars O
  let v' : T →ₗ[O] v.range := v.rangeRestrict.toLinearMap
  have hk : LinearMap.ker Λ ≤ LinearMap.ker v' := fun g hg => by
    refine Subtype.ext (hv g fun x => ?_)
    have hx : x ∈ Submodule.span O (Set.range s) := hs ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      exact congrFun (LinearMap.mem_ker.1 hg) i
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_comm, hx, smul_zero]
  have : Module.Finite O (T ⧸ LinearMap.ker Λ) := Module.Finite.equiv Λ.quotKerEquivRange.symm
  refine Module.Finite.of_surjective ((LinearMap.ker Λ).liftQ v' hk) ?_
  rintro ⟨_, g, rfl⟩
  exact ⟨Submodule.Quotient.mk g, rfl⟩
end alg
end DerivedPatching.CohomologyModuloIdeal
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing MvPolynomial PolarisedDeformation PolarisedDeformation.th1 Filter

namespace DerivedPatching.CohomologyModuloIdeal
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem aeval_mem {W : Type} {u : W → Ql l} (hu : ∀ w, u w ∈ E) (f : MvPolynomial W (OE E)) : aeval u f ∈ E := by
  induction f using MvPolynomial.induction_on with
  | C o => rw [aeval_C]; exact (mem_coefficientRing_iff.1 o.2).1
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p w hp => rw [map_mul, aeval_X]; exact mul_mem hp (hu w)

theorem conv (fd : FiniteDimensional ℚ_[l] E) {a : ℕ → Ql l} (ha : ∀ n, a n ∈ E) (hc : CauchySeq a) :
    ∃ L, Tendsto a atTop (nhds L) := by
  let V : Submodule ℚ_[l] (Ql l) := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[l] V := fd
  have := FiniteDimensional.complete ℚ_[l] V
  let b : ℕ → V := fun n => ⟨a n, ha n⟩
  have hb : CauchySeq b := Metric.cauchySeq_iff.2 fun ε h => by
    simpa [Subtype.dist_eq, b] using Metric.cauchySeq_iff.1 hc ε h
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hb
  exact ⟨L, (continuous_subtype_val.tendsto L).comp hL⟩

def IsApproximatedBy {R₀ : CompleteNoetherianLocalAlgebra E} {W : Type} (t : W → R₀.R) (x : R₀.R) (g : ℕ → MvPolynomial W (OE E)) : Prop :=
  ∀ n, x - aeval t (g n) ∈ maximalIdeal R₀.R ^ n

theorem ext_pt {R₀ : CompleteNoetherianLocalAlgebra E} {W : Type} {t : W → R₀.R} {u : W → Ql l} (fd : FiniteDimensional ℚ_[l] E)
    (hD : IsTopologicallyGeneratedBy R₀ (Set.range t)) (hu : ∀ w, u w ∈ E)
    (hk : ∀ ε > 0, ∃ N, ∀ h : MvPolynomial W (OE E), aeval t h ∈ maximalIdeal R₀.R ^ N → ‖aeval u h‖ < ε) :
    ∃ z : Pt R₀, ∀ w, z (t w) = u w := by
  have hF : ∀ x, ∃ g, IsApproximatedBy t x g := fun x => by
    have : ∀ n, ∃ f : MvPolynomial W (OE E), x - aeval t f ∈ maximalIdeal R₀.R ^ n := fun n => by
      obtain ⟨b, hb, e⟩ := hD x n
      rw [Algebra.adjoin_range_eq_range_aeval] at hb
      obtain ⟨f, rfl⟩ := hb
      exact ⟨f, e⟩
    choose g hg using this
    exact ⟨g, hg⟩
  have hd : ∀ {x g g'}, IsApproximatedBy t x g → IsApproximatedBy t x g' → ∀ N n m, N ≤ n → N ≤ m →
      aeval t (g n - g' m) ∈ maximalIdeal R₀.R ^ N := fun {x g g'} h h' N n m hn hm => by
    have := sub_mem (Ideal.pow_le_pow_right hm (h' m)) (Ideal.pow_le_pow_right hn (h n))
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  have hC : ∀ x g, IsApproximatedBy t x g → ∃ L, Tendsto (fun n => aeval u (g n)) atTop (nhds L) := fun x g h =>
    conv fd (fun n => aeval_mem hu _) (Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hk ε hε
      refine ⟨N, fun n hn m hm => ?_⟩
      rw [dist_eq_norm, ← map_sub]
      exact hN _ (hd h h N n m hn hm))
  have hL : ∀ x, ∃ L, ∀ g, IsApproximatedBy t x g → Tendsto (fun n => aeval u (g n)) atTop (nhds L) := fun x => by
    obtain ⟨g₀, h₀⟩ := hF x
    obtain ⟨L, hL⟩ := hC x g₀ h₀
    refine ⟨L, fun g h => ?_⟩
    have h1 : Tendsto (fun n => aeval u (g n) - aeval u (g₀ n)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hk ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right, ← map_sub]
      exact hN _ (hd h h₀ N n n hn hn)
    simpa using h1.add hL
  choose L hL using hL
  have hc : ∀ x f, aeval t f = x → L x = aeval u f := fun x f e =>
    tendsto_nhds_unique (hL x (fun _ => f) fun n => by simp [e]) tendsto_const_nhds
  refine ⟨{ toFun := L
            map_one' := by simpa using hc 1 1 (map_one _)
            map_zero' := by simpa using hc 0 0 (map_zero _)
            commutes' := fun o => by simpa using hc (algebraMap _ _ o) (C o) (aeval_C _ _)
            map_add' := fun x y => ?_
            map_mul' := fun x y => ?_ }, fun w => by simpa using hc (t w) (X w) (aeval_X _ _)⟩
  · obtain ⟨g, hg⟩ := hF x
    obtain ⟨g', hg'⟩ := hF y
    refine tendsto_nhds_unique (hL (x * y) (g * g') fun n => ?_)
      (((hL x g hg).mul (hL y g' hg')).congr fun n => (map_mul _ _ _).symm)
    have : x * y - aeval t ((g * g') n) = (x - aeval t (g n)) * y + aeval t (g n) * (y - aeval t (g' n)) := by
      rw [Pi.mul_apply, map_mul]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg' n))
  · obtain ⟨g, hg⟩ := hF x
    obtain ⟨g', hg'⟩ := hF y
    refine tendsto_nhds_unique (hL (x + y) (g + g') fun n => ?_)
      (((hL x g hg).add (hL y g' hg')).congr fun n => (map_add _ _ _).symm)
    have : x + y - aeval t ((g + g') n) = (x - aeval t (g n)) + (y - aeval t (g' n)) := by
      rw [Pi.add_apply, map_add]; ring
    rw [this]
    exact add_mem (hg n) (hg' n)
end DerivedPatching.CohomologyModuloIdeal
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing MvPolynomial PolarisedDeformation PolarisedDeformation.th1 Filter

namespace DerivedPatching.CohomologyModuloIdeal
section cx
variable {T : Type} [CommRing T] (K : Cx T)

theorem mk_zero {j : ℕ} {v : K.X j} (hv : v ∈ K.Z ⊥ j) (h : (Submodule.Quotient.mk ⟨v, hv⟩ : K.H ⊥ j) = 0) :
    v ∈ K.B j := by
  have h0 : (⟨v, hv⟩ : K.Z ⊥ j) ∈ (K.B j ⊔ (⊥ : Ideal T) • (⊤ : Submodule T (K.X j))).submoduleOf (K.Z ⊥ j) :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  have h1 : v ∈ K.B j ⊔ (⊥ : Ideal T) • (⊤ : Submodule T (K.X j)) := h0
  rwa [Submodule.bot_smul, sup_bot_eq] at h1

theorem mk_zero' {j : ℕ} {v : K.X j} (hv : v ∈ K.Z ⊥ j) (h : v ∈ K.B j) :
    (Submodule.Quotient.mk ⟨v, hv⟩ : K.H ⊥ j) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (show v ∈ K.B j ⊔ (⊥ : Ideal T) • (⊤ : Submodule T (K.X j)) from
    Submodule.mem_sup_left h)

theorem kills_B {j : ℕ} {f : T} (h : ∀ x : K.H ⊥ j, f • x = 0) {v : K.X j} (hv : K.d j v = 0) : f • v ∈ K.B j := by
  have h1 : v ∈ K.Z ⊥ j := (Z_bot K).2 hv
  have h2 : f • v ∈ K.Z ⊥ j := (K.Z ⊥ j).smul_mem f h1
  exact mk_zero K h2 (h (Submodule.Quotient.mk ⟨v, h1⟩))

theorem tors_B {j r c : ℕ} {P : T} (h : ∀ x : K.H ⊥ j, P ^ r • x = 0 → P ^ c • x = 0) {w : K.X j} (hw : K.d j w = 0)
    (hr : P ^ r • w ∈ K.B j) : P ^ c • w ∈ K.B j := by
  have h1 : w ∈ K.Z ⊥ j := (Z_bot K).2 hw
  exact mk_zero K ((K.Z ⊥ j).smul_mem _ h1) (h (Submodule.Quotient.mk ⟨w, h1⟩)
    (mk_zero' K ((K.Z ⊥ j).smul_mem _ h1) hr))
end cx

section rs
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {T M : Type} [CommRing T] [Algebra (OE E) T] [AddCommGroup M] [Module T M]

theorem bdd' {O : Type} [CommRing O] [IsNoetherianRing O] {T M : Type} [CommRing T] [Algebra O T] [AddCommGroup M]
    [Module T M] (hf : Module.Finite O (RestrictScalars O T M)) (a : O) :
    ∃ c, ∀ r (x : M), (algebraMap O T a) ^ r • x = 0 → (algebraMap O T a) ^ c • x = 0 := by
  let _ : Module O M := Module.compHom M (algebraMap O T)
  have : IsScalarTower O T M := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite O M := hf
  have : IsNoetherian O M := isNoetherian_of_isNoetherianRing_of_finite _ _
  obtain ⟨c, hc⟩ := bdd (M := M) a
  refine ⟨c, fun r x h => ?_⟩
  have h1 := hc r x (by rw [← algebraMap_smul T, map_pow]; exact h)
  rw [← algebraMap_smul T, map_pow] at h1
  exact h1

theorem bound' (hf : Module.Finite (OE E) (RestrictScalars (OE E) T M)) (v : T →ₐ[OE E] Ql l)
    (hv : ∀ g : T, (∀ x : M, g • x = 0) → v g = 0) {g : T} {a : OE E}
    (h : ∀ x : M, ∃ y : M, g • x = algebraMap _ T a • y) : ‖v g‖ ≤ ‖(a : Ql l)‖ := by
  let _ : Module (OE E) M := Module.compHom M (algebraMap (OE E) T)
  have : IsScalarTower (OE E) T M := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite (OE E) M := hf
  exact bound (M := M) v hv h

theorem fin_range' {O : Type} [CommRing O] [IsNoetherianRing O] {T M : Type} [CommRing T] [Algebra O T]
    [AddCommGroup M] [Module T M] (hf : Module.Finite O (RestrictScalars O T M)) {R : Type} [CommRing R] [Algebra O R]
    (v : T →ₐ[O] R) (hv : ∀ g : T, (∀ x : M, g • x = 0) → v g = 0) : Module.Finite O v.range := by
  let _ : Module O M := Module.compHom M (algebraMap O T)
  have : IsScalarTower O T M := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite O M := hf
  exact fin_range (M := M) v hv
end rs

section pts
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem evI (ι : Ql l ≃+* ℂ) {W : Type} (y : W → Ql l) (f : MvPolynomial W (OE E)) :
    eval₂ ((ι : Ql l →+* ℂ).comp (algebraMap (OE E) (Ql l))) (fun w => ι (y w)) f = ι (aeval y f) := by
  rw [aeval_def]
  exact (eval₂_comp_left (ι : Ql l →+* ℂ) _ _ f).symm

theorem close {W : Type} {u : W → Ql l} {a : W → OE E} (hu : ∀ w, ‖u w - a w‖ < 1) (f : MvPolynomial W (OE E)) :
    ‖aeval u f‖ ≤ 1 ∧ ‖aeval u f - (eval₂Hom (RingHom.id _) a f : OE E)‖ < 1 := by
  induction f using MvPolynomial.induction_on with
  | C o =>
    rw [aeval_C, eval₂Hom_C]
    exact ⟨nle o, by rw [show algebraMap (OE E) (Ql l) o = (o : Ql l) from rfl]; simp⟩
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1)
    · rw [map_add, map_add, Subring.coe_add, add_sub_add_comm]
      exact norm_add_lt_of_lt_of_lt₂ hp.2 hq.2
  | mul_X p w hp =>
    have hU : ‖u w‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (u w - a w) (a w)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (hu w).le (nle _))
    refine ⟨?_, ?_⟩
    · rw [map_mul, aeval_X, norm_mul]
      exact mul_le_one₀ hp.1 (norm_nonneg _) hU
    · rw [map_mul, map_mul, aeval_X, eval₂Hom_X', Subring.coe_mul]
      have e : ∀ x y U A : Ql l, x * U - y * A = (x - y) * U + y * (U - A) := fun x y U A => by ring
      rw [e]
      refine norm_add_lt_of_lt_of_lt₂ ?_ ?_
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hU).trans_lt hp.2
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (nle _)).trans_lt (hu w)

theorem unit_norm {W : Type} {u : W → Ql l} {a : W → OE E} (hu : ∀ w, ‖u w - a w‖ < 1)
    {s : MvPolynomial W (OE E)} (hs : s ∉ residualSystemMaximalIdeal (RingHom.id _) a) : ‖aeval u s‖ = 1 := by
  obtain ⟨h1, h2⟩ := close hu s
  refine le_antisymm h1 (not_lt.1 fun h => hs ?_)
  refine RingHom.mem_ker.2 (residue_eq_zero_iff_norm_lt_one₃.2 ?_)
  have := norm_add_lt_of_lt_of_lt₂ h (by rwa [norm_neg] : ‖-(aeval u s - (eval₂Hom (RingHom.id _) a s : OE E))‖ < 1)
  simpa using this

theorem eig_field {I : Type} (v : MvPolynomial I (OE (⊥ : Cf l)) →ₐ[OE (⊥ : Cf l)] Ql l)
    (hf : Module.Finite (OE (⊥ : Cf l)) v.range) : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ w, v (X w) ∈ OE E := by
  classical
  obtain ⟨t, ht⟩ := hf.fg_top
  let S : Set (Ql l) := (fun x : v.range => (x : Ql l)) '' (t : Set v.range)
  have hS : Finite S := (t.finite_toSet.image _).to_subtype
  have hm : ∀ x : v.range, (x : Ql l) ∈ IntermediateField.adjoin ℚ_[l] S := fun x => by
    have hx : x ∈ Submodule.span (OE (⊥ : Cf l)) (t : Set v.range) := ht ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x h => exact IntermediateField.subset_adjoin _ _ ⟨x, h, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      exact mul_mem ((bot_le : (⊥ : Cf l) ≤ _) (mem_coefficientRing_iff.1 a.2).1) hx
  have hI : Algebra.IsIntegral (OE (⊥ : Cf l)) v.range := Algebra.IsIntegral.of_finite _ _
  refine ⟨IntermediateField.adjoin ℚ_[l] S, IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x, fun w => ?_⟩
  have hw : v (X w) ∈ v.range := ⟨X w, rfl⟩
  exact mem_coefficientRing_iff.2 ⟨hm ⟨_, hw⟩, int_norm ((hI.isIntegral ⟨_, hw⟩).map v.range.val)⟩

theorem lam_eq {π : OE E} (h1 : ‖(π : Ql l)‖ < 1) (h2 : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → π ∣ o) :
    maximalIdealExtension₂ E (OE E) = Ideal.span {π} := by
  refine le_antisymm (Ideal.span_le.2 ?_) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span ⟨π, h1, rfl⟩))
  rintro x ⟨o, ho, e⟩
  rw [e]
  exact Ideal.mem_span_singleton.2 (h2 o ho)

theorem fin_lam (fd : FiniteDimensional ℚ_[l] E) (r : ℕ) : Finite (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) := by
  obtain ⟨π, -, h1, h2⟩ := unif fd
  have hk : maximalIdealExtension₂ E (OE E) = RingHom.ker (rs E) := by
    rw [lam_eq h1 h2]
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 (residue_eq_zero_iff_norm_lt_one₃.2 h1))) fun o ho => ?_
    exact Ideal.mem_span_singleton.2 (h2 o (residue_eq_zero_iff_norm_lt_one₃.1 (RingHom.mem_ker.1 ho)))
  have := (oEx l E fd).1
  have h3 : Finite (OE E ⧸ maximalIdealExtension₂ E (OE E)) := by
    rw [hk]; exact Finite.of_equiv _ (RingHom.quotientKerEquivRange (rs E)).symm.toEquiv
  have := noethO fd
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) r

theorem tors_lam (r : ℕ) (x : OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) : l ^ r • x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  have hl : (l : OE E) ∈ maximalIdealExtension₂ E (OE E) := Ideal.subset_span ⟨l, norm_natCast_coefficientRing_lt_one, rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hl r))
end pts
end DerivedPatching.CohomologyModuloIdeal

open DerivedPatching DerivedPatching.CohomologyModuloIdeal

theorem DerivedPatching.B.eigensystem_integral_of_pgl2System (h2 : A1b) (hS : PGLTwoSystemExists) : DerivedPatching.B.EigenvaluesAreAlgebraicIntegers := by
  intro l _ ι F _ D I ϖ Y' u j hb hL hU he
  have fd : FiniteDimensional ℚ_[l] (⊥ : Cf l) := inferInstance
  have := noethO fd
  obtain ⟨Y⟩ := hS F (OE (⊥ : Cf l)) D 1 I ϖ
    ⟨fun w _ => ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩, hU⟩
  obtain ⟨hf, h3⟩ := h2 l ⊥ F D I ϖ Y Y' ((ι : Ql l →+* ℂ).comp (algebraMap (OE (⊥ : Cf l)) (Ql l))) j fd hb hL
    (ι.injective.comp Subtype.val_injective)
  have hv := (h3 u).1 he
  let v : MvPolynomial I (OE (⊥ : Cf l)) →ₐ[OE (⊥ : Cf l)] Ql l := aeval fun w => ι.symm (u w)
  obtain ⟨E, h4, h5⟩ := eig_field v (fin_range' hf v fun g hg => ι.injective (by
    have e := evI ι (fun w => ι.symm (u w)) g
    simp only [RingEquiv.apply_symm_apply] at e
    rw [map_zero]
    exact e.symm.trans (hv g hg)))
  exact ⟨E, h4, fun w => by simpa [v] using h5 w⟩

theorem DerivedPatching.B.occurrenceTorsionToComplex_of_proFree (h1 : A1f) (h2 : A1b) (hC : B.ComplexProFree) (_hB : B.BCh) : DerivedPatching.B.OccurrenceTorsionToComplex := by
  intro l _ E ι F _ D I ϖ Y Y' a u j fd hb hL hu
  have := noethO fd
  obtain ⟨π, π0, π1, π2⟩ := unif fd
  obtain ⟨hPF, hHr, -⟩ := hC F (OE E) D 1 I ϖ Y
  have π0' : π ≠ 0 := fun h => π0 (by simp [h])
  have tf : ∀ j (v : Y.cx.X j), (C π : MvPolynomial I (OE E)) • v = 0 → v = 0 := fun j v h => by
    obtain ⟨_, e, he⟩ := hPF j
    have h3 := he π v
    erw [h, map_zero] at h3
    exact e.map_eq_zero_iff.1 ((smul_eq_zero.1 h3.symm).resolve_left π0')
  have tfr : ∀ r j (v : Y.cx.X j), (C π : MvPolynomial I (OE E)) ^ r • v = 0 → v = 0 := fun r j v h =>
    eq_zero_of_pow_smul_eq_zero_of_torsionFree₃ _ (tf j) r v h
  have hE : ∀ r j, Nonempty (Y.cx.H (Ideal.span {(C π : MvPolynomial I (OE E)) ^ r}) j ≃ₗ[MvPolynomial I (OE E)]
      Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) := fun r j => by
    have hm : (maximalIdealExtension₂ E (OE E) ^ r).map (C : OE E →+* MvPolynomial I (OE E)) = Ideal.span {C π ^ r} := by
      rw [lam_eq π1 π2, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
    have h3 := hHr (maximalIdealExtension₂ E (OE E) ^ r) j
    rwa [hm] at h3
  have hA := fun j => h2 l E F D I ϖ Y Y' ((ι : Ql l →+* ℂ).comp (algebraMap (OE E) (Ql l))) j fd hb hL
    (ι.injective.comp Subtype.val_injective)
  constructor
  · intro hO
    refine ((hA j).2 _).2 fun f hf => ?_
    rw [evI]
    suffices h : aeval u f = 0 by rw [h, map_zero]
    obtain ⟨c, hc⟩ := bdd' (hA (j + 1)).1 π
    replace hc : ∀ r (x : Y.H (OE E) (j + 1)), (C π : MvPolynomial I (OE E)) ^ r • x = 0 →
        (C π : MvPolynomial I (OE E)) ^ c • x = 0 := hc
    obtain ⟨e₀⟩ := cxH Y j
    obtain ⟨e₁⟩ := cxH Y (j + 1)
    have h3 := hO ((C π) ^ c * f) fun r x _ => by
      obtain ⟨e⟩ := hE r j
      have h4 := kill Y.cx (tf _) (r := r) (c := c) (P := C π) (f := f)
        (fun w hw hr => tors_B _ (fun x h5 => e₁.map_eq_zero_iff.1 (by
          rw [map_smul]
          exact hc r _ (by rw [← map_smul, h5, map_zero]))) hw hr)
        (fun v hv => kills_B _ (fun x => e₀.map_eq_zero_iff.1 (by rw [map_smul]; exact hf _)) hv) (e.symm x)
      rw [← map_smul, e.symm.map_eq_zero_iff] at h4
      exact h4
    rw [map_mul, map_pow, aeval_C] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ π0)
  · intro hEig
    have hv : ∀ g : MvPolynomial I (OE E), (∀ x : Y.H (OE E) j, g • x = 0) → aeval u g = 0 := fun g hg => ι.injective (by
      rw [map_zero, ← evI]
      exact ((hA j).2 _).1 hEig g hg)
    refine ⟨‖(π : Ql l)‖, π1, fun r f hf => ?_⟩
    have h𝔪 : residualSystemMaximalIdeal (RingHom.id (OE E)) a ≠ ⊤ := RingHom.ker_ne_top _
    have := fin_lam fd r
    have := (h1 l F (OE E) D 1 I ϖ Y (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j (Fact.out) hb hL inferInstance
      ⟨r, tors_lam r⟩).1
    obtain ⟨s, hs, hP⟩ := exists_not_mem_smul_mem_primaryPart (M := Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) h𝔪
    obtain ⟨e⟩ := hE r j
    obtain ⟨e₀⟩ := cxH Y j
    have hg : ∀ x : Y.cx.H (Ideal.span {(C π : MvPolynomial I (OE E)) ^ r}) j, (f * s) • x = 0 := fun x =>
      e.map_eq_zero_iff.1 (by
        rw [map_smul, mul_smul]
        exact hf _ (hP _))
    have hl := lift Y.cx (fun v h => tfr r _ v h) hg
    have b := bound' (hA j).1 (aeval u) hv (g := f * s) (a := π ^ r) fun x => by
      obtain ⟨y, hy⟩ := hl (e₀.symm x)
      refine ⟨e₀ y, ?_⟩
      have h3 := congrArg e₀ hy
      rw [map_smul, map_smul, e₀.apply_symm_apply] at h3
      rw [h3, MvPolynomial.algebraMap_eq, map_pow]
    rw [map_mul, norm_mul, unit_norm hu hs, mul_one] at b
    simpa using b

theorem DerivedPatching.B.point_statement_holds : DerivedPatching.B.Zpt := by
  intro l _ E R₀ W t δ j 𝔞 u fd hD hu h𝔧 ⟨b, hb, hB⟩
  have hδ : δ ≠ 0 := by
    rintro rfl
    obtain ⟨𝔧, -, h⟩ := h𝔧 1
    have := hB 1 _ (h 0 (by simp))
    simp only [pow_zero, map_one, norm_one, pow_one] at this
    linarith
  have b0 : 0 ≤ b := by
    obtain ⟨𝔧, -, h⟩ := h𝔧 1
    simpa using (norm_nonneg _).trans (hB 1 _ (h 0 (by simp)))
  refine ⟨fun f hf => ?_, CohomologyModuloIdeal.ext_pt fd hD hu fun ε hε => ?_⟩
  · exact norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one b0 hb) fun r => hB r f (hf r))
  · obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (pow_pos hε δ) hb
    obtain ⟨𝔧, hfin, h⟩ := h𝔧 r
    refine ⟨Nat.card (R₀.R ⧸ 𝔧), fun f hf => ?_⟩
    have e : aeval t f ∈ 𝔧 := Ideal.Quotient.eq_zero_iff_mem.1
      ((PolarisedDeformation.ca2.pow_ker (Ideal.Quotient.mk 𝔧) (s := 0) (by simpa using hf)).trans (map_zero _))
    have := hB r _ (h f e)
    rw [map_pow, norm_pow] at this
    exact lt_of_pow_lt_pow_left₀ δ hε.le (this.trans_lt hr)

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.TaylorWilesAugmentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mem_primaryPart_iff₂ {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] {𝔪 : Ideal T} {x : M} :
    x ∈ PrimaryPart 𝔪 M ↔ ∀ f ∈ 𝔪, ∃ n : ℕ, f ^ n • x = 0 := by
  simp only [PrimaryPart, Submodule.mem_iInf]
  refine forall₂_congr fun f _ => ?_
  rw [Submodule.mem_iSup_of_directed]
  · simp [Submodule.mem_torsionBy_iff]
  · refine Monotone.directed_le (monotone_nat_of_le_succ fun n x hx => ?_)
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [pow_succ', mul_smul, hx, smul_zero]

theorem exists_primaryPart_addEquiv {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [Module T M] [AddCommGroup M']
    [Module T' M'] (ψ : T →+* T') (hs : Function.Surjective ψ) {𝔪 : Ideal T} {𝔪' : Ideal T'}
    (h : 𝔪 = 𝔪'.comap ψ) (e : M ≃+ M') (he : ∀ (f : T) x, e (f • x) = ψ f • e x) :
    ∃ e' : PrimaryPart 𝔪 M ≃+ PrimaryPart 𝔪' M', ∀ x, (e' x : M') = e x := by
  subst h
  have key : ∀ x, x ∈ PrimaryPart (𝔪'.comap ψ) M ↔ e x ∈ PrimaryPart 𝔪' M' := fun x => by
    have hp : ∀ (f : T) (n : ℕ), f ^ n • x = 0 ↔ ψ f ^ n • e x = 0 := fun f n => by
      rw [← map_pow, ← he, EmbeddingLike.map_eq_zero_iff]
    simp only [mem_primaryPart_iff₂]
    refine ⟨fun H f' hf' => ?_, fun H f hf => ?_⟩
    · obtain ⟨f, rfl⟩ := hs f'
      obtain ⟨n, hn⟩ := H f hf'
      exact ⟨n, (hp f n).1 hn⟩
    · obtain ⟨n, hn⟩ := H (ψ f) hf
      exact ⟨n, (hp f n).2 hn⟩
  exact ⟨{ toFun := fun x => ⟨e x, (key _).1 x.2⟩
           invFun := fun y => ⟨e.symm y, (key _).2 (by simp)⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           map_add' := fun x y => Subtype.ext (by simp) }, fun _ => rfl⟩

theorem exists_primary_addEquiv_of_comap (hB : B.BCh) {F : Type} [Field F] [NumberField F] {S S' : Type} [CommRing S] [CommRing S']
    (φ : S →+* S') (hφ : Function.Surjective φ) {D : Finset (AdelicSymplecticBasics.Pl F)} {c c'} {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ}
    (Y : PGL2IwahoriSystem S D c I ϖ) (Y' : PGL2IwahoriSystem S' D c' I ϖ) {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N']
    [Module S' N'] (u : N ≃+ N') (j : ℕ) (tm : Tm D c ϖ) (tm' : Tm D c' ϖ)
    (hc : ∀ w ∈ D, ∀ y, Valued.v y = 1 → φ (c w y) = c' w y) (hu : ∀ s x, u (s • x) = φ s • u x)
    {𝔪 : Ideal (MvPolynomial I S)} {𝔪' : Ideal (MvPolynomial I S')} (h : 𝔪 = 𝔪'.comap (map φ)) :
    ∃ e : PrimaryPart 𝔪 (Y.H N j) ≃+ PrimaryPart 𝔪' (Y'.H N' j), ∀ (f : MvPolynomial I S) x, e (f • x) = map φ f • e x := by
  obtain ⟨e, he⟩ := hB F S S' φ D c c' I I subset_rfl ϖ Y Y' N N' u j tm tm' hc hu
  have hr : ∀ g : MvPolynomial I S', rename (Set.inclusion (subset_rfl : I ⊆ I)) g = g := fun g => by
    rw [show Set.inclusion (subset_rfl : I ⊆ I) = id from rfl, rename_id_apply]
  obtain ⟨e', h'⟩ := exists_primaryPart_addEquiv (map φ) (map_surjective φ hφ) h e fun f x => by rw [he, hr]
  exact ⟨e', fun f x => Subtype.ext (by simp [h', he, hr])⟩

theorem residualSystemMaximalIdeal_congr {I : Type} {a a' : I → OE E} (h : ∀ w, rs E (a w) = rs E (a' w)) :
    residualSystemMaximalIdeal (RingHom.id (OE E)) a = residualSystemMaximalIdeal (RingHom.id _) a' := by
  unfold residualSystemMaximalIdeal
  congr 1
  refine MvPolynomial.ringHom_ext (fun o => by simp) fun w => by simp [h]

theorem tame_one_of_uniformizer {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] (D : Finset (AdelicSymplecticBasics.Pl F)) {ϖ}
    (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) : Tm D (1 : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) ϖ :=
  ⟨fun _ _ => ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩, hu⟩

theorem chain (hA : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}
    {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} (𝔟 : Ideal (OE E)) (j : ℕ) (fd : FiniteDimensional ℚ_[l] E) (hb : ModularityOverCMFields.IsAdmissibleCMField F)
    (hL : Lrg 5 l F) (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (hf : Finite (OE E ⧸ 𝔟)) (V : Finset I) :
    ∀ (D' : Finset (TameTaylorWilesSystems.Pl F)) (_ : D' = D ∪ V.image Subtype.val) (a₀ a₁ : I → OE E)
      (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y₁ : PGL2IwahoriSystem (OE E) D' 1 I ϖ),
      (∀ v ∈ V, v.1 ∉ D ∧ (Ideal.absNorm v.1.asIdeal : OE E) - 1 ∈ 𝔟 ∧ ∃ β, rs E (a₁ v) ≠ rs E β ∧
        rs E (a₁ v * β) = 1 ∧ rs E (a₀ v) = rs E (a₁ v + β)) → (∀ w ∉ V, rs E (a₀ w) = rs E (a₁ w)) →
      ∃ e : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₁) (Y₁.H (OE E ⧸ 𝔟) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ 𝔟) j),
        ∀ f ∈ supported (OE E) ((V : Set I)ᶜ), ∀ x, e (f • x) = f • e x := by
  induction V using Finset.induction_on with
  | empty =>
    intro D' hD a₀ a₁ Y₀ Y₁ _ h2
    simp only [Finset.image_empty, Finset.union_empty] at hD
    subst hD
    obtain ⟨e, he⟩ := exists_primary_addEquiv_of_comap hB (RingHom.id (OE E)) Function.surjective_id Y₁ Y₀
      (AddEquiv.refl (OE E ⧸ 𝔟)) j (tame_one_of_uniformizer _ hu) (tame_one_of_uniformizer _ hu) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      (𝔪 := residualSystemMaximalIdeal (RingHom.id _) a₁) (𝔪' := residualSystemMaximalIdeal (RingHom.id _) a₀)
      (by
        rw [residualSystemMaximalIdeal_congr fun w => (h2 w (Finset.notMem_empty w)).symm]
        ext f; simp [Ideal.mem_comap, map_id])
    exact ⟨e, fun f _ x => by simpa [map_id] using he f x⟩
  | insert v V hv ih =>
    intro D' hD a₀ a₁ Y₀ Y₁ h1 h2
    obtain ⟨nD, nq, β, b1, b2, b3⟩ := h1 v (Finset.mem_insert_self _ _)
    have hD' : D' = insert v.1 (D ∪ V.image Subtype.val) := by
      rw [hD, Finset.image_insert, Finset.union_insert]
    subst hD'
    obtain ⟨Y'⟩ := hS F (OE E) (D ∪ V.image Subtype.val) 1 I ϖ (tame_one_of_uniformizer _ hu)
    have ne : ∀ u ∈ V, u ≠ v := fun u hu' e => hv (e ▸ hu')
    obtain ⟨e₁, k₁⟩ := ih _ rfl a₀ (Function.update a₁ v (a₀ v)) Y₀ Y'
      (fun u hu' => by
        obtain ⟨x1, x2, x3⟩ := h1 u (Finset.mem_insert_of_mem hu')
        simpa [Function.update_of_ne (ne u hu')] using (⟨x1, x2, x3⟩ : _ ∧ _ ∧ _))
      (fun w hw => by
        by_cases e : w = v
        · subst e; simp
        · rw [Function.update_of_ne e]
          exact h2 w (by simp [e, hw]))
    obtain ⟨e₂, k₂⟩ := hA l E F _ I ϖ v Y' Y₁ (Function.update a₁ v (a₀ v)) a₁ β 𝔟 j fd hb hL hu
      (by
        simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨nD, fun u hu' e => ne u hu' (Subtype.ext e)⟩) hf nq
      (fun w hw => Function.update_of_ne hw _ _) b1 b2 (by simpa using b3)
    refine ⟨e₂.trans e₁, fun f hf' x => ?_⟩
    have s1 := supported_mono (R := OE E) (s := ((insert v V : Finset I) : Set I)ᶜ) (t := ({v} : Set I)ᶜ)
      (by simp) hf'
    have s2 := supported_mono (R := OE E) (s := ((insert v V : Finset I) : Set I)ᶜ) (t := (V : Set I)ᶜ)
      (by simp [Set.subset_insert]) hf'
    simp only [AddEquiv.trans_apply, k₂ f s1, k₁ f s2]
end DerivedPatching.TaylorWilesAugmentation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching
variable {l : ℕ} [Fact l.Prime]
structure LiftingSetup (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) (T : Finset (Ideal Zb))
    (E : Cf l) (R : Rep 2 (Ol l)) (τ : Ideal Zb → G) (ζ : (OE E)ˣ) (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E)
    (ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ) (a₀ : HeckePolynomialComparisonPlaces l F B U → OE E) : Prop where
  bs : ModularityOverCMFields.IsAdmissibleCMField F
  lrg : Lrg 11 l F
  lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U
  und : IsPlacesUnder U D
  tg : ModularityOverCMFields.IsLiftingTarget F U R
  residualCondition : Rsi F T E (red R)
  cov : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ P ∉ U ∧ (l : Zb) ∉ P)
  large : ∀ P ∈ T, (l : Zb) ∈ P → Large E F P
  card : (T.filter fun P => (l : Zb) ∈ P).card ≤ 2 * finrank ℚ (kp F)
  gen : ∀ P ∈ T, (l : Zb) ∉ P → TameTaylorWilesSystems.GeneratesProLInertia l F P (τ P)
  zeta : ζ ^ l = 1 ∧ ζ ≠ 1
  tame : Tm D cU ϖ
  ord : ∀ w ∈ D, ∀ y, Valued.v y = 1 → cU w y ^ l = 1
  val : ∀ P ∈ T, (l : Zb) ∉ P → ∀ w, TameTaylorWilesSystems.Ov w P → cU w (TameTaylorWilesSystems.rc w P (τ P)) = ζ
  trc : ∀ w, Trc (red R) w.1 (a₀ w)
def T2 (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) (R : Rep 2 (Ol l)) (δ : ℕ)
    (E : Cf l) : Prop := ∀ (q N m : ℕ) (Q : TaylorWilesData F E q) cU c ϖ
    (a : HeckePolynomialComparisonPlaces l F B U → OE E) (Y : PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) (Q.lev D) c (HeckePolynomialComparisonPlaces l F B U) ϖ),
    Q.Ok (HeckePolynomialComparisonPlaces l F B U) (red R) N → Tm (Q.lev D) c ϖ → Q.Ch N D _ (red R) cU c a →
    (∃ j, PrimaryPart (residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a) (Y.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j) ≠ ⊥) →
    ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (PolarisedDeformation.DiamondGroupRing E q N) →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧
      IsLiftOfLevelType F U (red R) Q cU A ρ (fun i y => ev (C (c (Q.w i) y))) ∧
      (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (X w) = (ρ φ⁻¹).val.trace) ∧
      ∀ j, ∀ f ∈ RingHom.ker ev ^ δ,
        ∀ x ∈ PrimaryPart (residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a) (Y.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j),
          rename (Set.inclusion fun _ h => h.1) f • x = 0
variable {E : Cf l}
def Cut (F : Fld) {T : Finset (Ideal Zb)} (ρb : Rep 2 (kl l)) (τ : Ideal Zb → G) (ζ : (OE E)ˣ) {Rv : T → CompleteNoetherianLocalAlgebra E}
    (ρv : ∀ P, Rep 2 (Rv P).R) (I : Bool → ∀ P, Ideal (Rv P).R) : Prop := ∀ (P : T) k (A B : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R)
  (j : A.R →ₐ[OE E] B.R) γ t f, IsLift E (loc F P) ρb (maximalIdeal A.R) σ →
  LcA F ρb P (τ P) (if k then 1 else ζ) A σ → One B γ → t - 1 ∈ maximalIdeal B.R →
  ClassifiesUnramifiedTwist F P (ρv P) B (push (j : A.R →+* B.R) σ) γ t f → I k P ≤ RingHom.ker f
def Dgn {F : Fld} [NumberField F] {q : ℕ} (Q : TaylorWilesData F E q) (N : ℕ) (c : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → DiamondGroupRing E q N) : Prop :=
  ∀ i, TameTaylorWilesSystems.IsTameChar (Q.w i) (c (Q.w i)) ∧ ∃ τ, TameTaylorWilesSystems.GeneratesProLInertia l F (Q.P i) τ ∧ c (Q.w i) (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) τ) = gn E q N i
structure LG (F : Fld) [NumberField F] {T : Finset (Ideal Zb)} (ρb : Rep 2 (kl l)) (I : Set (TameTaylorWilesSystems.Pl F)) {q : ℕ}
    (Q : TaylorWilesData F E q) (N : ℕ) (c : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → DiamondGroupRing E q N) {Rv : T → CompleteNoetherianLocalAlgebra E} (ρv : ∀ P, Rep 2 (Rv P).R)
    (R : CompleteNoetherianLocalAlgebra E) (f : ∀ P, (Rv P).R →ₐ[OE E] R.R) (R₀ : CompleteNoetherianLocalAlgebra E) (r₀ : Rep 2 R₀.R) : Type 1 where
  RN : CompleteNoetherianLocalAlgebra E
  r : Rep 2 RN.R
  κ : MvPolynomial (Q.off I) (DiamondGroupRing E q N) →ₐ[OE E] RN.R
  p : R.R →ₐ[OE E] (psC RN (4 * T.card)).R
  a : RN.R →ₐ[OE E] R₀.R
  un : UnG F T ρb Q.P N RN r
  κX : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → κ (X w) = (r φ⁻¹).val.trace
  dia : ∀ i φ, IsFrob F (Q.P i) φ → ∃ d₁ d₂, LocalGlobalTorsion.TaylorWilesSplitCondition F (Q.P i) φ⁻¹ (Q.α i) (Q.β i) RN r d₁ d₂ ∧
    ∀ g ∈ Ine (Q.P i) ⊓ Gal F, κ (C (c (Q.w i) (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g))) = d₁ g
  dn : IsTopologicallyGeneratedBy RN (Set.range κ)
  ps : Function.Surjective p
  as : Function.Surjective a
  ker : RingHom.ker a = Ideal.span (Set.range fun i => κ (C (gn E q N i) - 1))
  ar : ∃ β, One R₀ β ∧ ∀ g ∈ Gal F, push (a : RN.R →+* R₀.R) r g = cj β r₀ g
  framed₂ : ∃ ε, Frd F ρv RN r ε fun P => p.comp (f P)
structure IsAdmissibleLevel {F : Fld} [NumberField F] {T : Finset (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)} {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ}
    (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (a₀ : I → OE E) {Rv : T → CompleteNoetherianLocalAlgebra E} (ρv : ∀ P, Rep 2 (Rv P).R) {R R₀ : CompleteNoetherianLocalAlgebra E}
    (f : ∀ P, (Rv P).R →ₐ[OE E] R.R) (r₀ : Rep 2 R₀.R) {J q h₀ δ N c} (L : Lw R R₀ J q h₀ δ N I c) (Z : Set I) :
    Prop where
  far : ∀ w ∈ Z, (Ideal.absNorm w.1.asIdeal) ≡ 1 [MOD l ^ N]
  tr : ∀ w ∉ Z, ∀ P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → L.a (L.κ (L.η w)) = (r₀ φ⁻¹).val.trace
  ann : ∀ x ∈ supported (OE E) Zᶜ, ∀ j, ∀ r ≤ N, L.ι (aeval L.η x) ∈ L.Ann j r ↔
    x ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j
  lc : ∃ β, One R₀ β ∧ ∀ P : T, ∀ g ∈ loc F P.1, ∀ i j, L.a (MvPowerSeries.constantCoeff (R := L.RN.R)
    (L.p (f P ((ρv P g).val i j)))) = (cj β r₀ g).val i j
abbrev emptyPrimeFamily : Fin 0 → Ideal Zb := Fin.elim0

namespace A
def LiftingSetupExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb))
  (D : Finset (TameTaylorWilesSystems.Pl F)) (R : Rep 2 (Ol l)) (E₁ : Cf l) ϖ, ModularityOverCMFields.IsAdmissibleCMField F → Lrg 11 l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D → ModularityOverCMFields.IsLiftingTarget F U R →
  (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → FiniteDimensional ℚ_[l] E₁ →
  ∃ (E : Cf l) (T : Finset (Ideal Zb)) (τ : Ideal Zb → G) (ζ : (OE E)ˣ) (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E)
    (a₀ : HeckePolynomialComparisonPlaces l F B U → OE E), E₁ ≤ E ∧ LiftingSetup F B U D T E R τ ζ cU ϖ a₀
def Pts : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (σ : Rep 2 (Ol l)) (R₀ : CompleteNoetherianLocalAlgebra E) r₀,
  Rsi F T E (red σ) → IsRep (Gal F) σ → (∀ g ∈ Gal F, eps l g * (gen σ g).val.det = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P σ) → UnG F T (red σ) emptyPrimeFamily 0 R₀ r₀ →
  ∃ (z : Pt R₀) (γ : GL (Fin 2) (Ol l)), IsPt (Gal F) r₀ (z : R₀.R →+* Ql l) (cj γ σ)
def GaloisLevelExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l))
  (I : Set (TameTaylorWilesSystems.Pl F)) (q N g : ℕ) (Q : TaylorWilesData F E q) c (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (R : CompleteNoetherianLocalAlgebra E) f (x : Fin g → R.R) (R₀ : CompleteNoetherianLocalAlgebra E) r₀
  (D : AdjointTraceZero₂ E F ρb) e, Rsi F T E ρb → Q.In T ρb N → D.Prj Q.P e →
  finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P))) ≤ 3 →
  q ≤ g + 3 * finrank ℚ (kp F) → (∀ w ∈ I, ∀ P, TameTaylorWilesSystems.Ov w P → GreenbergWilesCohomology.Out F T P) →
  (∃ B : Finset ℕ, ∀ w P, TameTaylorWilesSystems.Ov w P → Off B P → Spl F P → w ∈ I) → Dgn Q N c →
  (∀ i y, ∃ n : ZMod (l ^ N), c (Q.w i) y = AddMonoidAlgebra.single (Pi.single i n) 1) → AreUniversalLocalLifts F ρb Rv ρv →
  IsCop Rv g R f x → UnG F T ρb emptyPrimeFamily 0 R₀ r₀ → Nonempty (LG F ρb I Q N c ρv R f R₀ r₀)
def TypedLiftGivesQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (q N : ℕ)
  (Q : TaylorWilesData F E q) c (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (Ri : CompleteNoetherianLocalAlgebra E) f (R₀ : CompleteNoetherianLocalAlgebra E) r₀ (J : Bool → ∀ P, Ideal (Rv P).R)
  (L : LG F (red R) (HeckePolynomialComparisonPlaces l F B U) Q N c ρv Ri f R₀ r₀) (k : Bool) (A : CompleteNoetherianLocalAlgebra E)
  (ev : MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (DiamondGroupRing E q N) →ₐ[OE E] A.R) (ρ : Rep 2 A.R),
  LiftingSetup F B U D T E R τ ζ cU ϖ a₀ → Q.In T (red R) N → Dgn Q N c →
  (∀ i y, ∃ n : ZMod (l ^ N), c (Q.w i) y = AddMonoidAlgebra.single (Pi.single i n) 1) → AreUniversalLocalLifts F (red R) Rv ρv →
  Cut F (red R) τ ζ ρv J → IsLiftOfLevelType F U (red R) Q (if k then 1 else cU) A ρ (fun i y => ev (C (c (Q.w i) y))) →
  (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (X w) = (ρ φ⁻¹).val.trace) →
  ∃ b : L.RN.R →ₐ[OE E] A.R, b.comp L.κ = ev ∧ (loI f (J k)).map L.p ≤ (RingHom.ker b).map (constPowerSeriesAlgHom L.RN (4 * T.card))
def Lev : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (q N g δ : ℕ)
  (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (Ri : CompleteNoetherianLocalAlgebra E) f (x : Fin g → Ri.R) (R₀ : CompleteNoetherianLocalAlgebra E) r₀ (J : Bool → ∀ P, Ideal (Rv P).R)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (Da : AdjointTraceZero₂ E F (red R)), LiftingSetup F B U D T E R τ ζ cU ϖ a₀ → T2 F B U D R δ E →
  Module.Finite Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) →
  finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) ≤ q → q ≤ g + 3 * finrank ℚ (kp F) →
  AreUniversalLocalLifts F (red R) Rv ρv → Cut F (red R) τ ζ ρv J → IsCop Rv g Ri f x → UnG F T (red R) emptyPrimeFamily 0 R₀ r₀ →
  ∃ (L : Lw Ri R₀ (fun k => loI f (J k)) q (4 * T.card) δ N (HeckePolynomialComparisonPlaces l F B U) fun j =>
      Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j))) (Z : Set (HeckePolynomialComparisonPlaces l F B U)),
    IsAdmissibleLevel Y₀ a₀ ρv f r₀ L Z
def Bas : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (δ : ℕ)
  (R₀ : CompleteNoetherianLocalAlgebra E) r₀ (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (t : HeckePolynomialComparisonPlaces l F B U → R₀.R), LiftingSetup F B U D T E R τ ζ cU ϖ a₀ →
  T2 F B U D R δ E → UnG F T (red R) emptyPrimeFamily 0 R₀ r₀ →
  (∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace) → IsTopologicallyGeneratedBy R₀ (Set.range t) ∧
  ∀ j r, ∃ 𝔧 : Ideal R₀.R, Finite (R₀.R ⧸ 𝔧) ∧ ∀ x, aeval t x ∈ 𝔧 →
    x ^ (δ + 1) ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j
def Core : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (δ : ℕ)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (u₀ u : HeckePolynomialComparisonPlaces l F B U → Ql l), Lrg C₀ l F → LiftingSetup F B U D T E R τ ζ cU ϖ a₀ →
  T2 F B U D R δ E → (∀ w, u₀ w ∈ E) →
  (∃ j, EigensystemOccursBounded (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j) →
  (∀ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j →
    finrank ℚ (kp F) ≤ j ∧ j ≤ 2 * finrank ℚ (kp F)) →
  (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → u w = (gen R φ⁻¹).val.trace) →
  ∃ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j
end A
end DerivedPatching
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField MvPolynomial

noncomputable section
namespace DerivedPatching.B
def CongruentCharacterCohomology : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Type) [CommRing S] (D : Finset (AdelicSymplecticBasics.Pl F)) c c'
  (I : Set (AdelicSymplecticBasics.Pl F)) ϖ (Y : PGL2IwahoriSystem S D c I ϖ) (Y' : PGL2IwahoriSystem S D c' I ϖ) (𝔟 : Ideal S) (j : ℕ), Tm D c ϖ → Tm D c' ϖ →
  (∀ w ∈ D, ∀ y, Valued.v y = 1 → c w y - c' w y ∈ 𝔟) →
  Nonempty (Y.H (S ⧸ 𝔟) j ≃ₗ[MvPolynomial I S] Y'.H (S ⧸ 𝔟) j)
def UOperatorInvertible : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Type) [CommRing S] (D : Finset (AdelicSymplecticBasics.Pl F))
  (I : Set (AdelicSymplecticBasics.Pl F)) ϖ (Y : PGL2IwahoriSystem S D 1 I ϖ) (N : Type) [AddCommGroup N] [Module S N] (v : I) (j : ℕ),
  (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → v.1 ∈ D → IsUnit (Ideal.absNorm v.1.asIdeal : S) →
  Function.Bijective fun x : Y.H N j => (X v : MvPolynomial I S) • x
end DerivedPatching.B
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DerivedPatching
abbrev permRep (R : Type) [CommRing R] {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) : Rep R Γ :=
  @Rep.ofMulAction R Γ _ _ (𝒢 ⧸ K) (MulAction.compHom (𝒢 ⧸ K) ι)
def GeometricHomologyFinitelyGenerated : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
  (n : ℕ) (_ : ArithmeticGroupCohomology.Geom ι K n) (j : ℕ), FiniteDimensional ℚ_[l] E → l ≠ 2 →
  Module.Finite (OE E) (groupHomology (permRep (OE E) ι K) j)
def A1h : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) (j : ℕ),
  FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F → PolarisedDeformation.Lrg 5 l F →
  Module.Finite (OE E) (groupHomology (permRep (OE E) (ArithmeticGroupCohomology.rationalToAdelicPGL F) (ArithmeticGroupCohomology.prodSubgroupPGL (IwahoriLevelOn D))) j)
namespace B
def AuxiliaryPlaceExists₄ : Prop := ∀ (l : ℕ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)), l.Prime → PolarisedDeformation.Lrg 5 l F →
  ∃ (w : TameTaylorWilesSystems.Pl F) (p : ℕ), w ∉ D ∧ p.Prime ∧ p ≠ 2 ∧ (p : 𝓞 F) ∈ w.asIdeal ∧ (p : 𝓞 F) ∉ w.asIdeal ^ 2 ∧
    ¬ l ∣ Ideal.absNorm w.asIdeal * (Ideal.absNorm w.asIdeal ^ 2 - 1)
end B
end DerivedPatching
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DerivedPatching
namespace PermutationModuleMap

theorem nat_notin {M : ℕ} (hM : M ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : ∀ p ∈ M.primeFactors, (p : Zb) ∉ P) : (M : Zb) ∉ P := by
  induction M using Nat.recOnMul with
  | zero => exact absurd rfl hM
  | one => simpa using hP.ne_top ∘ (Ideal.eq_top_iff_one P).2
  | prime p hp =>
    exact h p (by simp [hp.primeFactors])
  | mul a b ha hb =>
    have a0 : a ≠ 0 := left_ne_zero_of_mul hM
    have b0 : b ≠ 0 := right_ne_zero_of_mul hM
    rw [Nat.cast_mul]
    intro c
    rcases hP.isPrime.mem_or_mem c with c | c
    · exact ha a0 (fun p hp => h p (Nat.primeFactors_mono (Dvd.intro _ rfl) hM hp)) c
    · exact hb b0 (fun p hp => h p (Nat.primeFactors_mono (Dvd.intro_left _ rfl) hM hp)) c

theorem q_mod {l q : ℕ} (hl : l.Prime) (h5 : 5 < l) (h : (q : ZMod l) = 2) : ¬ l ∣ q * (q ^ 2 - 1) := by
  have : Fact l.Prime := ⟨hl⟩
  intro c
  have q1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | p
    · exfalso
      have : ((2 : ℕ) : ZMod l) = 0 := by simpa using h.symm
      have := (ZMod.natCast_eq_zero_iff 2 l).1 this
      have := Nat.le_of_dvd (by omega) this
      omega
    · exact p
  have e : ((q * (q ^ 2 - 1) : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 c
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ q1), Nat.cast_pow, h] at e
  have e6 : ((6 : ℕ) : ZMod l) = 0 := by
    push_cast at e ⊢
    linear_combination e
  have := (ZMod.natCast_eq_zero_iff 6 l).1 e6
  have h6 : l ≤ 6 := Nat.le_of_dvd (by omega) this
  have : l = 6 := by omega
  subst this
  exact absurd hl (by norm_num)

end PermutationModuleMap

end DerivedPatching
end
end
section

open ArithmeticGroupCohomology DerivedPatching.PrimaryPartComplex
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.UniversalCoefficients
variable {R S T 𝒢 Γ N : Type} [CommRing R] [CommRing S] [CommRing T] [Group 𝒢] [Group Γ] [Algebra S T]
  {L : Level S 𝒢} [AddCommGroup N] [Module S N] [Module R N] [SMulCommClass R S N] (ι : Γ →* 𝒢)

abbrev Ch (R : Type) [CommRing R] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) : ChainComplex (ModuleCat R) ℕ :=
  groupHomology.inhomogeneousChains (permRep R ι K)

def hE (R S N : Type) [CommRing R] [CommRing S] [AddCommGroup N] [Module S N] [Module R N] [SMulCommClass R S N]
    (A B : Type) : (A × B → N) ≃ₗ[S] ((A →₀ MonoidAlgebra R B) →ₗ[R] N) :=
  (LinearEquiv.curry S N A B).trans ((LinearEquiv.piCongrRight fun _ => (Finsupp.llift N R S B).trans
    (LinearEquiv.congrLeft N S (MonoidAlgebra.coeffLinearEquiv R).symm)).trans (Finsupp.lsum S))

theorem hE_single_single_one (A B : Type) (w : A × B → N) (c : A) (x : B) :
    hE R S N A B w (Finsupp.single c (MonoidAlgebra.single x 1)) = w (c, x) := by
  simp [hE]

theorem ext2 {A B : Type} {f g : (A →₀ MonoidAlgebra R B) →ₗ[R] N}
    (h : ∀ c x, f (Finsupp.single c (MonoidAlgebra.single x 1)) = g (Finsupp.single c (MonoidAlgebra.single x 1))) :
    f = g :=
  Finsupp.lhom_ext' fun c => MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (h c x)

def cochainChainPairing₂ (R : Type) [CommRing R] (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] [Module R N]
    [SMulCommClass R S N] (j : ℕ) :
    (complexOfCochainComplex (cochains a N ι)).X j ≃+ ((Ch R ι L.K).X j →ₗ[R] N) :=
  (evX ι a N j).trans (hE R S N (Fin j → Γ) (𝒢 ⧸ L.K)).toAddEquiv

variable {ι}
theorem cochainChainPairing_single (a : L.Act T) (j : ℕ) (v : (complexOfCochainComplex (cochains a N ι)).X j) (c : Fin j → Γ) (x : 𝒢 ⧸ L.K) :
    cochainChainPairing₂ ι R a N j v (Finsupp.single c (MonoidAlgebra.single x 1)) = Fn.val (a := a) (N := N) (v c) (Quotient.out x) :=
  hE_single_single_one (R := R) (S := S) _ _ _ c x

theorem cochainChainPairing_smul (a : L.Act T) (j : ℕ) (s : S) (v : (complexOfCochainComplex (cochains a N ι)).X j) :
    cochainChainPairing₂ ι R a N j (algebraMap S T s • v) = s • cochainChainPairing₂ ι R a N j v := by
  show hE R S N _ _ (evX ι a N j _) = _
  rw [cochain_eval_smul, map_smul]
  rfl

theorem sgn (a : L.Act T) (k : ℕ) (f : Fn a N) (y : 𝒢) : ((-1 : T) ^ k • f).val y = (-1 : R) ^ k • f.val y := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_smul, neg_smul, one_smul, one_smul]
    rfl

theorem coset (hχ : L.χ = 1) (a : L.Act T) (f : Fn a N) (γ : Γ) (x : 𝒢 ⧸ L.K) :
    f.val ((ι γ)⁻¹ * Quotient.out x) = f.val (Quotient.out (((ι γ)⁻¹ • x : 𝒢 ⧸ L.K))) := by
  have e := sub_eq f.2 ((ι γ)⁻¹ * Quotient.out x)
  have e2 : (((ι γ)⁻¹ * Quotient.out x : 𝒢) : 𝒢 ⧸ L.K) = (ι γ)⁻¹ • x := by
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rfl
  rw [e2, hχ] at e
  refine e.trans ?_
  simp
  rfl

theorem chD (K : Subgroup 𝒢) (j : ℕ) (c : Fin (j + 1) → Γ) (x : 𝒢 ⧸ K) :
    ((Ch R ι K).d (j + 1) j).hom (Finsupp.single c (MonoidAlgebra.single x 1)) =
      Finsupp.single (fun i => c i.succ) (MonoidAlgebra.single ((ι (c 0))⁻¹ • x) 1) +
      ∑ i : Fin (j + 1), (-1 : R) ^ ((i : ℕ) + 1) • Finsupp.single (Fin.contractNth i (· * ·) c) (MonoidAlgebra.single x 1) := by
  rw [groupHomology.inhomogeneousChains.d_def]
  refine (groupHomology.inhomogeneousChains.d_single _ _ _).trans ?_
  have h : (permRep R ι K).ρ (c 0)⁻¹ (MonoidAlgebra.single x 1) = MonoidAlgebra.single ((ι (c 0))⁻¹ • x) 1 := by
    rw [← map_inv]
    letI := MulAction.compHom (𝒢 ⧸ K) ι
    exact Representation.ofMulAction_single (k := R) (G := Γ) (c 0)⁻¹ x 1
  rw [h]

theorem cochainChainPairing_d (hχ : L.χ = 1) (a : L.Act T) (j : ℕ) (v : (complexOfCochainComplex (cochains a N ι)).X j) :
    cochainChainPairing₂ ι R a N (j + 1) ((complexOfCochainComplex (cochains a N ι)).d j v) = cochainChainPairing₂ ι R a N j v ∘ₗ ((Ch R ι L.K).d (j + 1) j).hom := by
  refine ext2 fun c x => ?_
  let ev : Fn a N →+ N := ⟨⟨fun f => f.val (Quotient.out x), rfl⟩, fun _ _ => rfl⟩
  have e1 : cochainChainPairing₂ ι R a N (j + 1) ((complexOfCochainComplex (cochains a N ι)).d j v) (Finsupp.single c (MonoidAlgebra.single x 1)) = _ :=
    (cochainChainPairing_single a (j + 1) _ c x).trans (congrArg ev (dX (coef a N ι) j v c))
  rw [e1, LinearMap.comp_apply, chD]
  refine Eq.trans ?_ (map_add (cochainChainPairing₂ ι R a N j v) _ _).symm
  refine Eq.trans ?_ (congrArg _ (map_sum (cochainChainPairing₂ ι R a N j v) _ _).symm)
  rw [map_add ev, map_sum ev]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [cochainChainPairing_single, ← coset hχ a]
    rfl
  · refine (sgn (R := R) a _ _ _).trans (Eq.trans ?_ (map_smul (cochainChainPairing₂ ι R a N j v) _ _).symm)
    exact congrArg _ (cochainChainPairing_single a j v _ x).symm
end DerivedPatching.UniversalCoefficients
end
end
section

open ArithmeticGroupCohomology DerivedPatching.PrimaryPartComplex CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.UniversalCoefficients
section hom
variable {R : Type} [CommRing R]

theorem fin_hom (K : ChainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) [Module.Finite R (K.homology j)] {C : Type}
    [AddCommGroup C] [Module R C] (d : K.X j →ₗ[R] C) (hd : ∀ x, d x = 0 ↔ (K.d j (j - 1)).hom x = 0) :
    Module.Finite R (LinearMap.ker d ⧸ (LinearMap.range (K.d (j + 1) j).hom).submoduleOf (LinearMap.ker d)) := by
  have hi : (ComplexShape.down ℕ).prev j = j + 1 := (ComplexShape.down ℕ).prev_eq' (by simp)
  have hk : (ComplexShape.down ℕ).next j = j - 1 := by
    cases j with
    | zero => exact ChainComplex.next_nat_zero
    | succ j => exact (ComplexShape.down ℕ).next_eq' (by simp)
  let e0 := ((K.homologyIsoSc' (j + 1) j (j - 1) hi hk) ≪≫ (K.sc' (j + 1) j (j - 1)).moduleCatHomologyIso).toLinearEquiv
  exact Module.Finite.equiv (e0.trans (Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq (LinearMap.ker (K.sc' (j + 1) j (j - 1)).g.hom) (LinearMap.ker d) (by
      ext v; exact (hd v).symm)) (by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, h⟩
      exact ⟨y, congrArg Subtype.val h⟩
    · rintro ⟨y, h⟩
      exact ⟨⟨_, _⟩, ⟨y, rfl⟩, Subtype.ext h⟩)))
end hom

variable {R S T 𝒢 Γ N : Type} [CommRing R] [CommRing S] [CommRing T] [Group 𝒢] [Group Γ] [Algebra S T]
  {L : Level S 𝒢} [AddCommGroup N] [Module S N] [Module R N] [SMulCommClass R S N] {ι : Γ →* 𝒢}

abbrev dC (R : Type) [CommRing R] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (j : ℕ) : (Ch R ι K).X (j + 1) →ₗ[R] (Ch R ι K).X j :=
  ((Ch R ι K).d (j + 1) j).hom

theorem piZ (hχ : L.χ = 1) (a : L.Act T) (j : ℕ) (f : HomCocycles (dC R ι L.K j) S N) :
    (cochainChainPairing₂ ι R a N j).symm f.1 ∈ (complexOfCochainComplex (cochains a N ι)).Z ⊥ j := by
  refine (mem_Z_bot _ _ _).2 ((cochainChainPairing₂ ι R a N (j + 1)).injective ?_)
  rw [cochainChainPairing_d hχ, AddEquiv.apply_symm_apply, map_zero]
  exact LinearMap.ext f.2

def piH (hχ : L.χ = 1) (a : L.Act T) (j : ℕ) : HomCocycles (dC R ι L.K j) S N →+ (complexOfCochainComplex (cochains a N ι)).H ⊥ j where
  toFun f := Submodule.Quotient.mk ⟨_, piZ hχ a j f⟩
  map_zero' := (Submodule.Quotient.mk_eq_zero _).2 (by
    have : (⟨_, piZ hχ a j (0 : HomCocycles (dC R ι L.K j) S N)⟩ : (complexOfCochainComplex (cochains a N ι)).Z ⊥ j) = 0 :=
      Subtype.ext (map_zero (cochainChainPairing₂ ι R a N j).symm)
    rw [this]; exact Submodule.zero_mem _)
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add (cochainChainPairing₂ ι R a N j).symm _ _)

theorem homCocycleClass_smul (hχ : L.χ = 1) (a : L.Act T) (j : ℕ) (s : S) (f : HomCocycles (dC R ι L.K j) S N) :
    piH hχ a j (s • f) = algebraMap S T s • piH hχ a j f := by
  show Submodule.Quotient.mk _ = _ • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  refine Subtype.ext ((cochainChainPairing₂ ι R a N j).injective ?_)
  show _ = cochainChainPairing₂ ι R a N j (algebraMap S T s • (cochainChainPairing₂ ι R a N j).symm f.1)
  rw [cochainChainPairing_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

theorem homCocycleClass_surjective (hχ : L.χ = 1) (a : L.Act T) (j : ℕ) : Function.Surjective (piH (R := R) (N := N) (S := S) (ι := ι) hχ a j) := by
  intro x
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hc : cochainChainPairing₂ ι R a N j v ∈ HomCocycles (dC R ι L.K j) S N := fun c => by
    have e := LinearMap.congr_fun (cochainChainPairing_d (R := R) hχ a j v) c
    rw [(mem_Z_bot _ _ _).1 hv, map_zero] at e
    exact e.symm
  refine ⟨⟨_, hc⟩, ?_⟩
  show Submodule.Quotient.mk _ = _
  congr 1
  exact Subtype.ext ((cochainChainPairing₂ ι R a N j).symm_apply_apply v)

theorem homCocycleClass_succ_eq_zero_iff (hχ : L.χ = 1) (a : L.Act T) (i : ℕ) (f : HomCocycles (dC R ι L.K (i + 1)) S N) :
    piH hχ a (i + 1) f = 0 ↔ ∃ g : (Ch R ι L.K).X i →ₗ[R] N, ∀ x, f.1 x = g (dC R ι L.K i x) := by
  refine ((mk_eq_zero_bot _ _ _).trans ?_)
  constructor
  · rintro ⟨v', hv'⟩
    refine ⟨cochainChainPairing₂ ι R a N i v', fun x => ?_⟩
    have e := LinearMap.congr_fun (cochainChainPairing_d (R := R) hχ a i v') x
    rw [show (complexOfCochainComplex (cochains a N ι)).d i v' = (cochainChainPairing₂ ι R a N (i + 1)).symm f.1 from hv',
      AddEquiv.apply_symm_apply] at e
    exact e
  · rintro ⟨g, hg⟩
    refine ⟨(cochainChainPairing₂ ι R a N i).symm g, (cochainChainPairing₂ ι R a N (i + 1)).injective ?_⟩
    rw [cochainChainPairing_d hχ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact LinearMap.ext fun x => (hg x).symm

theorem homCocycleClass_zero_eq_zero_iff (hχ : L.χ = 1) (a : L.Act T) (f : HomCocycles (dC R ι L.K 0) S N) :
    piH hχ a 0 f = 0 ↔ ∃ g : PUnit.{1} →ₗ[R] N, ∀ x, f.1 x = g ((0 : (Ch R ι L.K).X 0 →ₗ[R] PUnit.{1}) x) := by
  refine ((mk_eq_zero_bot _ _ _).trans ?_)
  constructor
  · intro h0
    have e : (cochainChainPairing₂ ι R a N 0).symm f.1 = 0 := h0
    have e2 : f.1 = 0 := by simpa using e
    exact ⟨0, fun x => by rw [e2]; rfl⟩
  · rintro ⟨g, hg⟩
    have e2 : f.1 = 0 := LinearMap.ext fun x => by
      rw [hg, LinearMap.zero_apply]
      exact map_zero g
    show (cochainChainPairing₂ ι R a N 0).symm f.1 = 0
    rw [e2, map_zero]
end DerivedPatching.UniversalCoefficients
end
end
