import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.HeightTwo
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
namespace ArtinSoluble.L.Rep.HartogsAlgebra
open IsLocalRing Polynomial Iwasawa
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

def Shallow (𝔮 : Ideal A) : Prop := ∀ a ∈ 𝔮, ∀ b ∈ 𝔮, (∀ t, a ∣ b * t → a ∣ t) → a = 0

theorem hartogs {k : Type} [Field k] [Algebra A k] [IsFractionRing A k] [IsNoetherianRing A] (z : k)
    (h : ∀ 𝔮 : Ideal A, 𝔮.IsPrime → Shallow 𝔮 → ∃ s ∉ 𝔮, ∃ t, algebraMap A k t = s • z) : ∃ t, algebraMap A k t = z := by
  by_contra n
  have e (s : A) (z : k) : s ∈ (⊥ : Submodule A _).colon {(1 : Submodule A k).mkQ z} ↔ ∃ t, algebraMap A k t = s • z := by
    rw [Submodule.mem_colon_singleton, ← map_smul, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  obtain ⟨𝔮, as, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A ((1 : Submodule A k).mkQ z) (by simpa using n)
  obtain ⟨pr, y, rfl⟩ := isAssociatedPrime_iff.1 as
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  refine (h _ pr fun a ha b hb reg => ?_).elim fun s hs => hs.1 (le ((e _ _).2 hs.2))
  obtain ⟨s, hs⟩ := (e _ _).1 ha
  obtain ⟨t, ht⟩ := (e _ _).1 hb
  rw [Algebra.smul_def] at hs ht
  obtain ⟨c, rfl⟩ := reg s ⟨t, IsFractionRing.injective A k (by rw [map_mul, map_mul, hs, ht, mul_left_comm])⟩
  rw [map_mul, mul_eq_mul_left_iff] at hs
  simpa using hs.resolve_left fun h => pr.one_notMem ((e _ _).2 ⟨c, by rwa [one_smul]⟩)

def Reg (I : Ideal A) (a b : A) : Prop := ∀ t, b * t ∈ Ideal.span {a} ⊔ I → t ∈ Ideal.span {a} ⊔ I

theorem reg_iff (f : A →+* B) (s : Function.Surjective f) {a b} : Reg (RingHom.ker f) a b ↔ ∀ t, f a ∣ f b * t → f a ∣ t := by
  simp only [Reg, s.forall, ← Ideal.comap_map_of_surjective' f s, Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton, map_mul]

theorem exists_local [Algebra A B] [Module.Flat A B] [IsNoetherianRing B] [IsLocalRing R] (I : Ideal A) (pr : (I.map (algebraMap A B)).IsPrime)
    (x : B →+* R) (hx : I.map (algebraMap A B) ≤ RingHom.ker x) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (_ : IsDomain C) (y : B →+* C) (f : C →+* R), IsLocalHom f ∧
      x = f.comp y ∧ I.map (algebraMap A B) ≤ RingHom.ker y ∧
      ∀ a b, Reg I a b → ∀ t, y (algebraMap A B a) ∣ y (algebraMap A B b) * t → y (algebraMap A B a) ∣ t := by
  let P := (maximalIdeal R).comap x
  let L := Localization.AtPrime P
  let J := I.map (algebraMap A L)
  have e : J = (I.map (algebraMap A B)).map (algebraMap B L) := by rw [Ideal.map_map]; rfl
  have : J.IsPrime := e ▸ Ideal.isPrime_map_of_isLocalizationAtPrime P (hx.trans (Ideal.ker_le_comap x))
  obtain ⟨g, hg⟩ : ∃ g : L →+* R, ∀ b, g (algebraMap B L b) = x b :=
    ⟨_, IsLocalization.lift_eq (M := P.primeCompl) (g := x) fun s => not_not.1 s.2⟩
  have le : J ≤ RingHom.ker g := e.trans_le (Ideal.map_le_iff_le_comap.2 fun b m => (hg b).trans (hx m))
  refine ⟨L ⧸ J, inferInstance, .of_surjective' _ Ideal.Quotient.mk_surjective, inferInstance, inferInstance, algebraMap _ _, Ideal.Quotient.lift J g le,
    ⟨Ideal.Quotient.mk_surjective.forall.2 fun a (u : IsUnit (g a)) => .map _ ?_⟩, RingHom.ext fun b => (hg b).symm,
    fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (e.ge (Ideal.mem_map_of_mem _ m)), fun a b r => ?_⟩
  · obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj P.primeCompl a
    have := u.mul ((IsLocalization.map_units L s).map g)
    rw [← map_mul, h, hg] at this
    exact isUnit_of_mul_isUnit_left (h.symm ▸ IsLocalization.map_units (M := P.primeCompl) L ⟨b, not_not.2 this⟩ : IsUnit (a * algebraMap B L s))
  refine (reg_iff (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (a := algebraMap A L a) (b := algebraMap A L b)).1 fun t => ?_
  simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mk_ker] using FlatColon.mem (y := t) r

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (maximalIdeal A) A] [PComplete p A]

theorem reg_of_chars {γ g g' : G} (a b : G →ₜ* Multiplicative ℤ_[p]) (a1 : a γ = 1) (a2 : a g ≠ 1) (b1 : b γ = 1) (b2 : b g = 1) (b3 : b g' ≠ 1)
    (n : ¬ IsOfFinOrder γ) {P P' : A[X]} (o : P.coeff 0 = 1) (o' : P'.coeff 0 = 1) :
    Reg (.span {of A γ - 1}) 0 (aeval (of A g) P) ∧ Reg (.span {of A γ - 1}) (aeval (of A g) P) (aeval (of A g') P') := by
  have ne {P : A[X]} (o : P.coeff 0 = 1) : P.map (residue A) ≠ 0 := ne_of_apply_ne (coeff · 0) (by simp [o])
  constructor
  · intro t
    simpa [Ideal.mem_span_singleton] using (IndepPair.of_hom n a a1 (not_isOfFinOrder_of_isMulTorsionFree a2)).dvd_of_dvd_mul (x := t)
      ((monic_X_sub_C (1 : A)).map _).ne_zero (ne o)
  let N := (Subgroup.closure {γ}).topologicalClosure
  have : IsClosed (N : Set G) := isClosed_closure
  let π : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let d (a : G →ₜ* Multiplicative ℤ_[p]) (h : a γ = 1) : G ⧸ N →ₜ* Multiplicative ℤ_[p] :=
    ⟨QuotientGroup.lift N a (Subgroup.topologicalClosure_minimal _ (by simpa) (isClosed_eq a.continuous continuous_const)), a.continuous.quotient_lift _⟩
  have k : RingHom.ker (push A π).toRingHom = .span {of A γ - 1} := (ker_push π).trans <| by
    rw [show {g | π g = 1} = N from Set.ext QuotientGroup.eq_one_iff, augIdeal_topologicalClosure, augIdeal, Set.image_singleton]
  have i : IndepPair (π g) (π g') := .of_hom (fun h => not_isOfFinOrder_of_isMulTorsionFree a2 ((d a a1).toMonoidHom.isOfFinOrder h)) (d b b1) b2
    (not_isOfFinOrder_of_isMulTorsionFree b3)
  rw [← k, reg_iff (push A π).toRingHom (push_surjective QuotientGroup.mk_surjective)]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algHom_apply, push_of]
  exact fun _ => i.dvd_of_dvd_mul (ne o) (ne o')

end ArtinSoluble.L.Rep.HartogsAlgebra
