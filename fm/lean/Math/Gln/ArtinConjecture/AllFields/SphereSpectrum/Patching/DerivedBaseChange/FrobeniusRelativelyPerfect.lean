import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedBaseChange.TorIndependence
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function
namespace ArtinAllFields.SphereSpectrum.Pat.Der
variable {p : ℕ} [hp : Fact p.Prime] {Λ A K L X : Type} [CommRing Λ] [CommRing A] {σ : Λ →+* Λ} {φ : Λ →+* A}
  [AddCommGroup K] [Module Λ K] [AddCommGroup L] [Module Λ L] [AddCommGroup X] [Module Λ X]

def Cartier (F : X →ₛₗ[σ] X) : Prop := ∀ (E N : ModuleCat.{0} Λ) (ρ : E →ₗ[Λ] N), Surjective ρ → ∀ g : X →ₛₗ[σ] N,
  ∃ (μ : X →ₗ[Λ] N) (ν : X →ₛₗ[σ] E), ∀ x, g x = μ (F x) + ρ (ν x)

theorem Cartier.syzygy {F : X →ₛₗ[σ] X} (c : Cartier F) (h : Indep σ X) [Module.Projective Λ L] {i : K →ₗ[Λ] L} {π : L →ₗ[Λ] X} (s : IsShortExactModules i π)
    {G : L →ₛₗ[σ] L} {H : K →ₛₗ[σ] K} (hG : ∀ x, π (G x) = F (π x)) (hH : ∀ x, i (H x) = G (i x)) {N : Type} [AddCommGroup N] [Module Λ N]
    (g : K →ₛₗ[σ] N) : ∃ (μ : K →ₗ[Λ] N) (ν : L →ₛₗ[σ] N), ∀ x, g x = μ (H x) + ν (i x) := by
  obtain ⟨K', k, bk⟩ := exists_base K σ
  obtain ⟨L', l, bl⟩ := exists_base L σ
  obtain ⟨X', f, bf⟩ := exists_base X σ
  obtain ⟨i', π', s', e1, e2⟩ := s.base ((s.van_zero .projective).1 (h 0)) bk bl bf
  obtain ⟨r, ν, e3⟩ := c _ _ π' s'.surj f
  obtain ⟨rl, e4⟩ := proj_lift s'.surj (r ∘ₗ π)
  obtain ⟨rk, e5⟩ := s'.lift (rl ∘ₗ i) (by simp [e4, s.zero])
  obtain ⟨θ, e6⟩ := s'.lift (l - rl.comp G - ν.comp π) (by simp [e2, e3, e4, hG])
  obtain ⟨g', e7⟩ := bk.lift g
  refine ⟨g' ∘ₗ rk, g'.comp θ, fun x => ?_⟩
  simp only [LinearMap.comp_apply, ← e7, ← map_add]
  exact congrArg _ (s'.inj (by simp [e1, e5, e6, hH, s.zero]))

variable (p) in
def frob (S : Type) [CommRing S] [Algebra (ZMod p) S] : S →+* S := .mk' (powMonoidHom p) fun x y => by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.out x y
  rw [← map_natCast (algebraMap (ZMod p) S), ZMod.natCast_self] at e
  simpa using e

theorem frob_apply [Algebra (ZMod p) A] (x : A) : frob p A x = x ^ p := rfl

variable [Algebra (ZMod p) Λ]

variable (p Λ) in
def frobₗ (S : Type) [CommRing S] [Algebra Λ S] : S →ₛₗ[frob p Λ] S :=
  letI := Algebra.compHom S (algebraMap (ZMod p) Λ)
  ⟨⟨(· ^ p), (frob p S).map_add⟩, fun a x => smul_pow a x p⟩

def IsFrob (F : X →ₛₗ[frob p Λ] X) : Prop := ∃ (S : Type) (_ : CommRing S) (_ : Algebra Λ S) (j : X →ₗ[Λ] S), Injective j ∧
  (∀ x, j (F x) = frobₗ p Λ S (j x)) ∧ ∀ a x, a * j x ∈ j.range

theorem IsFrob.syzygy {F : X →ₛₗ[frob p Λ] X} (h : IsFrob F) {i : K →ₗ[Λ] X →₀ Λ} (s : IsShortExactModules i (Finsupp.linearCombination Λ id)) :
    ∃ (G : (X →₀ Λ) →ₛₗ[frob p Λ] X →₀ Λ) (H : K →ₛₗ[frob p Λ] K), IsFrob H ∧
      (∀ x, Finsupp.linearCombination Λ id (G x) = F (Finsupp.linearCombination Λ id x)) ∧ (∀ x, i (H x) = G (i x)) ∧
      ∀ x, ∃ m : (X →₀ Λ) →ₗ[Λ] K, H x = m (i x) := by
  obtain ⟨S, _, _, j, inj, fr, mul⟩ := h
  obtain ⟨G, eG⟩ : ∃ G : (X →₀ Λ) →ₛₗ[frob p Λ] X →₀ Λ, ∀ x a, G (.single x a) = .single (F x) (frob p Λ a) :=
    ⟨(Finsupp.lmapDomain Λ Λ F).comp (Finsupp.mapRange.linearMap (frob p Λ).toSemilinearMap), by simp⟩
  have hG (x) : Finsupp.linearCombination Λ id (G x) = F (Finsupp.linearCombination Λ id x) := by induction x using Finsupp.induction_linear <;> simp [*]
  obtain ⟨H, hH⟩ := s.lift (φ := frob p Λ) (G.comp i) (by simp [hG, s.zero])
  obtain ⟨J, iJ, eJ⟩ : ∃ J : (X →₀ Λ) →ₗ[Λ] MonoidAlgebra Λ S, Injective J ∧ ∀ x a, J (.single x a) = .single (j x) a :=
    ⟨_, (MonoidAlgebra.basis S Λ).linearIndependent.comp j inj, by simp⟩
  have f1 (x) : J (G x) = frobₗ p Λ _ (J x) := by
    induction x using Finsupp.induction_linear <;> simp [*]
    simp [frobₗ, frob_apply]
  have f2 (x) : j (Finsupp.linearCombination Λ id x) = MonoidAlgebra.lift Λ S S (.id S) (J x) := by induction x using Finsupp.induction_linear <;> simp [*]
  have f3 (a x) : a * J x ∈ J.range := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y h k => rw [map_add, mul_add]; exact add_mem h k
    | single x r =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y h k => rw [add_mul]; exact add_mem h k
      | single a c => obtain ⟨y, e⟩ := mul a x; exact ⟨.single y (c * r), by rw [eJ, eJ, e, MonoidAlgebra.single_mul_single]⟩
  have f4 (a x) : ∃ y, J (i y) = a * J (i x) := by
    obtain ⟨y, e⟩ := f3 a (i x)
    obtain ⟨y, rfl⟩ := (s.ex y).1 (inj (by rw [f2, e, map_mul, ← f2, s.zero]; simp))
    exact ⟨y, e⟩
  have I := iJ.comp s.inj
  refine ⟨G, H, ⟨_, _, _, J ∘ₗ i, I, by simp [hH, f1], f4⟩, hG, hH, fun x => ?_⟩
  choose m e using fun y => f4 (J y * J (i x) ^ (p - 2)) x
  refine ⟨⟨⟨m, fun _ _ => I (by simp [e, add_mul])⟩, fun _ _ => I (by simp [e])⟩, I ?_⟩
  simp [hH, f1, e, frobₗ, ← pow_succ, ← pow_succ', show p - 2 + 1 + 1 = p from Nat.sub_add_cancel hp.out.two_le]

theorem pure_of_kills {Z : Type} (i : K →ₗ[Λ] Z →₀ Λ) (fl : φ.range.subtype.Flat)
    (h : ∀ (N : ModuleCat.{0} A) (g : K →ₛₗ[φ] N) x, (∀ z, φ (i x z) = 0) → g x = 0) : Pure φ i := fun N hN g => by
  have : RingHomSurjective φ.rangeRestrict := ⟨φ.rangeRestrict_surjective⟩
  have : RingHomCompTriple φ.rangeRestrict φ.range.subtype φ := ⟨rfl⟩
  let q := Finsupp.mapRange.linearMap (α := Z) φ.rangeRestrict.toSemilinearMap
  let r : K →ₛₗ[φ.rangeRestrict] _ := q.comp i
  obtain ⟨G, a⟩ := exists_desc (ψ := φ.range.subtype) (χ := φ) (fun _ => rfl) φ.rangeRestrict_surjective r.surjective_rangeRestrict g
    fun x e => h N g x fun z => congrArg (fun y : r.range => (y.1 z).1) e
  obtain ⟨H, b⟩ := Pure.of_flat fl r.range.injective_subtype N hN G
  exact ⟨H.comp q, fun x => (b (r.rangeRestrict x)).trans (a x)⟩

variable (p Λ) in
structure RelPerfect (S : Type) [CommRing S] [Algebra Λ S] : Prop where
  indep : Indep (frob p Λ) S
  lift : ∀ (N : ModuleCat.{0} Λ) (g : S →ₛₗ[frob p Λ] N), ∃ μ : S →ₗ[Λ] N, ∀ x, μ (x ^ p) = g x

theorem RelPerfect.tor {S : Type} [CommRing S] [Algebra Λ S] (h : RelPerfect p Λ S) [Algebra (ZMod p) A] [PerfectRing A p] (fl : φ.range.subtype.Flat) :
    Indep φ S := by
  refine .coind (fun X _ _ => Indep (frob p Λ) X ∧ ∃ F : X →ₛₗ[frob p Λ] X, IsFrob F ∧ Cartier F) ?_
    ⟨h.indep, frobₗ p Λ S, ⟨S, _, _, .id, injective_id, fun _ => rfl, fun _ _ => ⟨_, rfl⟩⟩,
      fun E N ρ _ g => (h.lift N g).imp fun μ e => ⟨0, by simp [frobₗ, e]⟩⟩
  rintro X K _ _ _ _ i s ⟨ind, F, fr, c⟩
  obtain ⟨G, H, fr, hG, hH, sq⟩ := fr.syzygy s
  refine ⟨pure_of_kills i fl fun N g x z => ?_, s.left .projective ind, H, fr, fun E N ρ su g => ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r : A →+* A, ∀ a, r (a ^ p) = a :=
      let e := RingEquiv.ofBijective (frob p A) PerfectRing.bijective_frobenius
      ⟨e.symm, e.symm_apply_apply⟩
    let _ := Module.compHom N (r.comp φ)
    have sm (a : Λ) (y : N) : a • y = r (φ a) • y := rfl
    obtain ⟨μ, ν, e⟩ := c.syzygy ind s hG hH (N := N) ⟨g.toAddHom, fun a x => by rw [sm, frob_apply, φ.map_pow, hr]; exact g.map_smulₛₗ a x⟩
    obtain ⟨m, hm⟩ := sq x
    refine (e x).trans ?_
    rw [hm, show i x = (i x).sum fun z a => a • Finsupp.single z 1 by simp]
    simp only [Finsupp.sum, map_sum, LinearMap.map_smulₛₗ, sm, frob_apply, RingHom.id_apply, map_pow, z]
    simp [hp.out.ne_zero]
  · obtain ⟨μ, ν, e⟩ := c.syzygy ind s hG hH g
    obtain ⟨ν', e'⟩ := proj_lift su ν
    exact ⟨μ, ν'.comp i, by simp [e, e']⟩

theorem flat_range_of_surjective (h : Surjective φ) : φ.range.subtype.Flat := .of_bijective ⟨Subtype.val_injective, fun a => ⟨⟨a, h a⟩, rfl⟩⟩

theorem flat_subring {κ : Type} [Field κ] (R : Subring κ) : R.subtype.Flat := by
  let _ := FractionRing.liftAlgebra R κ
  exact RingHom.flat_algebraMap_iff.2 (.trans R (FractionRing R) κ)

end ArtinAllFields.SphereSpectrum.Pat.Der
