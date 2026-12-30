import Mathlib
namespace ArtinSoluble.L.Multivectors.Germ
open TensorProduct
variable {S S₂ A A₂ T R k : Type} [CommRing S] [CommRing S₂] [CommRing A] [CommRing A₂] [CommRing T] [CommRing R] [Field k]

theorem tensor_lift [Algebra S A] [Algebra S T] (a : A →+* R) (w : T →+* R) (e : ∀ s : S, w (algebraMap _ _ s) = a (algebraMap _ _ s)) :
    ∃ j : A ⊗[S] T →+* R, (∀ x, j (x ⊗ₜ 1) = a x) ∧ ∀ x, j (1 ⊗ₜ x) = w x :=
  letI := (a.comp (algebraMap S A)).toAlgebra
  ⟨(Algebra.TensorProduct.productMap (R := S) ⟨a, fun _ => rfl⟩ ⟨w, e⟩).toRingHom, by simp, by simp⟩

theorem lift_frac {q : A →+* T} {h : A} (fr : ∀ b, ∃ a, q a = q h * b) {g : A →+* R} (u : IsUnit (g h)) (z : RingHom.ker q ≤ RingHom.ker g) :
    ∃ f : T →+* R, f.comp q = g := by
  choose n hn using fr
  obtain ⟨v, hv⟩ := u.exists_left_inv
  have e (a b) (e : q a = q b) : g a = g b := (RingHom.sub_mem_ker_iff _).1 (z ((RingHom.sub_mem_ker_iff _).2 e))
  have key (a) : v * g (n (q a)) = g a := by rw [e _ (h * a) (by simp [hn]), map_mul, ← mul_assoc, hv, one_mul]
  refine ⟨.mk' ⟨⟨fun b => v * g (n b), by simpa using key 1⟩, fun a b => ?_⟩ fun a b => ?_, RingHom.ext key⟩
  · have := e (h * n (a * b)) (n a * n b) (by simp [hn]; ring)
    simp only [map_mul] at this ⊢
    linear_combination v ^ 2 * this - v * g (n (a * b)) * hv
  · simp [e (n (a + b)) (n a + n b) (by simp [hn, mul_add]), mul_add]

theorem uniform {M : Type} [AddCommGroup M] [Module A M] (x : A →+* k) {N N' : Submodule A M} (fg : N.FG) (h : ∀ m ∈ N, ∃ a, x a ≠ 0 ∧ a • m ∈ N') :
    ∃ a, x a ≠ 0 ∧ ∀ m ∈ N, a • m ∈ N' := by
  classical
  obtain ⟨s, rfl⟩ := fg
  choose! a n e using fun m (k : m ∈ s) => h m (Submodule.subset_span k)
  refine ⟨∏ m ∈ s, a m, by simpa [Finset.prod_ne_zero_iff] using n, (Submodule.span_le (p := N'.comap (LinearMap.lsmul A M _))).2 fun m k => ?_⟩
  show (_ : A) • m ∈ N'
  rw [← Finset.prod_erase_mul _ _ k, mul_smul]; exact N'.smul_mem _ (e m k)

def VanishesOnFibreAway [Algebra S A] (I : Ideal S) (h t : A) : Prop :=
  ∀ (R : Type) [CommRing R] (g : A →+* R), I ≤ RingHom.ker (g.comp (algebraMap S A)) → IsUnit (g h) → g t = 0

theorem exists_dies_ker_of_etale [Algebra S A] [Algebra S₂ A₂] {σ : S →+* S₂} (sur : Function.Surjective σ) {q : A →+* A₂}
    (comm : ∀ s, q (algebraMap _ _ s) = algebraMap _ _ (σ s)) (x : A₂ →+* k) {a a₂} (n : x (q a) ≠ 0) (n₂ : x a₂ ≠ 0)
    (_ : Algebra.Etale S (Localization.Away a)) (_ : Algebra.Etale S₂ (Localization.Away a₂)) {t} (z : q t = 0) :
    ∃ h, x (q h) ≠ 0 ∧ VanishesOnFibreAway (RingHom.ker σ) h t := by
  let _ := σ.toAlgebra
  obtain ⟨B, _, _, i, y, _, u, hy⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra S₂ B) (i : A₂ →ₐ[S₂] B) (y : B →+* k),
      Module.Flat S₂ B ∧ IsUnit (i (q a)) ∧ ∀ b, y (i b) = x b := by
    let b := algebraMap _ (Localization.Away a₂) (q a)
    exact ⟨Localization.Away b, _, _, (IsScalarTower.toAlgHom S₂ (Localization.Away a₂) _).comp (IsScalarTower.toAlgHom ..),
      IsLocalization.Away.lift (g := IsLocalization.Away.lift a₂ n₂.isUnit) b (by simpa [b]), .trans _ (Localization.Away a₂) _,
      IsLocalization.Away.algebraMap_isUnit b, by simp⟩
  obtain ⟨j, j₁, j₂⟩ := tensor_lift (S := S) (T := Localization.Away a) (algebraMap S₂ B) (IsLocalization.Away.lift (g := i.toRingHom.comp q) a u)
    fun s => by rw [IsScalarTower.algebraMap_apply S A]; simp [comm]; rfl
  let _ := j.toAlgebra
  have : IsScalarTower S₂ (S₂ ⊗[S] Localization.Away a) B := .of_algebraMap_eq fun s => (j₁ s).symm
  have := Algebra.FormallyUnramified.flat_of_restrictScalars S₂ (S₂ ⊗[S] Localization.Away a) B
  obtain ⟨m, c, v, e, o⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := S₂ ⊗[S] Localization.Away a) (M := B) (ι := Unit)
    (f := fun _ => 1 ⊗ₜ algebraMap A _ t) (x := 1) (Finset.sum_eq_zero fun _ _ => show j _ * _ = 0 by simp [j₂, z])
  obtain ⟨l, -, (ne : y (j _ * _) ≠ 0)⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((congrArg y (e ())).trans (map_sum ..)).symm.trans_ne (by simp))
  obtain ⟨w, (hw : 1 ⊗ₜ w = _)⟩ := Algebra.TensorProduct.includeRight_surjective _ sur (c () l)
  obtain ⟨r, s, hs⟩ := IsLocalization.Away.surj a w
  refine ⟨s * a, ?_, fun R _ g le un => ?_⟩
  · have := congrArg (fun w => y (j (1 ⊗ₜ w))) hs
    rw [← hw, j₂, map_mul] at ne
    simp [j₂, hy] at this
    rw [map_mul, map_mul, ← this]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul ne) (pow_ne_zero _ n)) n
  rw [map_mul, IsUnit.mul_iff] at un
  obtain ⟨f, -, hf⟩ := tensor_lift (S := S) (T := Localization.Away a) (σ.liftOfSurjective sur ⟨_, le⟩) (IsLocalization.Away.lift a un.2) fun s => by
    rw [IsScalarTower.algebraMap_apply S A, RingHom.algebraMap_toAlgebra σ, RingHom.liftOfRightInverse_comp_apply]; simp
  have a := congrArg f (o l)
  have b := congrArg (fun w => f (1 ⊗ₜ w)) hs
  simp [← hw, hf] at a b
  rw [← un.1.mul_left_eq_zero, ← b, ← mul_assoc, a, zero_mul]

theorem exists_dies_forall_of_fg [Algebra S A] {I : Ideal S} (x : A →+* k) {N : Ideal A} (fg : N.FG) (h : ∀ t ∈ N, ∃ h, x h ≠ 0 ∧ VanishesOnFibreAway I h t) :
    ∃ h, x h ≠ 0 ∧ ∀ t ∈ N, VanishesOnFibreAway I h t := by
  obtain ⟨s, rfl⟩ := fg
  choose! a n e using fun m (k : m ∈ s) => h m (Submodule.subset_span k)
  exact ⟨∏ m ∈ s, a m, by simpa [Finset.prod_ne_zero_iff] using n, fun t m R _ g le u => (Ideal.span_le (I := RingHom.ker g)).2
    (fun m k => e m k R g le (isUnit_of_dvd_unit (map_dvd g (Finset.dvd_prod_of_mem a k)) u)) m⟩

theorem exists_conductor [Algebra A T] (fin : Module.Finite A T) (x : A →+* k) {a} (n : x a ≠ 0)
    (s : Function.Surjective (Localization.awayMap (algebraMap A T) a)) : ∃ h, x h ≠ 0 ∧ ∀ t, ∃ b, algebraMap A T b = algebraMap A T h * t := by
  have := uniform x (N' := LinearMap.range (Algebra.linearMap A T)) fin.1 fun t _ => by
    obtain ⟨b, m, e⟩ := Localization.awayMap_surjective_iff.1 s t
    exact ⟨a ^ m, by simp [n], b, by simp [e, Algebra.smul_def]⟩
  simpa [Algebra.smul_def] using this

theorem exists_normal [Algebra A T] [Algebra.IsIntegral A T] [IsDomain A₂] (inj : Function.Injective (algebraMap A T)) (q : A →+* A₂) {h} (n : q h ≠ 0)
    (fr : ∀ t, ∃ b, algebraMap A T b = algebraMap A T h * t) :
    ∃ f : T →+* integralClosure A₂ (FractionRing A₂), ∀ a, f (algebraMap _ _ a) = algebraMap _ _ (q a) := by
  obtain ⟨f, e⟩ := lift_frac fr (g := (algebraMap A₂ (FractionRing A₂)).comp q) (by simpa) (by simp [(RingHom.injective_iff_ker_eq_bot _).1 inj])
  exact ⟨f.codRestrict _ fun t => (Algebra.IsIntegral.isIntegral (R := A) t).map_of_comp_eq q f e.symm, fun a => Subtype.ext (RingHom.congr_fun e a)⟩

end ArtinSoluble.L.Multivectors.Germ
