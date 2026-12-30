import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.MacLaneResolution
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.RadicalIdeals
noncomputable section
open CategoryTheory
namespace ArtinAllFields.GammaSpaceModel.Witt

variable {p : ℕ} [hp : Fact p.Prime] {𝒯 : Type*} [Category.{0} 𝒯]

structure FreeRing (T : 𝒯 ⥤ ModuleCat.{0} (ZMod p)) (F A : 𝒯) (M O : Type) [CommMonoid M] [CommRing O] [Algebra (ZMod p) O] where
  η : F ⟶ A
  sub : (F ⟶ A) → (A ⟶ A)
  η_sub : ∀ v, η ≫ sub v = v
  sub_sub : ∀ v w, sub (v ≫ sub w) = sub v ≫ sub w
  mul : M → (A ⟶ A)
  mul_sub : ∀ m w, ∃ m', mul m ≫ sub w = sub w ≫ mul m'
  perfect : Function.Bijective fun m : M => m ^ p
  e : (F ⟶ A) ≃ (ℕ → M)
  e_mul : ∀ v m i, e (v ≫ mul m) i = m * e v i
  θ : T.obj A ≃ₗ[ZMod p] O
  reduced : IsReduced O
  Φ : MonoidAlgebra (ZMod p) M →ₐ[ZMod p] O
  surj : Function.Surjective Φ
  θ_mul : ∀ m x, θ (T.map (mul m) x) = Φ (.single m 1) * θ x
  one : ∃ (o : F ⟶ A) (t : _), (∀ w, o ≫ sub w = o) ∧ θ (T.map o t) = 1

theorem charP_monoidAlgebra (M : Type) [CommMonoid M] : CharP (MonoidAlgebra (ZMod p) M) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p

attribute [local instance] charP_monoidAlgebra

theorem perfect_monoidAlgebra {M : Type} [CommMonoid M] (h : Function.Bijective fun m : M => m ^ p) :
    PerfectRing (MonoidAlgebra (ZMod p) M) p := by
  let e := MonoidAlgebra.domCongr (ZMod p) (ZMod p) (MulEquiv.ofBijective (powMonoidHom p) h)
  have this (x) : x ^ p = e x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [hp.out.ne_zero]
    | add x y hx hy => rw [add_pow_char, hx, hy, map_add]
    | single m c => rw [MonoidAlgebra.single_pow, ZMod.pow_card]; exact (MonoidAlgebra.domCongr_single (R := ZMod p) (MulEquiv.ofBijective (powMonoidHom p) h) m c).symm
  exact ⟨(funext this) ▸ e.bijective⟩

variable {T : 𝒯 ⥤ ModuleCat.{0} (ZMod p)} {F A : 𝒯} {M O : Type} [CommMonoid M] [CommRing O] [Algebra (ZMod p) O]
variable (S : FreeRing T F A M O) (R : Res F T)

namespace FreeRing

def Equivariant {B B' : Type} (h : Fr (ZMod p) B (F ⟶ A) →ₗ[ZMod p] Fr (ZMod p) B' (F ⟶ A)) : Prop :=
  ∀ w x, h (fmap (S.sub w) x) = fmap (S.sub w) (h x)

theorem exists_lift (n : ℕ) (N : Submodule (ZMod p) (Fr (ZMod p) (R.B n) (F ⟶ A))) (hN : ∀ w, ∀ x ∈ N, fmap (S.sub w) x ∈ N)
    (u : Module.End (ZMod p) (Fr (ZMod p) (R.B n) (F ⟶ A))) (hu : S.Equivariant u) (H : ∀ x, ∃ z, u x - R.d n A z ∈ N) :
    ∃ h, S.Equivariant h ∧ ∀ x, u x - R.d n A (h x) ∈ N := by
  choose z hz using H
  refine ⟨ev _ fun b v => fmap (S.sub v) (z (gen _ b S.η)), fun w x => ?_, fun x => ?_⟩
  · induction x using Fr.ind with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | gen c b v => simp [S.sub_sub]
  · induction x using Fr.ind with
    | zero => simp
    | add x y hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | gen c b v =>
      have := N.smul_mem c (hN v _ (hz (gen _ b S.η)))
      rw [map_sub, ← hu, fmap_gen, S.η_sub, ← R.d_nat] at this
      simpa only [map_smul, ev_gen, smul_sub] using this

set_option maxHeartbeats 600000 in
theorem aux (Λ : Type) [CommRing Λ] [Algebra (ZMod p) Λ] [Module Λ (MonoidAlgebra (ZMod p) (F ⟶ A))]
    [IsScalarTower (ZMod p) Λ (MonoidAlgebra (ZMod p) (F ⟶ A))] (perf : Perf p (⊥ : Ideal Λ))
    (red : Red Λ (MonoidAlgebra (ZMod p) (F ⟶ A))) (μ : M → Λ)
    (ind : ∀ Q : Λ → Prop, (∀ m, Q (μ m)) → (∀ x y, Q x → Q y → Q (x + y)) → (∀ (c : ZMod p) x, Q x → Q (c • x)) → ∀ x, Q x)
    (hμ : ∀ m (v : F ⟶ A), μ m • MonoidAlgebra.single v (1 : ZMod p) = .single (v ≫ S.mul m) 1)
    (Φ : Λ →ₐ[ZMod p] O) (surj : Function.Surjective Φ) (hΦ : ∀ m x, S.θ (T.map (S.mul m) x) = Φ (μ m) * S.θ x)
    (n : ℕ) (c : Fr (ZMod p) (R.B (n + 1)) (F ⟶ A) →ₗ[ZMod p] T.obj A)
    (hc : ∀ m x, c (fmap (S.mul m) x) = T.map (S.mul m) (c x)) (cd : ∀ x, c (R.d (n + 1) A x) = 0) :
    ∃ h, S.Equivariant h ∧ ∀ x, c (h (R.d n A x)) = c x := by
  have := S.reduced
  have mul {B : Type} (m) (x : Fr (ZMod p) B (F ⟶ A)) : μ m • x = fmap (S.mul m) x := by
    induction x using Fr.ind with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy]
    | gen c b v => rw [map_smul, fmap_gen, smul_comm, gen, Finsupp.smul_single, hμ]; rfl
  have lin {B : Type} (c : Fr (ZMod p) B (F ⟶ A) →ₗ[ZMod p] T.obj A) (hc : ∀ m x, c (fmap (S.mul m) x) = T.map (S.mul m) (c x)) (x) :
      ∀ l : Λ, S.θ (c (l • x)) = Φ l * S.θ (c x) :=
    ind _ (fun m => by rw [mul, hc, hΦ]) (fun a b ha hb => by simp only [add_smul, map_add, ha, hb, add_mul])
      fun r a ha => by simp only [smul_assoc, map_smul, ha, smul_mul_assoc]
  let I := RingHom.ker Φ
  have kill {B : Type} (c : Fr (ZMod p) B (F ⟶ A) →ₗ[ZMod p] T.obj A) (hc : ∀ m x, c (fmap (S.mul m) x) = T.map (S.mul m) (c x)) (x)
      (hx : x ∈ I • (⊤ : Submodule Λ (Fr (ZMod p) B (F ⟶ A)))) : c x = 0 := by
    refine Submodule.smul_induction_on hx (fun l hl y _ => S.θ.injective ?_) fun x y hx hy => by rw [map_add, hx, hy, add_zero]
    rw [lin c hc, RingHom.mem_ker.1 hl, zero_mul, map_zero]
  have dl (n x) : ∀ l : Λ, R.d n A (l • x) = l • R.d n A x :=
    ind _ (fun m => by rw [mul, mul, R.d_nat]) (fun a b ha hb => by simp only [add_smul, map_add, ha, hb])
      fun r a ha => by simp only [smul_assoc, map_smul, ha]
  let d (n) : Fr (ZMod p) (R.B (n + 1)) (F ⟶ A) →ₗ[Λ] Fr (ZMod p) (R.B n) (F ⟶ A) := ⟨(R.d n A).toAddHom, fun l x => dl n x l⟩
  have de (n x) : d n x = R.d n A x := rfl
  have dd (n x) := (R.exact n A).apply_apply_eq_zero x
  have ac := acyc_of_kills (L := fun n => Fr (ZMod p) (R.B n) (F ⟶ A)) (I := I) d perf
    (fun x ⟨k, h⟩ => IsReduced.eq_zero (Φ x) ⟨k, by rw [← map_pow]; exact h⟩) bot_le (fun n => red.finsupp _) dd
    (fun a ha x _ => by
      obtain ⟨y, hy⟩ := (R.exact₀ A _).1 (kill _ (fun m => R.ε_nat _) (a • x) (Submodule.smul_mem_smul ha trivial))
      exact ⟨y, by rw [de, hy, sub_self]; exact zero_mem _⟩)
    (fun n a ha x hx => by
      rw [Submodule.bot_smul, Submodule.mem_bot] at hx
      obtain ⟨y, hy⟩ := (R.exact n A _).1 hx
      exact ⟨a • y, by rw [de, dl, hy, sub_self]; exact zero_mem _⟩)
  have ex (n x) (hx : R.d n A x ∈ I • (⊤ : Submodule Λ (Fr (ZMod p) (R.B n) (F ⟶ A)))) :
      ∃ z, x - R.d (n + 1) A z ∈ I • (⊤ : Submodule Λ (Fr (ZMod p) (R.B (n + 1)) (F ⟶ A))) := by
    obtain ⟨y, hy, e⟩ : ∃ y ∈ I • (⊤ : Submodule Λ (Fr (ZMod p) (R.B (n + 1)) (F ⟶ A))),
        R.d n A x - d n y ∈ (⊥ : Ideal Λ) • (⊤ : Submodule Λ (Fr (ZMod p) (R.B n) (F ⟶ A))) := by
      cases n with
      | zero => exact ac.1 _ hx (zero_mem _)
      | succ n => exact ac.2 n _ hx (by rw [de, dd]; exact zero_mem _)
    rw [Submodule.bot_smul, Submodule.mem_bot, de, ← map_sub] at e
    obtain ⟨z, hz⟩ := (R.exact n A _).1 e
    exact ⟨z, by rwa [hz, sub_sub_cancel]⟩
  obtain ⟨o, so, eo⟩ : ∃ o, (∀ w, fmap (S.sub w) o = o) ∧ ∀ l : Λ, S.θ (R.ε A (l • o)) = Φ l := by
    obtain ⟨o, t, h, e⟩ := S.one
    obtain ⟨x, rfl⟩ := R.surj F t
    exact ⟨fmap o x, fun w => by rw [fmap_fmap, h], fun l => by rw [lin _ fun m => R.ε_nat _, R.ε_nat, e, mul_one]⟩
  have semi (w) : ∀ l : Λ, ∃ l' : Λ, ∀ n (x : Fr (ZMod p) (R.B n) (F ⟶ A)), fmap (S.sub w) (l • x) = l' • fmap (S.sub w) x := by
    refine ind _ (fun m => ?_) ?_ ?_
    · obtain ⟨m', h⟩ := S.mul_sub m w
      exact ⟨μ m', fun n x => by rw [mul, mul, fmap_fmap, fmap_fmap, h]⟩
    · rintro a b ⟨a', ha⟩ ⟨b', hb⟩
      exact ⟨a' + b', fun n x => by rw [add_smul, map_add, ha, hb, add_smul]⟩
    · rintro r a ⟨a', ha⟩
      exact ⟨r • a', fun n x => by rw [smul_assoc, map_smul, ha, smul_assoc]⟩
  have st (n w x) (hx : x ∈ I • (⊤ : Submodule Λ (Fr (ZMod p) (R.B n) (F ⟶ A)))) :
      fmap (S.sub w) x ∈ I • (⊤ : Submodule Λ (Fr (ZMod p) (R.B n) (F ⟶ A))) := by
    refine Submodule.smul_induction_on hx (fun l hl y _ => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    obtain ⟨l', h⟩ := semi w l
    rw [h]
    refine Submodule.smul_mem_smul (RingHom.mem_ker.2 ?_) trivial
    rw [← eo, ← so w, ← h, R.ε_nat, kill _ (fun m => R.ε_nat _) _ (Submodule.smul_mem_smul hl trivial), map_zero, map_zero]
  have main (n) : ∃ h, S.Equivariant h ∧ ∀ x, R.d n A (x - h (R.d n A x)) ∈ I • (⊤ : Submodule Λ (Fr (ZMod p) (R.B n) (F ⟶ A))) := by
    induction n with
    | zero =>
      obtain ⟨h, eq, H⟩ := S.exists_lift R 0 ((Λ ∙ o).restrictScalars _) (fun w x hx => by
          obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.1 (show x ∈ Λ ∙ o from hx)
          obtain ⟨l', h⟩ := semi w l
          exact Submodule.mem_span_singleton (R := Λ).2 ⟨l', by rw [h, so]⟩) .id (fun _ _ => rfl) fun x => by
          obtain ⟨l, hl⟩ := surj (S.θ (R.ε A x))
          obtain ⟨z, hz⟩ := (R.exact₀ A (x - l • o)).1 (S.θ.injective (by rw [map_sub, map_sub, eo, hl, sub_self, map_zero]))
          exact ⟨z, Submodule.mem_span_singleton (R := Λ).2 ⟨l, by rw [hz, LinearMap.id_apply, sub_sub_cancel]⟩⟩
      refine ⟨h, eq, fun x => ?_⟩
      obtain ⟨l, hl⟩ := Submodule.mem_span_singleton (R := Λ).1 (H (R.d 0 A x))
      rw [LinearMap.id_apply, ← map_sub] at hl
      rw [← hl]
      exact Submodule.smul_mem_smul (RingHom.mem_ker.2 (by rw [← eo, hl, (R.exact₀ A).apply_apply_eq_zero, map_zero])) trivial
    | succ n ih =>
      obtain ⟨g, eg, G⟩ := ih
      obtain ⟨h, eq, H⟩ := S.exists_lift R (n + 1) ((I • (⊤ : Submodule Λ _)).restrictScalars _) (st _) (.id - g ∘ₗ R.d n A)
        (fun w x => by simp [R.d_nat, eg w]) fun x => ex n (x - g (R.d n A x)) (G x)
      exact ⟨h, eq, fun x => by simpa [dd] using H (R.d _ A x)⟩
  obtain ⟨h, eq, H⟩ := main n
  refine ⟨h, eq, fun x => ?_⟩
  obtain ⟨z, hz⟩ := ex n _ (H x)
  have := kill c hc _ hz
  rwa [map_sub, cd, sub_zero, map_sub, sub_eq_zero, eq_comm] at this

theorem exists_homotopy (n : ℕ) (c : Fr (ZMod p) (R.B (n + 1)) (F ⟶ A) →ₗ[ZMod p] T.obj A)
    (hc : ∀ m x, c (fmap (S.mul m) x) = T.map (S.mul m) (c x)) (cd : ∀ x, c (R.d (n + 1) A x) = 0) :
    ∃ h, S.Equivariant h ∧ ∀ x, c (h (R.d n A x)) = c x := by
  obtain ⟨_, e, he⟩ : ∃ (_ : CommMonoid (F ⟶ A)) (e : (F ⟶ A) ≃* (ℕ → M)), ∀ v m i, e (v ≫ S.mul m) i = m * e v i :=
    ⟨S.e.commMonoid, S.e.mulEquiv, S.e_mul⟩
  let δ : M →* (F ⟶ A) := e.symm.toMonoidHom.comp (Pi.constMonoidHom ℕ M)
  let f := MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) δ
  let _ := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom f
  have := perfect_monoidAlgebra S.perfect
  have := perfect_monoidAlgebra (p := p) (M := F ⟶ A) <| (e.bijective.of_comp_iff' _).1 <| by
    convert (S.perfect.comp_left (α := ℕ)).comp e.bijective using 1
    ext v i; simp
  have root := surjective_frobenius (MonoidAlgebra (ZMod p) M) p
  refine S.aux R (MonoidAlgebra (ZMod p) M) ⟨?_, CharP.cast_eq_zero _ p, fun x => (root x).imp fun y h => sub_eq_zero.2 h.symm⟩
    (Red.algebra (p := p) _ root) (.single · 1) (fun Q a b c x => MonoidAlgebra.induction_on x a b c) (fun m v => ?_)
    S.Φ S.surj S.θ_mul n c hc cd
  · exact (Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt).2 fun x h =>
      injective_frobenius (MonoidAlgebra (ZMod p) M) p (Eq.trans h (map_zero _).symm)
  · have : v ≫ S.mul m = δ m * v := e.injective (funext fun i => by simp [he, δ])
    show f _ * _ = _
    simp [f, this]

end FreeRing
end ArtinAllFields.GammaSpaceModel.Witt
