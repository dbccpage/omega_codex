import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChartLifts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Main

open CategoryTheory Ideal PadicHodge Function
open scoped TensorProduct
universe u

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CrystallineGluing
section
variable (W : Type) {M : Type} [CommRing W] [AddCommGroup M] [Module W M] {J : Type} (e : J → M)
def phi (N : Type u) [AddCommGroup N] [Module W N] : (J →₀ N) →+ M ⊗[W] N :=
  Finsupp.liftAddHom fun j => (TensorProduct.mk W M N (e j)).toAddMonoidHom
theorem phi_eq (N : Type u) [AddCommGroup N] [Module W N] (y : J →₀ N) :
    phi W e N y = y.sum fun j x => e j ⊗ₜ[W] x := rfl
theorem phi_single (N : Type u) [AddCommGroup N] [Module W N] (j : J) (x : N) :
    phi W e N (Finsupp.single j x) = e j ⊗ₜ[W] x := by simp [phi]
theorem phi_nat {N N' : Type u} [AddCommGroup N] [Module W N] [AddCommGroup N'] [Module W N']
    (f : N →ₗ[W] N') (y : J →₀ N) :
    f.lTensor M (phi W e N y) = phi W e N' (Finsupp.mapRange.linearMap f y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single j x => simp [phi_single]
omit [Module W M] in
theorem five {A A' B B' C C' : Type*} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
    [AddCommGroup B'] [AddCommGroup C] [AddCommGroup C'] (i : A →+ B) (q : B →+ C) (i' : A' →+ B')
    (q' : B' →+ C') (a : A →+ A') (b : B →+ B') (c : C →+ C') (h1 : ∀ x, b (i x) = i' (a x))
    (h2 : ∀ x, c (q x) = q' (b x)) (hi : Injective i) (hq : Surjective q) (ex : Exact i q)
    (hi' : Injective i') (ex' : Exact i' q') (ha : Bijective a) (hc : Bijective c) : Bijective b := by
  refine ⟨(injective_iff_map_eq_zero b).2 fun x hx => ?_, fun y => ?_⟩
  · have : q x = 0 := hc.1 (by rw [h2, hx, map_zero, map_zero])
    obtain ⟨z, rfl⟩ := (ex x).1 this
    rw [h1] at hx
    have := ha.1 (hi' (hx.trans (map_zero _).symm) |>.trans (map_zero _).symm)
    rw [this, map_zero]
  · obtain ⟨z, hz⟩ := hc.2 (q' y)
    obtain ⟨x, rfl⟩ := hq z
    rw [h2] at hz
    obtain ⟨w, hw⟩ := (ex' (y - b x)).1 (by rw [map_sub, hz, sub_self])
    obtain ⟨v, rfl⟩ := ha.2 w
    exact ⟨x + i v, by rw [map_add, h1, hw]; abel⟩
theorem step [Module.Flat W M] (π : W) (n : ℕ)
    (h1 : ∀ (N : Type u) [AddCommGroup N] [Module W N], (∀ x : N, π • x = 0) → Bijective (phi W e N))
    (hn : ∀ (N : Type u) [AddCommGroup N] [Module W N], (∀ x : N, π ^ n • x = 0) → Bijective (phi W e N))
    (N : Type u) [AddCommGroup N] [Module W N] (hN : ∀ x : N, π ^ (n + 1) • x = 0) :
    Bijective (phi W e N) := by
  let S : Submodule W N := LinearMap.range (π • LinearMap.id : N →ₗ[W] N)
  have hS : ∀ x : S, π ^ n • x = 0 := by
    rintro ⟨_, y, rfl⟩
    refine Subtype.ext ?_
    change π ^ n • π • y = 0
    rw [smul_smul, ← pow_succ, hN]
  have hQ : ∀ x : N ⧸ S, π • x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, rfl⟩
  have ex : Exact S.subtype S.mkQ := LinearMap.exact_subtype_mkQ S
  refine five (Finsupp.mapRange.linearMap S.subtype).toAddMonoidHom
    (Finsupp.mapRange.linearMap S.mkQ).toAddMonoidHom (S.subtype.lTensor M).toAddMonoidHom
    (S.mkQ.lTensor M).toAddMonoidHom (phi W e S) (phi W e N) (phi W e (N ⧸ S)) (fun y => (phi_nat W e _ y).symm)
    (fun y => (phi_nat W e _ y).symm) (Finsupp.mapRange_injective _ (map_zero _) S.injective_subtype)
    (Finsupp.mapRange_surjective _ (map_zero _) S.mkQ_surjective) ?_
    (Module.Flat.lTensor_preserves_injective_linearMap _ S.injective_subtype)
    (lTensor_exact M ex S.mkQ_surjective) (hn S hS) (h1 _ hQ)
  intro y
  constructor
  · intro h
    have hy : ∀ j, y j ∈ S := fun j => by
      have := DFunLike.congr_fun h j
      simpa [Finsupp.mapRange_apply] using this
    classical
    refine ⟨Finsupp.mapRange (fun x => if h : x ∈ S then (⟨x, h⟩ : S) else 0) (by simp) y, ?_⟩
    ext j
    simp [Finsupp.mapRange_apply, hy j]
  · rintro ⟨z, rfl⟩
    ext j
    simp [Finsupp.mapRange_apply]
variable {W}
theorem gen (π : W) (hm : (span {π}).IsMaximal) : ∃ (J : Type) (e : J → M),
    ∀ (N : Type u) [AddCommGroup N] [Module W N], (∀ x : N, π • x = 0) → Bijective (phi W e N) := by
  let I := span {π}
  letI : Field (W ⧸ I) := Ideal.Quotient.field I
  let b := Module.Basis.ofVectorSpace (W ⧸ I) (M ⧸ (I • ⊤ : Submodule W M))
  obtain ⟨s, hs⟩ : ∃ s : (M ⧸ (I • ⊤ : Submodule W M)) → M, ∀ v, Submodule.Quotient.mk (s v) = v :=
    ⟨fun v => (Submodule.Quotient.mk_surjective _ v).choose, fun v => (Submodule.Quotient.mk_surjective _ v).choose_spec⟩
  refine ⟨_, fun j => s (b j), fun N _ _ hN => ?_⟩
  have hI : ∀ r ∈ I, ∀ x : N, r • x = 0 := fun r hr x => by
    obtain ⟨c, rfl⟩ := mem_span_singleton'.1 hr
    rw [mul_smul, hN, smul_zero]
  letI : Module (W ⧸ I) N := Module.IsTorsionBySet.module (I := I) fun x r => hI r r.2 x
  have hsm : ∀ (r : W) (x : N), (Ideal.Quotient.mk I r) • x = r • x := fun r x => rfl
  have hv : ∀ (r : W) (m : M), (Submodule.Quotient.mk (r • m) : M ⧸ (I • ⊤ : Submodule W M)) =
      (Ideal.Quotient.mk I r) • Submodule.Quotient.mk m := fun r m => rfl
  let B : M →ₗ[W] N →ₗ[W] (_ →₀ N) := LinearMap.mk₂ W
    (fun m x => (b.repr (Submodule.Quotient.mk m)).mapRange (· • x) (zero_smul _ _))
    (fun m m' x => by
      ext j; simp [Finsupp.mapRange_apply, add_smul, Submodule.Quotient.mk_add])
    (fun r m x => by
      ext j
      rw [hv, map_smul]
      simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, mul_smul, hsm])
    (fun m x x' => by ext j; simp [Finsupp.mapRange_apply])
    (fun r m x => by
      ext j
      simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, ← hsm r]
      exact smul_comm _ _ _)
  let ψ := TensorProduct.lift B
  have hB : ∀ m x, ψ (m ⊗ₜ x) = (b.repr (Submodule.Quotient.mk m)).mapRange (· • x) (zero_smul _ _) :=
    fun m x => rfl
  have hz : ∀ y ∈ (I • ⊤ : Submodule W M), ∀ x : N, y ⊗ₜ[W] x = 0 := fun y hy x => by
    induction hy using Submodule.smul_induction_on' with
    | smul r hr n _ => rw [TensorProduct.smul_tmul, hI r hr, TensorProduct.tmul_zero]
    | add a _ c _ h1 h2 => rw [TensorProduct.add_tmul, h1, h2, add_zero]
  have l : ∀ y, ψ (phi W (fun j => s (b j)) N y) = y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | single j x =>
      rw [phi_single, hB, hs, b.repr_self, Finsupp.mapRange_single, one_smul]
  have r : ∀ t, phi W (fun j => s (b j)) N (ψ t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul m x =>
      obtain ⟨ρ, hρ⟩ : ∃ ρ : W ⧸ I → W, ∀ c, Ideal.Quotient.mk I (ρ c) = c :=
        ⟨fun c => (Ideal.Quotient.mk_surjective c).choose,
          fun c => (Ideal.Quotient.mk_surjective c).choose_spec⟩
      set c := b.repr (Submodule.Quotient.mk m) with hc
      have e1 : phi W (fun j => s (b j)) N (ψ (m ⊗ₜ x)) =
          (∑ j ∈ c.support, ρ (c j) • s (b j)) ⊗ₜ[W] x := by
        rw [hB, phi_eq, Finsupp.sum_mapRange_index (fun _ => TensorProduct.tmul_zero _ _),
          TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hc, TensorProduct.smul_tmul, ← hsm, hρ]
      have e2 : (Submodule.Quotient.mk (∑ j ∈ c.support, ρ (c j) • s (b j)) :
          M ⧸ (I • ⊤ : Submodule W M)) = Submodule.Quotient.mk m := by
        have := b.linearCombination_repr (Submodule.Quotient.mk m)
        rw [← this, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, ← Submodule.mkQ_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.mkQ_apply, hv, hρ, hs]
      have e3 := hz _ ((Submodule.Quotient.eq _).1 e2.symm) x
      rw [e1]
      rw [TensorProduct.sub_tmul, sub_eq_zero] at e3
      exact e3.symm
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩
theorem gen_all [Module.Flat W M] (π : W) (hm : (span {π}).IsMaximal) : ∃ (J : Type) (e : J → M),
    ∀ (N : Type u) [AddCommGroup N] [Module W N] (n : ℕ), (∀ x : N, π ^ n • x = 0) →
      Bijective (phi W e N) := by
  obtain ⟨J, e, h⟩ := gen.{u} (M := M) π hm
  refine ⟨J, e, fun N _ _ n => ?_⟩
  induction n generalizing N with
  | zero =>
    intro hN
    refine h N fun x => ?_
    rw [show x = 0 by simpa using hN x, smul_zero]
  | succ n ih => exact step W e π n h (fun N i1 i2 => @ih N i1 i2) N
end
end CrystallineGluing
open CrystallineGluing in
theorem free : T.Free.{u} p := by
  refine ⟨?_, fun {R₀} _ ι D => ?_⟩
  · obtain ⟨e, -, -⟩ := maxPeriodRingEquiv_holds p
    have := (PhiModuleAlgebra.mDom (p := p)).1
    exact e.toMulEquiv.isDomain _
  · have hdo : IsDomain D.W := inferInstanceAs (IsDomain (WittVector p D.k))
    have hdv : IsDiscreteValuationRing D.W :=
      inferInstanceAs (IsDiscreteValuationRing (WittVector p D.k))
    have hm : (span {(p : D.W)}).IsMaximal := by
      refine Ideal.Quotient.maximal_of_isField _ ?_
      exact (WittVector.quotientPEquiv (p := p) (k := D.k)).toMulEquiv.isField (Field.toIsField D.k)
    have ht : Module.IsTorsionFree D.W (AmaxRing p) := by
      refine Module.isTorsionFree_iff_smul_eq_zero.2 fun {w m} h => ?_
      by_cases hw : w = 0
      · exact Or.inl hw
      right
      obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' (p := p) (k := D.k) w hw
      let u' : D.W := (u : WittVector p D.k)
      have hu' : IsUnit u' := u.isUnit
      have h' : (p : AmaxRing p) ^ n * (D.ω₀ u' * m) = 0 := by
        have e : (p : AmaxRing p) ^ n * D.ω₀ u' = D.ω₀ ((p : D.W) ^ n * u') := by
          rw [map_mul, map_pow, map_natCast]
        rw [← mul_assoc, e]; exact h
      have tf : ∀ (n : ℕ) (y : AmaxRing p), (p : AmaxRing p) ^ n * y = 0 → y = 0 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          refine fun y hy => ih y (amax_p_torsionFree _ _ ?_)
          rw [← mul_assoc, ← pow_succ']; exact hy
      exact (hu'.map D.ω₀).mul_right_eq_zero.1 (tf n _ h')
    have hf : Module.Flat D.W (AmaxRing p) := inferInstance
    obtain ⟨J, e, h⟩ := gen_all.{u} (M := AmaxRing p) (p : D.W) hm
    exact ⟨hf, J, e, fun N _ _ n hN => h N n hN⟩
end
end PerfectRingCohomology.CrystallinePoincareLemma
