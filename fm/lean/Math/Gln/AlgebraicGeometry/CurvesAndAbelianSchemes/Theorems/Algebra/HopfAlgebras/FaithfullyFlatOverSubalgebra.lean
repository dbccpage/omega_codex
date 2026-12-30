import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_HopfAlgebra_exists_subalgebra_pow_char_pow_isReduced

set_option autoImplicit false

open scoped TensorProduct

universe u v

theorem solution
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    ∃ (r : ℕ) (K' : Subalgebra k H), K' ≤ K ∧ K'.FG ∧ IsReduced ↥K' ∧
      (K' : Set H) = {y : H | ∃ x ∈ K, y = x ^ p ^ r} ∧
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') := by
  classical
  have hp : p.Prime := Fact.out

  haveI : Algebra.FiniteType k ↥K := ⟨(Subalgebra.fg_top K).mpr hfg⟩
  haveI : IsNoetherianRing ↥K := Algebra.FiniteType.isNoetherianRing k ↥K
  obtain ⟨m, hm⟩ := IsNoetherianRing.isNilpotent_nilradical ↥K
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m ≤ p ^ r := ⟨m, (Nat.lt_pow_self hp.one_lt).le⟩
  have hq0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero

  have hadd : ∀ x y : H, (x + y) ^ p ^ r = x ^ p ^ r + y ^ p ^ r := by
    rcases subsingleton_or_nontrivial H with hH | hH
    · intro x y; exact Subsingleton.elim _ _
    · haveI : CharP H p := charP_of_injective_algebraMap (algebraMap k H).injective p
      intro x y; exact add_pow_char_pow x y p r
  have hadd₂ : ∀ x y : H ⊗[k] H, (x + y) ^ p ^ r = x ^ p ^ r + y ^ p ^ r := by
    rcases subsingleton_or_nontrivial (H ⊗[k] H) with hH | hH
    · intro x y; exact Subsingleton.elim _ _
    · haveI : CharP (H ⊗[k] H) p := charP_of_injective_algebraMap (algebraMap k (H ⊗[k] H)).injective p
      intro x y; exact add_pow_char_pow x y p r

  have hroot' : ∀ (n : ℕ) (c : k), ∃ d : k, d ^ p ^ n = c := by
    intro n
    induction n with
    | zero => intro c; exact ⟨c, by rw [pow_zero, pow_one]⟩
    | succ n ih =>
        intro c
        obtain ⟨d, hd⟩ := ih c
        obtain ⟨e, he⟩ := (bijective_frobenius k p).2 d
        have he' : e ^ p = d := by rw [← frobenius_def]; exact he
        exact ⟨e, by rw [pow_succ', pow_mul, he', hd]⟩
  have hroot : ∀ c : k, ∃ d : k, d ^ p ^ r = c := hroot' r

  have hSpow : ∀ (x : H) (n : ℕ), HopfAlgebra.antipode k (x ^ n) = (HopfAlgebra.antipode k x) ^ n := by
    intro x n
    induction n with
    | zero => rw [pow_zero, pow_zero, HopfAlgebra.antipode_one]
    | succ n ih => rw [pow_succ, HopfAlgebra.antipode_mul, ih, ← pow_succ']

  let K' : Subalgebra k H :=
    { carrier := {y : H | ∃ x ∈ K, y = x ^ p ^ r}
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, K.mul_mem hx hy, (mul_pow x y _).symm⟩
      one_mem' := ⟨1, K.one_mem, (one_pow _).symm⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, K.add_mem hx hy, (hadd x y).symm⟩
      zero_mem' := ⟨0, K.zero_mem, (zero_pow hq0).symm⟩
      algebraMap_mem' := fun c => by
        obtain ⟨d, hd⟩ := hroot c
        exact ⟨algebraMap k H d, K.algebraMap_mem d, by rw [← map_pow, hd]⟩ }
  have memK' : ∀ y : H, y ∈ K' ↔ ∃ x ∈ K, y = x ^ p ^ r := fun _ => Iff.rfl
  have hpowK' : ∀ x ∈ K, x ^ p ^ r ∈ K' := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨r, K', ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact K.pow_mem hx _
  ·
    obtain ⟨t, ht⟩ := hfg
    refine ⟨t.image fun x => x ^ p ^ r, le_antisymm ?_ ?_⟩
    · apply Algebra.adjoin_le
      intro y hy
      rw [Finset.coe_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hpowK' x (ht ▸ Algebra.subset_adjoin hx)
    · rintro _ ⟨x, hx, rfl⟩
      rw [← ht] at hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
          apply Algebra.subset_adjoin
          rw [Finset.coe_image]
          exact ⟨y, hy, rfl⟩
      | algebraMap c => rw [← map_pow]; exact Subalgebra.algebraMap_mem _ _
      | add y z _ _ hy hz => rw [hadd]; exact Subalgebra.add_mem _ hy hz
      | mul y z _ _ hy hz => rw [mul_pow]; exact Subalgebra.mul_mem _ hy hz
  ·
    refine ⟨fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := hy
    obtain ⟨x, hx, hxq⟩ := (memK' y).mp y.2
    have hyn : (y : H) ^ n = 0 := by
      have := congrArg Subtype.val hn
      simpa using this
    have hxn : (⟨x, hx⟩ : ↥K) ∈ nilradical ↥K := by
      refine ⟨p ^ r * n, Subtype.ext ?_⟩
      show x ^ (p ^ r * n) = 0
      rw [pow_mul, ← hxq]
      exact hyn
    have hxm : x ^ m = 0 := by
      have h1 := Ideal.pow_mem_pow hxn m
      rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at h1
      simpa using congrArg Subtype.val h1
    apply Subtype.ext
    show (y : H) = 0
    rw [hxq, ← Nat.add_sub_cancel' hr, pow_add, hxm, zero_mul]
  ·
    rintro _ ⟨x, hx, rfl⟩
    have hpow : ∀ t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
        t ^ p ^ r ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b} := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem s hs =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hs
          rw [Algebra.TensorProduct.tmul_pow]
          exact Submodule.subset_span ⟨_, hpowK' a ha, _, hpowK' b hb, rfl⟩
      | zero => rw [zero_pow hq0]; exact Submodule.zero_mem _
      | add s t _ _ hs ht => rw [hadd₂]; exact Submodule.add_mem _ hs ht
      | smul c s _ hs => rw [smul_pow]; exact Submodule.smul_mem _ _ hs
    have : Coalgebra.comul (R := k) (x ^ p ^ r) = (Coalgebra.comul (R := k) x) ^ p ^ r := by
      rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply]
    rw [this]
    exact hpow _ (hΔ x hx)
  ·
    rintro _ ⟨x, hx, rfl⟩
    rw [hSpow]
    exact hpowK' _ (hS x hx)
end S_HopfAlgebra_exists_subalgebra_pow_char_pow_isReduced
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem HopfAlgebra.exists_subalgebra_pow_char_pow_isReduced
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    ∃ (r : ℕ) (K' : Subalgebra k H), K' ≤ K ∧ K'.FG ∧ IsReduced ↥K' ∧
      (K' : Set H) = {y : H | ∃ x ∈ K, y = x ^ p ^ r} ∧
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_exists_subalgebra_pow_char_pow_isReduced.solution
end
section
namespace FermatProofs.S_HopfAlgebra_exists_hopfAlgebra_bialgHom_surjective_ker_eq_of_hopfIdeal
set_option autoImplicit false
universe u v

open scoped TensorProduct

namespace HopfAlgebra
p2m_export "HopfAlgebra" "mk antipode_one ofAlgHom mul_antipode_lTensor_comul_apply antipode_mul mul_antipode_rTensor_comul mul_antipode_lTensor_comul mul_antipode_rTensor_comul_apply"
p2m_open "HopfAlgebra"
namespace HopfIdealQuotient

variable {F : Type u} [Field F] {A : Type v} [CommRing A] [HopfAlgebra F A] (I : Ideal A)
  (hcomul : ∀ a ∈ I, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)
      (Coalgebra.comul (R := F) a) = 0)
  (hcounit : ∀ a ∈ I, Coalgebra.counit (R := F) a = 0)
  (hanti : ∀ a ∈ I, HopfAlgebraStruct.antipode (R := F) a ∈ I)

local notation "Q" => A ⧸ I
local notation "mk" => Ideal.Quotient.mkₐ F I

noncomputable def comulQ : (A ⧸ I) →ₐ[F] (A ⧸ I) ⊗[F] (A ⧸ I) :=
  Ideal.Quotient.liftₐ I
    ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)).comp
      (Bialgebra.comulAlgHom F A))
    (fun a ha => by simpa [Bialgebra.comulAlgHom_apply] using hcomul a ha)

lemma comulQ_mk (a : A) :
    comulQ I hcomul (Ideal.Quotient.mk I a) =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)
        (Coalgebra.comul (R := F) a) := rfl

lemma comulQ_comp_mk :
    (comulQ I hcomul).comp (Ideal.Quotient.mkₐ F I) =
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)).comp
        (Bialgebra.comulAlgHom F A) := by
  ext a; rfl

noncomputable def counitQ : (A ⧸ I) →ₐ[F] F :=
  Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom F A) (fun a ha => by simpa using hcounit a ha)

lemma counitQ_mk (a : A) : counitQ I hcounit (Ideal.Quotient.mk I a) = Coalgebra.counit (R := F) a := rfl

lemma counitQ_comp_mk : (counitQ I hcounit).comp (Ideal.Quotient.mkₐ F I) = Bialgebra.counitAlgHom F A := by
  ext a; rfl

noncomputable def antipodeAlgHom : A →ₐ[F] A :=
  AlgHom.ofLinearMap (HopfAlgebraStruct.antipode (R := F))
    (HopfAlgebra.antipode_one (R := F) (A := A))
    (fun a b => by rw [HopfAlgebra.antipode_mul, mul_comm])

lemma antipodeAlgHom_apply (a : A) : antipodeAlgHom (F := F) a = HopfAlgebraStruct.antipode (R := F) a := rfl

noncomputable def antipodeQ : (A ⧸ I) →ₐ[F] (A ⧸ I) :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ F I).comp (antipodeAlgHom (F := F)))
    (fun a ha => by
      simpa [antipodeAlgHom_apply] using (Ideal.Quotient.eq_zero_iff_mem).mpr (hanti a ha))

lemma antipodeQ_mk (a : A) :
    antipodeQ I hanti (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (HopfAlgebraStruct.antipode (R := F) a) := rfl

omit hcomul hcounit hanti in
lemma algMap_apply {B C B' C' : Type*} [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
    [Algebra F B] [Algebra F C] [Algebra F B'] [Algebra F C'] (f : B →ₐ[F] B') (g : C →ₐ[F] C')
    (z : B ⊗[F] C) :
    Algebra.TensorProduct.map f g z = TensorProduct.map f.toLinearMap g.toLinearMap z := rfl

lemma law_rTensor :
    (Algebra.TensorProduct.map (counitQ I hcounit) (AlgHom.id F (A ⧸ I))).comp (comulQ I hcomul) =
      ↑(Algebra.TensorProduct.lid F (A ⧸ I)).symm := by
  apply Ideal.Quotient.algHom_ext
  ext a
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, comulQ_mk]
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, counitQ_comp_mk, AlgHom.id_comp,
    algMap_apply]

  have h1 : TensorProduct.map (Bialgebra.counitAlgHom F A).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap
      = TensorProduct.map LinearMap.id (Ideal.Quotient.mkₐ F I).toLinearMap ∘ₗ
          (Coalgebra.counit (R := F) (A := A)).rTensor A := by
    rw [LinearMap.rTensor, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]; rfl
  rw [h1, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, TensorProduct.map_tmul]
  simp

lemma law_lTensor :
    (Algebra.TensorProduct.map (AlgHom.id F (A ⧸ I)) (counitQ I hcounit)).comp (comulQ I hcomul) =
      ↑(Algebra.TensorProduct.rid F F (A ⧸ I)).symm := by
  apply Ideal.Quotient.algHom_ext
  ext a
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, comulQ_mk]
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, counitQ_comp_mk, AlgHom.id_comp,
    algMap_apply]
  have h1 : TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Bialgebra.counitAlgHom F A).toLinearMap
      = TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap LinearMap.id ∘ₗ
          (Coalgebra.counit (R := F) (A := A)).lTensor A := by
    rw [LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]; rfl
  rw [h1, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, TensorProduct.map_tmul]
  simp

lemma law_coassoc :
    ((Algebra.TensorProduct.assoc F F F (A ⧸ I) (A ⧸ I) (A ⧸ I) :
        ((A ⧸ I) ⊗[F] (A ⧸ I)) ⊗[F] (A ⧸ I) ≃ₐ[F] (A ⧸ I) ⊗[F] ((A ⧸ I) ⊗[F] (A ⧸ I))) :
        ((A ⧸ I) ⊗[F] (A ⧸ I)) ⊗[F] (A ⧸ I) →ₐ[F] (A ⧸ I) ⊗[F] ((A ⧸ I) ⊗[F] (A ⧸ I))).comp
        ((Algebra.TensorProduct.map (comulQ I hcomul) (AlgHom.id F (A ⧸ I))).comp (comulQ I hcomul)) =
      (Algebra.TensorProduct.map (AlgHom.id F (A ⧸ I)) (comulQ I hcomul)).comp (comulQ I hcomul) := by
  apply Ideal.Quotient.algHom_ext
  ext a
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, comulQ_mk]
  rw [← AlgHom.comp_apply (Algebra.TensorProduct.map (comulQ I hcomul) _), ← Algebra.TensorProduct.map_comp,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (AlgHom.id F (A ⧸ I)) _), ← Algebra.TensorProduct.map_comp,
    comulQ_comp_mk, AlgHom.id_comp]

  have hL : Algebra.TensorProduct.map
        ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)).comp
          (Bialgebra.comulAlgHom F A)) (Ideal.Quotient.mkₐ F I) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I))
          (Ideal.Quotient.mkₐ F I)).comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom F A) (AlgHom.id F A)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  have hR : Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I)
        ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)).comp
          (Bialgebra.comulAlgHom F A)) =
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I)
          (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I))).comp
        (Algebra.TensorProduct.map (AlgHom.id F A) (Bialgebra.comulAlgHom F A)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  rw [hL, hR, AlgHom.comp_apply, AlgHom.comp_apply]

  have hco := Coalgebra.coassoc_apply (R := F) a

  have e1 : Algebra.TensorProduct.map (Bialgebra.comulAlgHom F A) (AlgHom.id F A) (Coalgebra.comul (R := F) a)
      = (Coalgebra.comul (R := F)).rTensor A (Coalgebra.comul (R := F) a) := by
    rw [algMap_apply]; rfl
  have e2 : Algebra.TensorProduct.map (AlgHom.id F A) (Bialgebra.comulAlgHom F A) (Coalgebra.comul (R := F) a)
      = (Coalgebra.comul (R := F)).lTensor A (Coalgebra.comul (R := F) a) := by
    rw [algMap_apply]; rfl
  rw [e1, e2, ← hco]

  set w := (Coalgebra.comul (R := F)).rTensor A (Coalgebra.comul (R := F) a)
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x c =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a1 a2 => simp [Algebra.TensorProduct.assoc_tmul]
      | add x y hx hy => simp_all [TensorProduct.add_tmul]
  | add x y hx hy => simp_all

@[reducible] noncomputable def bialgebraQ : Bialgebra F (A ⧸ I) :=
  Bialgebra.ofAlgHom (comulQ I hcomul) (counitQ I hcounit)
    (law_coassoc I hcomul) (law_rTensor I hcomul hcounit) (law_lTensor I hcomul hcounit)

lemma antipodeQ_comp_mk_linear :
    (antipodeQ I hanti).toLinearMap ∘ₗ (Ideal.Quotient.mkₐ F I).toLinearMap =
      (Ideal.Quotient.mkₐ F I).toLinearMap ∘ₗ HopfAlgebraStruct.antipode (R := F) := by
  ext a; rfl

omit hcomul hcounit hanti in
lemma mul'_comp_map_mk :
    LinearMap.mul' F (A ⧸ I) ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap =
      (Ideal.Quotient.mkₐ F I).toLinearMap ∘ₗ LinearMap.mul' F A := by
  apply TensorProduct.ext'
  intro a b
  simp [LinearMap.mul'_apply]

@[reducible] noncomputable def hopfAlgebraQ : HopfAlgebra F (A ⧸ I) :=
  letI : Bialgebra F (A ⧸ I) := bialgebraQ I hcomul hcounit
  { antipode := (antipodeQ I hanti).toLinearMap
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (LinearMap.mul' F (A ⧸ I) ∘ₗ (antipodeQ I hanti).toLinearMap.rTensor (A ⧸ I) ∘ₗ
          (comulQ I hcomul).toLinearMap) (Ideal.Quotient.mk I a) =
        (Algebra.linearMap F (A ⧸ I) ∘ₗ (counitQ I hcounit).toLinearMap) (Ideal.Quotient.mk I a)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, comulQ_mk, counitQ_mk, algMap_apply]
      have h1 : (antipodeQ I hanti).toLinearMap.rTensor (A ⧸ I)
          (TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap
            (Coalgebra.comul (R := F) a)) =
          TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap
            ((HopfAlgebraStruct.antipode (R := F)).rTensor A (Coalgebra.comul (R := F) a)) := by
        have hmaps : (antipodeQ I hanti).toLinearMap.rTensor (A ⧸ I) ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap ∘ₗ
              (HopfAlgebraStruct.antipode (R := F)).rTensor A := by
          simp only [LinearMap.rTensor, ← TensorProduct.map_comp, antipodeQ_comp_mk_linear,
            LinearMap.id_comp, LinearMap.comp_id]
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hmaps (Coalgebra.comul (R := F) a)
      rw [h1, ← LinearMap.comp_apply, mul'_comp_map_mk, LinearMap.comp_apply,
        HopfAlgebra.mul_antipode_rTensor_comul_apply]
      simp [Algebra.linearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.algebraMap_eq_smul_one]
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (LinearMap.mul' F (A ⧸ I) ∘ₗ (antipodeQ I hanti).toLinearMap.lTensor (A ⧸ I) ∘ₗ
          (comulQ I hcomul).toLinearMap) (Ideal.Quotient.mk I a) =
        (Algebra.linearMap F (A ⧸ I) ∘ₗ (counitQ I hcounit).toLinearMap) (Ideal.Quotient.mk I a)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, comulQ_mk, counitQ_mk, algMap_apply]
      have h1 : (antipodeQ I hanti).toLinearMap.lTensor (A ⧸ I)
          (TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap
            (Coalgebra.comul (R := F) a)) =
          TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap
            ((HopfAlgebraStruct.antipode (R := F)).lTensor A (Coalgebra.comul (R := F) a)) := by
        have hmaps : (antipodeQ I hanti).toLinearMap.lTensor (A ⧸ I) ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap ∘ₗ
              (HopfAlgebraStruct.antipode (R := F)).lTensor A := by
          simp only [LinearMap.lTensor, ← TensorProduct.map_comp, antipodeQ_comp_mk_linear,
            LinearMap.id_comp, LinearMap.comp_id]
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hmaps (Coalgebra.comul (R := F) a)
      rw [h1, ← LinearMap.comp_apply, mul'_comp_map_mk, LinearMap.comp_apply,
        HopfAlgebra.mul_antipode_lTensor_comul_apply]
      simp [Algebra.linearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.algebraMap_eq_smul_one] }

end HopfIdealQuotient
end HopfAlgebra

open HopfAlgebra.HopfIdealQuotient in
theorem solution
    {F : Type u} [Field F] {A : Type v} [CommRing A] [HopfAlgebra F A] (I : Ideal A)
    (hcomul : ∀ a ∈ I, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)
      (Coalgebra.comul (R := F) a) = 0)
    (hcounit : ∀ a ∈ I, Coalgebra.counit (R := F) a = 0)
    (hanti : ∀ a ∈ I, HopfAlgebraStruct.antipode (R := F) a ∈ I) :
    ∃ (A' : Type v) (_ : CommRing A') (_ : HopfAlgebra F A') (π : A →ₐc[F] A'),
      Function.Surjective π ∧
      RingHom.ker (π : A →+* A') = I ∧
      (Coalgebra.IsCocomm F A → Coalgebra.IsCocomm F A') ∧
      (Module.Finite F A → Module.Finite F A') ∧
      (∀ (T : Type v) [CommRing T] [Algebra F T] (φ : A →ₐ[F] T),
        I ≤ RingHom.ker (φ : A →+* T) → ∃! φ' : A' →ₐ[F] T, φ'.comp (π : A →ₐ[F] A') = φ) := by
  letI hH : HopfAlgebra F (A ⧸ I) := hopfAlgebraQ I hcomul hcounit hanti
  let π : A →ₐc[F] (A ⧸ I) :=
    BialgHom.ofAlgHom (Ideal.Quotient.mkₐ F I) (counitQ_comp_mk I hcounit) (comulQ_comp_mk I hcomul).symm
  have hπ : ∀ a : A, π a = Ideal.Quotient.mk I a := fun a => rfl
  have hπalg : (π : A →ₐ[F] (A ⧸ I)) = Ideal.Quotient.mkₐ F I := by ext a; rfl
  refine ⟨A ⧸ I, inferInstance, hH, π, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact ⟨a, hπ a⟩
  · ext a
    rw [RingHom.mem_ker]
    show π a = 0 ↔ a ∈ I
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem]
  · intro hco
    refine ⟨?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change TensorProduct.comm F (A ⧸ I) (A ⧸ I) (comulQ I hcomul (Ideal.Quotient.mk I a)) =
      comulQ I hcomul (Ideal.Quotient.mk I a)
    rw [comulQ_mk, algMap_apply]
    have hnat : ∀ w : A ⊗[F] A,
        TensorProduct.comm F (A ⧸ I) (A ⧸ I)
          (TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap w) =
        TensorProduct.map (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ F I).toLinearMap
          (TensorProduct.comm F A A w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hnat, Coalgebra.comm_comul]
  · intro hfin
    exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ_surjective F I)
  · intro T _ _ φ hφ
    refine ⟨Ideal.Quotient.liftₐ I φ (fun a ha => hφ ha), ?_, ?_⟩
    · rw [hπalg]; ext a; rfl
    · intro ψ hψ
      apply Ideal.Quotient.algHom_ext
      rw [← hπalg, hψ]
      ext a; rfl
end S_HopfAlgebra_exists_hopfAlgebra_bialgHom_surjective_ker_eq_of_hopfIdeal
end FermatProofs
end
section
set_option autoImplicit false
universe u v
open scoped TensorProduct
theorem HopfAlgebra.exists_hopfAlgebra_bialgHom_surjective_ker_eq_of_hopfIdeal
    {F : Type u} [Field F] {A : Type v} [CommRing A] [HopfAlgebra F A] (I : Ideal A)
    (hcomul : ∀ a ∈ I, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)
      (Coalgebra.comul (R := F) a) = 0)
    (hcounit : ∀ a ∈ I, Coalgebra.counit (R := F) a = 0)
    (hanti : ∀ a ∈ I, HopfAlgebraStruct.antipode (R := F) a ∈ I) :
    ∃ (A' : Type v) (_ : CommRing A') (_ : HopfAlgebra F A') (π : A →ₐc[F] A'),
      Function.Surjective π ∧
      RingHom.ker (π : A →+* A') = I ∧
      (Coalgebra.IsCocomm F A → Coalgebra.IsCocomm F A') ∧
      (Module.Finite F A → Module.Finite F A') ∧
      (∀ (T : Type v) [CommRing T] [Algebra F T] (φ : A →ₐ[F] T),
        I ≤ RingHom.ker (φ : A →+* T) → ∃! φ' : A' →ₐ[F] T, φ'.comp (π : A →ₐ[F] A') = φ) := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_exists_hopfAlgebra_bialgHom_surjective_ker_eq_of_hopfIdeal.solution
end
section
namespace FermatProofs.S_HopfAlgebra_exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem

set_option autoImplicit false

open scoped TensorProduct

universe u v w

namespace TakeuchiAntipodeConvolution
variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

noncomputable def S : H →ₐ[k] H :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode k (A := H)) HopfAlgebra.antipode_one
    (fun a b => by rw [HopfAlgebra.antipode_mul, mul_comm])

theorem S_apply (a : H) : S (k := k) a = HopfAlgebra.antipode k a := rfl

section
variable {A : Type w} [CommRing A] [Algebra k A]

theorem comp_S_mul_self (x : H →ₐ[k] A) :
    WithConv.toConv (x.comp (S (k := k))) * WithConv.toConv x = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.convOne_apply]
  have h : ∀ t : H ⊗[k] H, Algebra.TensorProduct.lift (x.comp S) x (fun _ _ => Commute.all _ _) t
      = x (LinearMap.mul' k H (LinearMap.rTensor H (HopfAlgebra.antipode k (A := H)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.lift_tmul, LinearMap.rTensor_tmul, S_apply]
    | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, map_add]
  rw [h, HopfAlgebra.mul_antipode_rTensor_comul_apply, AlgHom.commutes]

theorem mul_comp_S_self (x : H →ₐ[k] A) :
    WithConv.toConv x * WithConv.toConv (x.comp (S (k := k))) = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.convOne_apply]
  have h : ∀ t : H ⊗[k] H, Algebra.TensorProduct.lift x (x.comp S) (fun _ _ => Commute.all _ _) t
      = x (LinearMap.mul' k H (LinearMap.lTensor H (HopfAlgebra.antipode k (A := H)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.lift_tmul, LinearMap.lTensor_tmul, S_apply]
    | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, map_add]
  rw [h, HopfAlgebra.mul_antipode_lTensor_comul_apply, AlgHom.commutes]
end

noncomputable def ee : H ⊗[k] H →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.counit (R := k) (A := H)) (Coalgebra.counit (R := k) (A := H))

theorem ee_tmul (a b : H) : ee (k := k) (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b := by
  simp [ee]

theorem auxiliaryMap_comul (a : H) : ee (k := k) (Coalgebra.comul (R := k) a) = Coalgebra.counit (R := k) a := by
  have h1 : TensorProduct.map (Coalgebra.counit (R := k) (A := H)) (Coalgebra.counit (R := k) (A := H))
      (Coalgebra.comul (R := k) a) = (1 : k) ⊗ₜ[k] Coalgebra.counit (R := k) a := by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
      LinearMap.lTensor_tmul]
  simp [ee, h1]

theorem map_eq_of_mem_span (K' : Subalgebra k H) {B : Type w} [CommRing B] [Algebra k B] (φ : H →ₐ[k] B)
    (hφ : ∀ x ∈ K', φ x = algebraMap k B (Coalgebra.counit (R := k) x))
    {t : H ⊗[k] H} (ht : t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) :
    Algebra.TensorProduct.map φ φ t = ee (k := k) t • (1 : B ⊗[k] B) := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [Algebra.TensorProduct.map_tmul, hφ a ha, hφ b hb, ee_tmul, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        smul_smul, mul_comm, Algebra.TensorProduct.one_def]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, add_smul]
  | smul c x _ hx => rw [map_smul, hx, map_smul, smul_eq_mul, mul_smul]

end TakeuchiAntipodeConvolution

theorem solution
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K' : Subalgebra k H)
    (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
    (hS' : ∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') :
    ∃ (Hb : Type v) (_ : CommRing Hb) (_ : HopfAlgebra k Hb) (π : H →ₐc[k] Hb),
      Function.Surjective π ∧
      RingHom.ker (π : H →+* Hb) = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0} ∧
      (∀ x : H, Coalgebra.counit (R := k) (π x) = Coalgebra.counit (R := k) x) ∧
      (∀ x : H, π (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (π x)) ∧
      ∀ (K : Subalgebra k H),
        (∀ x ∈ K, Coalgebra.comul (R := k) x ∈
          Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) →
        (∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) →
        (∀ y ∈ K.map (π : H →ₐ[k] Hb), Coalgebra.comul (R := k) y ∈
          Submodule.span k {t : Hb ⊗[k] Hb |
            ∃ a ∈ K.map (π : H →ₐ[k] Hb), ∃ b ∈ K.map (π : H →ₐ[k] Hb), t = a ⊗ₜ[k] b}) ∧
        (∀ y ∈ K.map (π : H →ₐ[k] Hb), HopfAlgebra.antipode k y ∈ K.map (π : H →ₐ[k] Hb)) := by
  classical
  set J : Ideal H := Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0} with hJ
  let mk : H →ₐ[k] H ⧸ J := Ideal.Quotient.mkₐ k J

  have hmk : ∀ x ∈ K', mk x = algebraMap k (H ⧸ J) (Coalgebra.counit (R := k) x) := by
    intro x hx
    have hmem : x - algebraMap k H (Coalgebra.counit (R := k) x) ∈ J :=
      Ideal.subset_span ⟨K'.sub_mem hx (K'.algebraMap_mem _), by simp [Bialgebra.counit_algebraMap]⟩
    have h0 : mk (x - algebraMap k H (Coalgebra.counit (R := k) x)) = 0 := by
      show Ideal.Quotient.mkₐ k J _ = 0
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at h0
    exact h0

  have hcomul : ∀ a ∈ J, Algebra.TensorProduct.map mk mk (Coalgebra.comul (R := k) a) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨hxK, hxε⟩ := hx
        rw [TakeuchiAntipodeConvolution.map_eq_of_mem_span K' mk hmk (hΔ' x hxK), TakeuchiAntipodeConvolution.auxiliaryMap_comul, hxε, zero_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, Bialgebra.comul_mul, map_mul, hx, mul_zero]

  have hcounit : ∀ a ∈ J, Coalgebra.counit (R := k) a = 0 := by
    have hle : J ≤ RingHom.ker (Bialgebra.counitAlgHom k H) :=
      Ideal.span_le.mpr (fun x hx => by
        show x ∈ RingHom.ker (Bialgebra.counitAlgHom k H)
        rw [RingHom.mem_ker]; exact hx.2)
    intro a ha
    have := hle ha
    rwa [RingHom.mem_ker] at this

  have hanti : ∀ a ∈ J, HopfAlgebraStruct.antipode (R := k) a ∈ J := by
    have hmap : Ideal.map (TakeuchiAntipodeConvolution.S (k := k) (H := H)) J ≤ J := by
      rw [Ideal.map_span]
      apply Ideal.span_mono
      rintro _ ⟨x, ⟨hxK, hxε⟩, rfl⟩
      exact ⟨hS' x hxK, by rw [TakeuchiAntipodeConvolution.S_apply, HopfAlgebra.counit_antipode, hxε]⟩
    intro a ha
    exact hmap (Ideal.mem_map_of_mem (TakeuchiAntipodeConvolution.S (k := k) (H := H)) ha)

  obtain ⟨Hb, _, _, π, hπ, hker, -, -, -⟩ :=
    HopfAlgebra.exists_hopfAlgebra_bialgHom_surjective_ker_eq_of_hopfIdeal J hcomul hcounit hanti

  have hε : ∀ x : H, Coalgebra.counit (R := k) (π x) = Coalgebra.counit (R := k) x :=
    fun x => CoalgHomClass.counit_comp_apply π x

  have hSπ : ∀ x : H, π (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (π x) := by
    let p : H →ₐ[k] Hb := (π : H →ₐ[k] Hb)
    have h1 : WithConv.toConv (p.comp (TakeuchiAntipodeConvolution.S (k := k))) * WithConv.toConv p = 1 := TakeuchiAntipodeConvolution.comp_S_mul_self p
    have h2 : WithConv.toConv p * WithConv.toConv ((TakeuchiAntipodeConvolution.S (k := k)).comp p) = 1 := by

      have e := AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv (AlgHom.id k Hb))
        (WithConv.toConv (TakeuchiAntipodeConvolution.S (k := k) (H := Hb))) π
      have hid : WithConv.toConv (AlgHom.id k Hb) * WithConv.toConv (TakeuchiAntipodeConvolution.S (k := k) (H := Hb)) = 1 := by
        simpa [AlgHom.id_comp] using TakeuchiAntipodeConvolution.mul_comp_S_self (k := k) (AlgHom.id k Hb)
      rw [hid] at e
      simp only [WithConv.ofConv_toConv, AlgHom.id_comp] at e

      have e1 : (WithConv.ofConv (1 : WithConv (Hb →ₐ[k] Hb))).comp (π : H →ₐ[k] Hb)
          = WithConv.ofConv (1 : WithConv (H →ₐ[k] Hb)) := by
        apply AlgHom.ext
        intro x
        rw [AlgHom.comp_apply, AlgHom.convOne_apply, AlgHom.convOne_apply]
        exact congrArg _ (hε x)
      rw [e1] at e
      exact (WithConv.ofConv_injective e).symm
    have h3 : WithConv.toConv (p.comp (TakeuchiAntipodeConvolution.S (k := k))) = WithConv.toConv ((TakeuchiAntipodeConvolution.S (k := k)).comp p) := by
      calc WithConv.toConv (p.comp (TakeuchiAntipodeConvolution.S (k := k)))
          = WithConv.toConv (p.comp TakeuchiAntipodeConvolution.S) * (WithConv.toConv p * WithConv.toConv (TakeuchiAntipodeConvolution.S.comp p)) := by
            rw [h2, mul_one]
        _ = (WithConv.toConv (p.comp TakeuchiAntipodeConvolution.S) * WithConv.toConv p) * WithConv.toConv (TakeuchiAntipodeConvolution.S.comp p) := by
            rw [mul_assoc]
        _ = WithConv.toConv ((TakeuchiAntipodeConvolution.S (k := k)).comp p) := by rw [h1, one_mul]
    intro x
    have := congrArg (fun f : WithConv (H →ₐ[k] Hb) => WithConv.ofConv f x) h3
    simp [TakeuchiAntipodeConvolution.S_apply] at this
    exact this
  refine ⟨Hb, inferInstance, inferInstance, π, hπ, hker, hε, hSπ, ?_⟩

  intro K hΔ hS
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    show Coalgebra.comul (R := k) (π x) ∈ _
    rw [← CoalgHomClass.map_comp_comul_apply π x]

    have aux : ∀ t : H ⊗[k] H, t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b} →
        TensorProduct.map ((π : H →ₐ[k] Hb) : H →ₗ[k] Hb) ((π : H →ₐ[k] Hb) : H →ₗ[k] Hb) t ∈
          Submodule.span k {t : Hb ⊗[k] Hb |
            ∃ a ∈ K.map (π : H →ₐ[k] Hb), ∃ b ∈ K.map (π : H →ₐ[k] Hb), t = a ⊗ₜ[k] b} := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
          obtain ⟨a, ha, b, hb, rfl⟩ := ht
          rw [TensorProduct.map_tmul]
          exact Submodule.subset_span ⟨π a, Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩, π b,
            Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩
      | zero => simp
      | add s t _ _ hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht
      | smul c t _ ht => rw [map_smul]; exact Submodule.smul_mem _ c ht
    exact aux _ (hΔ x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    show HopfAlgebra.antipode k (π x) ∈ _
    rw [← hSπ]
    exact Subalgebra.mem_map.mpr ⟨_, hS x hx, rfl⟩
end S_HopfAlgebra_exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v

theorem HopfAlgebra.exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K' : Subalgebra k H)
    (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
    (hS' : ∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') :
    ∃ (Hb : Type v) (_ : CommRing Hb) (_ : HopfAlgebra k Hb) (π : H →ₐc[k] Hb),
      Function.Surjective π ∧
      RingHom.ker (π : H →+* Hb) = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0} ∧
      (∀ x : H, Coalgebra.counit (R := k) (π x) = Coalgebra.counit (R := k) x) ∧
      (∀ x : H, π (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (π x)) ∧
      ∀ (K : Subalgebra k H),
        (∀ x ∈ K, Coalgebra.comul (R := k) x ∈
          Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) →
        (∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) →
        (∀ y ∈ K.map (π : H →ₐ[k] Hb), Coalgebra.comul (R := k) y ∈
          Submodule.span k {t : Hb ⊗[k] Hb |
            ∃ a ∈ K.map (π : H →ₐ[k] Hb), ∃ b ∈ K.map (π : H →ₐ[k] Hb), t = a ⊗ₜ[k] b}) ∧
        (∀ y ∈ K.map (π : H →ₐ[k] Hb), HopfAlgebra.antipode k y ∈ K.map (π : H →ₐ[k] Hb)) := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem.solution
end
section
namespace FermatProofs.S_HopfAlgebra_exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped TensorProduct

universe u v

namespace HopfSubalgebraTorsor

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (K : Subalgebra k H)

def J : Ideal H := Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}

abbrev Q : Type v := H ⧸ J K

def π : H →ₐ[k] Q K := Ideal.Quotient.mkₐ k (J K)

theorem π_eq_algebraMap_counit_of_mem {x : H} (hx : x ∈ K) :
    π K x = algebraMap k (Q K) (Coalgebra.counit (R := k) x) := by
  have hmem : x - algebraMap k H (Coalgebra.counit (R := k) x) ∈ J K := by
    apply Ideal.subset_span
    refine ⟨K.sub_mem hx (K.algebraMap_mem _), ?_⟩
    rw [map_sub, Bialgebra.counit_algebraMap]; simp
  have := (Ideal.Quotient.mkₐ_eq_mk k (J K)) ▸ (Ideal.Quotient.eq.mpr hmem : Ideal.Quotient.mk (J K) x = Ideal.Quotient.mk (J K) _)
  rw [π]
  show Ideal.Quotient.mkₐ k (J K) x = _
  rw [Ideal.Quotient.mkₐ_eq_mk] at *
  rw [this, ← Ideal.Quotient.mkₐ_eq_mk k, AlgHom.commutes]

noncomputable def mapK : H ⊗[k] H →ₗ[k] H ⊗[↥K] H :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun x y : H => x ⊗ₜ[↥K] y)
      (fun x₁ x₂ y => TensorProduct.add_tmul x₁ x₂ y)
      (fun c x y => by show (c • x) ⊗ₜ[↥K] y = c • (x ⊗ₜ[↥K] y); exact (TensorProduct.smul_tmul' c x y).symm)
      (fun x y₁ y₂ => TensorProduct.tmul_add x y₁ y₂)
      (fun c x y => by show x ⊗ₜ[↥K] (c • y) = c • (x ⊗ₜ[↥K] y); exact TensorProduct.tmul_smul c x y))

@[scoped simp] theorem mapK_tmul (x y : H) : mapK K (x ⊗ₜ[k] y) = x ⊗ₜ[↥K] y := rfl

theorem mapK_mul (s t : H ⊗[k] H) : mapK K (s * t) = mapK K s * mapK K t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp [mul_add, hx, hy]
  | add x y hx hy => simp [add_mul, hx, hy]

noncomputable def mapKₐ : H ⊗[k] H →ₐ[k] H ⊗[↥K] H :=
  AlgHom.ofLinearMap (mapK K) (by simp [Algebra.TensorProduct.one_def]) (mapK_mul K)

noncomputable def Sₐ : H →ₐ[k] H :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode k) HopfAlgebra.antipode_one
    (fun a b => by rw [HopfAlgebra.antipode_mul, mul_comm])

noncomputable def ψ₀ : H →ₐ[k] H ⊗[↥K] H :=
  (mapKₐ K).comp ((Algebra.TensorProduct.map (Sₐ (k := k) (H := H)) (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

theorem ψ₀_apply (c : H) :
    ψ₀ K c = mapK K ((HopfAlgebra.antipode k).rTensor H (Coalgebra.comul (R := k) c)) := by
  simp only [ψ₀, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  show mapK K (Algebra.TensorProduct.map (Sₐ (k := k)) (AlgHom.id k H) (Coalgebra.comul c)) = _
  congr 1

theorem ψ₀_eq_zero_of_mem {a : H} (ha : a ∈ K) (hε : Coalgebra.counit (R := k) a = 0)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    ψ₀ K a = 0 := by

  have key : ∀ t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
      mapK K ((HopfAlgebra.antipode k).rTensor H t)
        = (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H t)) ⊗ₜ[↥K] (1 : H) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ht
      simp only [LinearMap.rTensor_tmul, mapK_tmul, LinearMap.mul'_apply]
      rw [show (HopfAlgebra.antipode k x) ⊗ₜ[↥K] y = (HopfAlgebra.antipode k x) ⊗ₜ[↥K] ((⟨y, hy⟩ : ↥K) • (1 : H)) by
        simp [Subalgebra.smul_def]]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Subalgebra.smul_def, smul_eq_mul, mul_comm]
    | zero => simp
    | add s t _ _ hs ht => simp [map_add, TensorProduct.add_tmul, hs, ht]
    | smul c t _ ht => simp [map_smul, ht, TensorProduct.smul_tmul']
  rw [ψ₀_apply, key _ (hΔ a ha), HopfAlgebra.mul_antipode_rTensor_comul_apply, hε, map_zero,
    TensorProduct.zero_tmul]

variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

abbrev C : Type v := H ⊗[k] Q K

noncomputable def θ : H ⊗[k] H →ₐ[k] C K := Algebra.TensorProduct.map (AlgHom.id k H) (π K)

@[scoped simp] theorem θ_tmul (x y : H) : θ K (x ⊗ₜ[k] y) = x ⊗ₜ[k] π K y := rfl

theorem θ_eq_of_mem_span (t : H ⊗[k] H)
    (ht : t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    θ K t = (TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H t)) ⊗ₜ[k] (1 : Q K) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    simp only [θ_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rw [π_eq_algebraMap_counit_of_mem K hy, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | zero => simp
  | add s t _ _ hs ht => simp [map_add, TensorProduct.add_tmul, hs, ht]
  | smul c t _ ht => simp [map_smul, ht, TensorProduct.smul_tmul']

include hΔ in
theorem θ_comul_of_mem {a : H} (ha : a ∈ K) : θ K (Coalgebra.comul (R := k) a) = a ⊗ₜ[k] (1 : Q K) := by
  rw [θ_eq_of_mem_span K _ (hΔ a ha), Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

noncomputable def g : H →ₐ[↥K] C K :=
  { ((θ K).comp (Bialgebra.comulAlgHom k H)).toRingHom with
    commutes' := fun a => by
      show θ K (Coalgebra.comul (R := k) (a : H)) = algebraMap (↥K) (C K) a
      rw [θ_comul_of_mem K hΔ a.2]
      rfl }

theorem g_apply (h : H) : g K hΔ h = θ K (Coalgebra.comul (R := k) h) := rfl

noncomputable def β : H ⊗[↥K] H →ₐ[H] C K :=
  Algebra.TensorProduct.lift (Algebra.ofId H (C K)) (g K hΔ) (fun _ _ => Commute.all _ _)

theorem β_tmul (x y : H) : β K hΔ (x ⊗ₜ[↥K] y) = (x ⊗ₜ[k] (1 : Q K)) * θ K (Coalgebra.comul (R := k) y) := by
  rw [β, Algebra.TensorProduct.lift_tmul]
  rfl

noncomputable def ψ : Q K →ₐ[k] H ⊗[↥K] H :=
  Ideal.Quotient.liftₐ (J K) (ψ₀ K) (fun a ha => by
    have hle : J K ≤ RingHom.ker (ψ₀ K).toRingHom := by
      rw [J, Ideal.span_le]
      rintro x ⟨hxK, hxε⟩
      exact ψ₀_eq_zero_of_mem K hxK hxε hΔ
    exact hle ha)

theorem ψ_π (c : H) : ψ K hΔ (π K c) = ψ₀ K c := rfl

noncomputable def δ : C K →ₐ[H] H ⊗[↥K] H :=
  Algebra.TensorProduct.lift (Algebra.ofId H (H ⊗[↥K] H)) (ψ K hΔ) (fun _ _ => Commute.all _ _)

theorem δ_tmul (x c : H) : δ K hΔ (x ⊗ₜ[k] π K c) = x • ψ₀ K c := by
  rw [δ, Algebra.TensorProduct.lift_tmul, ψ_π, Algebra.ofId_apply]
  exact (Algebra.smul_def x (ψ₀ K c)).symm

omit [HopfAlgebra k H] in

theorem assoc_symm_lTensor_rTensor_assoc [AddCommGroup H] [Module k H] (f : H →ₗ[k] H) :
    (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ (f.rTensor H).lTensor H ∘ₗ
      (TensorProduct.assoc k H H H).toLinearMap = (f.lTensor H).rTensor H := by
  apply TensorProduct.ext_threefold
  intro x y z
  rfl

theorem smul_mapK (x : H) (s : H ⊗[k] H) :
    x • mapK K s = mapK K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm (x ⊗ₜ[k] s))) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [mapK_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  | add s t hs ht => simp only [map_add, smul_add, hs, ht, TensorProduct.tmul_add]

theorem δ_θ (t : H ⊗[k] H) :
    δ K hΔ (θ K t) = mapK K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((((HopfAlgebra.antipode k).rTensor H) ∘ₗ Coalgebra.comul).lTensor H t))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [θ_tmul, δ_tmul, ψ₀_apply, smul_mapK]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

theorem sweedler_antipode_comul_identity (h : H) :
    (LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((((HopfAlgebra.antipode k).rTensor H) ∘ₗ Coalgebra.comul).lTensor H (Coalgebra.comul (R := k) h)))
      = (1 : H) ⊗ₜ[k] h := by
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← Coalgebra.coassoc_apply]
  have h1 := LinearMap.congr_fun (assoc_symm_lTensor_rTensor_assoc (k := k) (H := H) (HopfAlgebra.antipode k))
    ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
  rw [h1, ← LinearMap.comp_apply (f := (LinearMap.mul' k H).rTensor H), ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (f := ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).lTensor H).rTensor H),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul,
    LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

theorem δ_β_includeRight (h : H) : δ K hΔ (β K hΔ ((1 : H) ⊗ₜ[↥K] h)) = (1 : H) ⊗ₜ[↥K] h := by
  rw [β_tmul, show ((1 : H) ⊗ₜ[k] (1 : Q K)) = 1 from rfl, one_mul, δ_θ, sweedler_antipode_comul_identity, mapK_tmul]

theorem sweedler_comul_antipode_identity (c : H) :
    (LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((Coalgebra.comul (R := k)).lTensor H (((HopfAlgebra.antipode k).rTensor H) (Coalgebra.comul (R := k) c))))
      = (1 : H) ⊗ₜ[k] c := by

  have e1 : (Coalgebra.comul (R := k)).lTensor H (((HopfAlgebra.antipode k).rTensor H) (Coalgebra.comul (R := k) c))
      = ((HopfAlgebra.antipode k).rTensor (H ⊗[k] H)) ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul (R := k) c)) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (g := (Coalgebra.comul (R := k)).lTensor H),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
  rw [e1, ← Coalgebra.coassoc_apply]
  have e2 : ∀ t : (H ⊗[k] H) ⊗[k] H, (TensorProduct.assoc k H H H).symm
      (((HopfAlgebra.antipode k).rTensor (H ⊗[k] H)) (TensorProduct.assoc k H H H t))
      = ((HopfAlgebra.antipode k).rTensor H).rTensor H t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s z =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rfl
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [e2, ← LinearMap.comp_apply (f := (LinearMap.mul' k H).rTensor H), ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (f := ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul,
    LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

theorem β_mapK (x y : H) : β K hΔ (mapK K (x ⊗ₜ[k] y)) = (x ⊗ₜ[k] (1 : Q K)) * θ K (Coalgebra.comul (R := k) y) := by
  rw [mapK_tmul, β_tmul]

theorem β_ψ₀ (c : H) : β K hΔ (ψ₀ K c) = (1 : H) ⊗ₜ[k] π K c := by
  rw [ψ₀_apply]

  have hgen : ∀ s : H ⊗[k] H, β K hΔ (mapK K s)
      = θ K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
          ((Coalgebra.comul (R := k)).lTensor H s))) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [β_mapK, LinearMap.lTensor_tmul]

      have : ∀ w : H ⊗[k] H, (x ⊗ₜ[k] (1 : Q K)) * θ K w
          = θ K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm (x ⊗ₜ[k] w))) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add a b ha hb => simp only [map_add, mul_add, ha, hb, TensorProduct.tmul_add]
      exact this _
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [hgen, sweedler_comul_antipode_identity, θ_tmul]

theorem β_δ_includeRight (c : H) : β K hΔ (δ K hΔ ((1 : H) ⊗ₜ[k] π K c)) = (1 : H) ⊗ₜ[k] π K c := by
  rw [δ_tmul, one_smul, β_ψ₀]

theorem δ_comp_β : (δ K hΔ).comp (β K hΔ) = AlgHom.id H (H ⊗[↥K] H) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply AlgHom.ext
    intro h
    simpa using δ_β_includeRight K hΔ h

theorem β_comp_δ : (β K hΔ).comp (δ K hΔ) = AlgHom.id H (C K) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro c
    simpa [π] using β_δ_includeRight K hΔ c

noncomputable def βEquiv : (H ⊗[↥K] H) ≃ₐ[H] C K :=
  AlgEquiv.ofAlgHom (β K hΔ) (δ K hΔ) (β_comp_δ K hΔ) (δ_comp_β K hΔ)

end HopfSubalgebraTorsor
p2m_reactivate "FermatProofs.S_HopfAlgebra_exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span.HopfSubalgebraTorsor"

theorem solution
    {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    ∃ β : (H ⊗[↥K] H) ≃ₐ[H]
        (H ⊗[k] (H ⧸ Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0})),
      ∀ h₁ h₂ : H, β (h₁ ⊗ₜ[↥K] h₂) =
        (h₁ ⊗ₜ[k] (1 : H ⧸ Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0})) *
          Algebra.TensorProduct.map (AlgHom.id k H)
            (Ideal.Quotient.mkₐ k (Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}))
            (Coalgebra.comul (R := k) h₂) :=
  ⟨HopfSubalgebraTorsor.βEquiv K hΔ, fun h₁ h₂ => HopfSubalgebraTorsor.β_tmul K hΔ h₁ h₂⟩
end S_HopfAlgebra_exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem HopfAlgebra.exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span
    {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    ∃ β : (H ⊗[↥K] H) ≃ₐ[H]
        (H ⊗[k] (H ⧸ Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0})),
      ∀ h₁ h₂ : H, β (h₁ ⊗ₜ[↥K] h₂) =
        (h₁ ⊗ₜ[k] (1 : H ⧸ Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0})) *
          Algebra.TensorProduct.map (AlgHom.id k H)
            (Ideal.Quotient.mkₐ k (Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}))
            (Coalgebra.comul (R := k) h₂) := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span.solution
end
section
namespace FermatProofs.S_HopfAlgebra_free_subalgebra_of_isNilpotent_ker_counit

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000

open scoped TensorProduct

universe u v

namespace NilpotentAugmentationFreeness

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (K : Subalgebra k H)

abbrev subalgebraAugmentationIdeal : Ideal ↥K := RingHom.ker ((Bialgebra.counitAlgHom k H).comp K.val)

abbrev JH : Ideal H := Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}

theorem mem_subalgebraAugmentationIdeal_iff (x : ↥K) : x ∈ subalgebraAugmentationIdeal K ↔ Coalgebra.counit (R := k) (x : H) = 0 := by
  rw [RingHom.mem_ker]; rfl

theorem extendedAugmentationIdeal_eq_map : JH K = Ideal.map (algebraMap ↥K H) (subalgebraAugmentationIdeal K) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨hxK, hx⟩
    exact Ideal.mem_map_of_mem (algebraMap ↥K H) ((mem_subalgebraAugmentationIdeal_iff K ⟨x, hxK⟩).mpr hx)
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact Ideal.subset_span ⟨x.2, (mem_subalgebraAugmentationIdeal_iff K x).mp hx⟩

theorem restrictScalars_eq_subalgebraAugmentationIdeal_smul_top : (JH K).restrictScalars ↥K = subalgebraAugmentationIdeal K • (⊤ : Submodule ↥K H) := by
  rw [Ideal.smul_top_eq_map, ← extendedAugmentationIdeal_eq_map]

theorem extendedAugmentationIdeal_pow_eq_bot (hnil : IsNilpotent (subalgebraAugmentationIdeal K)) : ∃ n : ℕ, JH K ^ n = ⊥ := by
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  rw [extendedAugmentationIdeal_eq_map, ← Ideal.map_pow, hn, Submodule.zero_eq_bot, Ideal.map_bot]

theorem mk_coe_eq (x : ↥K) :
    Ideal.Quotient.mk (JH K) (x : H) = algebraMap k (H ⧸ JH K) (Coalgebra.counit (R := k) (x : H)) := by
  rw [IsScalarTower.algebraMap_apply k H (H ⧸ JH K), Ideal.Quotient.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.subset_span ⟨?_, ?_⟩
  · exact Subalgebra.sub_mem _ x.2 (Subalgebra.algebraMap_mem _ _)
  · rw [map_sub, Bialgebra.counit_algebraMap, sub_self]

theorem coe_smul_quot (x : ↥K) (q : H ⧸ JH K) : x • q = Coalgebra.counit (R := k) (x : H) • q := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1
  exact mk_coe_eq K x

theorem eq_top_of_le_sup_smul {I : Ideal ↥K} (hI : IsNilpotent I) (N : Submodule ↥K H)
    (h : (⊤ : Submodule ↥K H) ≤ N ⊔ I • ⊤) : N = ⊤ := by
  have key : ∀ m : ℕ, (⊤ : Submodule ↥K H) ≤ N ⊔ I ^ m • ⊤ := by
    intro m
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact le_sup_right
    | succ m ih =>
        have h1 : I • (⊤ : Submodule ↥K H) ≤ N ⊔ I ^ (m + 1) • ⊤ := by
          calc I • (⊤ : Submodule ↥K H) ≤ I • (N ⊔ I ^ m • ⊤) := Submodule.smul_mono le_rfl ih
            _ = I • N ⊔ I ^ (m + 1) • ⊤ := by rw [Submodule.smul_sup, ← Submodule.mul_smul, pow_succ']
            _ ≤ N ⊔ I ^ (m + 1) • ⊤ := sup_le_sup_right Submodule.smul_le_right _
        exact h.trans (sup_le le_sup_left h1)
  obtain ⟨n, hn⟩ := hI
  have := key n
  rw [hn, Submodule.zero_eq_bot, Submodule.bot_smul, sup_bot_eq] at this
  exact eq_top_iff.mpr this

section Core

variable {ι : Type*} (e : ι → H)

noncomputable abbrev Λ : (ι →₀ ↥K) →ₗ[↥K] H := Finsupp.linearCombination ↥K e

theorem range_Λ_eq_top (hnil : IsNilpotent (subalgebraAugmentationIdeal K)) (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) : LinearMap.range (Λ K e) = ⊤ := by
  classical
  apply eq_top_of_le_sup_smul K hnil
  rintro h -
  let q : H →ₐ[k] H ⧸ JH K := Ideal.Quotient.mkₐ k (JH K)
  have hq : ∀ y, q y = Ideal.Quotient.mk (JH K) y := fun _ => rfl
  set c := b.repr (q h) with hc
  set h₀ : H := c.sum fun i a => a • e i with hh₀
  have hq₀ : q h₀ = q h := by
    rw [hh₀, map_finsuppSum]
    conv_rhs => rw [← b.linearCombination_repr (q h), Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [map_smul, hq, he]
  have hdiff : h - h₀ ∈ (JH K).restrictScalars ↥K := by
    show h - h₀ ∈ JH K
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hq, map_sub, hq₀, sub_self]
  have hh₀N : h₀ ∈ LinearMap.range (Λ K e) := by
    refine ⟨c.mapRange (algebraMap k ↥K) (map_zero _), ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index]
    · rw [hh₀]; exact Finsupp.sum_congr fun i _ => algebraMap_smul (↥K) (c i) (e i)
    · intro i; exact zero_smul _ _
  rw [restrictScalars_eq_subalgebraAugmentationIdeal_smul_top] at hdiff
  have : h = h₀ + (h - h₀) := by ring
  rw [this]
  exact Submodule.add_mem_sup hh₀N hdiff

noncomputable abbrev Λ' : (ι →₀ H) →ₗ[H] (H ⊗[↥K] H) :=
  Finsupp.linearCombination H (fun i => (1 : H) ⊗ₜ[↥K] e i)

theorem Λ'_surjective (hΛ : LinearMap.range (Λ K e) = ⊤) : Function.Surjective (Λ' K e) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro z -
  induction z with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul h h' =>
      have hh' : h' ∈ LinearMap.range (Λ K e) := by rw [hΛ]; exact Submodule.mem_top
      obtain ⟨a, rfl⟩ := hh'
      have : h ⊗ₜ[↥K] (Λ K e a) = h • ((1 : H) ⊗ₜ[↥K] (Λ K e a)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      refine Submodule.smul_mem _ h ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← TensorProduct.smul_tmul]

      have : ((a i) • (1 : H)) ⊗ₜ[↥K] e i = (algebraMap ↥K H (a i)) • ((1 : H) ⊗ₜ[↥K] e i) := by
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨Finsupp.single i 1, by simp [Finsupp.linearCombination_single]⟩)

theorem mk_smul (x : ↥K) (h : H) :
    Ideal.Quotient.mk (JH K) (x • h) = Coalgebra.counit (R := k) (x : H) • Ideal.Quotient.mk (JH K) h := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  exact mk_coe_eq K x

noncomputable def θ : H ⊗[↥K] H →ₗ[↥K] (H ⧸ JH K) ⊗[k] (H ⧸ JH K) :=
  TensorProduct.lift
    (LinearMap.mk₂ ↥K (fun h h' => Ideal.Quotient.mk (JH K) h ⊗ₜ[k] Ideal.Quotient.mk (JH K) h')
      (fun h₁ h₂ h' => by simp only [map_add, TensorProduct.add_tmul])
      (fun x h h' => by
        rw [mk_smul, ← coe_smul_quot]
        exact (TensorProduct.smul_tmul' x _ _).symm)
      (fun h h₁ h₂ => by simp only [map_add, TensorProduct.tmul_add])
      (fun x h h' => by
        rw [mk_smul, TensorProduct.tmul_smul]
        refine ((TensorProduct.smul_tmul' x _ _).trans ?_).symm
        rw [coe_smul_quot, TensorProduct.smul_tmul']))

theorem θ_tmul (h h' : H) :
    θ K (h ⊗ₜ[↥K] h') = Ideal.Quotient.mk (JH K) h ⊗ₜ[k] Ideal.Quotient.mk (JH K) h' :=
  TensorProduct.lift.tmul _ _

theorem apply_mem_extendedAugmentationIdeal_of_eq_zero (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) (m : ι →₀ H) (hm : Λ' K e m = 0) (i : ι) :
    m i ∈ JH K := by
  classical

  let Φ : (H ⧸ JH K) ⊗[k] (H ⧸ JH K) ≃ₗ[k] (ι →₀ H ⧸ JH K) :=
    (TensorProduct.congr (LinearEquiv.refl k _) b.repr).trans (TensorProduct.finsuppScalarRight k k (H ⧸ JH K) ι)
  have hΦ : ∀ (q : H ⧸ JH K) (j : ι), Φ (q ⊗ₜ[k] b j) = Finsupp.single j q := by
    intro q j
    simp [Φ, TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum_single_index]
  have hcalc : Φ (θ K (Λ' K e m)) = m.mapRange (Ideal.Quotient.mk (JH K)) (map_zero _) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    have : ∀ j ∈ m.support, Φ (θ K (m j • ((1 : H) ⊗ₜ[↥K] e j))) = Finsupp.single j (Ideal.Quotient.mk (JH K) (m j)) := by
      intro j _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, θ_tmul, he, hΦ]
    rw [Finset.sum_congr rfl this]
    ext j
    rw [Finset.sum_apply', Finsupp.mapRange_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same]
    · intro j' _ hj'; rw [Finsupp.single_apply, if_neg hj']
    · intro hj; rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hj, map_zero]
  rw [hm, map_zero, map_zero] at hcalc
  have := DFunLike.congr_fun hcalc.symm i
  rw [Finsupp.mapRange_apply, Finsupp.zero_apply] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

theorem ker_Λ'_eq_bot
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hnil : IsNilpotent (subalgebraAugmentationIdeal K)) (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) : LinearMap.ker (Λ' K e) = ⊥ := by
  classical

  obtain ⟨β, -⟩ := HopfAlgebra.exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span K hΔ
  haveI : Module.Free H (H ⊗[k] (H ⧸ JH K)) := Module.Free.of_basis (Algebra.TensorProduct.basis H b)
  haveI : Module.Projective H (H ⊗[↥K] H) := Module.Projective.of_equiv β.toLinearEquiv.symm

  have hsurj : Function.Surjective (Λ' K e) := Λ'_surjective K e (range_Λ_eq_top K e hnil b he)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (Λ' K e) LinearMap.id hsurj
  set M := LinearMap.ker (Λ' K e) with hM

  let p : (ι →₀ H) →ₗ[H] (ι →₀ H) := LinearMap.id - σ ∘ₗ (Λ' K e)
  have hp_mem : ∀ v, p v ∈ M := by
    intro v
    rw [hM, LinearMap.mem_ker]
    show Λ' K e (v - σ (Λ' K e v)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  have hp_fix : ∀ v ∈ M, p v = v := by
    intro v hv
    show v - σ (Λ' K e v) = v
    rw [LinearMap.mem_ker.mp hv, map_zero, sub_zero]

  have hMJ : M ≤ (JH K) • M := by
    intro v hv
    have hvJ : v ∈ (JH K) • (⊤ : Submodule H (ι →₀ H)) := by
      have hv' : v = v.sum fun i a => a • Finsupp.single i (1 : H) := by
        conv_lhs => rw [← Finsupp.sum_single v]
        exact Finsupp.sum_congr fun i _ => by rw [Finsupp.smul_single_one]
      rw [hv']
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
      exact apply_mem_extendedAugmentationIdeal_of_eq_zero K e b he v (LinearMap.mem_ker.mp hv) i
    have h1 : p v ∈ Submodule.map p ((JH K) • ⊤) := Submodule.mem_map_of_mem hvJ
    rw [Submodule.map_smul'', hp_fix v hv] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨w, -, rfl⟩
    exact hp_mem w

  have hiter : ∀ j : ℕ, M ≤ (JH K) ^ j • M := by
    intro j
    induction j with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ j ih =>
        calc M ≤ (JH K) ^ j • M := ih
          _ ≤ (JH K) ^ j • ((JH K) • M) := Submodule.smul_mono le_rfl hMJ
          _ = (JH K) ^ (j + 1) • M := by rw [← Submodule.mul_smul, ← pow_succ]
  obtain ⟨n, hn⟩ := extendedAugmentationIdeal_pow_eq_bot K hnil
  have := hiter n
  rw [hn, Submodule.bot_smul] at this
  exact le_bot_iff.mp this

theorem Λ_injective
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hnil : IsNilpotent (subalgebraAugmentationIdeal K)) (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) : Function.Injective (Λ K e) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  let a' : ι →₀ H := a.mapRange (algebraMap ↥K H) (map_zero _)
  have ha' : Λ' K e a' = (1 : H) ⊗ₜ[↥K] Λ K e a := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index]
    · rw [Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul', algebraMap_smul, TensorProduct.smul_tmul]
    · intro i; exact zero_smul _ _
  have hker : a' ∈ LinearMap.ker (Λ' K e) := by
    rw [LinearMap.mem_ker, ha', ha, TensorProduct.tmul_zero]
  rw [ker_Λ'_eq_bot K e hΔ hnil b he, Submodule.mem_bot] at hker
  ext i
  have := DFunLike.congr_fun hker i
  rw [Finsupp.mapRange_apply, Finsupp.zero_apply] at this
  simpa using this

end Core

end NilpotentAugmentationFreeness

open NilpotentAugmentationFreeness in
theorem solution
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hnil : IsNilpotent (RingHom.ker ((Bialgebra.counitAlgHom k H).comp K.val))) :
    Module.Free ↥K H := by
  classical
  let b := Module.Free.chooseBasis k (H ⧸ JH K)
  have hsurj := Ideal.Quotient.mk_surjective (I := JH K)
  let e : Module.Free.ChooseBasisIndex k (H ⧸ JH K) → H := fun i => (hsurj (b i)).choose
  have he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i := fun i => (hsurj (b i)).choose_spec
  have hbij : Function.Bijective (Λ K e) :=
    ⟨Λ_injective K e hΔ hnil b he, LinearMap.range_eq_top.mp (range_Λ_eq_top K e hnil b he)⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (Λ K e) hbij)
end S_HopfAlgebra_free_subalgebra_of_isNilpotent_ker_counit
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem HopfAlgebra.free_subalgebra_of_isNilpotent_ker_counit
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hnil : IsNilpotent (RingHom.ker ((Bialgebra.counitAlgHom k H).comp K.val))) :
    Module.Free ↥K H := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_free_subalgebra_of_isNilpotent_ker_counit.solution
end
section
namespace FermatProofs.S_HopfAlgebra_faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped TensorProduct

universe u v

namespace HopfSubalgebraTorsor

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (K : Subalgebra k H)

def J : Ideal H := Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}

abbrev Q : Type v := H ⧸ J K

def π : H →ₐ[k] Q K := Ideal.Quotient.mkₐ k (J K)

theorem π_eq_algebraMap_counit_of_mem {x : H} (hx : x ∈ K) :
    π K x = algebraMap k (Q K) (Coalgebra.counit (R := k) x) := by
  have hmem : x - algebraMap k H (Coalgebra.counit (R := k) x) ∈ J K := by
    apply Ideal.subset_span
    refine ⟨K.sub_mem hx (K.algebraMap_mem _), ?_⟩
    rw [map_sub, Bialgebra.counit_algebraMap]; simp
  have := (Ideal.Quotient.mkₐ_eq_mk k (J K)) ▸ (Ideal.Quotient.eq.mpr hmem : Ideal.Quotient.mk (J K) x = Ideal.Quotient.mk (J K) _)
  rw [π]
  show Ideal.Quotient.mkₐ k (J K) x = _
  rw [Ideal.Quotient.mkₐ_eq_mk] at *
  rw [this, ← Ideal.Quotient.mkₐ_eq_mk k, AlgHom.commutes]

noncomputable def mapK : H ⊗[k] H →ₗ[k] H ⊗[↥K] H :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun x y : H => x ⊗ₜ[↥K] y)
      (fun x₁ x₂ y => TensorProduct.add_tmul x₁ x₂ y)
      (fun c x y => by show (c • x) ⊗ₜ[↥K] y = c • (x ⊗ₜ[↥K] y); exact (TensorProduct.smul_tmul' c x y).symm)
      (fun x y₁ y₂ => TensorProduct.tmul_add x y₁ y₂)
      (fun c x y => by show x ⊗ₜ[↥K] (c • y) = c • (x ⊗ₜ[↥K] y); exact TensorProduct.tmul_smul c x y))

@[scoped simp] theorem mapK_tmul (x y : H) : mapK K (x ⊗ₜ[k] y) = x ⊗ₜ[↥K] y := rfl

theorem mapK_mul (s t : H ⊗[k] H) : mapK K (s * t) = mapK K s * mapK K t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp [mul_add, hx, hy]
  | add x y hx hy => simp [add_mul, hx, hy]

noncomputable def mapKₐ : H ⊗[k] H →ₐ[k] H ⊗[↥K] H :=
  AlgHom.ofLinearMap (mapK K) (by simp [Algebra.TensorProduct.one_def]) (mapK_mul K)

noncomputable def Sₐ : H →ₐ[k] H :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode k) HopfAlgebra.antipode_one
    (fun a b => by rw [HopfAlgebra.antipode_mul, mul_comm])

noncomputable def ψ₀ : H →ₐ[k] H ⊗[↥K] H :=
  (mapKₐ K).comp ((Algebra.TensorProduct.map (Sₐ (k := k) (H := H)) (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

theorem ψ₀_apply (c : H) :
    ψ₀ K c = mapK K ((HopfAlgebra.antipode k).rTensor H (Coalgebra.comul (R := k) c)) := by
  simp only [ψ₀, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  show mapK K (Algebra.TensorProduct.map (Sₐ (k := k)) (AlgHom.id k H) (Coalgebra.comul c)) = _
  congr 1

theorem ψ₀_eq_zero_of_mem {a : H} (ha : a ∈ K) (hε : Coalgebra.counit (R := k) a = 0)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    ψ₀ K a = 0 := by

  have key : ∀ t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
      mapK K ((HopfAlgebra.antipode k).rTensor H t)
        = (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H t)) ⊗ₜ[↥K] (1 : H) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ht
      simp only [LinearMap.rTensor_tmul, mapK_tmul, LinearMap.mul'_apply]
      rw [show (HopfAlgebra.antipode k x) ⊗ₜ[↥K] y = (HopfAlgebra.antipode k x) ⊗ₜ[↥K] ((⟨y, hy⟩ : ↥K) • (1 : H)) by
        simp [Subalgebra.smul_def]]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Subalgebra.smul_def, smul_eq_mul, mul_comm]
    | zero => simp
    | add s t _ _ hs ht => simp [map_add, TensorProduct.add_tmul, hs, ht]
    | smul c t _ ht => simp [map_smul, ht, TensorProduct.smul_tmul']
  rw [ψ₀_apply, key _ (hΔ a ha), HopfAlgebra.mul_antipode_rTensor_comul_apply, hε, map_zero,
    TensorProduct.zero_tmul]

variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

abbrev C : Type v := H ⊗[k] Q K

noncomputable def θ : H ⊗[k] H →ₐ[k] C K := Algebra.TensorProduct.map (AlgHom.id k H) (π K)

@[scoped simp] theorem θ_tmul (x y : H) : θ K (x ⊗ₜ[k] y) = x ⊗ₜ[k] π K y := rfl

theorem θ_eq_of_mem_span (t : H ⊗[k] H)
    (ht : t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    θ K t = (TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H t)) ⊗ₜ[k] (1 : Q K) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    simp only [θ_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rw [π_eq_algebraMap_counit_of_mem K hy, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | zero => simp
  | add s t _ _ hs ht => simp [map_add, TensorProduct.add_tmul, hs, ht]
  | smul c t _ ht => simp [map_smul, ht, TensorProduct.smul_tmul']

include hΔ in
theorem θ_comul_of_mem {a : H} (ha : a ∈ K) : θ K (Coalgebra.comul (R := k) a) = a ⊗ₜ[k] (1 : Q K) := by
  rw [θ_eq_of_mem_span K _ (hΔ a ha), Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

noncomputable def g : H →ₐ[↥K] C K :=
  { ((θ K).comp (Bialgebra.comulAlgHom k H)).toRingHom with
    commutes' := fun a => by
      show θ K (Coalgebra.comul (R := k) (a : H)) = algebraMap (↥K) (C K) a
      rw [θ_comul_of_mem K hΔ a.2]
      rfl }

theorem g_apply (h : H) : g K hΔ h = θ K (Coalgebra.comul (R := k) h) := rfl

noncomputable def β : H ⊗[↥K] H →ₐ[H] C K :=
  Algebra.TensorProduct.lift (Algebra.ofId H (C K)) (g K hΔ) (fun _ _ => Commute.all _ _)

theorem β_tmul (x y : H) : β K hΔ (x ⊗ₜ[↥K] y) = (x ⊗ₜ[k] (1 : Q K)) * θ K (Coalgebra.comul (R := k) y) := by
  rw [β, Algebra.TensorProduct.lift_tmul]
  rfl

noncomputable def ψ : Q K →ₐ[k] H ⊗[↥K] H :=
  Ideal.Quotient.liftₐ (J K) (ψ₀ K) (fun a ha => by
    have hle : J K ≤ RingHom.ker (ψ₀ K).toRingHom := by
      rw [J, Ideal.span_le]
      rintro x ⟨hxK, hxε⟩
      exact ψ₀_eq_zero_of_mem K hxK hxε hΔ
    exact hle ha)

theorem ψ_π (c : H) : ψ K hΔ (π K c) = ψ₀ K c := rfl

noncomputable def δ : C K →ₐ[H] H ⊗[↥K] H :=
  Algebra.TensorProduct.lift (Algebra.ofId H (H ⊗[↥K] H)) (ψ K hΔ) (fun _ _ => Commute.all _ _)

theorem δ_tmul (x c : H) : δ K hΔ (x ⊗ₜ[k] π K c) = x • ψ₀ K c := by
  rw [δ, Algebra.TensorProduct.lift_tmul, ψ_π, Algebra.ofId_apply]
  exact (Algebra.smul_def x (ψ₀ K c)).symm

omit [HopfAlgebra k H] in

theorem assoc_symm_lTensor_rTensor_assoc [AddCommGroup H] [Module k H] (f : H →ₗ[k] H) :
    (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ (f.rTensor H).lTensor H ∘ₗ
      (TensorProduct.assoc k H H H).toLinearMap = (f.lTensor H).rTensor H := by
  apply TensorProduct.ext_threefold
  intro x y z
  rfl

theorem smul_mapK (x : H) (s : H ⊗[k] H) :
    x • mapK K s = mapK K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm (x ⊗ₜ[k] s))) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [mapK_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  | add s t hs ht => simp only [map_add, smul_add, hs, ht, TensorProduct.tmul_add]

theorem δ_θ (t : H ⊗[k] H) :
    δ K hΔ (θ K t) = mapK K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((((HopfAlgebra.antipode k).rTensor H) ∘ₗ Coalgebra.comul).lTensor H t))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [θ_tmul, δ_tmul, ψ₀_apply, smul_mapK]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

theorem sweedler_antipode_comul_identity (h : H) :
    (LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((((HopfAlgebra.antipode k).rTensor H) ∘ₗ Coalgebra.comul).lTensor H (Coalgebra.comul (R := k) h)))
      = (1 : H) ⊗ₜ[k] h := by
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← Coalgebra.coassoc_apply]
  have h1 := LinearMap.congr_fun (assoc_symm_lTensor_rTensor_assoc (k := k) (H := H) (HopfAlgebra.antipode k))
    ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
  rw [h1, ← LinearMap.comp_apply (f := (LinearMap.mul' k H).rTensor H), ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (f := ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).lTensor H).rTensor H),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul,
    LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

theorem δ_β_includeRight (h : H) : δ K hΔ (β K hΔ ((1 : H) ⊗ₜ[↥K] h)) = (1 : H) ⊗ₜ[↥K] h := by
  rw [β_tmul, show ((1 : H) ⊗ₜ[k] (1 : Q K)) = 1 from rfl, one_mul, δ_θ, sweedler_antipode_comul_identity, mapK_tmul]

theorem sweedler_comul_antipode_identity (c : H) :
    (LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((Coalgebra.comul (R := k)).lTensor H (((HopfAlgebra.antipode k).rTensor H) (Coalgebra.comul (R := k) c))))
      = (1 : H) ⊗ₜ[k] c := by

  have e1 : (Coalgebra.comul (R := k)).lTensor H (((HopfAlgebra.antipode k).rTensor H) (Coalgebra.comul (R := k) c))
      = ((HopfAlgebra.antipode k).rTensor (H ⊗[k] H)) ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul (R := k) c)) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (g := (Coalgebra.comul (R := k)).lTensor H),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
  rw [e1, ← Coalgebra.coassoc_apply]
  have e2 : ∀ t : (H ⊗[k] H) ⊗[k] H, (TensorProduct.assoc k H H H).symm
      (((HopfAlgebra.antipode k).rTensor (H ⊗[k] H)) (TensorProduct.assoc k H H H t))
      = ((HopfAlgebra.antipode k).rTensor H).rTensor H t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s z =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rfl
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [e2, ← LinearMap.comp_apply (f := (LinearMap.mul' k H).rTensor H), ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (f := ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul,
    LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

theorem β_mapK (x y : H) : β K hΔ (mapK K (x ⊗ₜ[k] y)) = (x ⊗ₜ[k] (1 : Q K)) * θ K (Coalgebra.comul (R := k) y) := by
  rw [mapK_tmul, β_tmul]

theorem β_ψ₀ (c : H) : β K hΔ (ψ₀ K c) = (1 : H) ⊗ₜ[k] π K c := by
  rw [ψ₀_apply]

  have hgen : ∀ s : H ⊗[k] H, β K hΔ (mapK K s)
      = θ K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
          ((Coalgebra.comul (R := k)).lTensor H s))) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [β_mapK, LinearMap.lTensor_tmul]

      have : ∀ w : H ⊗[k] H, (x ⊗ₜ[k] (1 : Q K)) * θ K w
          = θ K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm (x ⊗ₜ[k] w))) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add a b ha hb => simp only [map_add, mul_add, ha, hb, TensorProduct.tmul_add]
      exact this _
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [hgen, sweedler_comul_antipode_identity, θ_tmul]

theorem β_δ_includeRight (c : H) : β K hΔ (δ K hΔ ((1 : H) ⊗ₜ[k] π K c)) = (1 : H) ⊗ₜ[k] π K c := by
  rw [δ_tmul, one_smul, β_ψ₀]

theorem δ_comp_β : (δ K hΔ).comp (β K hΔ) = AlgHom.id H (H ⊗[↥K] H) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply AlgHom.ext
    intro h
    simpa using δ_β_includeRight K hΔ h

theorem β_comp_δ : (β K hΔ).comp (δ K hΔ) = AlgHom.id H (C K) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro c
    simpa [π] using β_δ_includeRight K hΔ c

noncomputable def βEquiv : (H ⊗[↥K] H) ≃ₐ[H] C K :=
  AlgEquiv.ofAlgHom (β K hΔ) (δ K hΔ) (β_comp_δ K hΔ) (δ_comp_β K hΔ)

end HopfSubalgebraTorsor
p2m_reactivate "FermatProofs.S_HopfAlgebra_faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span.HopfSubalgebraTorsor"

namespace TensorSquareFaithfulFlatness
open HopfSubalgebraTorsor

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (K' K : Subalgebra k H) [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H]
variable (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

noncomputable abbrev subalgebraInclusionOver : ↥K →ₐ[↥K'] H := IsScalarTower.toAlgHom (↥K') (↥K) H

noncomputable abbrev idIncl : H ⊗[↥K'] ↥K →ₐ[↥K'] H ⊗[↥K'] H :=
  Algebra.TensorProduct.map (AlgHom.id (↥K') H) (subalgebraInclusionOver K' K)

noncomputable abbrev Kbar : Subalgebra k (Q K') := K.map (π K')

noncomputable abbrev ιbar : H ⊗[k] ↥(Kbar K' K) →ₐ[k] C K' :=
  Algebra.TensorProduct.map (AlgHom.id k H) (Kbar K' K).val

theorem ιbar_injective : Function.Injective (ιbar K' K) := by
  have : Function.Injective ((Kbar K' K).val.toLinearMap.lTensor H) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  intro x y hxy
  exact this (by exact hxy)

noncomputable def c : H ⊗[↥K'] ↥K →ₐ[k] C K' :=
  ((β K' hΔ').restrictScalars k).comp ((idIncl K' K).restrictScalars k)

theorem c_tmul (h : H) (a : ↥K) : c K' K hΔ' (h ⊗ₜ[↥K'] a) = (h ⊗ₜ[k] (1 : Q K')) * θ K' (Coalgebra.comul (R := k) (a : H)) := by
  simp only [c, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact β_tmul K' hΔ' h _

theorem θ_mem_range_of_mem_span (t : H ⊗[k] H)
    (ht : t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    θ K' t ∈ (ιbar K' K).range := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    refine ⟨x ⊗ₜ[k] ⟨π K' y, Subalgebra.mem_map.mpr ⟨y, hy, rfl⟩⟩, ?_⟩
    simp
  | zero => simp
  | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
  | smul r t _ ht => rw [map_smul]; exact Subalgebra.smul_mem _ ht r

include hΔ in

theorem range_c_le : (c K' K hΔ').range ≤ (ιbar K' K).range := by
  rintro _ ⟨t, rfl⟩
  show c K' K hΔ' t ∈ _
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul h a =>
    rw [c_tmul]
    have hθ : θ K' (Coalgebra.comul (R := k) (a : H)) ∈ (ιbar K' K).range :=
      θ_mem_range_of_mem_span K' K _ (hΔ a a.2)
    have h1 : (h ⊗ₜ[k] (1 : Q K')) ∈ (ιbar K' K).range := ⟨h ⊗ₜ[k] 1, by simp⟩
    exact mul_mem h1 hθ
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

include hΔ in

theorem le_range_c : (ιbar K' K).range ≤ (c K' K hΔ').range := by
  rw [Algebra.TensorProduct.map_range]
  apply sup_le
  · rintro _ ⟨h, rfl⟩
    refine ⟨h ⊗ₜ[↥K'] 1, ?_⟩
    show c K' K hΔ' (h ⊗ₜ[↥K'] 1) = h ⊗ₜ[k] (1 : Q K')
    rw [c_tmul, Subalgebra.coe_one, Bialgebra.comul_one, show (1 : H ⊗[k] H) = (1 : H) ⊗ₜ[k] (1 : H) from rfl,
      θ_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  · rintro _ ⟨⟨_, ha⟩, rfl⟩
    obtain ⟨a, haK, rfl⟩ := Subalgebra.mem_map.mp ha

    have key' : ∀ t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
        ∃ s : H ⊗[↥K'] ↥K, (idIncl K' K) s = mapK K' ((HopfAlgebra.antipode k).rTensor H t) := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨x, hx, y, hy, rfl⟩ := ht
        exact ⟨(HopfAlgebra.antipode k x) ⊗ₜ[↥K'] ⟨y, hy⟩, rfl⟩
      | zero => exact ⟨0, by simp⟩
      | add s t _ _ hs ht =>
        obtain ⟨s₁, hs₁⟩ := hs; obtain ⟨t₁, ht₁⟩ := ht
        exact ⟨s₁ + t₁, by simp [map_add, hs₁, ht₁]⟩
      | smul r t _ ht =>
        obtain ⟨t₁, ht₁⟩ := ht
        refine ⟨algebraMap k (↥K') r • t₁, ?_⟩
        rw [map_smul, ht₁, map_smul, algebraMap_smul, map_smul]
    obtain ⟨s, hs⟩ := key' _ (hΔ a haK)
    refine ⟨s, ?_⟩
    show (β K' hΔ') ((idIncl K' K) s) = (1 : H) ⊗ₜ[k] π K' a
    rw [hs, ← ψ₀_apply, β_ψ₀]

include hΔ in
theorem range_c_eq : (c K' K hΔ').range = (ιbar K' K).range :=
  le_antisymm (range_c_le K' K hΔ' hΔ) (le_range_c K' K hΔ' hΔ)

theorem nontrivial_Q : Nontrivial (Q K') := by
  refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
  have h1 : J K' = ⊤ := Ideal.Quotient.zero_eq_one_iff.mp h01
  revert h1
  intro h1

  have hε : ∀ x ∈ J K', Coalgebra.counit (R := k) x = 0 := by
    intro x hx
    rw [J] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx.2
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [Bialgebra.counit_mul, hx]
  have := hε 1 ((Ideal.eq_top_iff_one _).mp h1)
  rw [Bialgebra.counit_one] at this
  exact one_ne_zero this

noncomputable def e₂ [Module.Flat (↥K') H] : (H ⊗[↥K'] ↥K) ≃ₐ[k] (H ⊗[k] ↥(Kbar K' K)) :=
  have hinj : Function.Injective (c K' K hΔ') := by
    have h1 : Function.Injective (idIncl K' K) := by
      have : Function.Injective ((subalgebraInclusionOver K' K).toLinearMap.lTensor H) :=
        Module.Flat.lTensor_preserves_injective_linearMap _ (fun x y h => Subtype.ext h)
      intro x y hxy
      exact this (by exact hxy)
    intro x y hxy
    exact h1 ((βEquiv K' hΔ').injective hxy)
  (AlgEquiv.ofInjective (c K' K hΔ') hinj).trans
    ((Subalgebra.equivOfEq _ _ (range_c_eq K' K hΔ' hΔ)).trans
      (AlgEquiv.ofInjective (ιbar K' K) (ιbar_injective K' K)).symm)

theorem ιbar_e₂ [Module.Flat (↥K') H] (s : H ⊗[↥K'] ↥K) :
    ιbar K' K (e₂ K' K hΔ' hΔ s) = c K' K hΔ' s := by
  simp only [e₂, AlgEquiv.trans_apply]

  have h1 : ∀ y : ↥((ιbar K' K).range), ιbar K' K ((AlgEquiv.ofInjective (ιbar K' K) (ιbar_injective K' K)).symm y) = y := by
    intro y
    have := AlgEquiv.ofInjective_apply (ιbar K' K) (ιbar_injective K' K) ((AlgEquiv.ofInjective (ιbar K' K) (ιbar_injective K' K)).symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [h1]
  rfl

theorem idIncl_eq [Module.Flat (↥K') H] :
    (idIncl K' K).toRingHom = ((βEquiv K' hΔ').symm.toRingEquiv.toRingHom.comp (ιbar K' K).toRingHom).comp
      (e₂ K' K hΔ' hΔ).toRingEquiv.toRingHom := by
  apply RingHom.ext
  intro s
  show idIncl K' K s = (βEquiv K' hΔ').symm (ιbar K' K (e₂ K' K hΔ' hΔ s))
  rw [ιbar_e₂, AlgEquiv.eq_symm_apply]
  rfl

theorem respectsIso_left {R S T : Type v} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (e : S ≃+* T)
    (hf : f.FaithfullyFlat) : (e.toRingHom.comp f).FaithfullyFlat :=
  RingHom.FaithfullyFlat.respectsIso.1 f e hf

theorem respectsIso_right {R S T : Type v} [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (e : R ≃+* S)
    (hf : f.FaithfullyFlat) : (f.comp e.toRingHom).FaithfullyFlat :=
  RingHom.FaithfullyFlat.respectsIso.2 f e hf

set_option maxHeartbeats 1600000 in

theorem map_val_id (L : Subalgebra k (Q K')) [Module.Free ↥L (Q K')] :
    (Algebra.TensorProduct.map L.val (AlgHom.id k H) : ↥L ⊗[k] H →ₐ[k] Q K' ⊗[k] H).toRingHom.FaithfullyFlat := by
  haveI : Nontrivial (Q K') := nontrivial_Q K'
  haveI : Module.FaithfullyFlat (↥L) (Q K') := inferInstance
  haveI : Module.FaithfullyFlat (↥L ⊗[k] H) ((↥L ⊗[k] H) ⊗[↥L] Q K') := inferInstance
  have h1 : (algebraMap (↥L ⊗[k] H) ((↥L ⊗[k] H) ⊗[↥L] Q K')).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance

  let e : ((↥L ⊗[k] H) ⊗[↥L] Q K') ≃ₐ[↥L] (Q K' ⊗[k] H) :=
    (Algebra.TensorProduct.comm (↥L) (↥L ⊗[k] H) (Q K')).trans
      (Algebra.TensorProduct.cancelBaseChange k (↥L) (↥L) (Q K') H)
  have h2 := respectsIso_left _ e.toRingEquiv h1
  convert h2 using 1
  apply RingHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    show (a : Q K') ⊗ₜ[k] h = e ((a ⊗ₜ[k] h) ⊗ₜ[↥L] (1 : Q K'))
    simp only [e, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul]
    erw [Algebra.TensorProduct.cancelBaseChange_tmul]
    rw [Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem faithfullyFlat_quotientInclusion [Module.Free ↥(Kbar K' K) (Q K')] : (ιbar K' K).toRingHom.FaithfullyFlat := by
  have h := map_val_id K' (Kbar K' K)
  have h2 := respectsIso_right _ (Algebra.TensorProduct.comm k H ↥(Kbar K' K)).toRingEquiv
    (respectsIso_left _ (Algebra.TensorProduct.comm k (Q K') H).toRingEquiv h)
  convert h2 using 1
  apply RingHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul h a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

include hΔ' hΔ in

theorem faithfullyFlat_id_tensor_inclusion [Module.Flat (↥K') H] [Module.Free ↥(Kbar K' K) (Q K')] :
    (idIncl K' K).toRingHom.FaithfullyFlat := by
  rw [idIncl_eq K' K hΔ' hΔ]
  exact respectsIso_right _ _ (respectsIso_left _ _ (faithfullyFlat_quotientInclusion K' K))

include hΔ' hΔ in

theorem faithfullyFlat_map_inclusion_id [Module.Flat (↥K') H] [Module.Free ↥(Kbar K' K) (Q K')] :
    (Algebra.TensorProduct.map (subalgebraInclusionOver K' K) (AlgHom.id (↥K') H)).toRingHom.FaithfullyFlat := by
  have h := faithfullyFlat_id_tensor_inclusion K' K hΔ' hΔ
  have h2 := respectsIso_right _ (Algebra.TensorProduct.comm (↥K') (↥K) H).toRingEquiv
    (respectsIso_left _ (Algebra.TensorProduct.comm (↥K') H H).toRingEquiv h)
  convert h2 using 1
  apply RingHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a h => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end TensorSquareFaithfulFlatness
p2m_reactivate "FermatProofs.S_HopfAlgebra_faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span.HopfSubalgebraTorsor"

open HopfSubalgebraTorsor TensorSquareFaithfulFlatness in
theorem solution
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K' K : Subalgebra k H) [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H]
    (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    [Module.Flat ↥K' H]
    (Hb : Type v) [CommRing Hb] [Algebra k Hb] (π : H →ₐ[k] Hb) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0})
    [Module.Free ↥(K.map π) Hb] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H)).toRingHom.FaithfullyFlat := by
  classical

  have hJ : J K' = RingHom.ker π := by rw [hker]; rfl
  let e : Q K' ≃ₐ[k] Hb :=
    (Ideal.quotientEquivAlgOfEq k hJ).trans (Ideal.quotientKerAlgEquivOfSurjective hπ)
  have he : ∀ x : H, e (HopfSubalgebraTorsor.π K' x) = π x := by
    intro x
    show (Ideal.quotientKerAlgEquivOfSurjective hπ) ((Ideal.quotientEquivAlgOfEq k hJ) (Ideal.Quotient.mkₐ k (J K') x)) = π x
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk]
    try exact Ideal.quotientKerAlgEquivOfSurjective_apply hπ x
  have hmap : (Kbar K' K).map e.toAlgHom = K.map π := by
    rw [Kbar, Subalgebra.map_map]
    congr 1
  let eK : ↥(Kbar K' K) ≃ₐ[k] ↥(K.map π) :=
    ((Kbar K' K).equivMapOfInjective e.toAlgHom e.injective).trans (Subalgebra.equivOfEq _ _ hmap)
  have heK : ∀ a : ↥(Kbar K' K), ((eK a : ↥(K.map π)) : Hb) = e (a : Q K') := fun a => rfl
  have heK' : ∀ b : ↥(K.map π), ((eK.symm b : ↥(Kbar K' K)) : Q K') = e.symm (b : Hb) := by
    intro b
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, ← heK, AlgEquiv.apply_symm_apply]

  haveI : Module.Free ↥(Kbar K' K) (Q K') := by
    let σ : ↥(K.map π) →+* ↥(Kbar K' K) := eK.symm.toRingEquiv.toRingHom
    let σ' : ↥(Kbar K' K) →+* ↥(K.map π) := eK.toRingEquiv.toRingHom
    haveI : RingHomInvPair σ σ' := RingHomInvPair.of_ringEquiv eK.symm.toRingEquiv
    haveI : RingHomInvPair σ' σ := RingHomInvPair.of_ringEquiv eK.toRingEquiv
    let f : Hb ≃ₛₗ[σ] Q K' :=
      { e.symm.toLinearEquiv.toAddEquiv with
        map_smul' := fun b x => by
          show e.symm ((b : Hb) * x) = (eK.symm b : Q K') * e.symm x
          rw [map_mul, heK'] }
    exact Module.Free.of_equiv f
  exact faithfullyFlat_map_inclusion_id K' K hΔ' hΔ
end S_HopfAlgebra_faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v

theorem HopfAlgebra.faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K' K : Subalgebra k H) [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H]
    (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    [Module.Flat ↥K' H]
    (Hb : Type v) [CommRing Hb] [Algebra k Hb] (π : H →ₐ[k] Hb) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0})
    [Module.Free ↥(K.map π) Hb] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H)).toRingHom.FaithfullyFlat := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span.solution
end
section
namespace FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField

set_option maxHeartbeats 800000

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace FaithfullyFlatCodescent

end FaithfullyFlatCodescent

namespace SubalgebraBaseChangeFlatness

universe u₁ u₂ u₃

section Descent

variable (R : Type u₁) [CommRing R] (S : Type u₂) [CommRing S] [Algebra R S]
variable (M : Type u₃) [AddCommGroup M] [Module R M]

noncomputable def cancelIso (N : Type*) [AddCommGroup N] [Module R N] :
    (S ⊗[R] M) ⊗[S] (S ⊗[R] N) ≃ₗ[S] S ⊗[R] (M ⊗[R] N) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S (S ⊗[R] M) N).trans
    (TensorProduct.AlgebraTensorModule.assoc R R S S M N)

theorem cancelIso_tmul {N : Type*} [AddCommGroup N] [Module R N] (s s' : S) (m : M) (n : N) :
    cancelIso R S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] (s' ⊗ₜ[R] n)) = (s' * s) ⊗ₜ[R] (m ⊗ₜ[R] n) := by
  simp [cancelIso, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.assoc_tmul, TensorProduct.smul_tmul', smul_eq_mul]

theorem cancelIso_naturality {N : Type*} [AddCommGroup N] [Module R N] {N' : Type*} [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (z : (S ⊗[R] M) ⊗[S] (S ⊗[R] N)) :
    cancelIso R S M N' (((f.baseChange S).lTensor (S ⊗[R] M)) z)
      = (f.lTensor M).lTensor S (cancelIso R S M N z) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
      induction x with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul s m =>
          induction y with
          | zero => simp
          | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul s' n =>
              rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, cancelIso_tmul, cancelIso_tmul,
                LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]

theorem faithfullyFlat_of_faithfullyFlat_baseChange [Module.FaithfullyFlat R S]
    [Module.FaithfullyFlat S (S ⊗[R] M)] : Module.FaithfullyFlat R M := by
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  constructor
  ·
    rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R S]
    have hfS : Function.Injective (f.baseChange S) := Module.Flat.lTensor_preserves_injective_linearMap f hf
    have hg : Function.Injective ((f.baseChange S).lTensor (S ⊗[R] M)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hfS
    have hcomp : ((f.lTensor M).lTensor S : S ⊗[R] (M ⊗[R] N) → S ⊗[R] (M ⊗[R] N'))
        = (cancelIso R S M N') ∘ ((f.baseChange S).lTensor (S ⊗[R] M)) ∘ (cancelIso R S M N).symm := by
      funext z
      simp only [Function.comp_apply]
      rw [cancelIso_naturality, LinearEquiv.apply_symm_apply]
    rw [hcomp]
    exact (cancelIso R S M N').injective.comp (hg.comp (cancelIso R S M N).symm.injective)
  ·
    intro I hI hIM
    let J : Ideal S := I.map (algebraMap R S)
    have hJ : J ≠ ⊤ := by
      intro hJ
      have h1 := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp inferInstance).2 I hI
      apply h1
      have hJ' : Ideal.map (algebraMap R S) I = ⊤ := hJ
      rw [Ideal.smul_top_eq_map, hJ']
      rfl
    have h2 := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal S (S ⊗[R] M)).mp inferInstance).2 J hJ
    apply h2

    have hone : ∀ m : M, (1 : S) ⊗ₜ[R] m ∈ J • (⊤ : Submodule S (S ⊗[R] M)) := by
      intro m
      have hm : m ∈ I • (⊤ : Submodule R M) := by rw [hIM]; exact Submodule.mem_top
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro i hi n _
        have : (1 : S) ⊗ₜ[R] (i • n) = (algebraMap R S i) • ((1 : S) ⊗ₜ[R] n) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        rw [this]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hi) Submodule.mem_top
      · intro x y hx hy
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hx hy
    rw [eq_top_iff]
    rintro z -
    induction z with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul s m =>
        have : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ s (hone m)

end Descent

end SubalgebraBaseChangeFlatness

namespace FaithfullyFlatCodescent

theorem codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong (fun {R S} [CommRing R] [CommRing S] => RingHom.FaithfullyFlat (R := R) (S := S))
      (fun {R S} [CommRing R] [CommRing S] => RingHom.FaithfullyFlat (R := R) (S := S)) := by
  refine RingHom.CodescendsAlong.mk _ RingHom.FaithfullyFlat.respectsIso ?_
  intro R S T _ _ _ _ _ hRS hST
  rw [RingHom.faithfullyFlat_algebraMap_iff] at hRS hST ⊢
  exact SubalgebraBaseChangeFlatness.faithfullyFlat_of_faithfullyFlat_baseChange R S T

end FaithfullyFlatCodescent

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
open FaithfullyFlatCodescent in
theorem solution
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hred : ∀ K' : Subalgebra k H,
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) →
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') → K'.FG → IsReduced ↥K' →
      Module.FaithfullyFlat ↥K' H)
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    Module.FaithfullyFlat ↥K H := by
  classical
  have hp : p.Prime := Fact.out

  obtain ⟨r, K', hK'K, hK'fg, hK'red, hK'set, hΔ', hS'⟩ :=
    HopfAlgebra.exists_subalgebra_pow_char_pow_isReduced p K hΔ hS hfg
  haveI : IsReduced ↥K' := hK'red
  haveI hffK' : Module.FaithfullyFlat ↥K' H := hred K' hΔ' hS' hK'fg hK'red
  have hpowK' : ∀ x ∈ K, x ^ p ^ r ∈ K' := fun x hx => by
    show x ^ p ^ r ∈ (K' : Set H)
    rw [hK'set]; exact ⟨x, hx, rfl⟩

  letI : Algebra ↥K' ↥K := (Subalgebra.inclusion hK'K).toAlgebra
  haveI : IsScalarTower ↥K' ↥K H := IsScalarTower.of_algebraMap_eq (fun x => rfl)

  obtain ⟨Hb, _, _, πc, hπsurj, hker, hcounit, hanti, hsub⟩ :=
    HopfAlgebra.exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem K' hΔ' hS'
  obtain ⟨hΔb, hSb⟩ := hsub K hΔ hS
  let π : H →ₐ[k] Hb := (πc : H →ₐ[k] Hb)
  have hπsurj' : Function.Surjective π := hπsurj
  have hkerπ : RingHom.ker π = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0} := hker

  have hnil : IsNilpotent (RingHom.ker ((Bialgebra.counitAlgHom k Hb).comp (K.map π).val)) := by
    have hKfg : (K.map π).FG := hfg.map π
    haveI hKft : Algebra.FiniteType k ↥(K.map π) := (Subalgebra.fg_iff_finiteType _).mp hKfg
    haveI : IsNoetherianRing ↥(K.map π) := Algebra.FiniteType.isNoetherianRing k ↥(K.map π)
    refine (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr ?_
    intro y hy
    rw [RingHom.mem_ker] at hy
    have hy' : Coalgebra.counit (R := k) (y : Hb) = 0 := hy
    obtain ⟨x, hxK, hxy⟩ := Subalgebra.mem_map.mp y.2
    have hcx : Coalgebra.counit (R := k) x = 0 := by
      rw [← hcounit x]
      change Coalgebra.counit (R := k) (π x) = 0
      rw [hxy]
      exact hy'
    have hmem : x ^ p ^ r ∈ RingHom.ker π := by
      rw [hkerπ]
      refine Ideal.subset_span ⟨hpowK' x hxK, ?_⟩
      change Bialgebra.counitAlgHom k H (x ^ p ^ r) = 0
      rw [map_pow, show Bialgebra.counitAlgHom k H x = Coalgebra.counit x from rfl, hcx,
        zero_pow (pow_ne_zero _ hp.ne_zero)]
    rw [mem_nilradical]
    refine ⟨p ^ r, Subtype.ext ?_⟩
    rw [Subalgebra.coe_pow, Subalgebra.coe_zero, ← hxy, ← map_pow]
    exact RingHom.mem_ker.mp hmem

  haveI hfree : Module.Free ↥(K.map π) Hb := HopfAlgebra.free_subalgebra_of_isNilpotent_ker_counit (K.map π) hΔb hSb hnil

  have hsq := HopfAlgebra.faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span K' K hΔ' hΔ Hb π hπsurj' hkerπ

  haveI : Module.FaithfullyFlat ↥K (↥K ⊗[↥K'] H) := Module.FaithfullyFlat.instTensorProduct ↥K' H ↥K
  have hQS : (algebraMap ↥K (↥K ⊗[↥K'] H)).FaithfullyFlat := (RingHom.faithfullyFlat_algebraMap_iff).mpr inferInstance

  let e : (↥K ⊗[↥K'] H) ⊗[↥K] H ≃ₐ[↥K] H ⊗[↥K'] H :=
    (Algebra.TensorProduct.comm ↥K (↥K ⊗[↥K'] H) H).trans (Algebra.TensorProduct.cancelBaseChange ↥K' ↥K ↥K H H)
  have he : ∀ s : ↥K ⊗[↥K'] H, e (s ⊗ₜ[↥K] (1 : H))
      = Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H) s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | tmul a h =>
        show Algebra.TensorProduct.cancelBaseChange ↥K' ↥K ↥K H H
          (Algebra.TensorProduct.comm ↥K (↥K ⊗[↥K'] H) H ((a ⊗ₜ[↥K'] h) ⊗ₜ[↥K] (1 : H))) = _
        rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply, Algebra.smul_def, mul_one]
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  refine (RingHom.faithfullyFlat_algebraMap_iff).mp
    (RingHom.CodescendsAlong.algebraMap_tensorProduct _ ↥K (↥K ⊗[↥K'] H) H codescendsAlong_faithfullyFlat hQS ?_)

  have h1 := @(RingHom.FaithfullyFlat.respectsIso).1 (↥K ⊗[↥K'] H) (H ⊗[↥K'] H) ((↥K ⊗[↥K'] H) ⊗[↥K] H)
    _ _ _ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H)).toRingHom
    e.symm.toRingEquiv hsq
  have hEq : e.symm.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H)).toRingHom
      = algebraMap (↥K ⊗[↥K'] H) ((↥K ⊗[↥K'] H) ⊗[↥K] H) := by
    apply RingHom.ext
    intro s
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    show e.symm (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H) s) = s ⊗ₜ[↥K] 1
    rw [← he, AlgEquiv.symm_apply_apply]
  rw [hEq] at h1
  exact h1
end S_HopfAlgebra_faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem HopfAlgebra.faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hred : ∀ K' : Subalgebra k H,
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) →
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') → K'.FG → IsReduced ↥K' →
      Module.FaithfullyFlat ↥K' H)
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    Module.FaithfullyFlat ↥K H := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField.solution
end
