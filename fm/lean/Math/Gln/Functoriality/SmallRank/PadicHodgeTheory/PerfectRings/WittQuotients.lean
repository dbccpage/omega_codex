import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
section

open CategoryTheory Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G

theorem good_sub {R : Type} [CommRing R] [Algebra (Ainf p) R] (F : Pf p ⥤ ModuleCat.{0} R)
    (hs : ∀ B, Subsingleton (F.obj B)) : Good F := by
  rw [good_iff]
  intro hX h B r hB
  have z : ∀ {P : Fab hX.Elements} {q : ℕ} (x : FunctorExtGroup P (onE hX F) q), x = 0 := fun x => by
    have := functorExtGroup_smul_eq_zero (G := onE hX F) (1 : R) (fun c (y : (onE hX F).obj c) => @Subsingleton.elim _ (hs c.1.toPf) _ _) x
    rwa [one_smul] at this
  refine ⟨fun q x _ v => by rw [z v, smul_zero], fun x _ => ⟨fun y _ => Subsingleton.elim _ _, fun w => ⟨0, ?_⟩⟩⟩
  rw [map_zero, z w, smul_zero]

theorem goodOnDirectSums_of_subsingleton {R : Type} [CommRing R] [Algebra (Ainf p) R] (F : Pf p ⥤ ModuleCat.{0} R)
    (hs : ∀ B, Subsingleton (F.obj B)) : GoodOnDirectSums F := fun J => good_sub _ fun B => by
  haveI := hs B
  exact inferInstanceAs (Subsingleton (J →₀ F.obj B))

variable (B : Pf p)
abbrev ξW : WittVector p B.T := WittVector.map B.s (xi p)

theorem memI (a b : Ainf p) (z : B.W) : z ∈ (span {a, b} • ⊤ : Submodule (Ainf p) B.W) ↔
    ∃ x y : WittVector p B.T, z = x * WittVector.map B.s a + y * WittVector.map B.s b := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_span, Set.image_pair,
    mem_span_pair]
  exact ⟨fun ⟨x, y, e⟩ => ⟨x, y, e.symm⟩, fun ⟨x, y, e⟩ => ⟨x, y, e.symm⟩⟩

theorem xi_cc : WittVector.constantCoeff (ξW B) = - B.s (pb p) := by
  rw [cc, WittVector.map_coeff]
  change B.s (WittVector.constantCoeff (xi p)) = _
  rw [xi, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, map_neg]
  show -B.s ((tm (pb p)).coeff 0) = _
  rw [WittVector.teichmuller_coeff_zero]

theorem exists_eq_of_p_mul_eq_add_xi (hB : B.IsTiltParameterTorsionFree) (n : ℕ) (y x₁ x₂ : WittVector p B.T)
    (h : (p : WittVector p B.T) * y = x₁ * (p : WittVector p B.T) ^ (n + 1) + x₂ * ξW B) :
    ∃ x₃, y = x₁ * (p : WittVector p B.T) ^ n + x₃ * ξW B := by
  have h0 : (x₂ * ξW B).coeff 0 = 0 := by
    have : x₂ * ξW B = (p : WittVector p B.T) * (y - x₁ * (p : WittVector p B.T) ^ n) := by
      rw [mul_sub, h]; ring
    rw [this]; exact w_coeff_p_mul B _
  rw [← cc, map_mul, xi_cc, cc, mul_neg, neg_eq_zero, mul_comm] at h0
  obtain ⟨x₃, rfl⟩ := w_dvd B x₂ (hB _ h0)
  refine ⟨x₃, sub_eq_zero.1 (wittVector_eq_zero_of_p_mul_eq_zero B _ ?_)⟩
  rw [mul_sub, h]; ring
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G

abbrev PowXiIdeal (n : ℕ) : Ideal (Ainf p) := span {(p : Ainf p) ^ n, xi p}
abbrev WittVectorModule (B : Pf p) : Type := B.W
abbrev PowXiSubmodule (B : Pf p) (n : ℕ) : Submodule (Ainf p) B.W := PowXiIdeal (p := p) n • ⊤

abbrev wv (B : Pf p) (y : B.W) : WittVector p B.T := y
theorem wv_map_sub (B : Pf p) (y z : B.W) : wv B (y - z) = wv B y - wv B z := rfl
abbrev bw (B : Pf p) (y : WittVector p B.T) : B.W := y
theorem wv_bw_cancel (B : Pf p) (y : WittVector p B.T) : wv B (bw B y) = y := rfl

theorem mem_powXiIdeal_iff (B : Pf p) (n : ℕ) (z : B.W) : z ∈ PowXiSubmodule B n ↔
    ∃ x y : WittVector p B.T, wv B z = x * (p : WittVector p B.T) ^ n + y * ξW B := by
  have := memI B ((p : Ainf p) ^ n) (xi p) z
  rw [map_pow, map_natCast] at this
  exact this

theorem pI {n : ℕ} {r : Ainf p} (hr : r ∈ PowXiIdeal (p := p) n) : (p : Ainf p) * r ∈ PowXiIdeal (p := p) (n + 1) := by
  obtain ⟨x, y, rfl⟩ := mem_span_pair.1 hr
  exact mem_span_pair.2 ⟨x, p * y, by ring⟩

theorem Ile (n : ℕ) : PowXiIdeal (p := p) (n + 1) ≤ PowXiIdeal 1 := span_le.2 (by
  rintro _ (rfl | rfl)
  · exact mem_span_pair.2 ⟨p ^ n, 0, by ring⟩
  · exact subset_span (by simp))

theorem smul_p (B : Pf p) (y : B.W) : wv B ((p : Ainf p) • y) = (p : WittVector p B.T) * wv B y := by
  rw [Algebra.smul_def, map_natCast]; rfl

def pA (n : ℕ) : UntiltModPowFunctor p n ⟶ UntiltModPowFunctor p (n + 1) where
  app B := ModuleCat.ofHom (Submodule.mapQ (PowXiSubmodule B n) (PowXiSubmodule B (n + 1))
    ((p : Ainf p) • LinearMap.id) (Submodule.smul_le.2 fun r hr m _ => by
      rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      exact Submodule.smul_mem_smul (pI hr) Submodule.mem_top))
  naturality B C f := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
    congrArg Submodule.Quotient.mk ((Pf.WittVectorAlgHom f).toLinearMap.map_smul _ x).symm))

def rA (n : ℕ) : UntiltModPowFunctor p (n + 1) ⟶ UntiltModPowFunctor p 1 where
  app B := ModuleCat.ofHom (Submodule.mapQ (PowXiSubmodule B (n + 1)) (PowXiSubmodule B 1)
    ((1 : Ainf p) • LinearMap.id) (Submodule.smul_le.2 fun r hr m _ => by
      rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, one_smul]
      exact Submodule.smul_mem_smul (Ile n hr) Submodule.mem_top))
  naturality B C f := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
    congrArg Submodule.Quotient.mk ((Pf.WittVectorAlgHom f).toLinearMap.map_smul _ x).symm))

def mkA (B : Pf p) (n : ℕ) (y : B.W) : (UntiltModPowFunctor p n).obj B := Submodule.Quotient.mk (p := PowXiSubmodule B n) y
theorem wittQuotientMk_surjective (B : Pf p) (n : ℕ) : Function.Surjective (mkA B n) := Submodule.Quotient.mk_surjective _
theorem wittQuotientMk_eq_zero_iff (B : Pf p) (n : ℕ) (y : B.W) : mkA B n y = 0 ↔ y ∈ PowXiSubmodule B n := Submodule.Quotient.mk_eq_zero _
theorem wittQuotientMk_eq_iff (B : Pf p) (n : ℕ) (y z : B.W) : mkA B n y = mkA B n z ↔ y - z ∈ PowXiSubmodule B n :=
  Submodule.Quotient.eq _
theorem pA_app_mkA (n : ℕ) (B : Pf p) (y : B.W) : (pA n).app B (mkA B n y) = mkA B (n + 1) ((p : Ainf p) • y) := rfl
theorem rA_app_mkA (n : ℕ) (B : Pf p) (y : B.W) : (rA n).app B (mkA B (n + 1) y) = mkA B 1 y := by
  show mkA B 1 (((1 : Ainf p) • LinearMap.id) y) = _
  rw [LinearMap.smul_apply, one_smul, LinearMap.id_apply]

theorem pA_rA_shortExact (n : ℕ) : ∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective ((pA n).app B) ∧
    Function.Exact ((pA n).app B) ((rA n).app B) ∧ Function.Surjective ((rA n).app B) := by
  intro B hB
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := wittQuotientMk_surjective B n x
    rw [pA_app_mkA, wittQuotientMk_eq_zero_iff, mem_powXiIdeal_iff, smul_p] at hx
    obtain ⟨x₁, x₂, h⟩ := hx
    obtain ⟨x₃, h3⟩ := exists_eq_of_p_mul_eq_add_xi B hB n (wv B y) x₁ x₂ h
    exact (wittQuotientMk_eq_zero_iff B n _).2 ((mem_powXiIdeal_iff B n _).2 ⟨x₁, x₃, h3⟩)
  · obtain ⟨w, rfl⟩ := wittQuotientMk_surjective B (n + 1) y
    rw [rA_app_mkA, wittQuotientMk_eq_zero_iff, mem_powXiIdeal_iff]
    constructor
    · rintro ⟨x₁, x₂, hw⟩
      refine ⟨mkA B n (bw B x₁), ?_⟩
      rw [pA_app_mkA, wittQuotientMk_eq_iff, mem_powXiIdeal_iff, wv_map_sub, smul_p, hw, wv_bw_cancel]
      exact ⟨0, -x₂, by ring⟩
    · rintro ⟨v, hv⟩
      obtain ⟨v, rfl⟩ := wittQuotientMk_surjective B n v
      rw [pA_app_mkA, wittQuotientMk_eq_iff, mem_powXiIdeal_iff, wv_map_sub, smul_p] at hv
      obtain ⟨x₁, x₂, h⟩ := hv
      exact ⟨wv B v - x₁ * (p : WittVector p B.T) ^ n, -x₂, by linear_combination (-1 : WittVector p B.T) * h⟩
  · obtain ⟨w, rfl⟩ := wittQuotientMk_surjective B 1 y
    exact ⟨mkA B (n + 1) w, rA_app_mkA n B w⟩

theorem an1 : UntiltModPowFunctor p 1 = TiltModTFunctor p := by
  have : PowXiIdeal (p := p) 1 = span {(p : Ainf p), tm (pb p)} := by
    rw [PowXiIdeal, pow_one]
    apply le_antisymm <;> rw [span_le] <;> rintro _ (rfl | rfl)
    · exact subset_span (by simp)
    · exact mem_span_pair.2 ⟨1, -1, by rw [xi]; ring⟩
    · exact subset_span (by simp)
    · exact mem_span_pair.2 ⟨1, -1, by rw [xi]; ring⟩
  unfold UntiltModPowFunctor TiltModTFunctor
  rw [show span {(p : Ainf p) ^ 1, xi p} = _ from this]

theorem an0 (B : Pf p) : Subsingleton ((UntiltModPowFunctor p 0).obj B) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := wittQuotientMk_surjective B 0 a
  obtain ⟨b, rfl⟩ := wittQuotientMk_surjective B 0 b
  rw [wittQuotientMk_eq_iff, mem_powXiIdeal_iff]
  exact ⟨wv B (a - b), 0, by rw [pow_zero, mul_one, zero_mul, add_zero]⟩

theorem untiltModPow_goodOnDirectSums (hG : GoodOnDirectSums (TiltModTFunctor p)) : ∀ n, GoodOnDirectSums (UntiltModPowFunctor p n)
  | 0 => goodOnDirectSums_of_subsingleton _ an0
  | n + 1 => good_sum.ext _ _ _ (pA n) (rA n) (pA_rA_shortExact n) (untiltModPow_goodOnDirectSums hG n) (an1 (p := p) ▸ hG)
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G

theorem mn0 (B : Pf p) : Subsingleton ((AmaxModPowFunctor p 0).obj B) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := B.amaxQuotientMk_surjective 0 a
  obtain ⟨b, rfl⟩ := B.amaxQuotientMk_surjective 0 b
  exact (amaxModPow_mk_eq_iff B 0 a b).2 (by rw [pow_zero]; exact one_dvd _)

theorem Mn_map_mq {B C : Pf p} (f : B ⟶ C) (n : ℕ) (y : B.M) : (AmaxModPowFunctor p n).map f (B.mq n y) = C.mq n (Pf.AmaxAlgHom f y) := rfl

def pM (n : ℕ) : AmaxModPowFunctor p 1 ⟶ AmaxModPowFunctor p (n + 1) where
  app B := ModuleCat.ofHom (B.pm n 1)
  naturality B C f := by
    ext x
    obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective 1 x
    change C.pm n 1 ((AmaxModPowFunctor p 1).map f (B.mq 1 y)) = (AmaxModPowFunctor p (n + 1)).map f (B.pm n 1 (B.mq 1 y))
    rw [Mn_map_mq, pm_mq_eq_mq_pow_mul, pm_mq_eq_mq_pow_mul, Mn_map_mq]
    congr 1
    rw [map_mul, map_pow, map_natCast]

theorem pM_Mn_shortExact (n : ℕ) : ∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective ((pM n).app B) ∧
    Function.Exact ((pM n).app B) ((AmaxModPowFunctor.r (Nat.le_add_right n 1)).app B) ∧
    Function.Surjective ((AmaxModPowFunctor.r (p := p) (Nat.le_add_right n 1)).app B) := fun B _ =>
  ⟨amaxMulPow_injective B n 1, amaxMulPow_exact_reduction B n 1, fun z => by
    obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective n z
    exact ⟨B.mq (n + 1) y, rfl⟩⟩

theorem mP_alg {B C : Pf p} (f : B.T →+* C.T) (x : WittVector p B.T) :
    Pf.mP f (algebraMap _ B.WittAwayP x) = algebraMap _ C.WittAwayP (WittVector.map f x) := IsLocalization.map_eq _ _

theorem mP_u {B C : Pf p} (f : B ⟶ C) : Pf.mP f.f B.u = C.u := by
  rw [Pf.u, Pf.mP, IsLocalization.map_mk']
  have e1 : WittVector.map f.f (WittVector.teichmuller p (B.s (pb p))) = WittVector.teichmuller p (C.s (pb p)) := by
    rw [WittVector.map_teichmuller, ← RingHom.comp_apply, f.hs]
  have e2 : (⟨WittVector.map f.f (p : WittVector p B.T), by exact ⟨1, by simp⟩⟩ : Submonoid.powers (p : WittVector p C.T)) =
      ⟨p, 1, pow_one _⟩ := Subtype.ext (map_natCast _ _)
  simp only [e1]
  congr 1

theorem mM_apply_iota {B C : Pf p} (f : B.T →+* C.T) (h : ∀ x ∈ B.tI, f x ∈ C.tI) (y : B.M0) :
    Pf.mM f h (ι B y) = ι C ⟨Pf.mP f y, Pf.mP_mem f h y y.2⟩ :=
  compMap_of _ _ _ _ y

theorem evalModP_naturality {B C : Pf p} (f : B ⟶ C) (P : Polynomial (WittVector p B.T)) :
    (AmaxModPowFunctor p 1).map f (B.ev1 P) = C.ev1 (P.map (WittVector.map f.f)) := by
  rw [evalModP_eq, evalModP_eq, Mn_map_mq]
  congr 1
  change Pf.mM f.f f.tI (ι B (B.ev P)) = _
  rw [mM_apply_iota]
  congr 1
  apply Subtype.ext
  change Pf.mP f.f ((B.ev P : B.M0) : B.WittAwayP) = ((C.ev _ : C.M0) : C.WittAwayP)
  rw [ev_val, ev_val, Polynomial.hom_eval₂, Polynomial.eval₂_map, mP_u]
  congr 1
  exact RingHom.ext fun x => mP_alg f.f x
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G

def modA (B : Pf p) : Module (Ainf p) (B.AmaxModPow 1) := Module.compHom _ (algebraMap (Ainf p) (AmaxRing p))
attribute [local instance] modA

theorem smulA (B : Pf p) (a : Ainf p) (z : B.AmaxModPow 1) : a • z = algebraMap (Ainf p) (AmaxRing p) a • z := rfl

variable (p) in
def AmaxModPFunctor : Pf p ⥤ ModuleCat.{0} (Ainf p) where
  obj B := ModuleCat.of (Ainf p) (B.AmaxModPow 1)
  map f := ModuleCat.ofHom
    { toFun := Pf.Mqm f 1
      map_add' := map_add _
      map_smul' := fun a x => (Pf.Mqm f 1).toLinearMap.map_smul (algebraMap (Ainf p) (AmaxRing p) a) x }
  map_id B := by ext x; exact congrArg (fun g => g.hom x) ((AmaxModPowFunctor p 1).map_id B)
  map_comp f g := by ext x; exact congrArg (fun g => g.hom x) ((AmaxModPowFunctor p 1).map_comp f g)

theorem MA_map_eq_Mn_map {B C : Pf p} (f : B ⟶ C) (z : B.AmaxModPow 1) : (AmaxModPFunctor p).map f z = (AmaxModPowFunctor p 1).map f z := rfl

theorem algebraMap_amaxRing_eq (a : Ainf p) : algebraMap (Ainf p) (AmaxRing p) a =
    ι (Pf.O p) (algebraMap (WittVector p (Pf.O p).T) (Pf.O p).M0 a) :=
  IsScalarTower.algebraMap_apply (WittVector p (Pf.O p).T) (Pf.O p).M0 (PadicCompletionRing₂ p (Pf.O p).M0) a

theorem algebraMap_smul_eq_evalModP_mul (B : Pf p) (a : Ainf p) (z : B.AmaxModPow 1) :
    algebraMap (Ainf p) (AmaxRing p) a • z = B.ev1 (C (WittVector.map B.s a)) * z := by
  rw [Algebra.smul_def]
  congr 1
  change B.mq 1 (Pf.mM B.perfectStructureMap.f B.perfectStructureMap.tI (algebraMap (Ainf p) (AmaxRing p) a)) = B.mq 1 (ι B (B.ev _))
  rw [algebraMap_amaxRing_eq, mM_apply_iota, ev_C]
  congr 2
  apply Subtype.ext
  exact mP_alg B.perfectStructureMap.f a

theorem evalModP_C_p (B : Pf p) : B.ev1 (C (p : WittVector p B.T)) = 0 := by
  rw [evalModP_eq, amaxModPow_mk_eq_zero_iff, ev_C, map_natCast, map_natCast, pow_one]

theorem evalModP_C_teichmuller_pFlat (B : Pf p) : B.ev1 (C (WittVector.teichmuller p (B.s (pb p)))) = 0 := by
  have : B.ev (C (WittVector.teichmuller p (B.s (pb p)))) = (p : B.M0) * B.u0 := by
    rw [ev_C]
    apply Subtype.ext
    change algebraMap _ B.WittAwayP _ = (p : B.WittAwayP) * B.u
    rw [pu]
  rw [evalModP_eq, amaxModPow_mk_eq_zero_iff, this, map_mul, map_natCast, pow_one]
  exact dvd_mul_right _ _

theorem toWittVector_smul (B : Pf p) (a : Ainf p) (w : B.W) : wv B (a • w) = WittVector.map B.s a * wv B w := rfl
theorem toWittVector_add (B : Pf p) (w w' : B.W) : wv B (w + w') = wv B w + wv B w' := rfl

def gk (B : Pf p) (k : ℕ) : B.W →ₗ[Ainf p] B.AmaxModPow 1 where
  toFun w := B.ev1 (C (wv B w) * X ^ k)
  map_add' w w' := by rw [toWittVector_add, C_add, add_mul, map_add]
  map_smul' a w := by
    rw [RingHom.id_apply, smulA, algebraMap_smul_eq_evalModP_mul, toWittVector_smul, map_mul C, mul_assoc, map_mul]

theorem kill (B : Pf p) (z : B.AmaxModPow 1) : (p : Ainf p) • z = 0 ∧ tm (pb p) • z = 0 := by
  constructor
  · rw [smulA, algebraMap_smul_eq_evalModP_mul, map_natCast, evalModP_C_p, zero_mul]
  · rw [smulA, algebraMap_smul_eq_evalModP_mul, WittVector.map_teichmuller, evalModP_C_teichmuller_pFlat, zero_mul]

def gq (B : Pf p) (k : ℕ) : (TiltModTFunctor p).obj B →ₗ[Ainf p] B.AmaxModPow 1 :=
  Submodule.liftQ (span {(p : Ainf p), tm (pb p)} • ⊤ : Submodule (Ainf p) B.W) (gk B k)
    (Submodule.smul_le.2 fun r hr m _ => by
      obtain ⟨x, y, rfl⟩ := mem_span_pair.1 hr
      rw [LinearMap.mem_ker, map_smul, add_smul, mul_smul, mul_smul, (kill B _).1, (kill B _).2,
        smul_zero, smul_zero, add_zero])

def mkF (B : Pf p) (w : B.W) : (TiltModTFunctor p).obj B :=
  Submodule.Quotient.mk (p := (span {(p : Ainf p), tm (pb p)} • ⊤ : Submodule (Ainf p) B.W)) w
theorem modTMk_surjective (B : Pf p) : Function.Surjective (mkF B) := Submodule.Quotient.mk_surjective _
theorem monomialMap_modTMk (B : Pf p) (k : ℕ) (w : B.W) : gq B k (mkF B w) = B.ev1 (C (wv B w) * X ^ k) := rfl
theorem Ft_map_mkF {B C : Pf p} (f : B ⟶ C) (w : B.W) : (TiltModTFunctor p).map f (mkF B w) = mkF C (Pf.WittVectorAlgHom f w) := rfl

theorem ψ_nat {B C : Pf p} (f : B ⟶ C) (x : ℕ →₀ (TiltModTFunctor p).obj B) :
    Finsupp.lsum (Ainf p) (gq C) (Finsupp.mapRange ((TiltModTFunctor p).map f) (map_zero _) x) =
      Pf.Mqm f 1 (Finsupp.lsum (Ainf p) (gq B) x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, hx, hy]
  | single k v =>
    obtain ⟨w, rfl⟩ := modTMk_surjective B v
    rw [Finsupp.mapRange_single, Finsupp.lsum_single, Finsupp.lsum_single, Ft_map_mkF, monomialMap_modTMk, monomialMap_modTMk]
    change _ = (AmaxModPowFunctor p 1).map f (B.ev1 _)
    rw [evalModP_naturality, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rfl

def ψ : TiltModTFunctor p ⋙ sf (Ainf p) ℕ ⟶ AmaxModPFunctor p where
  app B := ModuleCat.ofHom (Finsupp.lsum (Ainf p) (gq B))
  naturality B C f := by
    ext x
    exact ψ_nat f x
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
attribute [local instance] modA

theorem coeff_pair {R : Type} [CommRing R] {a b : R} {Q : Polynomial R} (h : Q ∈ span {C a, C b}) (j : ℕ) :
    Q.coeff j ∈ span {a, b} := by
  obtain ⟨c, d, rfl⟩ := mem_span_pair.1 h
  rw [coeff_add, coeff_mul_C, coeff_mul_C]
  exact mem_span_pair.2 ⟨_, _, rfl⟩

theorem sum_coeff {R : Type} [CommRing R] (s : Finset ℕ) (f : ℕ → R) (k : ℕ) (hk : k ∈ s) :
    (∑ j ∈ s, C (f j) * X ^ j).coeff k = f k := by
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq s k (fun j => f j), if_pos hk]

theorem modTMk_eq_zero_of_mem_span (B : Pf p) (w : B.W)
    (h : wv B w ∈ span {(p : WittVector p B.T), WittVector.teichmuller p (B.s (pb p))}) : mkF B w = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ((memI B _ _ w).2 ?_)
  obtain ⟨x, y, e⟩ := mem_span_pair.1 h
  exact ⟨x, y, by rw [map_natCast, WittVector.map_teichmuller]; exact e.symm⟩

theorem ψ_sum (B : Pf p) (s : Finset ℕ) (w : ℕ → B.W) :
    Finsupp.lsum (Ainf p) (gq B) (∑ k ∈ s, Finsupp.single k (mkF B (w k))) =
      B.ev1 (∑ k ∈ s, C (wv B (w k)) * X ^ k) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.lsum_single, monomialMap_modTMk]

theorem ψ_bij (B : Pf p) (hB : B.IsTiltParameterTorsionFree) : Function.Bijective ((ψ (p := p)).app B) := by
  change Function.Bijective (Finsupp.lsum (Ainf p) (gq B) : (ℕ →₀ (TiltModTFunctor p).obj B) → B.AmaxModPow 1)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    choose w hw using fun k => modTMk_surjective B (x k)
    have ex : x = ∑ k ∈ x.support, Finsupp.single k (mkF B (w k)) := by
      conv_lhs => rw [← Finsupp.sum_single x]
      exact Finset.sum_congr rfl fun k _ => by rw [hw]
    have h0 : B.ev1 (∑ k ∈ x.support, C (wv B (w k)) * X ^ k) = 0 := by
      rw [← ψ_sum, ← ex]; exact hx
    rw [← RingHom.mem_ker, ker_evalModP B hB] at h0
    ext k
    by_cases hk : k ∈ x.support
    · have := coeff_pair h0 k
      rw [sum_coeff _ _ _ hk] at this
      rw [Finsupp.zero_apply, ← hw]
      exact modTMk_eq_zero_of_mem_span B _ this
    · exact Finsupp.notMem_support_iff.1 hk
  · intro z
    obtain ⟨Q, rfl⟩ := evalModP_surjective B z
    refine ⟨∑ k ∈ Q.support, Finsupp.single k (mkF B (bw B (Q.coeff k))), ?_⟩
    rw [ψ_sum]
    conv_rhs => rw [Q.as_sum_support_C_mul_X_pow]

theorem amaxModP_goodOnDirectSums (hG : GoodOnDirectSums (TiltModTFunctor p)) : GoodOnDirectSums (AmaxModPowFunctor p 1) := by
  have h1 : GoodOnDirectSums (AmaxModPFunctor p) := ((good_sum.ai _ _ ψ fun B hB => almostIso_of_bijective _ (ψ_bij B hB)).1
    (good_sum.sum _ ℕ hG))
  refine (good_sum.ring (AmaxModPowFunctor p 1) (AmaxModPFunctor p) (fun B => AddEquiv.refl (B.AmaxModPow 1)) (fun u x => rfl) ?_).2 h1
  intro B a x
  change algebraMap (Ainf p) (AmaxRing p) a • x = algebraMap (Ainf p) (AmaxRing p) (algebraMap (Ainf p) (Ainf p) a) • x
  rw [Algebra.algebraMap_self, RingHom.id_apply]

theorem amaxModPow_goodOnDirectSums (hG : GoodOnDirectSums (TiltModTFunctor p)) : ∀ n, GoodOnDirectSums (AmaxModPowFunctor p n)
  | 0 => goodOnDirectSums_of_subsingleton _ mn0
  | n + 1 => good_sum.ext _ _ _ (pM n) (AmaxModPowFunctor.r (Nat.le_add_right n 1)) (pM_Mn_shortExact n) (amaxModP_goodOnDirectSums hG) (amaxModPow_goodOnDirectSums hG n)
end G

theorem good_coef : FunctorDescentStability.Coef p := fun hG =>
  ⟨good_sum.good _ hG, G.untiltModPow_goodOnDirectSums hG, fun n => good_sum.good _ (G.untiltModPow_goodOnDirectSums hG n), G.amaxModPow_goodOnDirectSums hG,
    fun n => good_sum.good _ (G.amaxModPow_goodOnDirectSums hG n)⟩
end
end PerfectRingCohomology
end
