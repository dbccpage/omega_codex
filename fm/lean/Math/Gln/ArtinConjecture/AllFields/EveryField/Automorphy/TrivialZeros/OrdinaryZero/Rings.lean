import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero.Branch
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Normalisations
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped TensorProduct
open Algebra.TensorProduct (productMap)
variable {p : ℕ} [Fact p.Prime] {O H : Type} [CommRing O] [CommRing H] [Algebra O H] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

variable (O) in
theorem pid [IsScal p O] (Λ : Type) [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [i : IsIntegrallyClosed Λ] [Algebra O Λ] [Module.Finite O Λ] : IsPrincipalIdealRing Λ := by
  have := Ring.DimensionLEOne.of_isIntegral O Λ
  have : IsDedekindRing Λ := { i with }
  infer_instance

theorem exists_order [IsPrincipalIdealRing E.Λ] (h : Tay E H R) : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra E.Λ B) (out : B →ₐ[E.Λ] R) (e : B →+* E.Λ) (k : H →+* B),
    Module.Finite E.Λ B ∧ Module.Free E.Λ B ∧ IsLocalHom e ∧ Function.Injective out ∧ (∀ a, IsNilpotent (a - algebraMap _ B (e a))) ∧
    (∀ a, e (algebraMap _ B a) = a) ∧ (∀ a, out (k a) = h.f a) ∧ ∀ a, e (k a) = h.pt a := by
  obtain ⟨B, fin, cnl, -, m, -, un, ex⟩ := h.bdd.ring h.bdd
  choose e he using ex
  have inj := FaithfulSMul.algebraMap_injective E.Λ E.κ
  have : Module.IsTorsionFree E.Λ R := .trans_faithfulSMul E.Λ E.κ R
  have := IsArtinianRing.of_finite E.κ R
  refine ⟨B, _, cnl, _, B.val, .mk' ⟨⟨e, inj (by simp [← he])⟩, fun _ _ => inj (by simp [← he])⟩ fun _ _ => inj (by simp [← he]), h.f.toRingHom.codRestrict B m,
    fin, inferInstance, ⟨fun a => (un _ _ (he a)).2⟩, Subtype.val_injective, fun a => ?_, fun a => inj ((he _).symm.trans (Lat.r_const a)), fun _ => rfl,
    fun a => inj ((he _).symm.trans (h.res a))⟩
  rw [← IsNilpotent.map_iff (f := B.val) Subtype.val_injective, Ring.KrullDimLE.isNilpotent_iff_mem_nonunits]
  simp [Lat.unit_iff_r, Lat.r_const, he]
  exact sub_self _

theorem exists_family [IsCNL H] [Module.Finite O E.Λ] {h : H →ₐ[O] R} {B : Type} [CommRing B] [IsLocalRing B] [Algebra E.Λ B] {out : B →ₐ[E.Λ] R} (inj : Function.Injective out)
    {k : H →+* B} (l : IsLocalHom k) (e : ∀ a, out (k a) = h a) {𝔯 : Ideal (H ⊗[O] E.Λ)} (q : 𝔯.IsPrime) (le : 𝔯 ≤ RingHom.ker (productMap h (IsScalarTower.toAlgHom O E.Λ R))) :
    ∃ (F : Type) (_ : CommRing F) (_ : IsCNL F) (_ : IsDomain F) (_ : Algebra O F) (g : H →ₐ[O] F) (i : E.Λ →ₐ[O] F) (j : F →+* B), IsLocalHom g ∧ IsLocalHom j ∧
      (∀ a, j (g a) = k a) ∧ (∀ a, j (i a) = algebraMap _ _ a) ∧ ∀ a, algebraMap H _ a ∈ 𝔯 → g a = 0 := by
  let _ := (k.comp (algebraMap O H)).toAlgebra
  let t : H ⊗[O] E.Λ →ₐ[O] B := productMap ⟨k, fun _ => rfl⟩ ⟨algebraMap _ _, fun c => inj ((out.commutes _).trans ((e _).trans (h.commutes c)).symm)⟩
  have ht y : out (t y) = productMap h (IsScalarTower.toAlgHom O E.Λ R) y := by
    induction y with
    | zero => simp
    | tmul a b => simp [t, e]
    | add _ _ a b => simp only [map_add, a, b]
  have fin : (algebraMap H (_ ⧸ 𝔯)).Finite := RingHom.finite_algebraMap.2 inferInstance
  have cnl := isCNL_of_finite_of_isDomain _ fin
  have loc : IsLocalHom (algebraMap H (_ ⧸ 𝔯)) :=
    ((local_hom_TFAE (algebraMap H (_ ⧸ 𝔯))).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ fin.to_isIntegral _))
  let j := Ideal.Quotient.lift 𝔯 t.toRingHom fun y m => inj (((ht y).trans (le m)).trans (map_zero out).symm)
  have hj : j.comp (algebraMap H _) = k := RingHom.ext fun a => show t (a ⊗ₜ 1) = _ by simp [t]
  exact ⟨_ ⧸ 𝔯, _, cnl, inferInstance, inferInstance, IsScalarTower.toAlgHom O H _, (Ideal.Quotient.mkₐ O 𝔯).comp Algebra.TensorProduct.includeRight, j, ⟨loc.1⟩,
    TrivialZeroProductFormula.local_of_comp _ fin.to_isIntegral j (hj ▸ l), RingHom.congr_fun hj, fun a => show t (1 ⊗ₜ a) = _ by simp [t], fun a => Ideal.Quotient.eq_zero_iff_mem.2⟩

structure Fam (h : Tay E H R) (Z : Set H) where
  (B F : Type)
  [b₁ : CommRing B] [b₂ : IsCNL B] [b₃ : Algebra E.Λ B] [b₄ : Module.Finite E.Λ B] [b₅ : Module.Free E.Λ B] [f₁ : CommRing F] [f₂ : IsCNL F] [f₃ : IsDomain F] [f₄ : Algebra O F]
  out : B →ₐ[E.Λ] R
  e : B →+* E.Λ
  g : H →ₐ[O] F
  i : E.Λ →ₐ[O] F
  j : F →+* B
  loc : IsLocalHom e ∧ IsLocalHom g ∧ IsLocalHom j
  inj : Function.Injective out
  nil : ∀ a, IsNilpotent (a - algebraMap _ B (e a))
  ji : ∀ a, j (i a) = algebraMap _ _ a
  ei : ∀ a, e (j (i a)) = a
  og : ∀ a, out (j (g a)) = h.f a
  eg : ∀ a, e (j (g a)) = h.pt a
  zero : ∀ a ∈ Z, g a = 0

theorem nonempty_fam [IsPrincipalIdealRing E.Λ] (_ : IsCNL H) [Module.Finite O E.Λ] {h : Tay E H R} {T : Type} {d : T → H} {Z : T → Prop}
    (ex : ∃ 𝔯 : Ideal (H ⊗[O] E.Λ), 𝔯.IsPrime ∧ 𝔯 ≤ RingHom.ker (productMap h.f (IsScalarTower.toAlgHom O E.Λ R)) ∧ ∀ a, Z a → algebraMap H _ (d a) ∈ 𝔯) :
    IsLocalHom h.pt.toRingHom → Nonempty (Fam h (d '' {a | Z a})) := fun l => by
  obtain ⟨𝔯, q, le, z⟩ := ex
  obtain ⟨B, _, _, _, out, e, k, _, _, le', inj, nil, ei, ok, ek⟩ := exists_order h
  obtain ⟨F, _, _, _, _, g, i, j, lg, lj, jg, ji, z'⟩ := exists_family inj (k := k) ⟨fun a u => l.1 a (by simpa only [ek] using! u.map e)⟩ ok q le
  exact ⟨B, F, out, e, g, i, j, ⟨le', lg, lj⟩, inj, nil, ji, by simp [ji, ei], by simp [jg, ok], by simp [jg, ek], Set.forall_mem_image.2 fun a m => z' _ (z a m)⟩

open RankInduction₂
variable [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {n : ℕ} {𝔜 : Chain O A}

include p in
variable (E) in
theorem faithful : FaithfulSMul O E.Λ := (faithfulSMul_iff_algebraMap_injective ..).2 <| (RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun h => by
  have := (algebraMap E.Λ E.κ).charZero
  exact (Fact.out : p.Prime).ne_zero (by simpa using (eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal h)).ge (IsScal.p_mem (p := p)))

theorem mem_hecke {t} : plainDataHom O D n t ∈ (sheet 𝔜 S n).comap (plainToLadder O D n) ↔ t ∈ hecke (sheet 𝔜 S n) :=
  (congrArg (· t ∈ sheet 𝔜 S n) (JetLifting.plainToLadder_data (O := O) (D := D) (n := n))).to_iff

variable (q : (sheet 𝔜 S n).IsPrime) {x : Tay E (PlainUniversalRingEmpty O D n) R} {h : Tay E (NormalisedHeckeRing 𝔜 S n) R}
include q

theorem frac (θ : NormalisedHeckeRing 𝔜 S n) : ∃ s t : 𝕋 O D.K n, (plainDataHom O D n).toRingHom t ∉ (sheet 𝔜 S n).comap (plainToLadder O D n) ∧ t • θ = algebraMap _ _ s :=
  let ⟨s, t, n, e⟩ := JetLifting.norm_frac θ; ⟨s, t, mt mem_hecke.1 n, e⟩

theorem above_unique (ab : Above h.f x.f) {k : NormalisedHeckeRing 𝔜 S n →ₐ[O] E.Λ} (ab' : Above k x.pt) : k = h.pt := pt_eq x _ (q.comap _) (frac q) h ab.2 ab'.1 ab'.2

theorem above_fam [IsPrincipalIdealRing E.Λ] [Module.Finite O E.Λ] (c : IsCNL (NormalisedHeckeRing 𝔜 S n)) (ab : Above h.f x.f) (loc : IsLocalHom (h.pt.comp (Algebra.algHom O (𝕋 O D.K n) _)))
    (r : RegAt ((sheet 𝔜 S n).comap (plainToLadder O D n)) x.prime) {I} (r' : RegAt I x.prime) (le : (sheet 𝔜 S n).comap (plainToLadder O D n) ≤ I) (l : I ≤ x.ker) :
    Nonempty (Fam h (Algebra.algHom O (𝕋 O D.K n) _ '' {a | plainDataHom O D n a ∈ I})) := by
  have := faithful E
  have ex := exists_branch x _ (q.comap _) (frac q) h ab.2 (fun _ _ _ _ _ k => JetLifting.exists_norm fun a => (k a).trans mem_hecke) r r' le l
  exact nonempty_fam c ex (TrivialZeroProductFormula.local_of_comp (algebraMap (𝕋 O D.K n) (NormalisedHeckeRing 𝔜 S n)) (fun a => integralClosure.isIntegral a) _ ⟨loc.1⟩)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
