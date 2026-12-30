import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.Statement
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.UnramifiedPointSurjective
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Polynomial

namespace ArtinGaloisProofs.F8A_deg

theorem degree_core {S A' A L : Type} [CommRing S] [CommRing A'] [CommRing A] [IsDomain A']
    [Algebra S A'] [Algebra S A] [Module.Finite S A] [FaithfulSMul S A] [Field L] [IsAlgClosed L]
    (f : A' →ₐ[S] A) (x : S →+* L)
    (het : ∀ (Q : Ideal A) [Q.IsPrime], Q.comap (algebraMap S A) = RingHom.ker x → Algebra.IsEtaleAt S Q)
    (hsep : ∀ y y' : A →+* L, y.comp (algebraMap S A) = x → y'.comp (algebraMap S A) = x →
      y.comp f.toRingHom = y'.comp f.toRingHom → y = y')
    (a : A) : ∃ u v : A', f v ≠ 0 ∧ f v * a = f u := by
  letI : Algebra A' A := f.toRingHom.toAlgebra
  haveI : IsScalarTower S A' A := IsScalarTower.of_algebraMap_eq fun s => (f.commutes s).symm
  haveI : Module.Finite A' A := Module.Finite.of_restrictScalars_finite S A' A
  obtain ⟨y, hy⟩ := exists_point (FaithfulSMul.algebraMap_injective S A) x
  obtain ⟨s, hs, hsA⟩ := exists_surj (B := S) (C := A') y (fun y' h' => by
      refine hsep y' y ?_ hy h'
      rw [← hy]
      refine RingHom.ext fun b => ?_
      simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply S A' A]
      exact RingHom.congr_fun h' _)
    (fun Q hQ hQy => het Q (by rw [hQy, RingHom.comap_ker, hy]))
  obtain ⟨c, hc⟩ := hsA a
  exact ⟨c, s, fun h => hs (by rw [show algebraMap A' A s = 0 from h, map_zero]), hc.symm⟩

theorem natDegree_minpoly_le {B Z : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [CommRing Z] [IsDomain Z] [Algebra B Z] [Module.Finite B Z] [FaithfulSMul B Z] (t : Z) :
    (minpoly B t).natDegree ≤ Module.finrank B Z := by
  have hI : IsIntegral B t := IsIntegral.of_finite B t
  have hm : (minpoly B t).Monic := minpoly.monic hI
  let h : AdjoinRoot (minpoly B t) →ₐ[B] Algebra.adjoin B ({t} : Set Z) := AdjoinRoot.Minpoly.toAdjoin B t
  let g : AdjoinRoot (minpoly B t) →ₗ[B] Z := ((Algebra.adjoin B ({t} : Set Z)).val.comp h).toLinearMap
  have := g.finrank_le_finrank_of_injective
    (Subtype.val_injective.comp (minpoly.ToAdjoin.injective hI))
  rwa [(AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim] at this

theorem roots_core {B Z L : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [CommRing Z] [IsDomain Z] [Algebra B Z] [Module.Finite B Z] [FaithfulSMul B Z]
    [Field L] [IsAlgClosed L] (t : Z) (x : B →+* L) :
    let P : Polynomial B := minpoly B t ^ (Module.finrank B Z / (minpoly B t).natDegree)
    (∀ r, (P.map x).IsRoot r ↔ ∃ y : Z →+* L, y.comp (algebraMap B Z) = x ∧ y t = r) ∧
    ∀ y : Z →+* L, y.comp (algebraMap B Z) = x →
      (∀ y' : Z →+* L, y'.comp (algebraMap B Z) = x → y' t = y t → y' = y) →
      (∀ (Q : Ideal Z) [Q.IsPrime], Q = RingHom.ker y → Algebra.IsEtaleAt B Q) →
      (P.map x).rootMultiplicity (y t) = 1 := by
  intro P
  have hI : IsIntegral B t := IsIntegral.of_finite B t
  have hm : (minpoly B t).Monic := minpoly.monic hI
  have hd : 0 < (minpoly B t).natDegree := minpoly.natDegree_pos hI
  have he : 0 < Module.finrank B Z / (minpoly B t).natDegree :=
    Nat.div_pos (natDegree_minpoly_le t) hd
  let C := AdjoinRoot (minpoly B t)
  let j : C →ₐ[B] Z := (Algebra.adjoin B ({t} : Set Z)).val.comp (AdjoinRoot.Minpoly.toAdjoin B t)
  have hj : Function.Injective j := Subtype.val_injective.comp (minpoly.ToAdjoin.injective hI)
  have hjr : j (AdjoinRoot.root _) = t := by simp [j, C, AdjoinRoot.Minpoly.toAdjoin]
  letI : Algebra C Z := j.toRingHom.toAlgebra
  haveI : IsScalarTower B C Z := IsScalarTower.of_algebraMap_eq fun b => (j.commutes b).symm
  haveI : Module.Finite C Z := Module.Finite.of_restrictScalars_finite B C Z
  have hroot : ∀ r, (P.map x).IsRoot r ↔ ((minpoly B t).map x).IsRoot r := fun r => by
    simp [P, Polynomial.IsRoot.def, Polynomial.map_pow, pow_eq_zero_iff he.ne']
  have hval : ∀ y : Z →+* L, y.comp (algebraMap B Z) = x → ((minpoly B t).map x).IsRoot (y t) := by
    intro y hy
    have := congrArg y (minpoly.aeval B t)
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hy, ← Polynomial.eval_map] at this
  refine ⟨fun r => ⟨fun hr => ?_, ?_⟩, fun y hy huniq het => ?_⟩
  · rw [hroot, Polynomial.IsRoot.def, Polynomial.eval_map] at hr
    obtain ⟨y, hy⟩ := exists_point (show Function.Injective (algebraMap C Z) from hj)
      (AdjoinRoot.lift x r hr)
    refine ⟨y, RingHom.ext fun b => ?_, ?_⟩
    · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply B C Z, ← RingHom.comp_apply y, hy]
      exact AdjoinRoot.lift_of hr
    · rw [← hjr]
      exact (RingHom.congr_fun hy _).trans (AdjoinRoot.lift_root hr)
  · rintro ⟨y, hy, rfl⟩
    exact (hroot _).2 (hval y hy)
  obtain ⟨s, hs, hsZ⟩ := exists_surj (B := B) (C := C) y (fun y' h' => by
      refine huniq y' ?_ ?_
      · rw [← hy]
        refine RingHom.ext fun b => ?_
        simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply B C Z]
        exact RingHom.congr_fun h' _
      · rw [← hjr]; exact RingHom.congr_fun h' _) het
  choose c hc using hsZ
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero, map_zero])
  have hc' : ∀ z, j (c z) = j s * z := hc
  have hle : Module.finrank B Z ≤ (minpoly B t).natDegree := by
    let F : Z →ₗ[B] C :=
      { toFun := c
        map_add' := fun a b => hj (by simp only [map_add, hc', mul_add])
        map_smul' := fun b a => hj (by simp only [RingHom.id_apply, map_smul, hc', mul_smul_comm]) }
    haveI : Module.Finite B C := (AdjoinRoot.powerBasis' hm).finite
    have := F.finrank_le_finrank_of_injective (fun a b hab => by
      have := congrArg j (show c a = c b from hab)
      rw [hc', hc'] at this
      exact mul_left_cancel₀ (fun h => hs0 (hj (h.trans (map_zero j).symm))) this)
    rwa [(AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim] at this
  have he1 : Module.finrank B Z / (minpoly B t).natDegree = 1 := by
    rw [le_antisymm hle (natDegree_minpoly_le t), Nat.div_self hd]
  simp only [P, he1, pow_one]
  have hne : (minpoly B t).map x ≠ 0 := (hm.map x).ne_zero
  refine le_antisymm (not_lt.1 fun h1 => ?_) ((Polynomial.rootMultiplicity_pos hne).2 (hval y hy))
  obtain ⟨hr, hr'⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hne).1 h1
  let T := TrivSqZeroExt L L
  let e : T := TrivSqZeroExt.inr 1
  have hev : (minpoly B t).eval₂ ((algebraMap L T).comp x) (algebraMap L T (y t) + e) = 0 := by
    rw [← Polynomial.eval_map, ← Polynomial.map_map,
      Polynomial.eval_add_of_sq_eq_zero _ _ _ (by simp [e, pow_two, T]),
      Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, Polynomial.derivative_map,
      Polynomial.eval_map, Polynomial.eval₂_at_apply, hr']
    simp
  let h : C →+* T := AdjoinRoot.lift _ _ hev
  let fs : T →+* L := (TrivSqZeroExt.fstHom L L L).toRingHom
  have hfh : fs.comp h = y.comp (algebraMap C Z) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun b => ?_) ?_
    · show fs (h (AdjoinRoot.of _ b)) = y (algebraMap C Z (algebraMap B C b))
      rw [← IsScalarTower.algebraMap_apply B C Z, ← RingHom.comp_apply y, hy]
      show fs (AdjoinRoot.lift _ _ hev _) = _
      rw [AdjoinRoot.lift_of]
      simp [fs, T, TrivSqZeroExt.algebraMap_eq_inl]
    · show fs (h (AdjoinRoot.root _)) = y (j (AdjoinRoot.root _))
      rw [hjr]
      show fs (AdjoinRoot.lift _ _ hev _) = _
      rw [AdjoinRoot.lift_root]
      simp [fs, T, e, TrivSqZeroExt.algebraMap_eq_inl]
  have hu : IsUnit (h s) := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 <| Ne.isUnit <| by
    rw [show (h s).fst = y (algebraMap C Z s) from RingHom.congr_fun hfh s]; exact hs
  have hkey : ∀ w : C, ∀ z : Z, j w = z → h (c z) = h s * h w := fun w z hw => by
    rw [← map_mul]; exact congrArg h (hj (by rw [map_mul, hc', hw]))
  let g : Z →+* T :=
    { toFun := fun z => (↑hu.unit⁻¹ : T) * h (c z)
      map_one' := by rw [hkey 1 1 (map_one j), map_one, mul_one]; exact hu.val_inv_mul
      map_mul' := fun a b => by
        have h2 : h s * h (c (a * b)) = h (c a) * h (c b) := by
          rw [← map_mul, ← map_mul]
          exact congrArg h (hj (by simp only [map_mul, hc']; ring))
        have h3 := hu.val_inv_mul
        linear_combination ((↑hu.unit⁻¹ : T) * ↑hu.unit⁻¹) * h2 -
          ((↑hu.unit⁻¹ : T) * h (c (a * b))) * h3
      map_zero' := by rw [hkey 0 0 (map_zero j), map_zero, mul_zero, mul_zero]
      map_add' := fun a b => by
        rw [← mul_add, ← map_add]
        exact congrArg (fun w => (↑hu.unit⁻¹ : T) * h w) (hj (by simp only [map_add, hc', mul_add])) }
  have hgC : ∀ w, g (algebraMap C Z w) = h w := fun w => by
    show (↑hu.unit⁻¹ : T) * h (c (j w)) = h w
    rw [hkey w _ rfl, ← mul_assoc, hu.val_inv_mul, one_mul]
  have hI2 : RingHom.ker fs ^ 2 = ⊥ := by
    rw [pow_two, ← le_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    refine TrivSqZeroExt.ext ?_ ?_
    · show a.fst * b.fst = 0
      rw [ha', zero_mul]
    · show a.fst • b.snd + MulOpposite.op b.fst • a.snd = 0
      simp [ha', hb']
  have hg := lift_unique y het g (RingHom.ker fs) hI2 (fun b => by
      rw [← RingHom.comp_apply y, hy, IsScalarTower.algebraMap_apply B C Z, hgC]
      exact AdjoinRoot.lift_of hev)
    (fun z => by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      have h1 : fs (h (c z)) = y (algebraMap C Z s) * y z :=
        ((RingHom.congr_fun hfh (c z)).trans (congrArg y (hc z))).trans (map_mul y _ _)
      have h2 : fs (↑hu.unit⁻¹ : T) * y (algebraMap C Z s) = 1 := by
        rw [show y (algebraMap C Z s) = fs (h s) from (RingHom.congr_fun hfh s).symm, ← map_mul,
          hu.val_inv_mul, map_one]
      show fs (↑hu.unit⁻¹ * h (c z)) = fs (algebraMap L T (y z))
      rw [map_mul, h1, ← mul_assoc, h2, one_mul]
      simp [fs, T, TrivSqZeroExt.algebraMap_eq_inl]) t
  have h1 : g t = algebraMap L T (y t) + e := by
    rw [← hjr]; exact (hgC _).trans ((AdjoinRoot.lift_root hev).trans (by rw [hjr]))
  rw [h1] at hg
  have := congrArg TrivSqZeroExt.snd hg
  simp [T, e, TrivSqZeroExt.algebraMap_eq_inl] at this

end ArtinGaloisProofs.F8A_deg

theorem ArtinGalois.FA.f_degree_holds : ArtinGalois.FA.F_degree := by
  intro S A' A L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f x hf het hsep a
  exact ArtinGaloisProofs.F8A_deg.degree_core f x het hsep a

theorem ArtinGalois.FA.finite_extension_roots_holds : ArtinGalois.FA.CharpolyRootsAtPoint := by
  intro B Z L _ _ _ _ _ _ _ _ _ _ _ t x
  exact ArtinGaloisProofs.F8A_deg.roots_core t x
