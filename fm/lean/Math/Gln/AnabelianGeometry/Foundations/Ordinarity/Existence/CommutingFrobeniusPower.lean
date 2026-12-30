import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CharacterStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FunctionsFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.TorsionFinitenessStatement

universe u

namespace PadicSections
namespace O
open PadicSections.B

def PicZeroCharQTorsionFinite : Prop :=
  ∀ (q : ℕ) (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → {x : PicardZero k F | q • x = 0}.Finite

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_push_comp_of_map_eq (s t w : ConstantPreservingAut₃ k F) (h : ∀ f, s.σ f = t.σ (w.σ f))
    (V : HPlace k F) : HPlace.push s V = HPlace.push t (HPlace.push w V) := by
  apply Subtype.ext
  ext x
  show s.σ.symm x ∈ V.1 ↔ w.σ.symm (t.σ.symm x) ∈ V.1
  have : s.σ.symm x = w.σ.symm (t.σ.symm x) := by
    rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [this]

theorem place_push_eq_self_of_map_eq_self (s : ConstantPreservingAut₃ k F) (h : ∀ f, s.σ f = f) (V : HPlace k F) :
    HPlace.push s V = V := by
  apply Subtype.ext
  ext x
  show s.σ.symm x ∈ V.1 ↔ x ∈ V.1
  have : s.σ.symm x = x := by rw [RingEquiv.symm_apply_eq, h]
  rw [this]

theorem pic0_push_comp_of_map_eq (s t w : ConstantPreservingAut₃ k F) (h : ∀ f, s.σ f = t.σ (w.σ f)) (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds s x =
      PicardZero.push placeDegreeAutInvariant_holds t (PicardZero.push placeDegreeAutInvariant_holds w x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    show (QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds s D) : PicardZero k F) =
      QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds t (DegreeZeroDivisors.push placeDegreeAutInvariant_holds w D))
    congr 1
    apply Subtype.ext
    show HDiv.push s D.1 = HDiv.push t (HDiv.push w D.1)
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun V _ => place_push_comp_of_map_eq s t w h V

theorem pic0_push_eq_self_of_map_eq_self (s : ConstantPreservingAut₃ k F) (h : ∀ f, s.σ f = f) (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds s x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    show (QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds s D) : PicardZero k F) = QuotientAddGroup.mk D
    congr 1
    apply Subtype.ext
    show HDiv.push s D.1 = D.1
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
    rw [Finsupp.mapDomain_congr (g := id) fun V _ => place_push_eq_self_of_map_eq_self s h V, Finsupp.mapDomain_id]

theorem frobeniusModel_pow_pic0_eq_iterate {q : ℕ} (m : FrobeniusModel q k F) (n : ℕ) (hn : 0 < n) (x : PicardZero k F) :
    (m.pow n hn).piP x = (m.piP)^[n] x := by
  have key : ∀ n, PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow m.pi n) x = (m.piP)^[n] x := by
    intro n
    induction n with
    | zero => exact pic0_push_eq_self_of_map_eq_self _ (fun f => rfl) x
    | succ n ih =>
      rw [pic0_push_comp_of_map_eq _ m.pi (ConstantPreservingAutPowers.pow m.pi n) (fun f => rfl), ih,
        Function.iterate_succ_apply']
      rfl
  exact key n

theorem piP_inj {q : ℕ} (m : FrobeniusModel q k F) : Function.Injective m.piP := by
  have h : ∀ x, PicardZero.push placeDegreeAutInvariant_holds m.pi.inv (m.piP x) = x := fun x => by
    exact (pic0_push_comp_of_map_eq ConstantPreservingAutPowers.one m.pi.inv m.pi
      (fun f => (m.pi.σ.symm_apply_apply f).symm) x).symm.trans (pic0_push_eq_self_of_map_eq_self _ (fun f => rfl) x)
  exact Function.LeftInverse.injective h

end

theorem tors_mul {A : Type*} [AddCommGroup A] (a b : ℕ)
    (ha : {x : A | a • x = 0}.Finite) (hb : {x : A | b • x = 0}.Finite) :
    {x : A | (a * b) • x = 0}.Finite := by
  have h1 : {x : A | (a * b) • x = 0} ⊆ (fun x => b • x) ⁻¹' {x : A | a • x = 0} := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_ofPred_eq, smul_smul]
    exact hx
  refine Set.Finite.subset (Set.Finite.preimage' ha fun y _ => ?_) h1
  by_cases hy : ∃ x0, b • x0 = y
  · obtain ⟨x0, rfl⟩ := hy
    refine (hb.image fun t => x0 + t).subset fun x hx => ⟨x - x0, ?_, by show x0 + (x - x0) = x; abel⟩
    have hx' : b • x = b • x0 := hx
    show b • (x - x0) = 0
    rw [smul_sub, hx', sub_self]
  · exact Set.Finite.subset Set.finite_empty fun x hx => hy ⟨x, hx⟩

theorem frobeniusPowCommutesFixesTorsion_of_finite (q : ℕ) (hTF : PicZeroPrimeToCharTorsionFinite.{u}) (hQ : PicZeroCharQTorsionFinite.{u}) :
    FrobeniusPowCommutesFixesTorsion.{u} q := by
  classical
  intro k F _ _ _ _ _ hq hk hF g hg m0 r β κ hβ
  have hfin : {x : PicardZero k F | (2 * q) • x = 0}.Finite := by
    apply tors_mul 2 q _ (hQ q k F hq hF)
    by_cases h2 : q = 2
    · subst h2; exact hQ 2 k F hq hF
    · apply hTF k F hF 2 (by norm_num)
      intro h0
      have hd : q ∣ 2 := (CharP.cast_eq_zero_iff k q 2).1 h0
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd)
  let S : Set (PicardZero k F) := {x | (2 * q) • x = 0}
  have : Finite S := hfin.to_subtype
  let f : S → S := fun x => ⟨m0.piP x.1, by
    show (2 * q) • m0.piP x.1 = 0
    rw [← map_nsmul]
    have hx : (2 * q) • x.1 = 0 := x.2
    rw [hx, map_zero]⟩
  have hfinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (piP_inj m0 (congrArg Subtype.val hxy))
  let e : Equiv.Perm S := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  obtain ⟨n2, hn2, he⟩ := (isOfFinOrder_of_finite e).exists_pow_eq_one
  have hit : ∀ (n : ℕ) (y : S), ((⇑e)^[n] y).1 = (m0.piP)^[n] y.1 := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have hiterFixTorsion : ∀ x : PicardZero k F, (2 * q) • x = 0 → (m0.piP)^[n2] x = x := by
    intro x hx
    have h1 := congrArg (fun p : Equiv.Perm S => (p ⟨x, hx⟩).1) he
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.coe_one, id] at h1
    exact (hit n2 ⟨x, hx⟩).symm.trans h1
  obtain ⟨S0, hS0⟩ := hF.1
  let T : Finset F := S0 ∪ Finset.univ.biUnion (fun i => S0.image (β i).σ)
  choose nf hnf0 hnf using fun x => exists_frobenius_pow_fixing_function q k F hq hk hF m0 x
  have hNpos : 0 < n2 * ∏ x ∈ T, nf x := Nat.mul_pos hn2 (Finset.prod_pos fun x _ => hnf0 x)
  have hTfix : ∀ x ∈ T, (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ x = x := by
    intro x hx
    obtain ⟨c, hc⟩ : nf x ∣ n2 * ∏ x ∈ T, nf x :=
      Dvd.dvd.mul_left (Finset.dvd_prod_of_mem nf hx) n2
    rw [hc]; exact autPow_mul_apply_eq_self m0.pi (nf x) x (hnf x) c
  refine ⟨n2 * ∏ x ∈ T, nf x, hNpos, fun i x => ?_, fun x hx => ?_⟩
  · let φ : F →+* F := (β i).σ.toRingHom.comp (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ.toRingHom
    let ψ : F →+* F := (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ.toRingHom.comp (β i).σ.toRingHom
    have hk' : ∀ c : k, algebraMap k F c ∈ RingHom.eqLocusField φ ψ := by
      intro c
      show (β i).σ ((ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ (algebraMap k F c)) =
        (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ ((β i).σ (algebraMap k F c))
      rw [m0.pow_const, hβ, hβ, m0.pow_const, ← pow_mul, ← pow_mul, mul_comm (q ^ κ i)]
    let E := (RingHom.eqLocusField φ ψ).toIntermediateField hk'
    have hSE : (↑S0 : Set F) ⊆ E := by
      intro y hy
      show (β i).σ ((ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ y) =
        (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ ((β i).σ y)
      rw [hTfix y (Finset.mem_union_left _ hy), hTfix _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩))]
    have hle := IntermediateField.adjoin_le_iff.2 hSE
    rw [hS0] at hle
    exact hle IntermediateField.mem_top
  · rw [frobeniusModel_pow_pic0_eq_iterate, Function.iterate_mul]
    exact Function.iterate_fixed (hiterFixTorsion x hx) _

end O
end PadicSections
