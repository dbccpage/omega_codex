import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ScalarConstants
namespace ArtinSoluble.L.PatchedFamilies

section
variable (R : Type) {Λ : Type} [CommRing R] [CommRing Λ] [IsDomain Λ] [Algebra R Λ]

def IsSmall {T : Type} (s : T → Λ) : Prop := ∃ d ≠ 0, ∀ A : Subalgebra R Λ, (∀ t, s t ∈ A) → ∀ a, d * a ∈ A

theorem exists_sub [IsNoetherianRing R] [IsIntegrallyClosed Λ] (fin : Module.Finite R Λ) {T : Type} [CommRing T] (s : T →+* Λ) :
    ∃ (N : Type) (_ : CommRing N) (_ : IsDomain N) (_ : IsIntegrallyClosed N) (_ : Algebra R N) (i : N →+* Λ) (s' : T →+* N),
      Function.Injective i ∧ (∀ r, i (algebraMap R N r) = algebraMap R Λ r) ∧ (∀ t, i (s' t) = s t) ∧ Module.Finite R N ∧ IsSmall R s' := by
  let A := Algebra.adjoin R (.range s)
  obtain ⟨N, hN⟩ : ∃ N : Subalgebra R Λ, ∀ a, a ∈ N ↔ ∃ d ∈ A, d ≠ 0 ∧ d * a ∈ A := ⟨
    { carrier := {a | ∃ d ∈ A, d ≠ 0 ∧ d * a ∈ A}
      mul_mem' := fun ⟨d, a, b, c⟩ ⟨e, x, y, z⟩ => ⟨_, mul_mem a x, mul_ne_zero b y, by convert mul_mem c z using 1; ring⟩
      add_mem' := fun ⟨d, a, b, c⟩ ⟨e, x, y, z⟩ => ⟨_, mul_mem a x, mul_ne_zero b y, by convert add_mem (mul_mem x c) (mul_mem a z) using 1; ring⟩
      algebraMap_mem' := fun r => ⟨1, by simp⟩ }, fun _ => .rfl⟩
  have le : A ≤ N := fun a h => (hN a).2 ⟨1, by simpa⟩
  have fin : Module.Finite R N := .of_injective N.val.toLinearMap Subtype.val_injective
  choose d dA d0 hd using fun a : N => (hN a).1 a.2
  refine ⟨N, inferInstance, inferInstance, (isIntegrallyClosed_iff (FractionRing N)).2 fun {x} hx => ?_, inferInstance, N.val,
    s.codRestrict N fun t => le (Algebra.subset_adjoin ⟨t, rfl⟩), Subtype.val_injective, fun _ => rfl, fun _ => rfl, fin, ?_⟩
  · have inj := IsFractionRing.injective Λ (FractionRing Λ)
    obtain ⟨f, hf⟩ : ∃ f : FractionRing N →+* FractionRing Λ, ∀ a : N, f (algebraMap _ _ a) = algebraMap Λ _ a.1 :=
      ⟨_, IsFractionRing.lift_algebraMap (g := (algebraMap Λ (FractionRing Λ)).comp N.val.toRingHom) (inj.comp Subtype.val_injective)⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.map_of_comp_eq N.val.toRingHom f (RingHom.ext fun a => (hf a).symm))
    obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors N) x
    have e : y * b = a := inj (by simpa only [map_mul, hf, hy] using congrArg f e)
    refine ⟨⟨y, (hN y).2 ⟨_, mul_mem (dA a) (hd b), by simp [d0, nonZeroDivisors.ne_zero hb], ?_⟩⟩, f.injective ((hf _).trans hy)⟩
    convert mul_mem (hd a) (dA b) using 1; rw [← e]; ring
  · classical
    obtain ⟨S, hS⟩ := fin
    refine ⟨⟨∏ a ∈ S, d a, le (prod_mem fun a _ => dA a)⟩, fun h => Finset.prod_ne_zero_iff.2 (fun a _ => d0 a) (congrArg Subtype.val h),
      fun C h a => ?_⟩
    have : (∏ a ∈ S, d a) * a.1 ∈ A := (Submodule.span_le (p := A.toSubmodule.comap (LinearMap.mulLeft R (∏ a ∈ S, d a) ∘ₗ N.val.toLinearMap))).2
      (fun a ha => show _ * a.1 ∈ A by rw [← S.prod_erase_mul _ ha, mul_assoc]; exact mul_mem (prod_mem fun a _ => dA a) (hd a)) (hS.ge trivial)
    obtain ⟨c, hc, e⟩ := (Algebra.adjoin_le (Set.range_subset_iff.2 fun t => ⟨_, h t, rfl⟩) : A ≤ C.map N.val) this
    exact Set.mem_of_eq_of_mem (s := (C : Set N)) (y := c) (Subtype.ext e.symm) hc
end

open Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ}
  (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements)
include hF hM

theorem good_of_ker {L L' : Type} [Field L] [Field L'] {y : 𝓕.TT →+* L} (y' : 𝓕.TT →+* L') (g : 𝓕.Good y) (k : ∀ a, y' a = 0 → y a = 0) :
    𝓕.Good y' := by
  obtain ⟨H, Cx, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, -, -, ⟨I, -, -, hI, -⟩, -⟩, -⟩ := (hM.fake J D c H Cx 𝓕.can h).2 φ 𝓕
  exact (hI L' (y'.comp (algebraMap 𝓕.A _))).2 (((hI L (y.comp (algebraMap 𝓕.A _))).1 g).imp fun _ => And.imp_right (mt (k _)))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_small {A} {a : ArtinGalois.Fam.Axis A 𝓕} {b} (S : ArtinGalois.Fam.Slice a b) :
    ∃ S' : ArtinGalois.Fam.Slice a b, IsSmall (A.IW b.c') S'.s ∧ ∀ t, S'.s t = 0 → S.s t = 0 := by
  obtain ⟨_, _, -, -, -, -, _, _, -⟩ := (hM.rings J b.c').1
  have := (CompletedScalarExtension.pComplete hM b.c').2
  obtain ⟨N, _, _, _, _, i, s, inj, r, e, fin, sm⟩ := exists_sub (A.IW b.c') S.fin S.s
  have z (t) (h : s t = 0) : S.s t = 0 := (e t).symm.trans ((congrArg i h).trans i.map_zero)
  exact ⟨{
    Λ := N, s, fin
    inj := fun x y h => S.inj ((r x).symm.trans ((congrArg i h).trans (r y)))
    sO := fun o o' h => inj ((e _).trans ((S.sO o o' h).trans (r _).symm))
    sG := fun w d => inj ((e _).trans ((S.sG w d).trans (r _).symm))
    good := good_of_ker hF hM _ S.good fun t h => (IsFractionRing.to_map_eq_zero_iff (R := S.Λ)).2 (z _ ((IsFractionRing.to_map_eq_zero_iff (R := N)).1 h))
    P := S.P.comap i
    ov := Eq.trans (b := S.P.comap S.s) (Ideal.ext fun t => (congrArg (· ∈ S.P) (e t)).to_iff) S.ov }, sm, z⟩

end ArtinSoluble.L.PatchedFamilies
