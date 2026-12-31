import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.GaloisInduction
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.e_s3
open DworkFamily.St (Fld)
open ArtinGalois.Pair ArtinGalois.InducedConverseTheorem

theorem inertia_one {R : Type} [CommRing R] [inst : Algebra R R] (h : ∀ x : R, algebraMap R R x = x)
    (P : Ideal R) [P.IsPrime] : P.inertiaDeg R = 1 := by
  obtain rfl : inst = Algebra.id R := Algebra.algebra_ext _ _ h
  have hL : P.LiesOver P := ⟨by ext x; simp [Ideal.under]⟩
  have h1 := Ideal.inertiaDeg_tower (R := R) (S := R) (T := R) P P
  have hfin : Module.Finite R R :=
    Module.Finite.of_surjective (Algebra.linearMap R R) (fun x => ⟨x, h x⟩)
  have h2 := Ideal.inertiaDeg_pos (R := R) P
  exact Nat.eq_of_mul_eq_mul_left h2 (by rw [mul_one]; exact h1.symm)

theorem under_one (K : Fld) [NumberField K] [Algebra (𝓞 K) (𝓞 K)] [Algebra.IsIntegral (𝓞 K) (𝓞 K)]
    (h : ∀ x : 𝓞 K, algebraMap (𝓞 K) (𝓞 K) x = x) (w : RamanujanSelberg.Pl K) : w.under (𝓞 K) = w := by
  ext x
  show x ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 K)) w.asIdeal ↔ _
  rw [Ideal.mem_comap, h]

theorem induction_refl (K : Fld) [NumberField K] (b : Dat K) : inductionAlongInclusion (le_refl K) b = b := by
  funext v m
  let := ArtinGalois.alg (le_refl K)
  show (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 K) = v}, _) = _
  have hs : {w : RamanujanSelberg.Pl K | w.under (𝓞 K) = v} = {v} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [under_one K (fun _ => rfl) w]
  rw [hs, finsum_mem_singleton, inertia_one (fun _ => rfl)]
  simp

end ArtinGaloisProofs.e_s3
