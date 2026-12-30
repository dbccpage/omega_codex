import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity

section split
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def pF (u : RamanujanSelberg.Pl F) : RamanujanSelberg.Ad F →+* u.adicCompletion F :=
  (RestrictedProduct.evalRingHom (fun v : RamanujanSelberg.Pl F => v.adicCompletion F) u).comp
    (RingHom.snd (InfiniteAdeleRing F) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))

def pI : RamanujanSelberg.Ad F →+* InfiniteAdeleRing F :=
  RingHom.fst (InfiniteAdeleRing F) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)

theorem pF_apply_eq_snd (u : RamanujanSelberg.Pl F) (z : RamanujanSelberg.Ad F) : pF u z = z.2 u := rfl

theorem mat_ext {A B : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)}
    (h1 : (pI (F := F)).mapMatrix A = (pI (F := F)).mapMatrix B) (h2 : ∀ u, (pF u).mapMatrix A = (pF u).mapMatrix B) :
    A = B := by
  refine Matrix.ext fun i j => ?_
  have e1 : (A i j).1 = (B i j).1 := congrFun (congrFun h1 i) j
  exact Prod.ext e1 (IsDedekindDomain.FiniteAdeleRing.ext (R := 𝓞 F) (K := F) fun u => congrFun (congrFun (h2 u) i) j)

def singleAdele (u : RamanujanSelberg.Pl F) (x : u.adicCompletion F) : RamanujanSelberg.Ad F :=
  ((0 : InfiniteAdeleRing F), RestrictedProduct.single (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) u x)

theorem infinitePart_finiteInclusion (u : RamanujanSelberg.Pl F) (x : u.adicCompletion F) : pI (singleAdele u x) = 0 := rfl
theorem pF_aF_self (u : RamanujanSelberg.Pl F) (x : u.adicCompletion F) : pF u (singleAdele u x) = x := by
  rw [pF_apply_eq_snd]; exact RestrictedProduct.single_eq_same _ _ x
theorem pF_aF_of_ne {u v : RamanujanSelberg.Pl F} (hv : v ≠ u) (x : u.adicCompletion F) : pF v (singleAdele u x) = 0 := by
  rw [pF_apply_eq_snd]; exact RestrictedProduct.single_eq_of_ne _ x hv

theorem jFin_entry (u : RamanujanSelberg.Pl F) (y : GL (Fin n) (u.adicCompletion F)) (i j : Fin n) :
    (RamanujanSelberg.finitePlaceEmbedding u y).val i j = (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) i j + singleAdele u ((y.val - 1) i j) := rfl

theorem infinitePart_localEmbedding₂ (u : RamanujanSelberg.Pl F) (y : GL (Fin n) (u.adicCompletion F)) :
    (pI (F := F)).mapMatrix (RamanujanSelberg.finitePlaceEmbedding u y).val = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, jFin_entry, map_add, infinitePart_finiteInclusion]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem finitePart_localEmbedding_same (u : RamanujanSelberg.Pl F) (y : GL (Fin n) (u.adicCompletion F)) :
    (pF u).mapMatrix (RamanujanSelberg.finitePlaceEmbedding u y).val = y.val := by
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, jFin_entry, map_add, pF_aF_self]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem finitePart_localEmbedding_ne {u v : RamanujanSelberg.Pl F} (hv : v ≠ u) (y : GL (Fin n) (u.adicCompletion F)) :
    (pF v).mapMatrix (RamanujanSelberg.finitePlaceEmbedding u y).val = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, jFin_entry, map_add, pF_aF_of_ne hv]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem comm_of {u : RamanujanSelberg.Pl F} (h'' : RamanujanSelberg.G F n) (hu : (pF u).mapMatrix h''.val = 1)
    (y : GL (Fin n) (u.adicCompletion F)) : h'' * RamanujanSelberg.finitePlaceEmbedding u y = RamanujanSelberg.finitePlaceEmbedding u y * h'' := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  apply mat_ext
  · rw [map_mul, map_mul, infinitePart_localEmbedding₂, mul_one, one_mul]
  · intro v
    by_cases hv : v = u
    · subst hv
      rw [map_mul, map_mul, hu, one_mul, mul_one]
    · rw [map_mul, map_mul, finitePart_localEmbedding_ne hv, one_mul, mul_one]

theorem split (h : RamanujanSelberg.G F n) : ∀ᶠ u in Filter.cofinite, ∃ (k0 : GL (Fin n) (u.adicCompletion F)) (h' : RamanujanSelberg.G F n),
    k0 ∈ RamanujanSelberg.KO u n ∧ h = h' * RamanujanSelberg.finitePlaceEmbedding u k0 ∧ ∀ y, h' * RamanujanSelberg.finitePlaceEmbedding u y = RamanujanSelberg.finitePlaceEmbedding u y * h' := by
  have hint : ∀ᶠ u in Filter.cofinite, ∀ i j, pF u (h.val i j) ∈ u.adicCompletionIntegers F ∧
      pF u ((h⁻¹ : RamanujanSelberg.G F n).val i j) ∈ u.adicCompletionIntegers F := by
    simp only [Filter.eventually_all]
    intro i j
    exact ((h.val i j).2.2).and (((h⁻¹ : RamanujanSelberg.G F n).val i j).2.2)
  filter_upwards [hint] with u hu
  let k0 : GL (Fin n) (u.adicCompletion F) := Matrix.GeneralLinearGroup.map (pF u) h
  refine ⟨k0, h * (RamanujanSelberg.finitePlaceEmbedding u k0)⁻¹, ?_, by group, fun y => ?_⟩
  · let M1 : Matrix (Fin n) (Fin n) (u.adicCompletionIntegers F) := Matrix.of fun i j => ⟨_, (hu i j).1⟩
    let M2 : Matrix (Fin n) (Fin n) (u.adicCompletionIntegers F) := Matrix.of fun i j => ⟨_, (hu i j).2⟩
    have e1 : (u.adicCompletionIntegers F).subtype.mapMatrix M1 = (pF u).mapMatrix h.val :=
      Matrix.ext fun _ _ => rfl
    have e2 : (u.adicCompletionIntegers F).subtype.mapMatrix M2 = (pF u).mapMatrix (h⁻¹ : RamanujanSelberg.G F n).val :=
      Matrix.ext fun _ _ => rfl
    have hinj : Function.Injective ((u.adicCompletionIntegers F).subtype.mapMatrix :
        Matrix (Fin n) (Fin n) (u.adicCompletionIntegers F) → Matrix (Fin n) (Fin n) (u.adicCompletion F)) :=
      Matrix.map_injective Subtype.val_injective
    have p1 : M1 * M2 = 1 := hinj (by rw [map_mul, map_one, e1, e2, ← map_mul, Units.mul_inv, map_one])
    have p2 : M2 * M1 = 1 := hinj (by rw [map_mul, map_one, e1, e2, ← map_mul, Units.inv_mul, map_one])
    exact ⟨⟨M1, M2, p1, p2⟩, Units.ext e1⟩
  · refine comm_of _ ?_ y
    rw [Units.val_mul, map_mul, ← map_inv, finitePart_localEmbedding_same]
    show k0.val * (k0⁻¹).val = 1
    exact k0.mul_inv

end split

theorem sat_span {F : DworkFamily.St.Fld} [NumberField F] {n : ℕ} {φ φ' : RamanujanSelberg.G F n → ℂ} (hs : ArtinGalois.FieldTowers.InSpan φ φ') :
    ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u φ' b := by
  obtain ⟨s, c, rfl⟩ := hs
  have hsp := (Filter.eventually_all_finset s).2 fun h _ => split (F := F) (n := n) h
  filter_upwards [hsp] with u hu b hb
  choose! k0 h' hk0 hh hcomm using hu
  have key : ∀ h ∈ s, ∀ g, φ (g * h) = φ (g * h' h) := fun h hs0 g => by
    calc φ (g * h) = φ (g * (h' h * RamanujanSelberg.finitePlaceEmbedding u (k0 h))) := by rw [← hh h hs0]
      _ = φ (g * h' h) := by rw [← mul_assoc, hb.2.1 _ (hk0 h hs0)]
  refine ⟨hb.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · beta_reduce
    refine Finset.sum_congr rfl fun h hs0 => ?_
    rw [key h hs0 (g * RamanujanSelberg.finitePlaceEmbedding u k), key h hs0 g, mul_assoc, ← hcomm h hs0 k, ← mul_assoc, hb.2.1 k hk]
  · have hfin : (MulAction.orbit (RamanujanSelberg.KO u n)
        ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (u.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO u n)).Finite :=
      ((RamanujanSelberg.hkL F n u).2.2.2 ϖ hϖ i hi).1
    unfold RamanujanSelberg.hecke
    beta_reduce
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hs0 => ?_
    have e := hb.2.2 ϖ hϖ i hi (g * h' h)
    unfold RamanujanSelberg.hecke at e
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at e
    calc ∑ x ∈ hfin.toFinset, c h * φ (g * RamanujanSelberg.finitePlaceEmbedding u x.out * h)
        = c h * ∑ x ∈ hfin.toFinset, φ (g * h' h * RamanujanSelberg.finitePlaceEmbedding u x.out) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [key h hs0, mul_assoc, ← hcomm h hs0, ← mul_assoc]
      _ = _ := by rw [e, key h hs0 g]; ring

end ArtinGaloisProofs.SatakeLocalReciprocity
