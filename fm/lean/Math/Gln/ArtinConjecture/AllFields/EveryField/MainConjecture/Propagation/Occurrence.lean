import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.RieszProjector
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
open Polynomial Sh.OperatorProjectors
variable {κ ι : Type*} {L H : Type} [Field L] [AddCommGroup H] [Module L H]

theorem exists_kill (g : C →+* L) {f : Module.End L H} {ζ : C} (no : ∀ h, f h = g ζ • h → h = 0) {V : C[X]} (mo : V.Monic) (z : aeval f (V.map g) = 0) :
    ∃ P : C[X], aeval f (P.map g) = 0 ∧ g (P.eval ζ) ≠ 0 := by
  have e : (V /ₘ (X - .C ζ) ^ (V.map g).rootMultiplicity (g ζ)).map g = V.map g /ₘ (X - .C (g ζ)) ^ (V.map g).rootMultiplicity (g ζ) := by
    rw [map_divByMonic _ ((monic_X_sub_C ζ).pow _)]; simp
  refine ⟨_, ?_, by rw [← eval_map_apply, e]; exact eval_divByMonic_pow_rootMultiplicity_ne_zero _ (mo.map g).ne_zero⟩
  have inj : Function.Injective (aeval f (X - Polynomial.C (g ζ))) := (injective_iff_map_eq_zero _).2 fun h e => no h (by simpa [sub_eq_zero] using e)
  rw [← pow_mul_divByMonic_rootMultiplicity_eq (V.map g) (g ζ), ← e, map_mul, map_pow] at z
  exact LinearMap.ext fun h => Module.End.iterate_injective inj _ ((LinearMap.congr_fun z h).trans (map_zero _).symm)

def freeAlgebraRename (f : ι → κ) : FreeAlgebra C ι →ₐ[C] FreeAlgebra C κ := FreeAlgebra.lift C fun i => .ι C (f i)

theorem act_rename₃ (g : C →+* L) (a : κ → Module.End L H) (f : ι → κ) (w) : act g a (freeAlgebraRename f w) = act g (fun i => a (f i)) w := by
  induction w using FreeAlgebra.induction with
  | grade0 => simp
  | grade1 => simp [freeAlgebraRename]
  | _ => simp [*]

theorem act_eigen (g : C →+* L) {a : ι → Module.End L H} {t : ι → C} {c : H} (e : ∀ i, a i c = g (t i) • c) (w) :
    act g a w c = g (FreeAlgebra.lift C t w) • c := by
  induction w using FreeAlgebra.induction <;> simp [*, add_smul, smul_smul, mul_comm]

variable {Y : ArtinAllFields.OperatorCalculus.Cx A} {op : κ → (Y ⟶ Y)} {j : ℤ} {𝒯 : Set (κ × C)} {𝔭 : Ideal C} [𝔭.IsPrime]

theorem OccursModPrime.eq_val (o : OccursModPrime op j 𝒯 𝔭) {g : C →+* 𝔭.ResidueField} (hg : g = algebraMap _ _) {u r} (be : Betti u Y r) (un : IsUnit (g (algebraMap A C u)))
    (bd : ∀ i > 0, Subsingleton (Y.X i)) {z : κ} {w₀ : FreeAlgebra C 𝒯}
    (hz : ∀ i, act g (fun a : 𝒯 => hm (g.comp (algebraMap A C)) i (op a.1.1)) w₀ = hm _ i (op z)) (unit : IsUnit (FreeAlgebra.lift C (·.1.2) w₀))
    (no : ∀ i > j, ∀ ζ h, IsUnit ζ → hm (g.comp (algebraMap A C)) i (op z) h = g ζ • h → h = 0) {Q I v c}
    (cut : Cut g (fun k => hm (g.comp (algebraMap A C)) j (op k)) z Q I v c) (w : FreeAlgebra C 𝒯) :
    FreeAlgebra.lift C (·.1.2) w - v (freeAlgebraRename (·.1.1) w) ∈ 𝔭 := by
  have mem (a) : a ∈ 𝔭 ↔ g a = 0 := by simp [hg]
  set θ : FreeAlgebra C 𝒯 →ₐ[C] C := FreeAlgebra.lift C (·.1.2)
  have ae (i) (P : C[X]) : act g (fun a : 𝒯 => hm (g.comp (algebraMap A C)) i (op a.1.1)) (aeval w₀ P) = aeval (hm (g.comp (algebraMap A C)) i (op z)) (P.map g) := by
    rw [← hz]; exact map_aeval_eq_aeval_map (RingHom.ext fun b => (act_alg g b).symm) _ _
  have kill (i) (no : ∀ h, hm (g.comp (algebraMap A C)) i (op z) h = g (θ w₀) • h → h = 0) :
      ∃ P : C[X], aeval (hm (g.comp (algebraMap A C)) i (op z)) (P.map g) = 0 ∧ g (P.eval (θ w₀)) ≠ 0 :=
    let ⟨V, mo, k⟩ := Sh.OperatorProjectors.exists_monic i be (op z)
    exists_kill g no (mo.map (algebraMap A C)) (by rw [Polynomial.map_map]; exact k (g.comp (algebraMap A C)) un)
  choose! P hP ne using fun i h => kill i fun c => no i h _ c unit
  have top (w) (e : act g (fun a : 𝒯 => hm (g.comp (algebraMap A C)) j (op a.1.1)) w = 0) : g (θ w) = 0 := by
    have : g (θ (w * aeval w₀ (∏ i ∈ .Ioc j 0, P i))) = 0 := (mem _).1 <| o _ fun i le => by
      rw [← hg, map_mul]
      obtain rfl | lt := le.eq_or_lt
      · rw [e, zero_mul]
      obtain pos | np := lt_or_ge 0 i
      · have := sub_tens (g.comp (algebraMap A C)) (bd i pos)
        have : Subsingleton (HAt (g.comp (algebraMap A C)) i Y) :=
          ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _ (@ModuleCat.isZero_of_subsingleton _ _ _ this))
        exact Subsingleton.elim _ _
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_Ioc.2 ⟨lt, np⟩), map_mul, map_mul, ae, hP i lt, zero_mul, mul_zero]
    rw [map_mul, map_mul, ← aeval_algHom_apply, coe_aeval_eq_eval, eval_prod, map_prod] at this
    exact (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun i m => ne i (Finset.mem_Ioc.1 m).1)
  have q : g (θ (aeval w₀ Q)) ≠ 0 := fun e => by
    rw [← aeval_algHom_apply, coe_aeval_eq_eval] at e
    obtain ⟨P, a, b⟩ := kill j fun h k => by rw [← cut.fix _ h unit k, aeval_eigen g k, e, zero_smul]
    exact b (by simpa only [← aeval_algHom_apply, coe_aeval_eq_eval] using top _ ((ae j P).trans a))
  have := top (aeval w₀ Q * (w - algebraMap C _ (v (freeAlgebraRename (·.1.1) w))) * aeval w₀ Q) <| LinearMap.ext fun h => by
    obtain ⟨r, e⟩ := cut.span h
    obtain ⟨ζ, a, b⟩ := cut.eigen
    have k := cut.val (freeAlgebraRename (·.1.1) w)
    rw [act_rename₃] at k
    simp only [map_mul, ae, Module.End.mul_apply, e, map_smul, map_sub, LinearMap.sub_apply, k, act_alg, Module.algebraMap_end_apply, cut.fix ζ c a b, sub_self,
      smul_zero, LinearMap.zero_apply]
  simpa [mem, q] using this

end ArtinAllFields.EF.MC.MainConjecturePropagation
