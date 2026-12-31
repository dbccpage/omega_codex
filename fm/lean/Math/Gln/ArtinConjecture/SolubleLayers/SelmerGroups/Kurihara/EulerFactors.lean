import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
noncomputable section
namespace ArtinSoluble.System
open Polynomial Iwasawa
variable {p : ℕ} {A A' B ι : Type} [CommRing A] [CommRing A'] [CommRing B] {S T U Z Z' : Set (Place p)}
  {w v : Place p} {g φ : 𝔾 p}

section
variable {K L M : Subgroup (𝔾 p)} (θ : System K A)

@[simp] theorem map_cl (h : S ⊆ T) (g : 𝔾 p) : Cl.map (le_refl K) h (cl K T g) = cl K S g := by
  by_cases hg : g ∈ K
  · exact Cl.map_cl _ _ hg
  · simp [cl, hg]

theorem cl_conj (hg : g ∈ K) (x : 𝔾 p) : cl K S (g * x * g⁻¹) = cl K S x := by
  by_cases hx : x ∈ K
  · have := cl_mul (S := S) (K.mul_mem (K.mul_mem hg hx) (K.inv_mem hg)) hg
    rw [inv_mul_cancel_right, cl_mul hg hx, mul_comm] at this
    exact (mul_right_cancel this).symm
  · simp [cl, hx, K.mul_mem_cancel_right (K.inv_mem hg), K.mul_mem_cancel_left hg]

theorem lower_of (h : S ⊆ T) (g : 𝔾 p) : lower K A h (of A (cl K T g)) = of A (cl K S g) := by simp

@[simp] theorem push_push_map (hL : L ≤ K) (hM : M ≤ L) (h : S ⊆ T) (h' : T ⊆ U) (r : Iwasawa A (Cl M U)) :
    push A (Cl.map hL h) (push A (Cl.map hM h') r) = push A (Cl.map (hM.trans hL) (h.trans h')) r := by
  rw [push_push]; congr 2
  ext x
  obtain ⟨x, rfl⟩ := toCl_surjective _ _ x
  change Cl.map hL h (Cl.map hM h' (toCl M U x)) = _
  rw [← cl_coe, Cl.map_cl _ _ x.2, Cl.map_cl _ _ x.2, Cl.map_cl _ _ (hM x.2)]

@[simp] theorem lower_self (h : S ⊆ S) (r : Iwasawa A (Cl K S)) : lower K A h r = r := by
  have : Cl.map (le_refl K) h = .id _ := by
    ext x
    obtain ⟨x, rfl⟩ := toCl_surjective _ _ x
    rw [← cl_coe, map_cl]; rfl
  rw [lower, this, push_id]

@[simp] theorem lower_euler (h : S ⊆ T) (w φ) : lower K A h (θ.euler T w φ) = θ.euler S w φ := by
  rw [euler, ← aeval_algHom_apply, lower_of, euler]

@[simp] theorem lower_cofactor (h : S ⊆ T) (q) : lower K A h (θ.cofactor T q) = θ.cofactor S q := by
  rw [cofactor, ← aeval_algHom_apply, lower_of, cofactor]

theorem apply_euler (f : Iwasawa A (Cl K S) →+* B) (w φ) :
    f (θ.euler S w φ) = ((θ.H w).map (f.comp (algebraMap A _))).eval (f (of A (cl K S φ))) := by
  rw [euler, aeval_def, hom_eval₂, eval_map]

theorem apply_cofactor (f : Iwasawa A (Cl K S) →+* B) (q : Marked p) : f (θ.cofactor S q) =
    -f (of A (cl K S q.φ)) * ((θ.H q.w).map (f.comp (algebraMap A _))).derivative.eval (f (of A (cl K S q.φ))) := by
  rw [cofactor, aeval_def, hom_eval₂, derivative_map, eval_map, eval₂_mul, eval₂_neg, eval₂_X]

@[simp] theorem mapCoeff_euler (j : A →+* A') (w φ) : mapCoeff _ j (θ.euler S w φ) = (θ.map j).euler S w φ := by
  rw [euler, euler, aeval_def, aeval_def, hom_eval₂, map_H, eval₂_map, mapCoeff_of]
  congr 1; exact RingHom.ext fun a => mapCoeff_algebraMap j a

@[simp] theorem mapCoeff_cofactor (j : A →+* A') (q) : mapCoeff _ j (θ.cofactor S q) = (θ.map j).cofactor S q := by
  have := mapCoeff_euler (S := S) ⟨θ.meas, fun w => -X * derivative (θ.H w)⟩ j q.w q.φ
  simpa [euler, cofactor] using this

@[simp] theorem eul_empty : θ.eul S ∅ = 1 := by simp [eul]

theorem mem_prime_iff : v ∈ w.prime K ↔ (⟦v⟧ : MulAction.orbitRel.Quotient K (Place p)) = ⟦w⟧ := by
  rw [Quotient.eq]
  exact ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩, fun ⟨g, h⟩ => ⟨g, g.2, h⟩⟩

theorem prime_subset (h : IsStable K S) (hw : w ∈ S) : w.prime K ⊆ S := by
  rintro _ ⟨g, hg, rfl⟩; exact h g hg w hw

theorem disjoint_prime (h : IsStable K S) (hw : w ∉ S) : Disjoint S (w.prime K) := by
  rw [Set.disjoint_right]; rintro _ ⟨g, hg, rfl⟩; rwa [h.smul_mem_iff hg]

theorem isPrimeSet_biUnion (v : ι → Place p) (I : Finset ι) : IsPrimeSet K (⋃ i ∈ I, (v i).prime K) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isPrimeSet_empty K
  | insert i I _ ih => rw [Finset.set_biUnion_insert]; exact (Place.isPrimeSet_prime K _).union ih

theorem isPrimeSet_iUnion [Finite ι] (v : ι → Place p) : IsPrimeSet K (⋃ i, (v i).prime K) := by
  have := Fintype.ofFinite ι
  simpa using isPrimeSet_biUnion (K := K) v .univ

theorem notMem_biUnion {v : ι → Place p} (hv : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j) {I : Finset ι} {i : ι}
    (hi : i ∉ I) : v i ∉ ⋃ j ∈ I, (v j).prime K := by
  simp only [Set.mem_iUnion]
  rintro ⟨j, hj, g, hg, h⟩
  exact hi (hv j i g hg h ▸ hj)

variable {θ}

theorem NormRel.mono (h : θ.NormRel S) (hT : IsLevel K T) (hS : S ⊆ T) : θ.NormRel T :=
  ⟨hT, fun w hw => h.H_smul w fun k => hw (hS k), fun U hU k => h.lower_eq U hU (hS.trans k)⟩

theorem NormRel.map (h : θ.NormRel S) (j : A →+* A') : (θ.map j).NormRel S :=
  ⟨h.level, fun w hw g hg => by simp [h.H_smul w hw g hg], fun T hT hS w hw φ hφ => by
    rw [map_meas, push_mapCoeff, h.lower_eq T hT hS w hw φ hφ, map_mul, mapCoeff_euler, map_meas]⟩

theorem NormRel.lower_eq' (h : θ.NormRel S) (hw : w ∉ S) (hφ : w.IsFrob K φ) (k : S ⊆ T)
    (e : T = S ∪ w.prime K) : lower K A k (θ.meas T) = θ.euler S w φ * θ.meas S := by
  subst e; exact h.lower_eq S h.level le_rfl w hw φ hφ

theorem NormRel.euler_eq (h : θ.NormRel S) (hw : w ∉ S) (hφ : w.IsFrob K φ) (hv : v ∈ w.prime K) {ψ : 𝔾 p}
    (hψ : v.IsFrob K ψ) : θ.euler S v ψ = θ.euler S w φ := by
  obtain ⟨g, hg, rfl⟩ := hv
  have h1 := hφ.smul hg
  have h2 := h1.isFrob_iff.1 hψ
  have h3 := cl_mul (S := S) h1.mem h2.2
  rw [mul_inv_cancel_left, cl_eq_one_of_mem_I (by rwa [h.level.stable.smul_mem_iff hg]) h2.1, cl_conj hg,
    mul_one] at h3
  rw [euler, euler, h3, h.H_smul w hw g hg]
end

variable {K : LimitField p} (θ : System K.toSubgroup A)

theorem finite_out (h : IsPrimeSet K Z) :
    {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ Z}.Finite := by
  obtain ⟨n, v, hv⟩ := h.exists_reps
  refine (Set.finite_range fun i => (⟦v i⟧ : MulAction.orbitRel.Quotient K.toSubgroup (Place p))).subset
    fun x hx => ?_
  obtain ⟨i, hi⟩ := hv.surj _ hx
  exact ⟨i, (mem_prime_iff.1 hi).symm.trans x.out_eq⟩

theorem eul_union (h : IsPrimeSet K Z) (h' : IsPrimeSet K Z') (hd : Disjoint Z Z') :
    θ.eul S (Z ∪ Z') = θ.eul S Z * θ.eul S Z' :=
  finprod_mem_union (hd.preimage Quotient.out) (finite_out h) (finite_out h')

theorem lower_eul (h : S ⊆ T) (hZ : IsPrimeSet K Z) : lower K A h (θ.eul T Z) = θ.eul S Z := by
  refine (MonoidHom.map_finprod_mem _ (lower K.toSubgroup A h).toMonoidHom (finite_out hZ)).trans ?_
  exact finprod_mem_congr rfl fun v _ => θ.lower_euler h _ _

theorem mapCoeff_eul (j : A →+* A') (hZ : IsPrimeSet K Z) : mapCoeff _ j (θ.eul S Z) = (θ.map j).eul S Z := by
  refine (MonoidHom.map_finprod_mem _ (mapCoeff (Cl K.toSubgroup S) j).toMonoidHom (finite_out hZ)).trans ?_
  exact finprod_mem_congr rfl fun v _ => θ.mapCoeff_euler j _ _

theorem eul_mem (M : Submonoid (Iwasawa A (Cl K.toSubgroup S)))
    (h : ∀ w ∈ Z, ∀ φ, w.IsFrob K φ → θ.euler S w φ ∈ M) : θ.eul S Z ∈ M :=
  finprod_mem_induction (s := {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ Z}) (· ∈ M)
    M.one_mem (fun _ _ => M.mul_mem) fun v hv => h _ hv _ (Classical.epsilon_spec (Place.exists_isFrob K v.out))

theorem isUnit_eul (f : Iwasawa A (Cl K.toSubgroup S) →+* B)
    (h : ∀ w ∈ Z, ∀ φ, w.IsFrob K φ → IsUnit (f (θ.euler S w φ))) : IsUnit (f (θ.eul S Z)) :=
  θ.eul_mem ((IsUnit.submonoid B).comap f) h

theorem prime_induction (hZ : IsPrimeSet K Z) {P : Set (Place p) → Prop} (h0 : P ∅)
    (h1 : ∀ Y ⊆ Z, IsPrimeSet K Y → ∀ w ∈ Z, w ∉ Y → P Y → P (Y ∪ w.prime K)) : P Z := by
  obtain ⟨n, v, hv⟩ := hZ.exists_reps
  have sub : ∀ I : Finset (Fin n), ⋃ i ∈ I, (v i).prime K ⊆ Z := fun I =>
    Set.iUnion₂_subset fun i _ => prime_subset hZ.stable (hv.mem i)
  have : ∀ I : Finset (Fin n), P (⋃ i ∈ I, (v i).prime K) := fun I => by
    induction I using Finset.induction_on with
    | empty => simpa
    | insert i I hi ih =>
      rw [Finset.set_biUnion_insert, Set.union_comm]
      exact h1 _ (sub I) (isPrimeSet_biUnion v I) _ (hv.mem i) (notMem_biUnion hv.inj hi) ih
  convert this .univ
  refine Set.Subset.antisymm (fun w hw => ?_) (sub _)
  obtain ⟨i, hi⟩ := hv.surj w hw
  exact Set.mem_biUnion (Finset.mem_univ i) hi

variable {θ}

theorem NormRel.eul_prime (h : θ.NormRel S) (hw : w ∉ S) (hφ : w.IsFrob K φ) :
    θ.eul S (w.prime K) = θ.euler S w φ := by
  simp only [eul, mem_prime_iff, Quotient.out_eq, finprod_cond_eq_left]
  exact h.euler_eq hw hφ (mem_prime_iff.2 (Quotient.out_eq _)) (Classical.epsilon_spec (Place.exists_isFrob K _))

theorem NormRel.eul_biUnion (h : θ.NormRel S) {v : ι → Place p} (hv : ∀ i j, ∀ g ∈ K.toSubgroup, g • v i = v j → i = j)
    {φ : ι → 𝔾 p} (hφ : ∀ i, (v i).IsFrob K (φ i)) (I : Finset ι) (hS : ∀ i ∈ I, v i ∉ S) :
    θ.eul S (⋃ i ∈ I, (v i).prime K) = ∏ i ∈ I, θ.euler S (v i) (φ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert, θ.eul_union (Place.isPrimeSet_prime _ _) (isPrimeSet_biUnion v I)
      (disjoint_prime (isPrimeSet_biUnion v I).stable (notMem_biUnion hv hi)).symm,
      ih fun j hj => hS j (by simp [hj]), h.eul_prime (hS i (by simp)) (hφ i), Finset.prod_insert hi]

theorem NormRel.eul_eq_prod [Fintype ι] (h : θ.NormRel S) (hZ : IsStable K Z) {v : ι → Place p} (hv : IsReps K Z v)
    {φ : ι → 𝔾 p} (hφ : ∀ i, (v i).IsFrob K (φ i)) (hS : ∀ i, v i ∉ S) :
    θ.eul S Z = ∏ i, θ.euler S (v i) (φ i) := by
  rw [← h.eul_biUnion hv.inj hφ _ fun i _ => hS i]
  congr 1
  refine Set.Subset.antisymm (fun w hw => ?_) (Set.iUnion₂_subset fun i _ => prime_subset hZ (hv.mem i))
  obtain ⟨i, hi⟩ := hv.surj w hw
  exact Set.mem_biUnion (Finset.mem_univ i) hi

theorem NormRel.lower_meas (h : θ.NormRel S) (hT : IsLevel K T) (k : S ⊆ T) :
    lower K A k (θ.meas T) = θ.eul S (T \ S) * θ.meas S := by
  refine prime_induction (hT.toIsPrimeSet.diff h.level.stable)
    (P := fun Y => ∀ U (k : S ⊆ U), U = S ∪ Y → lower K A k (θ.meas U) = θ.eul S Y * θ.meas S) ?_ ?_ T k
    (Set.union_diff_cancel k).symm
  · intro U k e
    obtain rfl : U = S := by simpa using e
    simp
  · intro Y _ hY w hw hwY ih U k e
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    rw [← Set.union_assoc] at e
    have := congrArg (lower K A (Set.subset_union_left (s := S) (t := Y)))
      ((h.mono (h.level.union hY) Set.subset_union_left).lower_eq' (fun x => x.elim hw.2 hwY) hφ
        (e ▸ Set.subset_union_left) e)
    rw [push_push_map, map_mul, lower_euler, ih _ _ rfl] at this
    rw [this, θ.eul_union hY (w.isPrimeSet_prime _) (disjoint_prime hY.stable hwY), h.eul_prime hw.2 hφ]
    ring

end ArtinSoluble.System
