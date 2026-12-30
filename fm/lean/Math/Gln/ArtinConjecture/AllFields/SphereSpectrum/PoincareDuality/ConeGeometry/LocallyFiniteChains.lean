import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Pairing
noncomputable section
open Filter Topology Set
open ArtinSoluble.Z.K (cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_map cob_nil cob_zero)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
open Ch Ch.PD
variable {Γ I k M : Type} [Group Γ] [MulAction Γ I] [Field k] [AddCommGroup M] [Module k M] {η : List I → k} {z : List I → M} {F : List I → List I →₀ ℤ}

variable (Γ) in
def LocallyFiniteChainPairing (η : List I → k) : Prop := ∀ s : List I, {γ : Γ | η (s.map (γ • ·)) ≠ 0}.Finite

theorem LocallyFiniteChainPairing.meet (o : LocallyFiniteChainPairing Γ η) (cof : Cof Γ z) (e : Eqv Γ F) : ∃ T : Finset (List I), ∀ s r, z s ≠ 0 → F s r ≠ 0 → η r ≠ 0 → s ∈ T := by
  classical
  have : IsOrientationForm Γ fun s => if η s = 0 then 0 else 1 := fun s => by simpa using o s
  exact (cof.finite (this.meet e)).exists.imp fun T h s r a b c => h s a (by rw [if_pos ⟨r, b, by simpa⟩]; simp)

theorem LocallyFiniteChainPairing.finite (o : LocallyFiniteChainPairing Γ η) (cof : Cof Γ z) : (Function.support fun s => η s • z s).Finite := by
  obtain ⟨T, h⟩ := o.meet cof equivariant_kroneckerDelta
  exact T.finite_toSet.subset fun s n => h s s (right_ne_zero_of_smul n) (by simp) (left_ne_zero_of_smul n)

theorem LocallyFiniteChainPairing.fubini (o : LocallyFiniteChainPairing Γ η) (cof : Cof Γ z) (e : Eqv Γ F) : ∑ᶠ r, η r • push F z r = ∑ᶠ s, ex η (F s) • z s := by
  obtain ⟨T, h⟩ := o.meet cof e
  have one (r : List I) : η r • push F z r = ∑ s ∈ T, (F s r • η r) • z s := by
    by_cases n : η r = 0
    · simp [n]
    rw [push, pair_eq_sum T fun s a b => h s r b a n, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_assoc, smul_comm]
  have sub (s : List I) : Function.support (fun r => (F s r • η r) • z s) ⊆ (F s).support :=
    fun r n => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul (left_ne_zero_of_smul n))
  rw [finsum_congr one, finsum_sum_comm _ _ fun s _ => (Finset.finite_toSet _).subset (sub s),
    finsum_eq_sum_of_support_subset (fun s => ex η (F s) • z s) (s := T) fun s n => ?_]
  · exact Finset.sum_congr rfl fun s _ => (finsum_eq_sum_of_support_subset _ (sub s)).trans Finset.sum_smul.symm
  obtain ⟨r, a, b⟩ := ex_ne (left_ne_zero_of_smul n)
  exact h s r (right_ne_zero_of_smul n) a b

theorem LocallyFiniteChainPairing.stokes {β : List I → k} (o : LocallyFiniteChainPairing Γ η) (b : LocallyFiniteChainPairing Γ β) (cof : Cof Γ z) (cl : ∀ t, β t ≠ 0 → bdry z t = 0) (c : k) :
    ∑ᶠ s, (c * η s + cob β s) • z s = c • ∑ᶠ s, η s • z s := by
  have e := b.fubini cof equivariant_kroneckerDelta.cob
  simp only [← bdry_eq_push, map_cob, extend_delta] at e
  obtain ⟨T, h⟩ := b.meet cof equivariant_kroneckerDelta.cob
  simp only [add_smul, mul_smul]
  rw [finsum_add_distrib (f := fun s => c • η s • z s) ((o.finite cof).subset fun s n => right_ne_zero_of_smul n) (T.finite_toSet.subset fun s n => ?_),
    ← e, smul_finsum, add_eq_left]
  · exact finsum_eq_zero_of_forall_eq_zero fun t => smul_eq_zero.2 (or_iff_not_imp_left.2 (cl t))
  obtain ⟨r, a, b⟩ := ex_ne (show ex β (cob dl s) ≠ 0 by simpa only [map_cob, extend_delta] using left_ne_zero_of_smul n)
  exact h s r (right_ne_zero_of_smul n) a b

theorem solve [IsCancelSMul Γ I] (C Nv : Set (List I)) (ne : [] ∉ C) (fin : ∃ T : Finset (List I), ∀ u ∈ Nv, ∃ γ : Γ, u.map (γ • ·) ∈ T) (cof : Cof Γ z)
    (e : Eqv Γ F) (h : ∀ η : List I →₀ k, (∀ t, η t ≠ 0 → t ∈ C) → (∀ u ∈ Nv, cob η u = 0) → ∑ᶠ s, ex η (F s) • z s = 0) :
    ∃ w, Cof Γ w ∧ ∀ t ∈ C, bdry w t = push F z t := by
  classical
  have cf {A : Type} [AddCommGroup A] (f : List I → A) : Cof Γ (Nv.indicator f) := fin.imp fun T h u n => h u (mem_of_indicator_ne_zero n)
  have (t : List I) (m : t ∈ C) : ∃ r : List I →₀ k, ∀ u, r u = cob (dl · t) u • Nv.indicator (1 : List I → k) u := by
    obtain ⟨T, h⟩ := ((cf (1 : List I → k)).finite (of_delta (ne_of_mem_of_not_mem m ne)).cob).exists
    exact ⟨.onFinset T (fun u => cob (dl · t) u • Nv.indicator (1 : List I → k) u) fun u n => h u (right_ne_zero_of_smul n) (left_ne_zero_of_smul n), fun _ => rfl⟩
  choose! row hr using this
  let f := Finsupp.linearCombination k row ∘ₗ (Finsupp.supported k k C).subtype
  let g := Finsupp.linearCombination k (push F z) ∘ₗ (Finsupp.supported k k C).subtype
  have le : f.ker ≤ g.ker := by
    rintro ⟨η, m⟩ (zr : ∑ t ∈ η.support, η t • row t = 0)
    change ∑ t ∈ η.support, η t • push F z t = 0
    have o : LocallyFiniteChainPairing Γ η := fun s => (η.support.finite_toSet.biUnion fun t i => of_delta (Γ := Γ) (ne_of_mem_of_not_mem (m i) ne) s).subset
      fun γ n => mem_biUnion (Finsupp.mem_support_iff.2 n) (by simp)
    rw [← finsum_eq_sum_of_support_subset (fun t => η t • push F z t) fun t n => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul n), o.fubini cof e]
    refine h η (fun t n => m (Finsupp.mem_support_iff.2 n)) fun u i => Eq.trans ?_ (DFunLike.congr_fun zr u)
    rw [cob_congr (c' := fun r => ∑ t ∈ η.support, zmultiplesHom k (η t) (dl r t)) fun r _ _ => by simp [kroneckerDelta_apply], ArtinSoluble.Z.K.cob_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun t j => by rw [← map_cob]; simp [hr t (m j), i, mul_comm]
  obtain ⟨W, hW⟩ : ∃ W : (List I →₀ k) →ₗ[k] M, ∀ x, W (f x) = g x := by
    obtain ⟨l, hl⟩ := (f.ker.liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    exact ⟨f.ker.liftQ g le ∘ₗ l, fun x => congrArg (f.ker.liftQ g le) (LinearMap.congr_fun hl (f.ker.mkQ x))⟩
  refine ⟨_, cf fun u => W (.single u 1), fun t m => ?_⟩
  have : W (row t) = push F z t := by simpa [f, g] using hW ⟨_, Finsupp.single_mem_supported k 1 m⟩
  rw [← this, bdry_eq_pair, pair, finsum_congr (g := fun u => row t u • W (.single u 1)) fun u => ?_,
    finsum_eq_sum_of_support_subset _ (s := (row t).support) fun u n => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul n)]
  · simp only [← map_smul, ← map_sum, Finsupp.smul_single_one]; exact congrArg W (row t).sum_single
  · rw [hr t m, smul_assoc]; by_cases i : u ∈ Nv <;> simp [i]

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
