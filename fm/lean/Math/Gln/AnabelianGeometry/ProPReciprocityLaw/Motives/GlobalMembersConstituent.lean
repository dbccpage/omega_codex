import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Subquotient

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.GlobalMembers
open Topology Matrix AnabelianReciprocityLaw AnabelianReciprocityLaw.Galois AnabelianReciprocityLaw.Galois.Subquotient

section algebra
variable {G k : Type} [Monoid G] [Field k] {m n : ℕ} {s : G →* GL (Fin n) k} (hn : 0 < n)
  (hs : Submodule.span k (Set.range fun g => (s g).val) = ⊤)
include hs

theorem action_surjective : Function.Surjective (action s) :=
  (action s).toLinearMap.range_eq_top.1 <| top_unique <| hs.ge.trans <| Submodule.span_le.2 <|
    Set.range_subset_iff.2 fun g => ⟨.single g 1, by simp⟩

include hn

theorem irreducible_of_span : AbelianCuspForms.Irreducible s := by
  refine ⟨hn, fun V hV => or_iff_not_imp_left.2 fun h => Submodule.eq_top_iff'.2 fun y => ?_⟩
  obtain ⟨x, hx, h0⟩ := V.ne_bot_iff.1 h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 h0
  have mem (a) : action s a *ᵥ x ∈ V := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simpa [add_mulVec] using add_mem ha hb
    | single g c => simpa [smul_mulVec] using V.smul_mem c (hV g x hx)
  obtain ⟨a, ha⟩ := action_surjective hs (vecMulVec y (Pi.single i (x i)⁻¹))
  simpa [ha, vecMulVec_mulVec, hi] using mem a

theorem exists_injective [CharZero k] {u : G →* GL (Fin m) k} (hu : AbelianCuspForms.Irreducible u)
    (h : ∀ g, (s g).val.charpoly = (u g).val.charpoly) :
    ∃ T : (Fin n → k) →ₗ[k] Fin m → k, Function.Injective T ∧
      ∀ g z, T ((s g).val *ᵥ z) = (u g).val *ᵥ T z := by
  have trace (a) : (action u a).trace = (action s a).trace := by
    simpa using trace_action_eq_sum (s := fun _ : Unit => s) (t := u) (by simp [h]) a
  have kill (a) (ha : action s a = 0) (x) : action u a *ᵥ x = 0 := by
    by_contra hx
    obtain ⟨b, hb⟩ := orbitMap_surjective hu hx x
    have nil : IsNilpotent (action u (b * a)) := isNilpotent_of_trace_eq_zero fun q => by
      rw [Polynomial.aeval_algHom_apply, trace]
      simp [ha]
    obtain rfl : x = 0 := mulVec_injective_of_isUnit nil.isUnit_sub_one <| by
      simpa [sub_mulVec, sub_eq_zero] using hb
    exact hx (mulVec_zero _)
  let y : Fin n → k := Pi.single ⟨0, hn⟩ 1
  obtain ⟨e, he⟩ := action_surjective hs (vecMulVec y y)
  obtain ⟨x, hx⟩ : ∃ x, action u e *ᵥ x ≠ 0 := by
    by_contra! h
    simpa [he, y, show action u e = 0 from ext_iff_mulVec.2 (by simpa)] using trace e
  have irreducible := irreducible_of_span hn hs
  have hy := orbitMap_surjective irreducible (x := y) (by simp [y])
  have hle : LinearMap.ker (orbitMap s y) ≤ LinearMap.ker (orbitMap u (action u e *ᵥ x)) :=
    fun a (ha : action s a *ᵥ y = 0) => by
      simpa using kill (a * e) (by simp [he, mul_vecMulVec, ha]) x
  obtain ⟨T, hT⟩ : ∃ T : (Fin n → k) →ₗ[k] (Fin m → k),
      ∀ a, T (orbitMap s y a) = orbitMap u (action u e *ᵥ x) a :=
    ⟨(LinearMap.ker (orbitMap s y)).liftQ _ hle ∘ₗ
      ((orbitMap s y).quotKerEquivOfSurjective hy).symm.toLinearMap,
      fun a => by simp [-orbitMap_apply]⟩
  have comm (g z) : T ((s g).val *ᵥ z) = (u g).val *ᵥ T z := by
    obtain ⟨a, rfl⟩ := hy z
    rw [hT]
    simpa [mul_assoc] using hT (.single g 1 * a)
  refine ⟨T, LinearMap.ker_eq_bot.1 ?_, comm⟩
  exact (irreducible.2 _ fun g z hz => by simp [comm, LinearMap.mem_ker.1 hz]).resolve_right fun h =>
    hx (by simpa [LinearMap.ker_eq_top.1 h] using (hT 1).symm)

end algebra

variable {L : Type} [Field L] [NumberField L] {p n : ℕ} [Fact p.Prime] {s : AbelianCuspForms.Rep L p n}

theorem exists_tate (hn : 0 < n)
    (hs : Submodule.span (PadicAlgCl p) (Set.range fun σ => (s σ).val) = ⊤) (h : IsAbelianRep s) :
    ∃ (A : AbelianCuspForms.AbelianVariety L) (T : AbelianCuspForms.Tate p A)
      (i : (Fin n → PadicAlgCl p) →ₗ[PadicAlgCl p] Fin T.N → PadicAlgCl p),
      A.Simple ∧ Function.Injective i ∧
        ∀ σ v, i ((s σ).val *ᵥ v) = (T.ρ σ).val.map (algebraMap _ _) *ᵥ i v := by
  obtain ⟨r, A, m, d, c, hc, h⟩ := h
  obtain ⟨i, hi⟩ := exists_charpoly_eq (s := fun i => (c i).toMonoidHom) (u := s.toMonoidHom)
    (t := s.toMonoidHom) (fun i => (hc i).2.1) (irreducible_of_span hn hs) h fun _ => id
  obtain ⟨hd, irreducible, T, j, hj, hT, -⟩ := hc i
  obtain ⟨f, hf, comm⟩ :=
    exists_injective (s := s.toMonoidHom) (u := (c i).toMonoidHom) hn hs irreducible hi
  exact ⟨_, T, j ∘ₗ .pi fun _ => f, (A i).simple, fun v w h => hf (congrFun (hj h) ⟨0, hd⟩),
    fun σ v => (congrArg j (funext fun _ => comm σ v)).trans (hT σ fun _ => f v)⟩

theorem not_scalar (hn : 1 < n)
    (hs : ∀ S ∈ 𝓝 1, Submodule.span (PadicAlgCl p) ((fun σ => (s σ).val) '' S) = ⊤)
    (U : Subgroup (GaloisGroup L)) [U.FiniteIndex] (c : GaloisGroup L → ℚ_[p]) :
    ¬ ∀ σ ∈ U, (s σ).val = c σ • 1 := fun h => by
  obtain ⟨i, j, hij⟩ := Fin.nontrivial_iff_two_le.2 hn
  have := Subgroup.finiteIndex_of_le U.le_topologicalClosure
  have zero : closure (U : Set (GaloisGroup L)) ⊆ {σ | (s σ).val i j = 0} :=
    closure_minimal (fun σ hσ => by simp [h σ hσ, hij])
      (isClosed_eq ((Units.continuous_val.comp s.continuous).matrix_elem i j) continuous_const)
  have : entryLinearMap (PadicAlgCl p) (PadicAlgCl p) i j = 0 := LinearMap.ext_on
    (hs _ ((U.topologicalClosure.isOpen_of_isClosed_of_finiteIndex
      U.isClosed_topologicalClosure).mem_nhds (one_mem _))) (Set.forall_mem_image.2 zero)
  simpa using LinearMap.congr_fun this (single i j 1)

end MainClauses.AnabelianReciprocity.ProP.Motives.GlobalMembers
