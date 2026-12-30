import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.LimitGenus

noncomputable section

namespace PadicSections
namespace G
namespace ModCC7B

open B UltralimitFunctionField FrattiniFrame FamilyLimitIsomorphism

variable {F : Fam} {U : Ultrafilter ℕ} {ix : ℕ → F.I}

theorem ae_fin {ι : Type} [Finite ι] {p : ℕ → ι → Prop} (h : ∀ᶠ i in (U : Filter ℕ), ∃ c, p i c) :
    ∃ c, ∀ᶠ i in (U : Filter ℕ), p i c := by
  by_contra hc
  have hn : ∀ c, ∀ᶠ i in (U : Filter ℕ), ¬ p i c := fun c => Ultrafilter.eventually_not.2 fun h' => hc ⟨c, h'⟩
  obtain ⟨i, h1, h2⟩ := (h.and (Filter.eventually_all.2 hn)).exists
  obtain ⟨c, hc'⟩ := h1
  exact h2 c hc'

theorem mk_smul (c : ∀ i, F.k) (f : ∀ i, F.L (ix i)) :
    (UltralimitFunctionField.mk U c : UP U (kS F)) • (UltralimitFunctionField.mk U f : UP U (GeneralFunctionFieldSequence F ix)) = UltralimitFunctionField.mk U (fun i => c i • f i) := by
  rw [Algebra.smul_def, ModCC7A.alg_mk, ← LimitValuationOrder.mk_mul]
  congr 1
  funext i
  rw [Algebra.smul_def]

theorem mk_sum {m : ℕ} (f : Fin m → ∀ i, F.L (ix i)) :
    ∑ a, (UltralimitFunctionField.mk U (f a) : UP U (GeneralFunctionFieldSequence F ix)) = UltralimitFunctionField.mk U (fun i => ∑ a, f a i) := by
  rw [← map_sum]
  congr 1
  funext i
  rw [Finset.sum_apply]

theorem rep (D : GeneralUltralimitData F U ix) (c : ∀ i, HPlace F.k (F.L (ix i))) (j : ℕ) (w : ∀ i, F.L (ix i))
    (hw : ∀ i, HR.PoleEx (c i) j (w i) ∨ (w i = 0 ∧ ∀ f, ¬ HR.PoleEx (c i) j f)) :
    ∃ z : D.Sf, D.iota z = UltralimitFunctionField.mk U w := by
  obtain ⟨hs, -, -, -, -, -, -, -, hran, -, -⟩ := D.lay
  by_cases hp : ∀ᶠ i in (U : Filter ℕ), HR.PoleEx (c i) j (w i)
  · have : UltralimitFunctionField.mk U w ∈ BoundedDegreeClasses (k := kS F) U := ⟨w, rfl, j, hp.mono fun i hi => by
      have := (hs i).1
      exact (OnePlaceRiemannRochSpace.fdeg_eq_of_mem_LSp_of_notMem (hs i).1 (hs i).2.1 (hs i).2.2 hi.1 hi.2).le⟩
    rw [← hran] at this
    exact this
  · have hz : ∀ᶠ i in (U : Filter ℕ), w i = 0 := by
      filter_upwards [Ultrafilter.eventually_not.2 hp] with i hi
      exact ((hw i).resolve_left hi).1
    exact ⟨0, by rw [map_zero, eq_comm, LimitValuationOrder.mk_eq_zero_iff]; exact hz⟩

theorem lim_pole (D : GeneralUltralimitData F U ix) (c : ∀ i, HPlace F.k (F.L (ix i))) (j : ℕ) (w : ∀ i, F.L (ix i))
    (hw : ∀ i, HR.PoleEx (c i) j (w i) ∨ (w i = 0 ∧ ∀ f, ¬ HR.PoleEx (c i) j f)) (z : D.Sf)
    (hz : D.iota z = UltralimitFunctionField.mk U w) :
    HR.PoleEx (D.pl c) j z ∨ (z = 0 ∧ ∀ f, ¬ HR.PoleEx (D.pl c) j f) := by
  by_cases hp : ∀ᶠ i in (U : Filter ℕ), HR.PoleEx (c i) j (w i)
  · exact Or.inl ((ModCC7A.poleEx_iff D c j z w hz).2 hp)
  · have h0 : ∀ᶠ i in (U : Filter ℕ), w i = 0 ∧ ∀ f, ¬ HR.PoleEx (c i) j f := by
      filter_upwards [Ultrafilter.eventually_not.2 hp] with i hi
      exact (hw i).resolve_left hi
    refine Or.inr ⟨(LimitValuationOrder.zeroRep hz).2 (h0.mono fun i hi => hi.1), fun f hf => ?_⟩
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (D.iota f)
    have := (ModCC7A.poleEx_iff D c j f v hv.symm).1 hf
    obtain ⟨i, h1, h2⟩ := (this.and h0).exists
    exact h2.2 _ h1

end ModCC7B
end G
end PadicSections
