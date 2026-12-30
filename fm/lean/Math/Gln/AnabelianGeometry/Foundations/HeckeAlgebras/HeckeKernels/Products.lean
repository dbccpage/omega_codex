import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om Om' : Type} [Field Om] [Field Om'] (j : Om →+* Om')

theorem map_finsum_coefficients {α : Sort _} (f : α → Om) : j (∑ᶠ a, f a) = ∑ᶠ a, j (f a) :=
  AddMonoidHom.map_finsum_of_injective j.toAddMonoidHom j.injective f

theorem map_fj (V : P ka K) (i : ℤ) (c : GL (Fin k) K) : j (fj V i c) = fj V i c := by
  have : ∀ i (c : GL (Fin k) K), j (fp V i c) = fp V i c := fun i c => by
    unfold fp
    split_ifs <;> simp
  unfold fj
  split_ifs <;> exact this ..

theorem kr_comp_eq_map_kr (l) (Φ : Fam ka K k → Om) : ∀ u, kr l (j ∘ Φ) u = j (kr l Φ u) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => intro u; simp only [kr, hk, map_finsum_coefficients, map_mul, map_fj, ih]

theorem changeOfValueField_of_premises : TwoPlaceOperatorRelation → SupportedCharpolySet → ChangeOfValueField := by
  rintro - - ka K _ _ _ X Om _ _ k hX hk _ D N' hD hP Om' _ j D' rfl
  refine ⟨⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨a, b, c, d, e, L, h1, h2⟩ := hD.2.2.2.2 x hx
    refine ⟨a, b, c, d, e, L.map fun y => (j y.1, j ∘ y.2), fun y hy => ?_, fun g hg => ?_⟩
    · obtain ⟨y, hz, rfl⟩ := List.mem_map.1 hy
      obtain ⟨p, q, r, s⟩ := h1 y hz
      refine ⟨?_, fun h hh => by simp [q h hh], fun g hg h hh => by simp [r g hg h hh], fun g hg h hh u hu => by simp [s g hg h hh u hu]⟩
      exact (Subring.closure_le (t := (Subring.closure _).comap j)).2 (fun a ha => Subring.subset_closure (j.toMonoidHom.isOfFinOrder ha)) p
    · show j (D.W x g) = _
      rw [h2 g hg, map_list_sum, List.map_map, List.map_map]
      simp [Function.comp_def]
  rintro r l Φ d ⟨W', h1, h2, h3, h4, h5⟩
  have e : ∀ x δ, bx X ⟨D.T, D.N, D.c, D.i, D.J, fun x g => j (D.W x g), D.z, D.t, D.M⟩ r (fun x => j ∘ W' x) x δ = j (bx X D r W' x δ) := fun x δ => by
    simp only [bx, wt, apply_ite j, map_div₀, map_natCast, map_zero, Function.comp]
  refine ⟨⟨fun x => j ∘ W' x, fun x hx c hc κ hκ γ γ' a b => congrArg j (h1 x hx c hc κ hκ γ γ' a b), h2, h3, fun x hx => ⟨fun u h hh => ?_, ?_⟩, fun u c hu hc => ?_⟩, ?_⟩
  · simp only [e, ((h4 x hx).1 u h hh).1, ((h4 x hx).1 u h hh).2, and_self]
  · simpa only [e, map_ne_zero] using (h4 x hx).2
  · simp only [e, Function.comp, h5 u c hu hc, apply_ite j, map_prod, map_zero]
  · simp only [Tr, TwistedKernelTrace, DegreeClassIntegral, map_finsum_coefficients, map_div₀, map_natCast, kr_comp_eq_map_kr]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
