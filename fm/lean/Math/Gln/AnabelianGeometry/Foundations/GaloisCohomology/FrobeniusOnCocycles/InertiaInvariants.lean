import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Part06
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InertiaInvariants
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
open FrobeniusOnCocyclesPart06
def IsInertiaFixedVector (H : Subgroup (GK K)) (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (s : ClosureValuationSubring K) (v : Fin d → PadicAlgClosure₃ l) : Prop := ∀ g ∈ H, InertAt g s → f g *ᵥ v = v
variable {z : GK K → Fin d → PadicAlgClosure₃ l} {v : Fin d → PadicAlgClosure₃ l} {u τ : GK K}
theorem dd (w : Fin d → PadicAlgClosure₃ l) : (du f g *ᵥ w) ⬝ᵥ v = w ⬝ᵥ f g⁻¹ *ᵥ v := by rw [du, mulVec_transpose, dotProduct_mulVec]
theorem in_inv (h : InertAt g s) : InertAt g⁻¹ s := mem_inertiaGroupAt_iff.1 (inv_mem (mem_inertiaGroupAt_iff.2 h))
theorem inertAt_conj_of_act (h : InertAt g (act u s)) : InertAt (u⁻¹ * g * u) s := by simpa [act_inv] using inert_conj u⁻¹ h
theorem isInertiaFixedVector_of_act (h : IsMultiplicativeOn₄ H f) (hl : H₁ ≤ H) (hu : u ∈ H) (hn : ∀ h ∈ H₁, u * h * u⁻¹ ∈ H₁) (hv : IsInertiaFixedVector H₁ f (act u s) v) : IsInertiaFixedVector H₁ f s (f u⁻¹ *ᵥ v) := fun g hg hi => by
  conv_rhs => rw [← hv _ (hn g hg) (inert_conj u hi)]
  rw [mulVec_mulVec, mulVec_mulVec, ← h.2 _ (hl hg) _ (H.inv_mem hu), ← h.2 _ (H.inv_mem hu) _ (hl (hn g hg))]
  simp [mul_assoc]
theorem fv_mulVec_of_fv_act (h : IsMultiplicativeOn₄ H f) (hu : u ∈ H) (hv : IsInertiaFixedVector H f (act u s) v) : IsInertiaFixedVector H f s (f u⁻¹ *ᵥ v) :=
  isInertiaFixedVector_of_act h le_rfl hu (fun _ k => H.mul_mem (H.mul_mem hu k) (H.inv_mem hu)) hv
theorem cj (hz : z ∈ GeometricCocycles₂ p H Z f) (hu : u ∈ GeometricGaloisSubgroup₇ p H) (hg : g ∈ GeometricGaloisSubgroup₇ p H) (e : f g⁻¹ *ᵥ v = v) : z (u⁻¹ * g * u) ⬝ᵥ f u⁻¹ *ᵥ v = z g ⬝ᵥ v := by
  have z4 := (mem_geometricCocycles.1 hz).2.2.2
  have := z4 _ hu _ (mul_mem (mul_mem (inv_mem hu) hg) hu)
  rw [show u * (u⁻¹ * g * u) = g * u by group, z4 _ hg _ hu] at this
  have := congrArg (· ⬝ᵥ v) this
  simp only [add_dotProduct, dd, e] at this
  rw [add_comm] at this
  exact (add_left_cancel this).symm
theorem ad (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (hl : H₁ ≤ H) (hz : z ∈ GeometricCocycles₂ p H Z f) (hv : IsInertiaFixedVector H₁ f s v) : ContinuousOn (fun g => z g ⬝ᵥ v) (H₁ ⊓ InertiaGroupAt s : Subgroup _) ∧
    ∀ g ∈ H₁ ⊓ InertiaGroupAt s, ∀ h ∈ H₁ ⊓ InertiaGroupAt s, z (g * h) ⬝ᵥ v = z g ⬝ᵥ v + z h ⬝ᵥ v := by
  have m : ∀ g ∈ H₁ ⊓ InertiaGroupAt s, g ∈ GeometricGaloisSubgroup₇ p H := fun g hg => ge_in hB hs (mem_inertiaGroupAt_iff.1 hg.2) (hl hg.1)
  exact ⟨(continuous_id.dotProduct continuous_const).comp_continuousOn ((mem_geometricCocycles.1 hz).1.mono m), fun g hg h hh => by
    rw [(mem_geometricCocycles.1 hz).2.2.2 _ (m g hg) _ (m h hh), add_dotProduct, dd, hv _ (H₁.inv_mem hg.1) (in_inv (mem_inertiaGroupAt_iff.1 hg.2))]⟩
theorem van (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (h : IsMultiplicativeOn₄ H f) (hs : s ≠ ⊤) (hτ : τ ∈ H ⊓ InertiaGroupAt s) (hw : ∀ k, ∃ w ∈ GeometricCocycles₂ p H Z f, ∀ v, IsInertiaFixedVector H f s v → w τ ⬝ᵥ v = v k)
    (hz : z ∈ GeometricCocycles₂ p H Z f) (h0 : ∀ v, IsInertiaFixedVector H f s v → z τ ⬝ᵥ v = 0) (hu : u ∈ GeometricGaloisSubgroup₇ p H) (hv : IsInertiaFixedVector H f (act u s) v) (hg : g ∈ H) (hi : InertAt g (act u s)) : z g ⬝ᵥ v = 0 := by
  rw [← cj hz hu (ge_in hB (act_ne u hs) hi hg) (hv _ (H.inv_mem hg) (in_inv hi))]
  have hv' := fv_mulVec_of_fv_act h hu.1 hv
  generalize f u⁻¹ *ᵥ v = v at hv'
  obtain ⟨t, ht⟩ := f6_holds l p ka K hB H s hH hs
  have k := fun z (hz : z ∈ GeometricCocycles₂ p H Z f) => (ht _ (ad hB hs le_rfl hz hv').1 (ad hB hs le_rfl hz hv').2).1
  obtain ⟨c, hc⟩ := k z hz
  rcases mul_eq_zero.1 ((hc τ hτ).symm.trans (h0 v hv')) with e | e
  · simpa [e] using hc (u⁻¹ * g * u) ⟨H.mul_mem (H.mul_mem (H.inv_mem hu.1) hg) hu.1, mem_inertiaGroupAt_iff.2 (inertAt_conj_of_act hi)⟩
  · rw [show v = 0 from funext fun j => ?_, dotProduct_zero]
    obtain ⟨w, w1, w2⟩ := hw j
    obtain ⟨c, hc⟩ := k w w1
    simpa [e, w2 v hv'] using hc τ hτ
theorem wt (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤) (hτ : τ ∈ H ⊓ InertiaGroupAt s) (hz : z ∈ GeometricCocycles₂ p H Z f) (hv : IsInertiaFixedVector H f s v) (ha : a ∈ H) (hf : Fr p a s n) :
    z τ ⬝ᵥ v = (p : PadicAlgClosure₃ l) ^ n * z (a⁻¹ * τ * a) ⬝ᵥ v := by
  obtain ⟨t, ht⟩ := f6_holds l p ka K hB H s hH hs
  have := (ht _ (ad hB hs le_rfl hz hv).1 (ad hB hs le_rfl hz hv).2).2 a ha n hf (a⁻¹ * τ * a) ⟨H.mul_mem (H.mul_mem (H.inv_mem ha) hτ.1) ha,
    mem_inertiaGroupAt_iff.2 (inertAt_conj_of_act (by rw [act_iff.2 hf.2.1]; exact mem_inertiaGroupAt_iff.1 hτ.2))⟩
  simpa [mul_assoc] using this
theorem par (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) : ∃ (m : ℕ) (o : Fin m → PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)), Function.Injective o ∧
    (∀ x, x ∈ Set.range o ↔ x.out ≠ ⊤ ∧ below x.out ∈ Z) ∧ (∀ s, s ≠ ⊤ → below s ∈ Z → ∃ j, ∃ b ∈ GeometricGaloisSubgroup₇ p H, act b (o j).out = s) ∧
    ∀ i, (o i).out ≠ ⊤ ∧ below (o i).out ∈ Z ∧ ∀ j, ∀ g ∈ GeometricGaloisSubgroup₇ p H, act g (o i).out = (o j).out → i = j := by
  obtain ⟨m, o, hi, ho'⟩ := (finite_geometric_places_above h1 hB hH hZ).fin_param
  have ho : ∀ x, x ∈ Set.range o ↔ x.out ≠ ⊤ ∧ below x.out ∈ Z := Set.ext_iff.1 ho'
  refine ⟨m, o, hi, ho, fun s a b => ?_, fun i => ⟨((ho _).1 ⟨i, rfl⟩).1, ((ho _).1 ⟨i, rfl⟩).2, fun j g hg e => hi ((o i).out_eq.symm.trans ((mk_eq _).2 ⟨g, hg, e⟩))⟩⟩
  obtain ⟨g, -, e⟩ := (mk_eq (s := s) (mk (GeometricGaloisSubgroup₇ p H) s)).1 rfl
  obtain ⟨j, hj⟩ := (ho (mk _ s)).2 (e ▸ ⟨act_ne g a, by rw [below_act]; exact b⟩)
  exact ⟨j, (mk_eq' _).1 hj.symm⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InertiaInvariants
