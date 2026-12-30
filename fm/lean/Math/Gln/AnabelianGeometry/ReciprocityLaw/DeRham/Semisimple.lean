import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Rational

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Semisimple
open Matrix

variable {k G : Type} [Field k] {n : ℕ} (r : G → Matrix (Fin n) (Fin n) k)

def ActsSemisimply : Prop :=
  ∀ W : Submodule k (Fin n → k), (∀ g, ∀ x ∈ W, r g *ᵥ x ∈ W) →
    ∃ W' : Submodule k (Fin n → k), (∀ g, ∀ x ∈ W', r g *ᵥ x ∈ W') ∧ IsCompl W W'

def TraceNondegenerate : Prop :=
  ∀ (s : Finset G) (c : G → k), (∀ h, ∑ g ∈ s, c g * (r g * r h).trace = 0) → ∑ g ∈ s, c g • r g = 0

variable {r}

theorem actsSemisimply_iff [CharZero k] (hone : ∃ g, r g = 1) (hmul : ∀ g h, ∃ m, r m = r g * r h) :
    ActsSemisimply r ↔ TraceNondegenerate r := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra k (Module.End k (Fin n → k)),
      A.toSubmodule = .span k (Set.range fun g => (r g).toLin') := by
    let S : Submonoid (Module.End k (Fin n → k)) :=
      { carrier := Set.range fun g => (r g).toLin'
        one_mem' := hone.imp fun _ h => (congrArg _ h).trans toLin'_one
        mul_mem' := by
          rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
          exact (hmul g h).imp fun _ h => (congrArg _ h).trans (toLin'_mul _ _) }
    exact ⟨Algebra.adjoin k S, by rw [Algebra.adjoin_eq_span, S.closure_eq]; rfl⟩
  let a (g) : A := ⟨(r g).toLin', hA.ge (Submodule.subset_span ⟨g, rfl⟩)⟩
  have hspan (P : Submodule k (Module.End k (Fin n → k))) (hP : ∀ g, (a g).1 ∈ P) (x : A) : x.1 ∈ P :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hP) (hA.le x.2)
  have hlift (W : Submodule k (Fin n → k)) (hW : ∀ g, ∀ x ∈ W, r g *ᵥ x ∈ W) :
      ∃ U : Submodule A (Fin n → k), U.restrictScalars k = W :=
    ⟨⟨W.toAddSubmonoid, fun y x hx => hspan (W.comap (.applyₗ x)) (hW · x hx) y⟩, rfl⟩
  have hsum (s : Finset G) (c : G → k) : (∑ g ∈ s, c g • a g).1 = (∑ g ∈ s, c g • r g).toLin' := by
    simp [a]
  have htrace (s : Finset G) (c : G → k) (h) :
      LinearMap.trace k _ ((∑ g ∈ s, c g • a g).1 * (a h).1) = ∑ g ∈ s, c g * (r g * r h).trace := by
    rw [hsum, Module.End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq]
    simp [Finset.sum_mul]
  refine ⟨fun h s c hc => ?_, fun h W hW => ?_⟩
  · have : IsSemisimpleModule A (Fin n → k) := (isSemisimpleModule_iff _ _).2 ⟨fun W => by
      obtain ⟨W', hW', h⟩ := h (W.restrictScalars k) fun g _ => W.smul_mem (a g)
      obtain ⟨U, rfl⟩ := hlift W' hW'
      exact ⟨U, (Submodule.isCompl_restrictScalars_iff k).1 h⟩⟩
    rw [← toLin'.map_eq_zero_iff, ← hsum, ZeroMemClass.coe_eq_zero]
    exact Motives.Rational.eq_zero_of_trace_mul A _ <|
      hspan (LinearMap.ker (LinearMap.trace k _ ∘ₗ .mulLeft k _)) fun g => (htrace s c g).trans (hc g)
  have : IsArtinianRing A := .of_finite k A
  have : IsSemisimpleRing A := by
    refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun x hx => ?_)
    obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    have hnil (g) : IsNilpotent (a g * x) := ⟨m, hm.le (Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hx) m)⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hA.le x.2)
    obtain rfl : ∑ g ∈ c.support, c g • a g = x := Subtype.ext (by simpa [a, Finsupp.sum] using hc)
    rw [Ideal.mem_bot, ← ZeroMemClass.coe_eq_zero, hsum, toLin'.map_eq_zero_iff]
    refine h _ _ fun g => ?_
    rw [← htrace, LinearMap.trace_mul_comm]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent ((hnil g).map A.val)).eq_zero
  obtain ⟨U, rfl⟩ := hlift W hW
  obtain ⟨U', hU⟩ := exists_isCompl U
  exact ⟨U'.restrictScalars k, fun g _ => U'.smul_mem (a g),
    (Submodule.isCompl_restrictScalars_iff k).2 hU⟩

theorem TraceNondegenerate.of_transpose (h : TraceNondegenerate fun g => (r g)ᵀ) :
    TraceNondegenerate r := fun s c hc => transpose_injective <| by
  simpa [transpose_sum] using h s c (by simpa only [trace_transpose_mul] using hc)

theorem TraceNondegenerate.map (h : TraceNondegenerate r) (k' : Type) [Field k'] [Algebra k k'] :
    TraceNondegenerate fun g => (r g).map (algebraMap k k') := by
  intro s c hc
  ext i j
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  have hφ (x : k') (y : k) : φ (x * algebraMap k k' y) = φ x * y := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have := h s (fun g => φ (c g)) fun g => by
    simpa only [← Matrix.map_mul, ← AddMonoidHom.map_trace, map_sum, hφ, map_zero]
      using congrArg φ (hc g)
  simpa [Matrix.sum_apply, hφ] using congrFun₂ this i j

theorem ActsSemisimply.of_twisted_dual [CharZero k] [Group G] {m : ℕ} (h : ActsSemisimply r)
    (ρ : G →* GL (Fin m) k) (e : (Fin n → k) ≃ₗ[k] Fin m → k)
    (he : ∀ g, ∃ c : k, c ≠ 0 ∧ ∀ x, e (r g *ᵥ x) = c • (ρ g⁻¹).valᵀ *ᵥ e x) (k' : Type) [Field k']
    [Algebra k k'] : ActsSemisimply fun g => (ρ g).val.map (algebraMap k k') := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  refine (actsSemisimply_iff ⟨1, by simp⟩ fun g h => ⟨g * h, by simp⟩).2 <| .map (.of_transpose <|
    (actsSemisimply_iff ⟨1, by simp⟩ fun g h => ⟨h * g, by simp⟩).1 fun W hW => ?_) k'
  choose c hc he using he
  obtain ⟨W', hW', hW⟩ := h (W.comap e.toLinearMap) fun g x hx =>
    Set.mem_of_eq_of_mem (s := W) (he g x) (W.smul_mem _ (hW _ _ hx))
  refine ⟨W'.map e.toLinearMap, ?_, ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨(c g⁻¹)⁻¹ • r g⁻¹ *ᵥ x, W'.smul_mem _ (hW' _ _ hx), by simp [he, hc]⟩
  · simpa [Submodule.map_comap_eq] using (Submodule.orderIsoMapComap e).isCompl hW

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Semisimple
