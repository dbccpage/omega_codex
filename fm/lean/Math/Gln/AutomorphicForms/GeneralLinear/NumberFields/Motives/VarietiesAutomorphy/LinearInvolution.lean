import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.LefschetzSteps

open MvPolynomial RamanujanBound RamanujanBound.Variety GaussianVarieties Matrix

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
variable {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {X : Variety A} {P : Factor} {B B' : Matrix P.Var P.Var A}

theorem Stable.aeval (s : Stable P B) {C : Type} [CommRing C] [Algebra A C] {x : P.Var → C} (h : ∀ f ∈ P.eqs, aeval x f = 0) :
    ∀ f ∈ P.eqs, aeval (fun a => ∑ b, B a b • x b) f = 0 := fun f m => by
  have ev (y : P.Var → C) (g : MvPolynomial P.Var ℤ) : MvPolynomial.aeval y (MvPolynomial.map (Int.castRingHom A) g) = MvPolynomial.aeval y g := by
    induction g using MvPolynomial.induction_on <;> simp_all
  have z : MvPolynomial.aeval x (Count.subst B (MvPolynomial.map (Int.castRingHom A) f)) = 0 :=
    (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := A) x))).2 (by rintro _ ⟨g, k, rfl⟩; exact (ev x g).trans (h g k)) (s.mem f m)
  rw [Count.aeval_subst, ev] at z
  refine .trans ?_ z
  congr 2 with a
  simp [mulVec, dotProduct, Algebra.smul_def]

theorem sum_sum {C : Type} [AddCommMonoid C] [Module A C] (B B' : Matrix P.Var P.Var A) (x : P.Var → C) (a) : ∑ b, B a b • ∑ c, B' b c • x c = ∑ c, (B * B') a c • x c := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_one {C : Type} [AddCommMonoid C] [Module A C] (x : P.Var → C) (a) : ∑ c, (1 : Matrix P.Var P.Var A) a c • x c = x a := by
  simp [one_apply]

variable (e : Embedded X ⟨fun _ : ι => P, fun _ => true⟩)

theorem exists_lin (s : Stable P B) : ∃ β, IsLin e B β := by
  let S (k : ι) : X.System P.Var := {
    deg := (e.system k).deg
    val a := ∑ b, B a b • (e.system k).val b
    mem a := sum_mem fun b _ => Submodule.smul_mem _ _ ((e.system k).mem b)
    irr_le := (e.system k).irr_le.trans <| Ideal.radical_mono <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun a => by
      rw [← sum_one (A := A) (e.system k).val a, ← s.sq, ← sum_sum]
      exact sum_mem fun b _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨b, rfl⟩) }
  refine ⟨e.lift S fun k => s.aeval (e.aeval_system k), inferInstance, e.degree.surjective.forall.2 fun g => (e.lift_degree ..).trans ?_, fun k a => (e.lift_reduce ..).trans (aeval_X ..)⟩
  simp only [S, Embedded.system, ← map_zsmul, ← map_sum]
  congr 1 with i
  simp [Pi.single_apply]

variable {e} {β β' : Map X X}

theorem IsLin.unique (h : IsLin e B β) (h' : IsLin e B β') : β = β' :=
  have := h.linear; have := h'.linear
  e.hom_ext (fun v => (h.val v.1 v.2).trans (h'.val v.1 v.2).symm) fun _ => (h.deg _).trans (h'.deg _).symm

variable (e) in
theorem IsLin.id : IsLin e 1 (.id X) := ⟨inferInstance, fun _ => rfl, fun k a => (sum_one (A := A) (e.system k).val a).symm⟩

theorem IsLin.comp (h : IsLin e B β) (h' : IsLin e B' β') : IsLin e (B * B') (β.comp β') :=
  have := h.linear; have := h'.linear
  ⟨inferInstance, fun g => (congrArg β'.deg (h.deg g)).trans (h'.deg g), fun k a => (congrArg β'.alg (h.val k a)).trans <| by
    rw [map_sum, ← sum_sum]
    exact Finset.sum_congr rfl fun b _ => (map_smul ..).trans (congrArg _ (h'.val k b))⟩

theorem IsLin.sq (h : IsLin e B β) (s : B * B = 1) : β.comp β = .id X := (h.comp h).unique (s ▸ .id e)

theorem s_lin : St_lin := fun _ _ _ _ _ _ _ e => ⟨fun _ => exists_lin e, fun _ _ _ => IsLin.unique, .id e, fun _ _ _ _ => .comp⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
