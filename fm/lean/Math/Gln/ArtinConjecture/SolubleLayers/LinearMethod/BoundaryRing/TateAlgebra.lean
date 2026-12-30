import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateBall
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars
variable {p : ℕ} [hp : Fact p.Prime] {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C]
  [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] {f g : Chars G C → C}
  {X U : Set (Chars G C)} {ϖ : C}

omit [IsAlgClosed C] [CompleteSpace C] [IsUltrametricDist C] in
theorem mem_tateAlg (hU : Affinoid U) {f : U → C} :
    f ∈ tateAlg U ↔ ∃ F : Chars G C → C, Approx U F ∧ ∀ χ : U, f χ = F χ := Tate.mem_iff hU

variable (p) in
def Indep (a b : G) : Prop := ∃ l m : G →ₜ* Multiplicative ℚ_[p], (l a).toAdd * (m b).toAdd ≠ (l b).toAdd * (m a).toAdd

include hp
variable [IsMulTorsionFree G]

section Ball
variable (G) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
include h0 h1

theorem tateAlg.isDomain : IsDomain (tateAlg (ball C (.univ : Set G) ‖ϖ‖)) := have := Tate.isRad h0 h1; inferInstance
theorem tateAlg.isNoetherianRing : IsNoetherianRing (tateAlg (ball C (.univ : Set G) ‖ϖ‖)) := have := Tate.isRad h0 h1; inferInstance
theorem tateAlg.ufd : UniqueFactorizationMonoid (tateAlg (ball C (.univ : Set G) ‖ϖ‖)) := have := Tate.isRad h0 h1; inferInstance

variable {G}

theorem tateAlg.mem_radical {I : Ideal (tateAlg (ball C (.univ : Set G) ‖ϖ‖))} {f : tateAlg (ball C (.univ : Set G) ‖ϖ‖)}
    (h : ∀ χ, (∀ a ∈ I, a.1 χ = 0) → f.1 χ = 0) : f ∈ I.radical := have := Tate.isRad h0 h1; (Tate.good G C ‖ϖ‖).mem_radical h

theorem Approx.exists_max [Finite ι] {f : ι → Chars G C → C} (h : ∀ i, Approx (ball C .univ ‖ϖ‖) (f i)) :
    ∃ χ ∈ ball C .univ ‖ϖ‖, ∀ i, ∀ ψ ∈ ball C .univ ‖ϖ‖, ‖f i ψ‖ ≤ ‖f i χ‖ := by
  have := Tate.isRad h0 h1
  obtain ⟨χ, k⟩ := (Tate.main G C ‖ϖ‖).2.1 fun i => Tate.res (h i)
  exact ⟨χ, χ.2, fun i ψ a => k i ⟨ψ, a⟩⟩

theorem Approx.dvd_of_norm_le (hf : Approx (ball C .univ ‖ϖ‖) f) (hg : Approx (ball C .univ ‖ϖ‖) g) {M : ℝ}
    (h : ∀ χ ∈ ball C .univ ‖ϖ‖, ‖f χ‖ ≤ M * ‖g χ‖) :
    ∃ q : Chars G C → C, Approx (ball C .univ ‖ϖ‖) q ∧ ∀ χ ∈ ball C .univ ‖ϖ‖, f χ = g χ * q χ := 
  have := Tate.isRad h0 h1
  Tate.of_dvd (hf := hf) (hg := hg) (affinoid_ball h1) (Tate.dvd_of_norm_le fun χ => h χ χ.2)

end Ball

theorem Hol.dvd_of_norm_le (hf : Hol f) (hg : Hol g) (h : ∀ U, Affinoid U → ∃ M : ℝ, ∀ χ ∈ U, ‖f χ‖ ≤ M * ‖g χ‖) :
    ∃ q : Chars G C → C, Hol q ∧ ∀ χ, f χ = g χ * q χ := 
  Tate.dvd_of_balls hf hg fun r _ => (h _ (Tate.aff G C r)).elim fun _ h => Tate.dvd_of_norm_le fun χ => h χ χ.2

variable (G C) in
theorem isIntegrallyClosed_holAlg : IsIntegrallyClosed (holAlg G C C) := by
  have := isDomain_holAlg G C
  refine Tate.isIntegrallyClosed_of fun a b h => ?_
  obtain ⟨q, hq, e⟩ := Tate.dvd_of_balls a.2 b.2 fun r _ => h _ _ (Tate.resHom_injective G C r)
  exact ⟨⟨q, hq⟩, Subtype.ext (funext e)⟩

theorem Hol.logForm_dvd (hf : Hol f) (c : G →₀ C) (k : C) (h : ∀ χ, logForm c χ = k → f χ = 0) :
    ∃ q : Chars G C → C, Hol q ∧ ∀ χ, f χ = (logForm c χ - k) * q χ := by
  by_cases! n : ∀ η, logForm c η = 0
  · refine ⟨_, (Hol.const (-k⁻¹)).mul hf, fun χ => ?_⟩
    obtain rfl | k0 := eq_or_ne k 0
    exacts [by simp [h χ (n χ)], by simp [n, k0]]
  obtain ⟨η, n⟩ := n
  refine Tate.dvd_of_balls (g := fun χ => logForm c χ - k) hf ((hol_logForm p c).sub (.const k)) fun r _ => ?_
  obtain ⟨m, hm⟩ := (Tate.good G C r).dvd_pow (g := Tate.form r c k) (f := Tate.res (hf _ (Tate.aff G C r)))
    fun χ e => h χ.1 (sub_eq_zero.1 ((Tate.pt_form c k χ).symm.trans e))
  exact (Tate.squarefree_form (r := r) n k).isRadical m _ hm

theorem HolOn.hol {V : Type} [NormedAddCommGroup V] [NormedSpace C V] {f : Chars G C → V} (h : HolOn .univ f) : Hol f := fun U hU => by
  obtain ⟨r, _, k⟩ := Tate.exists_subset hU
  have hB := Tate.aff G C r
  let I : Ideal (tateAlg (ball C (.univ : Set G) r)) :=
    { carrier := {a | ∃ g : Chars G C → V, Approx (ball C .univ r) g ∧ ∀ χ, Tate.pt χ a • f χ = g χ}
      zero_mem' := ⟨_, .const 0, by simp⟩
      add_mem' := fun ⟨_, h, e⟩ ⟨_, k, e'⟩ => ⟨_, h.add k, by simp [add_smul, e, e']⟩
      smul_mem' := fun c _ ⟨_, h, e⟩ => by
        obtain ⟨c, hc, rfl⟩ := Tate.exists_res hB c
        exact ⟨_, hc.smul hB h, by simp [mul_smul, e]⟩ }
  obtain ⟨g, hg, e⟩ : 1 ∈ I := I.eq_top_iff_one.1 <| by_contra fun n => by
    obtain ⟨χ, z⟩ := (Tate.good G C r).exists_point n
    obtain ⟨a, b, ha, hb, n, e⟩ := h _ hB χ ⟨trivial, χ.2⟩
    exact n (z (Tate.res hb) ⟨a, ha, fun ψ => e ψ ⟨trivial, ψ.2⟩⟩)
  exact (hg.mono k).congr fun χ a => (e ⟨χ, k a⟩).symm.trans (one_smul C _)

theorem Hol.inv (hf : Hol f) (h : ∀ χ, f χ ≠ 0) : Hol fun χ => (f χ)⁻¹ := HolOn.hol fun U hU χ _ =>
  ⟨_, f, .const 1, hf U hU, h χ, fun ψ _ => mul_inv_cancel₀ (h ψ)⟩

theorem Hol.norm_eq (hf : Hol f) (h : ∀ χ, f χ ≠ 0) (χ ψ : Chars G C) : ‖f χ‖ = ‖f ψ‖ := by
  obtain ⟨r, _, k⟩ := Tate.exists_subset ((Affinoid.singleton χ).union (.singleton ψ))
  obtain ⟨η, H⟩ := (Tate.main G C r).2.1 ![Tate.res (hf _ (Tate.aff G C r)), Tate.res (hf.inv h _ (Tate.aff G C r))]
  have e (χ) (a : χ ∈ ball C .univ r) : ‖f χ‖ = ‖f η‖ := (H 0 ⟨χ, a⟩).antisymm (by simpa [inv_le_inv₀, h] using H 1 ⟨χ, a⟩)
  rw [e χ (k (.inl rfl)), e ψ (k (.inr rfl))]

theorem HolOn.hartogs (hf : HolOn X f) (h : ∀ U, Affinoid U → ∃ s : Finset (G × G × Chars G C),
      ∀ χ ∈ U, χ ∉ X → ∃ x ∈ s, Indep p x.1 x.2.1 ∧ χ x.1 = x.2.2 x.1 ∧ χ x.2.1 = x.2.2 x.2.1) :
    ∃ F : Chars G C → C, Hol F ∧ ∀ χ ∈ X, F χ = f χ := by
  have ex {a b : G} (h : Indep p a b) : ∃ η : Chars G C, logForm (.single a 1) η ≠ 0 ∧ logForm (.single b 1) η = 0 := by
    obtain ⟨l, m, h⟩ := h
    obtain ⟨η, k⟩ := exists_char_padicLog_eq (l := fun g => algebraMap ℚ_[p] C ((l g).toAdd * (m b).toAdd - (l b).toAdd * (m g).toAdd))
      ((continuous_algebraMap _ _).comp (((continuous_toAdd.comp l.continuous).mul continuous_const).sub
        (continuous_const.mul (continuous_toAdd.comp m.continuous)))) fun _ _ => by simp; ring
    refine ⟨η, ?_, by simp [(k b).1]⟩
    rwa [logForm_single, one_mul, (k a).1, map_ne_zero, sub_ne_zero]
  refine Tate.hartogs hf fun r _ => ?_
  obtain ⟨s, hs⟩ := h _ (Tate.aff G C r)
  let u (a : G) (χ : Chars G C) := Tate.form r (.single a 1) (logForm (.single a 1) χ)
  refine .of_relPrime s (fun x => u x.1 x.2.2) (fun x => u x.2.1 x.2.2) fun χ n => ?_
  obtain ⟨x, hx, ⟨l, m, i⟩, e, e'⟩ := hs χ χ.2 n
  obtain ⟨η, h1, h2⟩ := ex ⟨l, m, i⟩
  obtain ⟨η', h3, -⟩ := ex ⟨l, m, i.symm⟩
  exact ⟨x, hx, Tate.isRelPrime_form h1 h2 h3 _ _, by simp [u, Tate.pt_form, e, e']⟩

end ArtinSoluble.L.Chars
