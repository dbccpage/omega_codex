import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Action
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Matrix Submodule
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
theorem holdsOffThinSet_pullback {W : Type} [Group W] [TopologicalSpace W] {ω : Pt p W → Pt p V} (tr : ∀ φ ∈ BoundedCharacterFunctions p V, φ ∘ ω ∈ BoundedCharacterFunctions p W) (c : ∀ Ψ : Pt p W, Continuous Ψ → Continuous (ω Ψ))
    (s : ∀ ψ : Pt p V, Continuous ψ → ∃ Ψ : Pt p W, Continuous Ψ ∧ ω Ψ = ψ) {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (ω Ψ) := by
  obtain ⟨φ, f, ⟨ψ, -, d, n⟩, w⟩ := h
  obtain ⟨Ψ, e, rfl⟩ := s ψ d
  exact ⟨_, tr φ f, ⟨Ψ, trivial, e, n⟩, fun χ _ k o => w _ trivial (c _ k) o⟩
theorem exists_isInvariantSectionGraph_two_by_two {N : Set (V → V)} {ψ χ : Pt p V} {A Y : Submodule ℂ_[p] (V → ℂ_[p])} (cψ : Continuous ψ) (cχ : Continuous χ) (hN : ∀ k ∈ N, ∀ y, (ψ * χ) (k y) = (ψ * χ) y) (s : IsStableCocycleSubmodule N χ Y)
    (h : HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) Y (TwistedCoboundaries (ψ * χ))) {g} (m : g ∈ A) (f : ∀ k ∈ N, g ∘ k = g) : ∃ M, IsInvariantSectionGraph (fun x => !![χ x, 0; χ x * g x, χ x * ψ x]) N 0 Y M := by
  obtain ⟨S, h⟩ := h
  replace h := h g m
  let P : Fin 2 → (V → Fin 2 → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p] := fun i => LinearMap.pi fun x => .proj i ∘ₗ .proj (φ := fun _ => Fin 2 → ℂ_[p]) x
  have e : ∀ b, b ∈ Y.comap (P 0) ⊓ (TwistedCoboundaries (ψ * χ)).comap (P 1 - S g ∘ₗ P 0) ↔ (b · 0) ∈ Y ∧ (b · 1) - S g (b · 0) ∈ TwistedCoboundaries (ψ * χ) := fun _ => .rfl
  have b0 := s.1 (sub_one_mem_coboundaries₂ χ)
  refine ⟨Y.comap (P 0) ⊓ (TwistedCoboundaries (ψ * χ)).comap (P 1 - S g ∘ₗ P 0), ?_, fun b n => subset_span ?_, fun c => ⟨fun n => ⟨fun x => ![c x, S g c x], (e _).2 ⟨n, ?_⟩, rfl⟩, ?_⟩, fun b n => ⟨fun o => ?_, fun k l => (e _).2 ?_⟩⟩
  · rintro b ⟨a, q⟩
    rw [e]
    have : (b · 0) = a 0 • (⇑χ - 1) := by
      subst q; ext x; simp [dotProduct, Fin.sum_univ_two]; ring
    rw [this, map_smul]
    refine ⟨smul_mem _ _ b0, ?_⟩
    convert sub_mem (smul_mem _ (a 1) (sub_one_mem_coboundaries₂ (ψ * χ))) (smul_mem _ (a 0) ((h _ b0).2.2.1 rfl)) using 1
    subst q; ext x; simp [dotProduct, Fin.sum_univ_two]; ring
  · obtain ⟨n, o⟩ := (e _).1 n
    obtain ⟨t, o⟩ := mem_bc_iff_smul.1 o
    obtain ⟨z1, z2⟩ := mem_continuousTwistedCocycles_iff₂.1 (s.2.1 n)
    obtain ⟨r1, r2⟩ := (h _ n).1
    have q : ∀ x, b x 1 = t * (ψ x * χ x - 1) + S g (b · 0) x := fun x => (eq_add_of_sub_eq (congrFun o x).symm)
    refine ⟨continuous_pi (Fin.forall_fin_two.2 ⟨z1, Continuous.congr (by fun_prop) fun x => (q x).symm⟩), fun x y => funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using z2 x y
    · simp [dotProduct, Fin.sum_univ_two, q, r2]; ring
  · convert zero_mem (TwistedCoboundaries (ψ * χ)) using 1
    exact sub_self _
  · rintro ⟨b, n, rfl⟩; exact n.1
  · obtain ⟨t, q⟩ := mem_bc_iff_smul.1 ((e _).1 n).2
    rw [o, map_zero, sub_zero] at q
    refine ⟨![0, t], funext fun x => funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using (congrFun o x).symm
    · rw [← show t * (ψ x * χ x - 1) = b x 1 from congrFun q x]; simp; ring
  · obtain ⟨n, o⟩ := (e _).1 n
    refine ⟨s.2.2 k l _ n, ?_⟩
    have r := ((h _ n).2.2.2 k l).1
    rw [f k l] at r
    rw [← comp_eq_self_of_mem_bc (hN k l) o] at o
    convert sub_mem o r using 1
    ext x; simp; rfl
end
theorem x1_of : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist → SplittingSymmetries → P1 → OrthogonalIsFixed → X1 := by
  rintro ⟨-, kp, ks, ke, -⟩ sw p1 zf p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ k1 k2 U₀ k3 k4 Y m pe ym tt X n px xl U le o
  replace ke := (ke p Q g a b G₀ h1 h2 h3 h4 h5 E κ k1 k2 U₀ k3 k4 U le o).2
  replace sw := sw p Q g a b G₀ h1 h2 h3 h4 h5 E κ k1 k2 U₀ k3 k4 U le o
  replace p1 := p1 p Q g a b G₀ h1 h2 h3 h4 h5 E κ k1 k2 U₀ k3 k4 U le o Y m pe (ym U le o).1
  replace zf := zf p Q g a b G₀ h1 h2 h3 h4 h5 E κ k1 k2 U₀ k3 k4 Y m pe ym tt X n px xl U le o
  obtain ⟨sa, st⟩ := (pe.1.2 U le o).1
  have bl : ∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ Y U ψ := fun ψ _ => by rw [← sa]; exact le_sup_left
  replace ks := ((ks p Q g a b G₀ h1 h2 h3 h4 h5 U (uc p U) (Y U) o (fun _ _ => rfl) bl).2.2.2 _ sa sa).2.1
  generalize κ.range = G at *
  obtain ⟨h, x, θ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  have := (ub_of_uv h2 u).1
  have fv := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U U o o).2.1
  obtain ⟨_, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U (fv_holds₂ (ub_of_uv h2 u))
  obtain ⟨_, ⟨_, -⟩, -, -, -, tr⟩ := boundedRingNoetherianFactorial_holds p _ fv
  obtain ⟨J, -, kq⟩ := kp p Q g a b G₀ h1 h2 h3 h4 h5 U h x θ (U × U) u fv ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _))
    ⟨(·, 1), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩
  replace kq := fun (ψ ω : Pt p U) (c : Continuous ψ) (d : Continuous ω) e => ((kq ⟨ψ.coprod ω, c.fst'.mul d.snd'⟩ ψ ω (ψ.coprod_comp_inl ω).symm (ψ.coprod_comp_inr ω).symm).2 e).1
  obtain ⟨O₀, l₀, c₀⟩ := exists_le_cr_of_proP h2 h3 ⟨U, o⟩
  obtain ⟨r, er, hr⟩ := (ke O₀ l₀ c₀).2.2 _ le_rfl
  have ev : HoldsForDeepGroups p G U (· ⊆ rs (HomologyTrivialStabilizer p G U) U) := ⟨O₀, 0, c₀, fun O l d _ c k ⟨s, t, w⟩ => ⟨s, (ke O (l.trans l₀) c).1 (dr_le_self d t), w⟩⟩
  refine ev_mono₃ (ev_and₂ (ev_and₂ ev st) (ev_and₂ p1 zf)) fun N ⟨⟨hN, st⟩, p1, zf⟩ => ?_
  have fx : ∀ ψ : Pt p U, Continuous ψ → ∀ k ∈ N, ∀ y, ψ (k y) = ψ y := fun ψ c k t => by obtain ⟨k, rfl⟩ := er.le (hN t); exact (hr k).2.2 ψ c
  have nz : ∀ (ψ : Pt p U) y, ψ y ≠ 0 := fun ψ y => ((Group.isUnit y).map ψ).ne_zero
  let L : Pt p (U × U) → Pt p U := (·.comp (.inl _ _))
  let R : Pt p (U × U) → Pt p U := (·.comp (.inr _ _))
  let ω : Pt p (U × U) → Pt p (U × U) := fun Ψ => (invMonoidHom.comp (L Ψ * R Ψ)).coprod (R Ψ)
  have cL : ∀ Ψ : Pt p (U × U), Continuous Ψ → Continuous (L Ψ) := fun Ψ c => c.comp (.prodMk_left 1)
  have cR : ∀ Ψ : Pt p (U × U), Continuous Ψ → Continuous (R Ψ) := fun Ψ c => c.comp (.prodMk_right 1)
  have cA : ∀ Ψ : Pt p (U × U), Continuous Ψ → Continuous (invMonoidHom.comp (L Ψ * R Ψ) : Pt p U) := fun Ψ c => ((cL Ψ c).mul (cR Ψ c)).inv₀ (nz (L Ψ * R Ψ))
  have cω : ∀ Ψ : Pt p (U × U), Continuous Ψ → Continuous (ω Ψ) := fun Ψ c => (cA Ψ c).fst'.mul (cR Ψ c).snd'
  have tL := fun {T} => holdsOffThinSet_pullback (R := T) (tr U (·, 1) L 1 (.const 1) (by fun_prop) fun _ _ => (mul_one _).symm) cL fun ψ c => ⟨ψ.comp (.fst _ _), c.fst', rfl⟩
  have tR := fun {T} => holdsOffThinSet_pullback (R := T) (tr U (1, ·) R 1 (.const 1) (by fun_prop) fun _ _ => (mul_one _).symm) cR fun ψ c => ⟨ψ.comp (.snd _ _), c.snd', rfl⟩
  have tω := fun {T} => holdsOffThinSet_pullback (R := T) (tr (U × U) (fun y => ((y.1, 1) * (1, y.1))⁻¹ * (1, y.2)) ω 1 (.const 1) (by fun_prop) fun Ψ y => by rw [map_mul, map_inv, map_mul]; exact (mul_one _).symm) cω fun Ψ c =>
    ⟨ω Ψ, cω Ψ c, by
      conv_rhs => rw [← Ψ.coprod_unique]
      simp only [ω, L, R, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]
      congr 1; ext y; have := nz (R Ψ) y; simp only [R] at this; simp only [MonoidHom.comp_apply (g := invMonoidHom), MonoidHom.mul_apply, invMonoidHom_apply]; field_simp⟩
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (tL (Th_and_of_isDomain (holdsOffThinSet_ne_one_of_universal u) ks)) (tR (holdsOffThinSet_ne_one_of_universal u))) (tω (Th_and_of_isDomain (tL (holdsOffThinSet_ne_one_of_universal u)) p1))) fun Ψ _ c ⟨⟨⟨n1, ks⟩, n2⟩, n3, p1⟩ ψ χ e1 e2 v mv => ?_
  have cψ := cL Ψ c
  have cχ := cR Ψ c
  have cα := cA Ψ c
  replace p1 := p1 _ _ (MonoidHom.coprod_comp_inl _ _).symm (MonoidHom.coprod_comp_inr _ _).symm
  simp only [ω, L, MonoidHom.coprod_comp_inl] at n3
  simp only [L, R] at *
  rw [← e1, ← e2] at *
  have e : χ * invMonoidHom.comp (ψ * χ) * ψ = 1 := by
    ext y; have := nz ψ y; have := nz χ y; simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, invMonoidHom_apply, MonoidHom.one_apply]; field_simp
  generalize invMonoidHom.comp (ψ * χ) = α at *
  have sz : IsStableCocycleSubmodule N α (ContinuousTwistedCocycles α) := ⟨span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc cα), le_rfl, fun k t d w => by
    obtain ⟨k, rfl⟩ := er.le (hN t)
    exact mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 w).1.comp (hr k).1, fun y z => by simp [(mem_continuousTwistedCocycles_iff₂.1 w).2, (hr k).2.2 α cα]⟩⟩
  have s1 := splitting_swap (fun k t y => ⟨fx α cα k t y, fx χ cχ k t y⟩) sz (st χ cχ) p1 n3
  rw [mul_comm α] at s1
  have s2 := (sw N hN χ α ψ _ _ _ cχ cα n3 n1 e (st χ cχ) sz (st _ (cχ.mul cα)) s1).2
  rw [← ks.2.2 _ e, kq α (χ * ψ) cα (cχ.mul cψ) (by rw [← e, ← mul_assoc, mul_comm α]), mul_comm χ] at s2
  have sp : IsStableCocycleSubmodule N ψ (pp (Y U) ψ) := ⟨le_sup_left, by rw [ks.2.2 _ e]; exact span_le.2 fun _ w => w.1, fun k t d w => ((zf ψ cψ).2 d w k t).symm ▸ w⟩
  exact exists_isInvariantSectionGraph_two_by_two cψ cχ (fx _ (cψ.mul cχ)) (st χ cχ) (splitting_swap (fun k t y => ⟨fx χ cχ k t y, fx ψ cψ k t y⟩) (st χ cχ) sp s2 n2) mv ((zf ψ cψ).2 v mv)
end ProPGrothendieck.VirtuallySolubleAction
