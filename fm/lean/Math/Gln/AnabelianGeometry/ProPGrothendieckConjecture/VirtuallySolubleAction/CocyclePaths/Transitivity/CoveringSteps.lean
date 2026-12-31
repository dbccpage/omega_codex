import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Transitivity.CoveringExtension

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V U J : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Fintype J] {n : ℕ}
variable {O K : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [Group K]
section
variable (j : O →* U) (r : K →* MulAut U) (r' : K →* MulAut O) (o : O) (κ : U → O) (t : Fin n → Pt p (U × U) → End ℂ_[p] (O → ℂ_[p])) (φ : Pt p (U × U) → ℂ_[p])
def psU (i : Fin n) (π ω : Pt p U) : End ℂ_[p] (U → ℂ_[p]) := φ (psD π ω) • psX o κ ω ∘ₗ t i (psD π ω) ∘ₗ LinearMap.funLeft _ _ j
structure psB : Prop where
  κ : ∀ y, j (κ y) = y⁻¹ * j o * y
  e : ∀ k y, j (r' k y) = r k (j y)
  hr : ∀ k, Continuous (r k) ∧ ∀ φ : Pt p U, Continuous φ → ∀ y, φ (r k y) = φ y
  hr' : ∀ k, Continuous (r' k)
  cj : Continuous j
  pr : ∀ ψ χ : Pt p U, Continuous ψ → Continuous χ → ψ * χ ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∃ s, IsCupProductPrimitive₂ ψ χ v c s
  th : HoldsOffThinSet (φ · ≠ 0)
  g : ∀ Ψ : Pt p (U × U), Continuous Ψ → φ Ψ ≠ 0 → ∀ ψ χ : Pt p U, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → (ψ (j o) ≠ 1 ∧ χ (j o) ≠ 1 ∧ (ψ * χ) (j o) ≠ 1) ∧
    (∀ i, ∃ v ∈ ContinuousTwistedCocycles ψ, t i Ψ ∈ DirectionSteps (Set.range fun k => ⇑(r' k)) (ψ.comp j) (χ.comp j) (v ∘ j)) ∧ (∀ w ∈ ContinuousTwistedCocycles ψ, DirectionSteps (Set.range fun k => ⇑(r' k)) (ψ.comp j) (χ.comp j) (w ∘ j) ⊆ ↑((ContinuousTwistedCocycles (χ.comp j)).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range (t · Ψ)))) ∧
    ∀ C D, IsStableCocycleSubmodule (Set.range fun k => ⇑(r k)) χ C → IsStableCocycleSubmodule (Set.range fun k => ⇑(r k)) (ψ * χ) D → (∀ i, ∀ c ∈ C.map (LinearMap.funLeft _ _ j), t i Ψ c ∈ D.map (LinearMap.funLeft _ _ j)) →
      HasInvariantPrimitives (Set.range fun k => ⇑(r k)) ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) C (ContinuousTwistedCocycles (ψ * χ) ⊓ (D.map (LinearMap.funLeft _ _ j)).comap (LinearMap.funLeft _ _ j))
def psW (τ : Fin n → Pt p U → Pt p U → End ℂ_[p] (U → ℂ_[p])) (i : ℕ → Fin n) (π : ℕ → Pt p U) : ℕ → End ℂ_[p] (U → ℂ_[p])
  | 0 => 1
  | k + 1 => τ (i k) (π k) (π (k + 1)) * psW τ i π k
end
variable {j : O →* U} {r : K →* MulAut U} {r' : K →* MulAut O} {o : O} {κ : U → O} {t : Fin n → Pt p (U × U) → End ℂ_[p] (O → ℂ_[p])} {φ : Pt p (U × U) → ℂ_[p]} {π ω χ : Pt p U} {c : U → ℂ_[p]}
  {τ : Fin n → Pt p U → Pt p U → End ℂ_[p] (U → ℂ_[p])}
omit [IsTopologicalGroup U] [TopologicalSpace U] in
theorem path_operator_congr {i i' : ℕ → Fin n} {π π' : ℕ → Pt p U} (m : ℕ) (a : ∀ l < m, i l = i' l) (b : ∀ l ≤ m, π l = π' l) : psW τ i π m = psW τ i' π' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [psW, psW, a m m.lt_succ_self, b m m.le_succ, b _ le_rfl, ih (fun l h => a l (by omega)) fun l h => b l (by omega)]
omit [IsTopologicalGroup U] in
theorem exists_coveringSteps_of_mem_path (i₀ : Fin n) : ∀ (m) (ω : Pt p U), ∀ P ∈ psP τ χ m ω, ∃ i π, π 0 = χ ∧ π m = ω ∧ (∀ l < m, π l ∈ FiniteOrderCharacters₂ p U) ∧ P = psW τ i π m
  | 0, _, _, ⟨rfl, rfl⟩ => ⟨fun _ => i₀, fun _ => _, rfl, rfl, by simp, rfl⟩
  | m + 1, ω, _, ⟨k, ψ, a, P, b, rfl⟩ => by
    obtain ⟨i, π, c, rfl, d, rfl⟩ := exists_coveringSteps_of_mem_path i₀ m ψ P b
    refine ⟨Function.update i m k, Function.update π (m + 1) ω, by simpa using c, by simp, fun l h => ?_, ?_⟩
    · rw [Function.update_of_ne h.ne]
      exact (Nat.lt_succ_iff_lt_or_eq.1 h).elim (d l) fun e => e ▸ a
    rw [psW, Function.update_self, Function.update_self, Function.update_of_ne m.lt_succ_self.ne, path_operator_congr (i := Function.update i m k) (π := Function.update π (m + 1) ω) (i' := i) (π' := π) m (fun l h => Function.update_of_ne h.ne _ _) fun l h => Function.update_of_ne (by omega) _ _]
omit [IsTopologicalGroup U] [IsTopologicalGroup O] in
theorem cocycle_comp_hom_mem (cj : Continuous j) (h : c ∈ ContinuousTwistedCocycles ω) : c ∘ j ∈ ContinuousTwistedCocycles (ω.comp j) := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 h).1.comp cj, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 h).2]⟩
omit [IsTopologicalGroup U] [TopologicalSpace U] in
theorem pair_character_comp_inr_inl_eq (Ψ : Pt p (U × U)) : psD (Ψ.comp (.inr _ _)) (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)) = Ψ := by
  rw [psD, mul_assoc, mul_comm _ (psI _), ps_i, mul_one, MonoidHom.coprod_unique]
theorem path_operator_mem_span_bounded {N} {x : J → U} {o : U} (H : psH N x τ o) (fv : HasFreeFiniteRankHomology p V) {w : ℕ → Pt p V → Pt p U} (a : ∀ l, psA (w l)) (i : ℕ → Fin n) (c : U → ℂ_[p]) (m : ℕ) :
    ∀ y, (fun Ξ => psW τ i (w · Ξ) m c y) ∈ span ℂ_[p] (BoundedCharacterFunctions p V : Set (Pt p V → ℂ_[p])) := by
  induction m with
  | zero => exact fun y => by convert smul_mem _ (c y) (subset_span (character_apply_mem_boundedFunctions (p := p) (1 : V))) using 1; ext; simp [psW]
  | succ m ih => exact step_apply_mem_of_mul_bounded_mem (u := fun Ξ => psW τ i (w · Ξ) m c) H fv (a m) (a (m + 1)) (span ℂ_[p] (BoundedCharacterFunctions p V : Set (Pt p V → ℂ_[p]))).toAddSubmonoid (fun f u φ v =>
      (span_le (p := Submodule.comap (LinearMap.mulRight ℂ_[p] φ) (span ℂ_[p] (BoundedCharacterFunctions p V : Set (Pt p V → ℂ_[p]))))).2 (fun _ s => subset_span (mul_mem_boundedFunctions s v)) u) ih (i m)
variable (B : psB j r r' o κ t φ) (a : Continuous π) (b : Continuous ω)
include B a b
omit [IsTopologicalGroup O]
theorem directionSteps_subset_compatibleMaps_sup_span (h : φ (psD π ω) ≠ 0) : ((ω * psI π) (j o) ≠ 1 ∧ π (j o) ≠ 1 ∧ ω (j o) ≠ 1) ∧ (∀ i, ∃ v ∈ ContinuousTwistedCocycles (ω * psI π), t i (psD π ω) ∈ DirectionSteps (Set.range fun k => ⇑(r' k)) ((ω * psI π).comp j) (π.comp j) (v ∘ j)) ∧
    ∀ w ∈ ContinuousTwistedCocycles (ω * psI π), DirectionSteps (Set.range fun k => ⇑(r' k)) ((ω * psI π).comp j) (π.comp j) (w ∘ j) ⊆ ↑((ContinuousTwistedCocycles (π.comp j)).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range (t · (psD π ω)))) := by
  have := B.g _ (continuous_div_character a b) h _ _ (MonoidHom.coprod_comp_inl ..).symm (MonoidHom.coprod_comp_inr ..).symm
  rw [ps_i'] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩
theorem exists_cocycle_extension_eq_smul (z : c ∈ ContinuousTwistedCocycles π) (i) (h : φ (psD π ω) ≠ 0) : ∃ d ∈ ContinuousTwistedCocycles ω, t i (psD π ω) (c ∘ j) = d ∘ j ∧ psU j o κ t φ i π ω c = (φ (psD π ω) * (ω (j o) - 1)) • d := by
  obtain ⟨⟨n1, n2, n3⟩, g, -⟩ := directionSteps_subset_compatibleMaps_sup_span B a b h
  obtain ⟨v, v1, v2⟩ := g i
  have k : Continuous (ω * psI π : Pt p U) := b.mul (a.comp continuous_inv)
  obtain ⟨d, d1, d2⟩ := ps_up B.κ r r' B.e B.hr B.cj k a n1 n2 v1 z (B.pr _ _ k a (by rw [ps_i']; rintro rfl; exact n3 rfl) v v1 c z) v2
  rw [ps_i'] at d1
  exact ⟨d, d1, d2, show φ _ • psX o κ ω (t i _ (c ∘ j)) = _ by rw [d2, ps_x B.κ d1, smul_smul]⟩
theorem extension_comp_eq_smul (z : c ∈ ContinuousTwistedCocycles π) (i) : psU j o κ t φ i π ω c ∘ j = (φ (psD π ω) * (ω (j o) - 1)) • t i (psD π ω) (c ∘ j) := by
  by_cases h : φ (psD π ω) = 0
  · simp [psU, h]
  obtain ⟨d, -, e, f⟩ := exists_cocycle_extension_eq_smul B a b z i h
  rw [e, f]; rfl
theorem ps_bz' [IsTopologicalGroup O] (i) : (∀ c ∈ ContinuousTwistedCocycles π, psU j o κ t φ i π ω c ∈ ContinuousTwistedCocycles ω) ∧ psU j o κ t φ i π ω (⇑π - 1) = 0 ∧ (ω (j o) = 1 → psU j o κ t φ i π ω = 0) ∧ ∀ k ∈ Set.range fun k => ⇑(r k), ∀ c ∈ ContinuousTwistedCocycles π,
    psU j o κ t φ i π ω c ∘ k ∈ span ℂ_[p] (Set.range (psU j o κ t φ · π ω c)) ∧ psU j o κ t φ i π ω (c ∘ k) ∈ span ℂ_[p] (Set.range (psU j o κ t φ · π ω c)) := by
  by_cases h : φ (psD π ω) = 0
  · simp [psU, h]
  obtain ⟨⟨n1, n2, n3⟩, g, g'⟩ := directionSteps_subset_compatibleMaps_sup_span B a b h
  obtain ⟨v, v1, v2⟩ := g i
  have u : Continuous (ω * psI π : Pt p U) := b.mul (a.comp continuous_inv)
  have f : ∀ (ψ : Pt p U), Continuous ψ → ∀ k y, ψ.comp j (r' k y) = ψ.comp j y := fun ψ q k y => (congrArg ψ (B.e k y)).trans ((B.hr k).2 ψ q _)
  refine ⟨fun c z => ?_, ?_, fun e => (n3 e).elim, ?_⟩
  · obtain ⟨d, e, -, f⟩ := exists_cocycle_extension_eq_smul B a b z i h
    exact f ▸ smul_mem _ _ e
  · show φ _ • psX o κ ω (t i _ (⇑(π.comp j) - 1)) = _
    rw [ps_bd (N := Set.range fun k => ⇑(r' k)) (χ := π.comp j) (by rintro _ ⟨k, rfl⟩; exact f π a k) (a.comp B.cj) n2 (cocycle_comp_hom_mem B.cj v1) v2, map_zero, smul_zero]
  rintro _ ⟨k, rfl⟩ c z
  have sp : ∀ w ∈ ContinuousTwistedCocycles (ω * psI π), ∀ T ∈ DirectionSteps (Set.range fun k => ⇑(r' k)) ((ω * psI π).comp j) (π.comp j) (w ∘ j), φ (psD π ω) • psX o κ ω (T (c ∘ j)) ∈ span ℂ_[p] (Set.range (psU j o κ t φ · π ω c)) := fun w q T m =>
    (sup_le (fun A m => Submodule.mem_comap.2 (by
      show φ _ • psX o κ ω (A (c ∘ j)) ∈ _
      rw [show A (c ∘ j) = 0 from m (cocycle_comp_hom_mem B.cj z), map_zero, smul_zero]; exact zero_mem _)) (span_le.2 (by rintro _ ⟨l, rfl⟩; exact subset_span ⟨l, rfl⟩)) :
      _ ≤ Submodule.comap (φ (psD π ω) • psX o κ ω ∘ₗ LinearMap.applyₗ (c ∘ j)) (span ℂ_[p] (Set.range (psU j o κ t φ · π ω c)))) (g' w q m)
  have ej : ∀ d : U → ℂ_[p], (d ∘ j) ∘ r' k = (d ∘ r k) ∘ j := fun d => funext fun y => congrArg d (B.e k y)
  obtain ⟨d, d1, d2, d3⟩ := exists_cocycle_extension_eq_smul B a b z i h
  refine ⟨?_, ?_⟩
  · have := sp v v1 _ (funLeft_comp_mem_directionSteps (k := r' k) (by rintro _ ⟨l, rfl⟩; exact ⟨l * k, by simp only [map_mul]; rfl⟩) v2)
    rw [show (LinearMap.funLeft _ _ (r' k) ∘ₗ t i (psD π ω)) (c ∘ j) = t i (psD π ω) (c ∘ j) ∘ r' k from rfl, d2, ej, ps_x B.κ (ps_zk' (B.hr k).1 (map_mul _) ((B.hr k).2 ω b) d1), smul_smul] at this
    rw [d3]; exact this
  have := sp _ (ps_zk' (B.hr k⁻¹).1 (map_mul _) ((B.hr k⁻¹).2 _ u) v1) _ (comp_funLeft_mem_directionSteps (k := r' k) (by rintro _ ⟨l, rfl⟩; exact ⟨k * l, by simp only [map_mul]; rfl⟩) (B.hr' k) (map_mul _) (f _ u k) (f _ a k)
    (T := t i (psD π ω)) (by rwa [ej, show (v ∘ r k⁻¹) ∘ r k = v from funext fun y => by simp]))
  rwa [show (t i (psD π ω) ∘ₗ LinearMap.funLeft _ _ (r' k)) (c ∘ j) = t i (psD π ω) ((c ∘ j) ∘ r' k) from rfl, ej] at this
omit a b
theorem coveringStep_product_condition : HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → ∀ C D, IsStableCocycleSubmodule (Set.range fun k => ⇑(r k)) χ C → IsStableCocycleSubmodule (Set.range fun k => ⇑(r k)) (ψ * χ) D →
    (∀ i, ∀ c ∈ C, psU j o κ t φ i χ (ψ * χ) c ∈ D) → HasInvariantPrimitives (Set.range fun k => ⇑(r k)) ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) C D := holdsOffThinSubset_mono B.th fun Ψ _ a h ψ χ e e' C D s s' q => by
  obtain ⟨⟨-, -, n3⟩, -, -, g⟩ := B.g Ψ a h ψ χ e e'
  have dd : psD χ (ψ * χ) = Ψ := by rw [e, e', pair_character_comp_inr_inl_eq]
  have c1 : Continuous χ := e' ▸ a.comp (.prodMk_right 1)
  have c2 : Continuous (ψ * χ : Pt p U) := Continuous.mul (e ▸ a.comp (.prodMk_left 1)) c1
  convert g C D s s' ?_ using 1
  · exact le_antisymm (fun d m => ⟨s'.2.1 m, d, m, rfl⟩) fun d ⟨m, d', u, v⟩ => sub_eq_zero.1 (ps_xi B.κ n3 (sub_mem (s'.2.1 u) m) (sub_eq_zero.2 v)) ▸ u
  rintro i _ ⟨c, m, rfl⟩
  obtain ⟨d, -, d2, d3⟩ := exists_cocycle_extension_eq_smul B c1 c2 (s.2.1 m) i (dd.symm ▸ h)
  have := q i c m
  rw [d3, smul_mem_iff _ (mul_ne_zero (dd.symm ▸ h) (sub_ne_zero.2 n3))] at this
  exact ⟨d, this, (dd ▸ d2).symm⟩
theorem ps_pa' {x : J → U} (H : psH (Set.range fun k => ⇑(r k)) x (psU j o κ t φ) (j o)) {ζ : Pt p U} (a : χ ∈ FiniteOrderCharacters₂ p U) (b : ω ∈ FiniteOrderCharacters₂ p U) (f : ζ ∈ FiniteOrderCharacters₂ p U) (e : ζ.comp j = 1) (z : c ∈ ContinuousTwistedCocycles (χ * ζ)) :
    ∀ d ∈ psT (psU j o κ t φ) (χ * ζ) 3 c (ω * ζ), ∃ A ∈ GenericPathSpace (Set.range fun k => ⇑(r' k)) j χ ω, A (c ∘ j) - d ∘ j ∈ TwistedCoboundaries (ω.comp j) := by
  have cj : ∀ ψ : Pt p U, (ψ * ζ).comp j = ψ.comp j := fun ψ => by rw [MonoidHom.mul_comp, e, mul_one]
  let S := ContinuousTwistedCocycles (ω * ζ) ⊓ (TwistedCoboundaries (ω.comp j) ⊔ (GenericPathSpace (Set.range fun k => ⇑(r' k)) j χ ω).map (LinearMap.applyₗ (c ∘ j))).comap (LinearMap.funLeft _ _ j)
  suffices h : psT (psU j o κ t φ) (χ * ζ) 3 c (ω * ζ) ≤ S from fun d m => by
    obtain ⟨u, u1, _, ⟨A, A1, rfl⟩, u2⟩ := mem_sup.1 (h m).2
    exact ⟨A, A1, by rw [show d ∘ j = _ from u2.symm]; simpa using u1⟩
  have bf := IsLocallyConstant.mul b f
  refine sup_le ((span_singleton_le_iff_mem _ _).2 ⟨ps_s1.2 (ω * ζ) bf.continuous, mem_sup_left (cj ω ▸ sub_one_mem_coboundaries₂ ((ω * ζ).comp j))⟩) (span_le.2 ?_)
  rintro _ ⟨m, l, P, u, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨i, ρ, ρ0, ρ1, ρ2, rfl⟩ := exists_coveringSteps_of_mem_path (Exists.choose u) _ _ P u
  have fv := ps_pi H.fv (Fin (k + 2))
  obtain ⟨w, wa, w0, w1, w3⟩ : ∃ w : ℕ → Pt p (Fin (k + 2) → U) → Pt p U, (∀ l, psA (w l)) ∧ (∀ Ξ, w 0 Ξ = χ) ∧ (∀ Ξ (l : Fin (k + 2)), w (l.1 + 1) Ξ = Ξ.comp (MonoidHom.mulSingle (fun _ => U) l)) ∧ ∀ Ξ, w (k + 3) Ξ = ω :=
    ⟨fun l Ξ => if l = 0 then χ else if h : l - 1 < k + 2 then Ξ.comp (MonoidHom.mulSingle (fun _ => U) ⟨l - 1, h⟩) else ω, fun l => by
      beta_reduce
      split_ifs
      exacts [affineCharMap_const a, affineCharMap_comp _ (ps_cs _), affineCharMap_const b], fun _ => rfl, by simp, by simp⟩
  replace wa : ∀ l, psA fun Ξ => w l Ξ * ζ := fun l => affineCharMap_mul (wa l) (affineCharMap_const f)
  have wc : ∀ Ξ : Pt p (Fin (k + 2) → U), Continuous Ξ → ∀ l, Continuous (w l Ξ * ζ : Pt p U) := fun Ξ q l => (continuous_and_mem_Ch_of_affineFamily (wa l)).1 q
  have Z : ∀ Ξ : Pt p (Fin (k + 2) → U), Continuous Ξ → ∀ m, psW (psU j o κ t φ) i (w · Ξ * ζ) m c ∈ ContinuousTwistedCocycles (w m Ξ * ζ) := fun Ξ q m => by
    induction m with
    | zero => rw [w0]; exact z
    | succ m ih => exact (H.z (i m) _ _ (wc Ξ q m) (wc Ξ q (m + 1))).1 _ ih
  obtain ⟨Ξ, q1, q2⟩ := exists_continuous_comp_mulSingle_eq (fun l : Fin (k + 2) => ρ (l + 1) * psI ζ) fun l => (ρ2 _ (by omega)).continuous.mul (inv_mem_finiteOrderCharacters f).continuous
  rw [path_operator_congr (i := i) (π := ρ) (π' := (w · Ξ * ζ)) _ (fun _ _ => rfl) fun l h => by
    obtain rfl | l := l
    · rw [w0, ρ0]
    by_cases h2 : l < k + 2
    · rw [w1 Ξ ⟨l, h2⟩, q2, ps_i']
    · rw [show l + 1 = k + 3 by omega, ρ1, w3]]
  refine cocycle_mem_of_generic_mem H (u := fun Ξ => psW (psU j o κ t φ) i (w · Ξ * ζ) (k + 3) c) (not_thin_generic fv H.bf) ?_ (S := S) inf_le_left (fun Θ q g => ⟨w3 Θ ▸ Z Θ q (k + 3), Submodule.mem_comap.2 (mem_sup_right ?_)⟩) q1 (w3 Ξ ▸ Z Ξ q1 (k + 3))
  · exact path_operator_mem_span_bounded H fv wa i c (k + 3)
  have : ∀ m, psW (psU j o κ t φ) i (w · Θ * ζ) m c ∘ j = 0 ∨ (∀ l < m, φ (psD (w l Θ * ζ) (w (l + 1) Θ * ζ)) ≠ 0) ∧
      ∃ s : ℂ_[p], psW (psU j o κ t φ) i (w · Θ * ζ) m c ∘ j = s • ((List.range m).map fun l => t (i l) (psD (w l Θ * ζ) (w (l + 1) Θ * ζ))).reverse.prod (c ∘ j) := fun m => by
    induction m with
    | zero => exact .inr ⟨by simp, 1, by simp [psW]⟩
    | succ m ih =>
      have := extension_comp_eq_smul B (wc Θ q m) (wc Θ q (m + 1)) (Z Θ q m) (i m)
      by_cases h : φ (psD (w m Θ * ζ) (w (m + 1) Θ * ζ)) = 0
      · exact .inl (this.trans (by rw [h, zero_mul, zero_smul]))
      rcases ih with ih | ⟨h1, s, ih⟩
      · exact .inl (this.trans (by rw [ih, map_zero, smul_zero]))
      exact .inr ⟨fun l u => (Nat.lt_succ_iff_lt_or_eq.1 u).elim (h1 l) fun e => e ▸ h, _, this.trans (by rw [ih, map_smul, smul_smul, List.range_succ, List.map_append, List.reverse_append]; rfl)⟩
  rcases this (k + 3) with h | ⟨h, s, e⟩
  · exact ⟨0, zero_mem _, h.symm⟩
  refine ⟨_, smul_mem _ s (mem_sup_right (subset_span ⟨k, Θ, (w · Θ), fun l => w (l + 1) Θ * ζ * psI (w l Θ * ζ), _, g, w0 Θ, w3 Θ, w1 Θ, fun l u => ⟨?_, ?_⟩, rfl⟩)), e.symm⟩
  · exact (mul_one _).symm.trans (by rw [← ps_i (w l Θ * ζ)]; beta_reduce; ac_rfl)
  exact cj (w l Θ) ▸ (directionSteps_subset_compatibleMaps_sup_span B (wc Θ q l) (wc Θ q (l + 1)) (h l u)).2.1 (i l)
end ProPGrothendieck.VirtuallySolubleAction
