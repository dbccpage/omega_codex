import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FiniteRingModels

open Function Matrix

namespace ArtinSoluble.LineModel
open Lovasz FinModel

variable {Λ I k l r : Type} [Ring Λ] [Finite Λ] [Fintype k] [Fintype l] {F : Fam Λ I} {t : k → I}

theorem exists_relations (hF : IsLE F t) (R₀ : Matrix r k Λ)
    (h0 : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], ∀ b ∈ F M, mvec R₀ (b ∘ t) = 0)
    (h : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (T : Submodule Λ M),
      Nat.card {x : k → M // mvec R₀ x = 0 ∧ ∃ b ∈ F (M ⧸ T), ∀ j, b (t j) = T.mkQ (x j)} ≤
        Nat.card (F M) * Nat.card T ^ Nat.card l) :
    ∃ (B : Matrix l k Λ) (u : Matrix I k Λ), FinPresents F (fromRows B R₀) u ∧
      ∀ (M : Type) [AddCommGroup M] [Module Λ M] (x : k → M), mvec (fromRows B R₀) x = 0 →
        ∀ j, mvec u x (t j) = x j := by
  classical
  obtain ⟨Y, _, _, π₀, y, hπ₀, hy⟩ := hF.exists_reps
  have := Finite.of_surjective _ hπ₀
  let π : (k → Λ) →ₗ[Λ] Y := Fintype.linearCombination Λ (y ∘ t)
  have hπ1 : ∀ j, π (Pi.single j 1) = y (t j) := by simp [π]
  have hπ : Surjective π := by
    have e := hF.det ((hy _).mapsTo (x := (LinearMap.range π).mkQ) trivial) fun j =>
      (Submodule.Quotient.mk_eq_zero _).2 ⟨_, hπ1 j⟩
    have : (LinearMap.range π).mkQ = 0 := (hy _).injOn trivial trivial e
    exact fun x => (Submodule.Quotient.mk_eq_zero (LinearMap.range π)).1 (LinearMap.congr_fun this x)
  let N := Submodule.span Λ (Set.range R₀.row)
  have hN : N ≤ LinearMap.ker π := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩; exact congrFun (h0 Y y ((hy Y).mapsTo (x := LinearMap.id) trivial)) i)
  let π' := N.liftQ π hN
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (l → Λ) →ₗ[Λ] LinearMap.ker π', Surjective ρ := by
    refine exists_surjective fun T _ _ _ _ => ?_
    obtain ⟨M, _, _, _, i, hi, hf⟩ := exists_efface (LinearMap.ker π') T
    choose f hf using hf
    let G : (Y →ₗ[Λ] M) × (LinearMap.ker π' →ₗ[Λ] T) → _ ⧸ N →ₗ[Λ] M := fun x => x.1 ∘ₗ π' + f x.2
    have hG : ∀ x (k : LinearMap.ker π'), G x k = i (x.2 k) := fun x k => by simp [G, hf]
    have hGi : Injective G := fun x y e => by
      have h2 : x.2 = y.2 := LinearMap.ext fun k => hi (by rw [← hG, e, hG])
      exact Prod.ext ((LinearMap.cancel_right (g := π') (Surjective.of_comp (g := N.mkQ) hπ)).1
        (by simpa [G, h2] using e)) h2
    have hc := h M (LinearMap.range i)
    rw [← hy.card, ← Nat.card_congr (LinearEquiv.ofInjective i hi).toEquiv] at hc
    rw [card_free]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) Nat.card_pos
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun x => ⟨fun j => (G x ∘ₗ N.mkQ) (Pi.single j 1), ?_, ?_⟩) fun x x' e => ?_
    · rw [mvec_map_single]; funext a
      have : N.mkQ (R₀ a) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨a, rfl⟩)
      rw [LinearMap.comp_apply, this]; simp
    · refine ⟨_, (hy _).mapsTo (x := (LinearMap.ker π).liftQ ((LinearMap.range i).mkQ ∘ₗ G x ∘ₗ N.mkQ)
        (fun v hv => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, (hG x ⟨N.mkQ v, hv⟩).symm⟩) ∘ₗ
        (π.quotKerEquivOfSurjective hπ).symm.toLinearMap) trivial, fun j => ?_⟩
      simp [← hπ1]; rfl
    · exact hGi (N.linearMap_qext ((Pi.basisFun Λ k).ext fun j => by simpa using congrArg (·.1 j) e))
  choose B hB using fun a : l => N.mkQ_surjective (ρ (Pi.single a 1))
  have hD : LinearMap.ker π = Submodule.span Λ (Set.range (fromRows (of B) R₀).row) := by
    have e : (fromRows (of B) R₀).row = Sum.elim B R₀.row := rfl
    have e2 : N.mkQ ∘ B = ((LinearMap.ker π').subtype ∘ₗ ρ) ∘ Pi.basisFun Λ l := funext fun a => by simpa using hB a
    rw [e, Set.Sum.elim_range, Submodule.span_union, sup_comm, ← Submodule.comap_map_mkQ N, Submodule.map_span,
      ← Set.range_comp, e2, Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top,
      LinearMap.range_comp, LinearMap.range_eq_top.2 hρ, Submodule.map_top, Submodule.range_subtype]
    rfl
  choose u hu using fun i => hπ (y i)
  refine ⟨of B, of u, fun M _ _ _ => ?_, fun M _ _ x hx j => ?_⟩
  · have b := bijOn_hom M hπ hD
    rw [← b.image_eq, ← Set.bijOn_comp_iff b.injOn]
    exact (hy M).congr fun f _ => ((mvec_map_single _ _).trans (funext fun i => congrArg f (hu i))).symm
  · obtain ⟨f, -, rfl⟩ := (bijOn_hom M hπ hD).surjOn hx
    exact (congrFun (mvec_map_single _ _) _).trans (congrArg f ((hu _).trans (hπ1 j).symm))

theorem card_orth {C W G G' : Type} [AddCommGroup C] [AddCommGroup W] [AddCommGroup G] [AddCommGroup G'] [Finite W]
    {N : ℕ} (hC : Dualises C N) (hW : ∀ w : W, N • w = 0) (f : G →+ W) (f' : G' →+ W →+ C)
    (h : ∀ g g', f' g' (f g) = 0) : Nat.card G * Nat.card G' ≤ Nat.card f.ker * Nat.card f'.ker * Nat.card W := by
  have := hC.finite hW
  rw [← f.ker.card_mul_index, ← f'.ker.card_mul_index, AddSubgroup.index_ker, AddSubgroup.index_ker, mul_mul_mul_comm,
    ← hC.card_ann hW f.range, mul_comm _ (Nat.card f.range)]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_⟩) fun x y e => Subtype.ext (congrArg (·.1) e)
  obtain ⟨_, g', rfl⟩ := x
  rintro _ ⟨g, rfl⟩; exact h g g'

theorem exists_retract {M N : Type} [AddCommGroup M] [AddCommGroup N] (π : M →+ N) :
    ∃ r : M → π.ker, ∀ m m', π m = π m' → r m = r m' → m = m' :=
  ⟨fun m => ⟨m - invFun π (π m), by simp [invFun_eq (f := π) ⟨m, rfl⟩]⟩, fun m m' h e => by simpa [h] using e⟩

end ArtinSoluble.LineModel
