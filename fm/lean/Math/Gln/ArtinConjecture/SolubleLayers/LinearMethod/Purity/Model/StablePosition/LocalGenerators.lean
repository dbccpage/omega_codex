import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.StablePosition.FittingCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.StablePosition.RegularRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.LocalScalars
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.StablePosition
open Blk (Weil weil gal recip H Conj ofChar Near)
open Module Filter
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {C : Type} [NontriviallyNormedField C] {c : Cocycle N B K C}
  {F F' : PField p} {g g' : 𝔾 p} {i : Fin N} {δ : Fˣ →ₜ* Cˣ} {δ' : F'ˣ →ₜ* Cˣ} {χ χ' : PadicAbsoluteGaloisGroup₂ p → Cˣ} {S : Set (Place p)}
  [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] F'] [HasQuad F] [HasQuad F']
  (E : Space c) (𝔏 : Multivectors.Locals p) (t : Bool)

variable (g i δ) in
def localGeneratorSpan : Submodule C E.V := .span C (.range fun j => E.inc g i δ ((𝔏.Bd F).h δ (Multivectors.enum F t j)))

instance : FiniteDimensional C (localGeneratorSpan g i δ E 𝔏 t) := .span_of_finite _ (Set.finite_range _)

theorem localGeneratorSpan_le_eigenspace (h : c.Fits g i δ χ) : localGeneratorSpan g i δ E 𝔏 t ≤ eig E.σ F.fixingSubgroup χ :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => E.inc_mem h _)

theorem indep (n : Near (𝔏.Bd F).c δ) : LinearIndependent C fun j => (𝔏.Bd F).h δ (Multivectors.enum F t j) := by
  obtain ⟨b, e⟩ := (𝔏.Bd F).basis n
  rw [← e]; exact b.linearIndependent.comp _ (Subtype.val_injective.comp (Multivectors.ArtinFormalismRatio.enumEquiv F t).injective)

theorem finrank_localGeneratorSpan (h : c.Fits g i δ χ) (n : Near (𝔏.Bd F).c δ) : finrank C (localGeneratorSpan g i δ E 𝔏 t) = Multivectors.half F :=
  (finrank_span_eq_card ((indep 𝔏 t n).map' (E.inc g i δ) (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective (E.proj_inc h))))).trans (Fintype.card_fin _)

variable (F) in
theorem two_half : 2 * Multivectors.half F = F.fixingSubgroup.index := by
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  simpa using Fintype.card_of_bijective (Multivectors.enum_bijective F).1

theorem half_eq {U : Subgroup F.fixingSubgroup} (e : F'.fixingSubgroup = U.map F.fixingSubgroup.subtype) : Multivectors.half F' = Multivectors.half F * U.index := by
  have := two_half F'
  rw [e, Subgroup.index_map_subtype, ← two_half] at this
  linarith

variable [B.Over L.toSubgroup] [Fact (IsLevel L.toSubgroup S)] {Y : Chars (Cl L.toSubgroup S) C → PadicAbsoluteGaloisGroup₂ p → Cˣ}

variable (F' i) in
theorem Runs.move (r : Runs B F g Y) {s} (ev : B.dec₀ s ∈ B.E₀) (e : g'⁻¹ * (B.dec₀ s * g) ∈ K) :
    ∀ᶠ a in (B.edge (toCl L.toSubgroup S)).near C, ∀ (δ : Fˣ →ₜ* Cˣ) (δ' : F'ˣ →ₜ* Cˣ) χ', c.Fits g i δ (Y a) → c.Fits g' i δ' χ' →
      (∀ u ∈ F'.fixingSubgroup, s⁻¹ * u * s ∈ F.fixingSubgroup ∧ Y a (s⁻¹ * u * s) = χ' u) → localGeneratorSpan g i δ E 𝔏 t ≤ (localGeneratorSpan g' i δ' E 𝔏 t).comap (E.σ s) := by
  obtain ⟨w, hw⟩ := Blk.exists_weil_emb (s⁻¹.toAlgHom.comp F'.val)
  have d := Blk.side_eq hw
  rw [show side (s⁻¹.toAlgHom.comp F'.val) = true by
    simp only [side, decide_eq_true_eq]
    exact fun x e => (B.dec_mem_E₀ (g := 1) (s := s⁻¹)).1 (by simpa using ev) x (congrArg Subtype.val e)] at d
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ F'.fixingSubgroup, s = u * gal w⁻¹ := ⟨s * gal w, fun x => (congrArg s (hw x)).trans (s.apply_symm_apply _), by simp⟩
  obtain ⟨n, hn⟩ := (𝔏.Bd F).toBd₀.pull_h B.odd (𝔏.Bd F').toBd₀ w⁻¹
  refine (r.near c i n).mono fun a near δ δ' χ' f f' k => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)
  have e : g'⁻¹ * (B.dec₀ (gal w⁻¹) * g) ∈ K := by simpa [B.dec_apply, mul_assoc] using mul_mem (inv_mem (f'.le u hu)) e
  have q := conj f f' e fun x m => by
    have := k _ (mul_mem (mul_mem hu m) (inv_mem hu))
    rwa [f'.isChar.conj hu m, show (u * gal w⁻¹)⁻¹ * (u * x * u⁻¹) * (u * gal w⁻¹) = (gal w⁻¹)⁻¹ * x * gal w⁻¹ by group] at this
  have m := (hn C δ δ' q (near δ f)).2 (Multivectors.enum F t j)
  rw [(Multivectors.enum_bijective F).2, show (Blk.deg w⁻¹).bodd = false by simpa using d, Bool.xor_false] at m
  replace m : E.inc g' i δ' _ ∈ localGeneratorSpan g' i δ' E 𝔏 t := (Submodule.span_le (p := (localGeneratorSpan g' i δ' E 𝔏 t).comap (E.inc g' i δ'))).2 (Set.image_subset_iff.2 fun σ m => by
    obtain ⟨j, e⟩ := (Multivectors.ArtinFormalismRatio.enumEquiv F' t).surjective ⟨σ, m⟩
    obtain rfl : Multivectors.enum F' t j = σ := congrArg Subtype.val e
    exact Submodule.subset_span ⟨j, rfl⟩) m
  rw [SetLike.mem_coe, Submodule.mem_comap, map_mul, End.mul_apply, E.inc_pull f f' q e, map_smul]
  exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (χ' u).ne_zero).1 (by rwa [E.inc_mem f' _ u hu]))

variable (r : Runs B F g Y) (h : c.Fits g i δ χ) (cc : ∀ a, IsContinuousCharacterOn₃ F.fixingSubgroup (Y a)) (le : F'.fixingSubgroup ≤ F.fixingSubgroup) [F'.fixingSubgroup.Normal]
include r h cc le

theorem Runs.eigen (U : Subgroup (F.fixingSubgroup ⧸ F'.fixingSubgroup.subgroupOf F.fixingSubgroup)) (ψ : U →* Cˣ) :
    ∀ᶠ a in (B.edge (toCl L.toSubgroup S)).near C, ∀ δ' : F'ˣ →ₜ* Cˣ, c.Fits g i δ' (Y a) → ∃ X ≤ localGeneratorSpan g i δ' E 𝔏 t, finrank C X = Multivectors.half F * U.index ∧
      ∀ (u : F.fixingSubgroup) m, ∀ x ∈ X, (ψ ⟨u, m⟩ : C) • (Y a u : C) • E.σ u x = x := by
  have l1 : F'.fixingSubgroup ≤ (U.comap (QuotientGroup.mk' _)).map F.fixingSubgroup.subtype := fun u m => ⟨⟨u, le m⟩, QuotientGroup.le_comap_mk' _ _ m, rfl⟩
  obtain ⟨M, _, eM⟩ := exists_field (Subgroup.isOpen_mono l1 F'.fixingSubgroup_isOpen)
  have l2 := eM.le.trans (Subgroup.map_subtype_le _)
  have := hasQuad l2
  have := QuotientGroup.discreteTopology (N := F'.fixingSubgroup.subgroupOf F.fixingSubgroup) (F'.fixingSubgroup_isOpen.preimage continuous_subtype_val)
  obtain ⟨θ, cθ, eθ⟩ : ∃ θ : PadicAbsoluteGaloisGroup₂ p → Cˣ, IsContinuousCharacterOn₃ M.fixingSubgroup θ ∧ ∀ (u : F.fixingSubgroup) m, θ u = ψ ⟨u, m⟩ := by
    let π : M.fixingSubgroup →* U := ((QuotientGroup.mk' _).comp (Subgroup.inclusion l2)).codRestrict U fun ⟨u, m⟩ => by obtain ⟨x, k, rfl⟩ := eM.le m; exact k
    have cπ : Continuous π := (continuous_quot_mk.comp (continuous_inclusion l2)).subtype_mk _
    have e := Subtype.val_injective.extend_apply (ψ.comp π) 1
    exact ⟨_, ⟨⟨ψ.comp π, (continuous_of_discreteTopology (f := ψ)).comp cπ⟩, fun u => (e u).symm⟩, fun u m => e ⟨u, eM.ge ⟨u, m, rfl⟩⟩⟩
  have r' : Runs B M g fun a => θ * Y a := ⟨fun u m => r.le u (l2 m), r.eq.elim fun χ e => ⟨θ * χ, by simp [e, mul_assoc]⟩⟩
  filter_upwards [r'.near c i (𝔏.Bd M).c, r'.move F' i E 𝔏 t (g' := g) (s := 1) (by simp) (by simp)] with a near mv δ' f'
  simp only [cc_iff] at cc cθ
  obtain ⟨η, f⟩ := exists_fits h l2 (χ' := θ * Y a) (cc_iff.2 ⟨cθ.1.mul ((cc a).1.mono l2), cθ.2.mul ((cc a).2.mono l2)⟩)
  refine ⟨localGeneratorSpan g i η E 𝔏 t, (mv η δ' _ f f' fun u m => ?_).trans (by rw [map_one]; rfl), ?_, fun u m x hx => ?_⟩
  · rw [inv_one, one_mul, mul_one]
    exact ⟨eM.ge (l1 m), mul_eq_right.2 ((eθ ⟨u, le m⟩ (QuotientGroup.le_comap_mk' _ _ m)).trans
      ((congrArg ψ (Subtype.ext ((QuotientGroup.eq_one_iff (N := F'.fixingSubgroup.subgroupOf F.fixingSubgroup) ⟨u, le m⟩).2 m))).trans ψ.map_one))⟩
  · rw [finrank_localGeneratorSpan E 𝔏 t f (near η f), half_eq eM, U.index_comap_of_surjective (QuotientGroup.mk'_surjective _)]
  · rw [← eθ, smul_smul]; exact localGeneratorSpan_le_eigenspace E 𝔏 t f hx u (eM.ge ⟨u, m, rfl⟩)

theorem Runs.gens [IsAlgClosed C] : ∀ᶠ a in (B.edge (toCl L.toSubgroup S)).near C, ∃ δ' : F'ˣ →ₜ* Cˣ, c.Fits g i δ' (Y a) ∧
    ∃ y : Fin (Multivectors.half F) → E.V, ∀ P : Submodule C E.V, (∀ u ∈ F.fixingSubgroup, ∀ j, E.σ u (y j) ∈ P) → localGeneratorSpan g i δ' E 𝔏 t ≤ P := by
  have : F'.fixingSubgroup.FiniteIndex := ⟨by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact finrank_pos.ne'⟩
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  have r' : Runs B F' g Y := ⟨fun u m => r.le u (le m), r.eq⟩
  have mv (u : F.fixingSubgroup) := r'.move F' i E 𝔏 t (g' := g) (s := u)
    (by rw [← B.dec_one]; exact B.dec_mem_E₀.2 fun x e => u.2 ⟨x, HasQuad.mem x e⟩) (by rw [← mul_assoc]; exact h.le u u.2)
  filter_upwards [r'.near c i (𝔏.Bd F').c, eventually_all.2 fun U => eventually_all.2 (r.eigen E 𝔏 t h cc le U),
    eventually_all.2 fun q : _ ⧸ F'.fixingSubgroup.subgroupOf F.fixingSubgroup => mv q.out] with a near eg mv
  obtain ⟨ch, ct⟩ := cc_iff.1 (cc a)
  obtain ⟨δ', f⟩ := exists_fits h le (cc_iff.2 ⟨ch.mono le, ct.mono le⟩)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation C F.fixingSubgroup E.V, ∀ u x, ρ u x = (Y a u : C) • E.σ u x :=
    ⟨⟨⟨fun u => (Y a u : C) • E.σ u, by simp [ch.map_one]⟩, fun u v => by simp only [Subgroup.coe_mul, ch u u.2 v v.2, map_mul, Units.val_mul, smul_mul_smul_comm]⟩, fun _ _ => rfl⟩
  have := generated ρ (F'.fixingSubgroup.subgroupOf F.fixingSubgroup) (T := localGeneratorSpan g i δ' E 𝔏 t) (a := Multivectors.half F)
  simp only [hρ] at this
  obtain ⟨y, hy⟩ := this (fun q x m => Submodule.smul_mem _ _ (mv q δ' δ' _ f f
      (fun u m => ⟨Subgroup.Normal.conj_mem' ‹_› u m _, by simpa only [inv_inv] using ch.conj (inv_mem q.out.2) (le m)⟩) m))
    (fun u m x hx => localGeneratorSpan_le_eigenspace E 𝔏 t f hx u m) ((finrank_localGeneratorSpan E 𝔏 t f (near _ f)).trans (half_eq (Subgroup.map_subgroupOf_eq_of_le le).symm)) fun U ψ => eg U ψ δ' f
  exact ⟨δ', f, y, fun P m => hy P fun u j => P.smul_mem _ (m u u.2 j)⟩

end ArtinSoluble.L.Purity₂.Mod.StablePosition
