import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open Subgroup (centralizer)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p}
theorem o2_nz (V : Subgroup P) [Pf V] (c : Multiplicative ℤ_[p] →ₜ* V) (w : V) :
    AssociatedSubgroup j (w.1 * (c (ofAdd 1)).1 * w.1⁻¹) ≤ (AssociatedSubgroup (j.comp V.subtype) (c (ofAdd 1))).map (MulAut.conj ((j.comp V.subtype) w)).toMonoidHom := by
  intro e he
  have rP : (Set.range fun t => w.1 * (c t).1 * w.1⁻¹) = Cyc (w.1 * (c (ofAdd 1)).1 * w.1⁻¹) := range_conj_eq_cyc_conj ((⟨V.subtype, continuous_subtype_val⟩ : V →ₜ* P).comp c) w.1
  have rV : (Set.range fun t => c t) = Cyc (c (ofAdd 1)) := by simpa using range_conj_eq_cyc_conj c 1
  have aP : ∀ x, x ∈ (Cyc (w.1 * (c (ofAdd 1)).1 * w.1⁻¹)).map j ↔ ∃ t, x = j (w.1 * (c t).1 * w.1⁻¹) := fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
      have hy' : y ∈ (Cyc (w.1 * (c (ofAdd 1)).1 * w.1⁻¹) : Set P) := hy
      rw [← rP] at hy'
      obtain ⟨t, rfl⟩ := hy'
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      have ht : w.1 * (c t).1 * w.1⁻¹ ∈ (Cyc (w.1 * (c (ofAdd 1)).1 * w.1⁻¹) : Set P) := by rw [← rP]; exact ⟨t, rfl⟩
      exact Subgroup.mem_map.2 ⟨_, ht, rfl⟩
  have aV : ∀ x, x ∈ (Cyc (c (ofAdd 1))).map (j.comp V.subtype) ↔ ∃ t, x = j (c t).1 := fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
      have hy' : y ∈ (Cyc (c (ofAdd 1)) : Set V) := hy
      rw [← rV] at hy'
      obtain ⟨t, rfl⟩ := hy'
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      have ht : c t ∈ (Cyc (c (ofAdd 1)) : Set V) := by rw [← rV]; exact ⟨t, rfl⟩
      exact Subgroup.mem_map.2 ⟨_, ht, rfl⟩
  have cv : ∀ x, x ∈ (Cyc (c (ofAdd 1))).map (j.comp V.subtype) ↔ j w.1 * x * (j w.1)⁻¹ ∈ (Cyc (w.1 * (c (ofAdd 1)).1 * w.1⁻¹)).map j := fun x => by
    rw [aV, aP]
    refine exists_congr fun t => ?_
    rw [map_mul, map_mul, map_inv]
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel (mul_right_cancel h)⟩
  refine ⟨(j w.1)⁻¹ * e * j w.1, Subgroup.mem_normalizer_iff.2 fun x => ?_, ?_⟩
  · refine (cv x).trans ((Subgroup.mem_normalizer_iff.1 he _).trans ?_)
    rw [show e * (j w.1 * x * (j w.1)⁻¹) * e⁻¹ = j w.1 * ((j w.1)⁻¹ * e * j w.1 * x * ((j w.1)⁻¹ * e * j w.1)⁻¹) * (j w.1)⁻¹ by group]
    exact (cv _).symm
  · show j w.1 * ((j w.1)⁻¹ * e * j w.1) * (j w.1)⁻¹ = e
    group
variable {Q E' : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E'] [TopologicalSpace E'] [Pf E'] {j' : Q →* E'} {κ' : E' →* MulAut Q} {r' : E' →* padicAbsGaloisGroup p} {f : E →* E'}
omit [Pf Q] [Pf E'] in
theorem o2_nr [IsTopologicalGroup Q] (hA' : IsFiniteIndexLocalAction j' κ' r') : j'.range.Normal := ⟨fun _ ⟨q, hq⟩ e => ⟨κ' e q, by rw [image_action_eq_conj_of_localAction hA', hq]⟩⟩
omit [Pf Q] in
theorem o2_push [IsTopologicalGroup Q] (hA : IsFiniteIndexLocalAction j κ r) (hA' : IsFiniteIndexLocalAction j' κ' r') (rf : r'.comp f = r) (kr : r.ker = j.range) {N₁ N₂ : Subgroup E} {C₁ C₂ : Subgroup E'}
    (Ψ : (j'.range.comap (f.comp j) : Subgroup P) → ℂ_[p]) (ψ : Q → ℂ_[p]) (hΨ : ∀ (v : (j'.range.comap (f.comp j) : Subgroup P)) y, j' y = f (j v) → Ψ v = ψ y)
    (l₁ : ∀ U ∈ 𝓝 (1 : E), ∀ᶠ e' in 𝓝 1, e' ∈ C₁ → ∃ e ∈ U, e ∈ N₁ ∧ f e = e') (l₂ : ∀ U ∈ 𝓝 (1 : E), ∀ᶠ e' in 𝓝 1, e' ∈ C₂ → ∃ e ∈ U, e ∈ N₂ ∧ f e = e')
    (h : DifferenceIsCoboundary (j.comp (j'.range.comap (f.comp j) : Subgroup P).subtype) r Ψ N₁ N₂) : DifferenceIsCoboundary j' r' ψ C₁ C₂ := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 (show _ ∈ 𝓝 ((1 : E), (1 : (j'.range.comap (f.comp j) : Subgroup P))) from hb)
  have emb : IsInducing (j.comp (j'.range.comap (f.comp j) : Subgroup P).subtype) := (o2_emb hA).isInducing.comp IsInducing.subtypeVal
  rw [emb.nhds_eq_comap, map_one] at hU₂
  obtain ⟨W₂, hW₂, hs⟩ := mem_comap.1 hU₂
  have cd : Tendsto (fun z : E × E => z.1 * z.2⁻¹) (𝓝 ((1 : E), (1 : E))) (𝓝 1) := by
    have : Continuous fun z : E × E => z.1 * z.2⁻¹ := by fun_prop
    simpa using this.tendsto ((1 : E), (1 : E))
  obtain ⟨A, hA₁, B, hB₁, hAB⟩ := mem_nhds_prod_iff.1 (cd hW₂)
  have hW : U₁ ∩ A ∩ B ∈ 𝓝 (1 : E) := inter_mem (inter_mem hU₁ hA₁) hB₁
  have t₁ : Tendsto (fun z : E' × Q => z.1) (𝓝 1) (𝓝 1) := continuous_fst.tendsto' _ _ rfl
  have t₂ : Tendsto (fun z : E' × Q => j' z.2 * z.1) (𝓝 1) (𝓝 1) :=
    ((hA'.2.2.1.comp continuous_snd).mul continuous_fst).tendsto' _ _ (by simp)
  filter_upwards [t₁.eventually (l₁ _ hW), t₂.eventually (l₂ _ hW)] with z h₁ h₂ m₁ m₂
  obtain ⟨e, eW, eN, fe⟩ := h₁ m₁
  obtain ⟨e₂, eW₂, eN₂, fe₂⟩ := h₂ m₂
  have rr : ∀ x, r x = r' (f x) := fun x => by rw [← rf]; rfl
  have k1 : e₂ * e⁻¹ ∈ r.ker := by
    have : r' (j' z.2) = 1 := DFunLike.congr_fun hA'.2.2.2.2.2.2.1 z.2
    rw [MonoidHom.mem_ker, map_mul, map_inv, rr, rr, fe, fe₂, map_mul, this, one_mul, mul_inv_cancel]
  rw [kr] at k1
  obtain ⟨v, hv⟩ := k1
  have fv : f (j v) = j' z.2 := by rw [hv, map_mul, map_inv, fe₂, fe, mul_inv_cancel_right]
  have vV : v ∈ (j'.range.comap (f.comp j) : Subgroup P) := ⟨z.2, fv.symm⟩
  have good := hU (show (e, (⟨v, vV⟩ : (j'.range.comap (f.comp j) : Subgroup P))) ∈ U₁ ×ˢ U₂ from
    ⟨eW.1.1, hs (show j v ∈ W₂ from hv ▸ hAB (show (e₂, e) ∈ A ×ˢ B from ⟨eW₂.1.2, eW.2⟩))⟩) eN (by
      show j v * e ∈ N₂
      rw [hv, inv_mul_cancel_right]; exact eN₂)
  rw [← hΨ ⟨v, vV⟩ z.2 fv.symm, ← fe, ← rr]
  exact good
end ProPGrothendieck.MotivicMarkedExtensions.W
