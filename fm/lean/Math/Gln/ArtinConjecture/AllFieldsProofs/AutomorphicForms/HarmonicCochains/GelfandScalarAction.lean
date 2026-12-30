import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.DoubleCosetProducts
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
set_option autoImplicit false
open scoped InnerProductSpace Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassLine

section gelf
variable {Γ : Type} [Group Γ] (K : Subgroup Γ) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V)

def ind (t g : Γ) : ℤ := if (g : Γ ⧸ K) ∈ MulAction.orbit K (t : Γ ⧸ K) then 1 else 0

theorem indicator_isHeckeFunction₂ (t : Γ) (hf : (MulAction.orbit K (t : Γ ⧸ K)).Finite) : UnitarySimilitudeShimura.HFn K (ind K t) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, hf.subset fun δ hδ => ?_⟩
  · have e : ((a * g : Γ) : Γ ⧸ K) ∈ MulAction.orbit K (t : Γ ⧸ K) ↔ (g : Γ ⧸ K) ∈ MulAction.orbit K (t : Γ ⧸ K) := by
      rw [show ((a * g : Γ) : Γ ⧸ K) = (⟨a, ha⟩ : K) • (g : Γ ⧸ K) from rfl, ← MulAction.orbit_eq_iff,
        MulAction.orbit_smul, MulAction.orbit_eq_iff]
    simp only [ind, e]
  · simp only [ind, QuotientGroup.mk_mul_of_mem g ha]
  · by_contra h
    have hδ' : ind K t δ.out ≠ 0 := hδ
    simp only [ind, QuotientGroup.out_eq', if_neg h, ne_eq, not_true_eq_false] at hδ'

theorem hecke_indicator_eq_sum (t : Γ) (hf : (MulAction.orbit K (t : Γ ⧸ K)).Finite) (x : V) :
    UnitarySimilitudeShimura.hk K ρ (ind K t) x = ∑ h ∈ hf.toFinset, ρ h.out x := by
  rw [UnitarySimilitudeShimura.Hk.hk_apply_eq_sum_of_support_subset (ind K t) hf.toFinset (fun δ hδ => by
    rw [hf.mem_toFinset] at hδ
    simp only [ind, QuotientGroup.out_eq', if_neg hδ])]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [hf.mem_toFinset] at hh
  simp only [ind, QuotientGroup.out_eq', if_pos hh, one_smul]

theorem doubleCoset_action_comm_of_gelfand (τ : Γ → Γ) (hm : ∀ x y, τ (x * y) = τ y * τ x) (hi : ∀ x, τ (τ x) = x) (hU : ∀ k ∈ K, τ k ∈ K)
    (hd : ∀ g, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') {s t : Γ} (hs : (MulAction.orbit K (s : Γ ⧸ K)).Finite)
    (ht : (MulAction.orbit K (t : Γ ⧸ K)).Finite) {x : V} (hx : ∀ k ∈ K, ρ k x = x) :
    ∑ h ∈ hs.toFinset, ρ h.out (∑ g ∈ ht.toFinset, ρ g.out x) =
      ∑ g ∈ ht.toFinset, ρ g.out (∑ h ∈ hs.toFinset, ρ h.out x) := by
  have hx' : x ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ := UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 hx
  rw [← hecke_indicator_eq_sum K ρ t ht, ← hecke_indicator_eq_sum K ρ s hs, ← hecke_indicator_eq_sum K ρ s hs, ← hecke_indicator_eq_sum K ρ t ht,
    ← UnitarySimilitudeShimura.Hk.heckeOperator_conv (indicator_isHeckeFunction₂ K s hs) (indicator_isHeckeFunction₂ K t ht) hx', ← UnitarySimilitudeShimura.Hk.heckeOperator_conv (indicator_isHeckeFunction₂ K t ht) (indicator_isHeckeFunction₂ K s hs) hx',
    UnitarySimilitudeShimura.LocalHeckeLift.gelfand τ hm hi hU hd (indicator_isHeckeFunction₂ K s hs) (indicator_isHeckeFunction₂ K t ht)]

end gelf

section glob
variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ G E) {ι : Type} {H : ι → Type} [∀ w, Group (H w)] (j : ∀ w, H w →* G)
  (U : ∀ w, Subgroup (H w)) (K : Subgroup G) (P Q : Submodule ℂ E)

abbrev lop (w : ι) (t : H w) : Module.End ℂ E := ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) t)

structure Dat : Prop where
  uni : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ
  PK : ∀ x ∈ P, ∀ k ∈ K, ρ k x = x
  PQ : P ≤ Q
  QP : ∀ v ∈ Q, (∀ k ∈ K, ρ k v = v) → v ∈ P
  Qs : ∀ g, ∀ x ∈ Q, ρ g x ∈ Q
  irr : ∀ W ≤ Q, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = Q
  LocalImageMem : ∀ w, ∀ u ∈ U w, j w u ∈ K
  comm : ∀ w w', w ≠ w' → ∀ a b, Commute (j w a) (j w' b)
  fin : ∀ w (t : H w), (MulAction.orbit (U w) (t : H w ⧸ U w)).Finite
  fac : ∀ k ∈ K, ∀ w, ∃ u ∈ U w, k * (j w u)⁻¹ ∈ K ∧ ∀ h, Commute (k * (j w u)⁻¹) (j w h)
  dec : ∀ g, ∃ l : List (Σ w, H w), l.Pairwise (fun p q => p.1 ≠ q.1) ∧ ∃ k ∈ K, g = ArtinGaloisProofs.HeckeLocalProducts.prodL j l * k

variable {ρ j U K P Q}

theorem Dat.localOperator_mem (D : Dat ρ j U K P Q) (w : ι) (t : H w) {x : E} (hx : x ∈ P) : lop ρ j U w t x ∈ P := by
  apply D.QP
  · rw [lop, ArtinGaloisProofs.HeckeLocalProducts.dbl_apply ρ j U t (D.fin w t)]
    exact Submodule.sum_mem _ fun h _ => D.Qs _ _ (D.PQ hx)
  · intro k hk
    obtain ⟨u, hu1, hk', hc⟩ := D.fac k hk w
    have e : k = (k * (j w u)⁻¹) * j w u := by group
    rw [e, map_mul, Module.End.mul_apply, lop, ArtinGaloisProofs.HeckeLocalProducts.dbl_apply ρ j U t (D.fin w t)]
    have := ArtinGaloisProofs.FlathFixedSpaces.orbit_sum_fixed (ρ.comp (j w)) (U w) t (D.fin w t) x
      (fun k hk => D.PK x hx _ (D.LocalImageMem w k hk)) u hu1
    simp only [MonoidHom.comp_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Module.End.mul_apply, ← map_mul, (hc _).eq, map_mul, Module.End.mul_apply, D.PK x hx _ hk']

theorem Dat.simple [FiniteDimensional ℂ P] (D : Dat ρ j U K P Q) (W : Submodule ℂ E) (hW : W ≤ P)
    (hs : ∀ w (t : H w), ∀ x ∈ W, lop ρ j U w t x ∈ W) : W = ⊥ ∨ W = P := by
  rcases ArtinGaloisProofs.HeckeLocalProducts.main ρ j U D.uni K P Q D.PK D.PQ D.QP D.Qs D.irr D.LocalImageMem D.comm D.fin D.fac D.dec
    (W.comap P.subtype) (fun w t z hz z' e => show (z' : E) ∈ W from e ▸ hs w t _ hz) with h | h
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    exact congrArg Subtype.val ((Submodule.eq_bot_iff _).1 h ⟨x, hW hx⟩ hx)
  · refine Or.inr (le_antisymm hW fun x hx => ?_)
    have h' : (⟨x, hx⟩ : P) ∈ W.comap P.subtype := h ▸ Submodule.mem_top
    exact h'

theorem Dat.localOperator_comm (D : Dat ρ j U K P Q) {w w' : ι} (h : w ≠ w') (t : H w) (t' : H w') (x : E) :
    lop ρ j U w t (lop ρ j U w' t' x) = lop ρ j U w' t' (lop ρ j U w t x) := by
  simp only [lop, ArtinGaloisProofs.HeckeLocalProducts.dbl_apply ρ j U t' (D.fin w' t'), map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact ArtinGaloisProofs.HeckeLocalProducts.dbl_comm ρ j U t (D.fin w t) (fun a => D.comm w w' h a _) x

theorem Dat.scal [FiniteDimensional ℂ P] (D : Dat ρ j U K P Q) (w : ι) (τ : H w → H w)
    (hm : ∀ x y, τ (x * y) = τ y * τ x) (hi : ∀ x, τ (τ x) = x) (hU : ∀ k ∈ U w, τ k ∈ U w)
    (hd : ∀ g, ∃ k ∈ U w, ∃ k' ∈ U w, τ g = k * g * k') (t : H w) :
    ∃ c : ℂ, ∀ x ∈ P, lop ρ j U w t x = c • x := by
  by_cases h0 : P = ⊥
  · exact ⟨0, fun x hx => by rw [h0, Submodule.mem_bot] at hx; simp [hx]⟩
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((lop ρ j U w t).restrict fun x hx => D.localOperator_mem w t hx)
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  let W : Submodule ℂ E := P ⊓ Module.End.eigenspace (lop ρ j U w t) c
  have hW : ∀ w' (t' : H w'), ∀ x ∈ W, lop ρ j U w' t' x ∈ W := by
    intro w' t' x hx
    refine ⟨D.localOperator_mem w' t' hx.1, Module.End.mem_eigenspace_iff.2 ?_⟩
    rw [← map_smul, ← Module.End.mem_eigenspace_iff.1 hx.2]
    by_cases h : w = w'
    · subst h
      simp only [lop, ArtinGaloisProofs.HeckeLocalProducts.dbl_apply ρ j U t (D.fin w t), ArtinGaloisProofs.HeckeLocalProducts.dbl_apply ρ j U t' (D.fin w t')]
      exact doubleCoset_action_comm_of_gelfand (U w) (ρ.comp (j w)) τ hm hi hU hd (D.fin w t) (D.fin w t')
        (fun k hk => D.PK x hx.1 _ (D.LocalImageMem w k hk))
    · exact D.localOperator_comm h t t' x
  have hz' : (z : E) ∈ W := ⟨z.2, Module.End.mem_eigenspace_iff.2
    (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hz.1))⟩
  rcases D.simple W inf_le_left hW with e | e
  · exact absurd (Subtype.ext ((Submodule.eq_bot_iff _).1 e _ hz')) hz.2
  · exact ⟨c, fun x hx => Module.End.mem_eigenspace_iff.1 (e ▸ hx : x ∈ W).2⟩

end glob
end ArtinAllFieldsLemmas.JO3_d11_ClassLine
