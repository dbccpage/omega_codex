import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.MarkedExtensions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre Iso IsMarkedExtensionIso)
variable {l : ℕ} [Fact l.Prime]

theorem isFreeProPOnPair_of_free_vec {P : Type} [Group P] [TopologicalSpace P] [Pf P] {a b : P} (h : Fre l ![a, b]) : Fr l a b := by
  refine ⟨fun U => ?_, fun D _ _ hD u v => ?_⟩
  · have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hc : IsClosed (U.toSubgroup.normalCore : Set P) := Subgroup.normalCore_isClosed _ U.isClosed
    obtain ⟨e, he⟩ := h.1 _ (Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc) inferInstance
    have hd := Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le
    rw [he] at hd
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
    exact ⟨i, hi⟩
  · simpa [Fin.forall_fin_two] using h.2 D hD ![u, v]

variable {G E E' P : Type} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [Pf E] [Group E'] [TopologicalSpace E'] [Pf E']
  [Group P] [TopologicalSpace P] [Pf P] {n : ℕ}

theorem profinite_ker_of_continuous [T1Space G] (pr : E →* G) (h : Continuous pr) : Pf pr.ker :=
  haveI : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage h : IsClosed (pr ⁻¹' {1})).isCompact
  {}

def isExtensionMarking (χ : G →* ℤ_[l]ˣ) (s : G →* Equiv.Perm (Fin n)) (pr : E →* G) (x : Fin n → pr.ker) : Prop := Continuous pr ∧ Function.Surjective pr ∧
  ∀ (e : E) (c : Fin n), ∃ g : pr.ker, IsPadicPower₂ l (x (s (pr e) c)) (χ (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)

omit [Pf E] in
theorem exists_conjNormal_marking_eq_conj {χ : G →* ℤ_[l]ˣ} {s : G →* Equiv.Perm (Fin n)} {pr : E →* G} {x : Fin n → pr.ker} (h : isExtensionMarking χ s pr x)
    (c : Fin n → Multiplicative ℤ_[l] →ₜ* P) (θ : pr.ker ≃ₜ* P) (hθ : ∀ i, IsConj (θ (x i)) (c i (ofAdd 1))) (e : E) (i : Fin n) :
    ∃ q, MulAut.conjNormal e (θ.symm (c i (ofAdd 1))) = θ.symm (q * c (s (pr e) i) (ofAdd (χ (pr e) : ℤ_[l])) * q⁻¹) := by
  obtain ⟨g, ε, hε, h1, h2⟩ := h.2.2 e i
  obtain ⟨u, hu⟩ := isConj_iff.1 (hθ i)
  obtain ⟨v, hv⟩ := isConj_iff.1 (hθ (s (pr e) i)).symm
  have h3 := map_apply_ofAdd_eq_conj_of_one (⟨ε, hε⟩ : Multiplicative ℤ_[l] →ₜ* pr.ker) (c (s (pr e) i)) θ.toMulEquiv.toMonoidHom θ.continuous 1 v
    (by rw [hv, ← h1]; rfl) (χ (pr e))
  rw [one_mul] at h3
  have h4 : θ (g * MulAut.conjNormal e (x i) * g⁻¹) = v * c (s (pr e) i) (ofAdd (χ (pr e) : ℤ_[l])) * v⁻¹ := by
    rw [h2]; exact h3
  refine ⟨θ (MulAut.conjNormal e (θ.symm u) * g⁻¹) * v, ?_⟩
  apply θ.injective
  have h5 : c (s (pr e) i) (ofAdd (χ (pr e) : ℤ_[l])) = v⁻¹ * θ (g * MulAut.conjNormal e (x i) * g⁻¹) * v := by
    rw [h4]; group
  rw [θ.apply_symm_apply, h5, ← hu]
  simp only [map_mul, map_inv, θ.symm_apply_apply]
  group

def markedExtensionOfKernelIso {χ : G →* ℤ_[l]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))} {pr : E →* G} {x : Fin (n + 2) → pr.ker} (h : isExtensionMarking χ s pr x)
    (c : Fin (n + 2) → Multiplicative ℤ_[l] →ₜ* P) (θ : pr.ker ≃ₜ* P) (hθ : ∀ i, IsConj (θ (x i)) (c i (ofAdd 1)))
    (hf : Fr l (c 0 (ofAdd 1)) (c 1 (ofAdd 1))) : MarkedFreeProPExtension χ s P E where
  j := ⟨pr.ker.subtype.comp θ.symm.toMulEquiv.toMonoidHom, continuous_subtype_val.comp θ.symm.continuous⟩
  π := ⟨pr, h.1⟩
  c := c
  inj := Subtype.val_injective.comp θ.symm.injective
  surj := h.2.1
  ex e := ⟨fun he => ⟨θ ⟨e, he⟩, congrArg Subtype.val (θ.symm_apply_apply _)⟩, fun ⟨q, hq⟩ => hq ▸ (θ.symm q).2⟩
  free := hf
  mark e i := (exists_conjNormal_marking_eq_conj h c θ hθ e i).imp fun _ hq => congrArg Subtype.val hq

theorem equivalent_markedExtensionOfKernelIso {χ : G →* ℤ_[l]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))} {pr : E →* G} {x : Fin (n + 2) → pr.ker} [Pf pr.ker]
    {pr' : E' →* G} {x' : Fin (n + 2) → pr'.ker} (h : isExtensionMarking χ s pr x) (h' : isExtensionMarking χ s pr' x')
    (c : Fin (n + 2) → Multiplicative ℤ_[l] →ₜ* pr.ker) (hc : ∀ i, c i (ofAdd 1) = x i) (θ₀ θ : pr'.ker ≃ₜ* pr.ker) (h₀) (h₁) (hf)
    (J : Subgroup G) (hθ : Iso J pr pr' x x' θ.toMulEquiv) :
    Eqv (markedExtensionOfKernelIso h' c θ₀ h₀ hf) (markedExtensionOfKernelIso h c (.refl _) h₁ hf) (fun _ => 1) J (θ₀.symm.trans θ) := by
  refine ⟨fun i => ?_, fun e he => ?_⟩
  · change IsConj (c i (ofAdd 1)) (θ (θ₀.symm (c i (ofAdd 1))))
    have a : IsConj (θ (θ₀.symm (θ₀ (x' i)))) (θ (θ₀.symm (c i (ofAdd 1)))) :=
      (θ₀.symm.trans θ).toMulEquiv.toMonoidHom.map_isConj (h₀ i)
    rw [θ₀.symm_apply_apply] at a
    exact (hc i ▸ (hθ.2.1 i).symm).trans a
  · obtain ⟨d, hd, H⟩ := hθ.2.2 e he
    refine ⟨d, hd, fun q r hq => ?_⟩
    have a : MulAut.conjNormal e (θ₀.symm q) = θ₀.symm r := Subtype.ext hq
    have b := H (θ₀.symm q)
    rw [a] at b
    exact (congrArg Subtype.val b).symm

theorem MIso_of_Glo {χ : G →* ℤ_[l]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))} {pr : E →* G} {x : Fin (n + 2) → pr.ker} [Pf pr.ker]
    {pr' : E' →* G} {x' : Fin (n + 2) → pr'.ker} (h : isExtensionMarking χ s pr x) (h' : isExtensionMarking χ s pr' x')
    (c : Fin (n + 2) → Multiplicative ℤ_[l] →ₜ* pr.ker) (hc : ∀ i, c i (ofAdd 1) = x i) (θ₀ : pr'.ker ≃ₜ* pr.ker) (h₀) (h₁) (hf)
    (Θ : E' ≃ₜ* E) (H : IsCuspScalingIso (markedExtensionOfKernelIso h' c θ₀ h₀ hf) (markedExtensionOfKernelIso h c (.refl _) h₁ hf) (fun _ => 1) Θ) : IsMarkedExtensionIso pr pr' x x' Θ.toMulEquiv := by
  refine ⟨Θ.continuous, H.1, fun i => ?_⟩
  obtain ⟨q, hq⟩ := H.2 i
  obtain ⟨u, hu⟩ := isConj_iff.1 (h₀ i).symm
  change Θ (θ₀.symm (c i (ofAdd 1)) : pr'.ker) = ((q * c i (ofAdd 1) * q⁻¹ : pr.ker) : E) at hq
  have a : x' i = θ₀.symm u * θ₀.symm (c i (ofAdd 1)) * (θ₀.symm u)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, hu, θ₀.symm_apply_apply]
  refine ⟨Θ (θ₀.symm u : pr'.ker) * q, mul_mem ((H.1 _).trans (θ₀.symm u).2) q.2, ?_⟩
  change Θ (x' i : E') = _
  rw [a, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv, hq, hc]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group
open NumberField
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)

theorem local_field_lemma_two_of_lemmas (l : ℕ) [Fact l.Prime] : NumberFieldExtensionPair → ExtensionPairComparison → LocalGaloisLemmaAtPrime → TwoMarkedExtensionsLemma l := by
  intro hAE hGF hCI k _ _ E E' _ _ _ _ _ _ pr pr' n x x' s S hf hM hM' hS hc
  have := isProfiniteGroup_galoisGroup k (Kb k)
  have := gal_int k (Kb k)
  have := profinite_ker_of_continuous pr hM.1
  have := profinite_ker_of_continuous pr' hM'.1
  have h : isExtensionMarking (cy l k (Kb k)) s pr x := hM
  have h' : isExtensionMarking (cy l k (Kb k)) s pr' x' := hM'
  have up : ∀ v : Ideal (𝓞 k), v.IsMaximal → (l : 𝓞 k) ∈ v → ∃ w : Ideal (𝓞 (Kb k)), w.IsMaximal ∧ (l : 𝓞 (Kb k)) ∈ w ∧
      w.comap (algebraMap (𝓞 k) (𝓞 (Kb k))) = v := fun v hv hl => by
    obtain ⟨w, hw, e⟩ := gal_over k (Kb k) v
    exact ⟨w, hw, by simpa [← e, Ideal.mem_comap] using hl, e⟩
  obtain ⟨w₀, hw₀⟩ : S.Nonempty := hc.elim (fun a => by
    obtain ⟨v, hv, hl⟩ := gal_place k l
    obtain ⟨w, hw, hl, -⟩ := up v hv hl
    exact ⟨w, a w hw hl⟩) And.left
  have hθ : ∀ w : S, ∃ θ : pr'.ker ≃ₜ* pr.ker, Iso (w.1.inertia (AbsGaloisGroup₂ k) ⊓ s.ker) pr pr' x x' θ.toMulEquiv := fun w => by
    obtain ⟨θ, H⟩ := (hS w.1 w.2).2.2
    exact ⟨⟨θ, H.1, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := θ.toEquiv) H.1⟩, H⟩
  choose θ hθ using hθ
  have hx : ∀ i, ∃ c : Multiplicative ℤ_[l] →ₜ* pr.ker, c (ofAdd 1) = x i := fun i => by
    obtain ⟨-, ε, hε, a, -⟩ := hM.2.2 1 i
    exact ⟨⟨ε, hε⟩, a.trans (by simp)⟩
  choose c hx using hx
  have fr : Fr l (c 0 (ofAdd 1)) (c 1 (ofAdd 1)) := by
    rw [hx, hx]; exact isFreeProPOnPair_of_free_vec hf
  have h₀ : ∀ i, IsConj (θ ⟨w₀, hw₀⟩ (x' i)) (c i (ofAdd 1)) := fun i => hx i ▸ (hθ ⟨w₀, hw₀⟩).2.1 i
  have h₁ : ∀ i, IsConj (ContinuousMulEquiv.refl pr.ker (x i)) (c i (ofAdd 1)) := fun i => hx i ▸ IsConj.refl _
  obtain ⟨m₀, l₀, -⟩ := hS w₀ hw₀
  have m₁ := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 k) w₀
  have key := hAE l k (Kb k) _ E' _ E n s (markedExtensionOfKernelIso h' c _ h₀ fr) (markedExtensionOfKernelIso h c _ h₁ fr) (fun _ => 1) S
    (fun w => w.1.inertia (AbsGaloisGroup₂ k) ⊓ s.ker) ⟨w₀, hw₀⟩ _ (fun _ _ => rfl)
    (fun w => ⟨(hS w.1 w.2).1, (hS w.1 w.2).2.1, by
      rw [Subgroup.inf_relIndex_left]
      exact Subgroup.FiniteIndex.index_ne_zero, _, equivalent_markedExtensionOfKernelIso h h' c hx _ _ h₀ h₁ fr _ (hθ w)⟩)
    (equivalent_markedExtensionOfKernelIso h h' c hx _ _ h₀ h₁ fr _ (hθ _)) (by
      rcases hc with a | ⟨-, a | a⟩
      · refine Or.inl fun v hv hl => ?_
        obtain ⟨w, hw, hl, e⟩ := up v hv hl
        exact ⟨w, a w hw hl, e⟩
      · exact Or.inl fun v hv hl => ⟨w₀, hw₀, a _ _ m₁ hv (by simpa [Ideal.mem_comap] using l₀) hl⟩
      · exact Or.inr ⟨a.1, fun v hv hl => ⟨w₀, hw₀, a.2 _ _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _) hv
          (by simpa [Ideal.mem_comap] using l₀) hl⟩⟩)
  obtain ⟨g, -, hg⟩ := hCI l k (Kb k) w₀ m₀ l₀
  obtain ⟨Θ, H, -⟩ := hGF l _ _ E' _ E n _ s _ _ _ _ ⟨g, hg⟩ key
  exact ⟨_, MIso_of_Glo h h' c hx _ h₀ h₁ fr Θ H⟩
end ProPGrothendieck.MeasureValuedCocycles
