import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.SplitPairs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev}

def Allowed (S : F.Lev) (𝓝 : Set (Ideal S.Λ)) : Set (Place p) :=
  {w | (w.IsDeep F.G ∧ w.D ≤ F.G) ∧ ∀ 𝔭 ∈ 𝓝, ¬ S.Collides 𝔭 w}

theorem allowed_mem {𝓝 : Set (Ideal S.Λ)} (hf : 𝓝.Finite) (h𝓝 : ∀ 𝔭 ∈ 𝓝, IsPlain S 𝔭) : Allowed S 𝓝 ∈ fresh F :=
  Filter.inter_mem fresh_deep ((hf.eventually_all).2 fun 𝔭 h => (h𝓝 𝔭 h).fresh)

theorem mem_of_marked {H : Subgroup F.G} (hc : IsClosed (H : Set F.G)) {q : Marked p} (hd : q.IsDeep F.G)
    (hτ : deepPrimeTameGenerator hd ∈ H) (hφ : deepPrimeFrobenius hd ∈ H) {g : F.G} (hg : (g : 𝔾 p) ∈ q.w.D) : g ∈ H := by
  have cl : IsClosed ((H.map F.G.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    exact F.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  obtain ⟨y, hy, e⟩ := hd.toIsOver.D_le (K := F.K) cl ⟨deepPrimeTameGenerator hd, hτ, rfl⟩ ⟨deepPrimeFrobenius hd, hφ, rfl⟩ ⟨hg, g.2⟩
  rwa [← Subtype.ext e]

def fixGroup (S : F.Lev) (𝔭 : Ideal S.Λ) : Subgroup F.G where
  carrier := {g | of ℤ_[p] (S.toCl g) - 1 ∈ 𝔭}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change of ℤ_[p] (S.toCl (a * b)) - 1 ∈ 𝔭
    have := add_mem (Ideal.mul_mem_left 𝔭 (of ℤ_[p] (S.toCl a)) hb) ha
    rw [map_mul, map_mul]
    convert this using 1
    ring
  inv_mem' {a} ha := by
    change of ℤ_[p] (S.toCl a⁻¹) - 1 ∈ 𝔭
    have := neg_mem (Ideal.mul_mem_left 𝔭 (of ℤ_[p] (S.toCl a⁻¹)) ha)
    convert this using 1
    rw [mul_sub, mul_one, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, neg_sub]

theorem isClosed_fixGroup (S : F.Lev) (𝔭 : Ideal S.Λ) : IsClosed (fixGroup S 𝔭 : Set F.G) :=
  by
  convert (Sd.isClosed_ker (I := 𝔭)).preimage (map_continuous S.toCl) using 1
  ext x
  exact Sd.character_eq_one_iff_sub_one_mem.symm

theorem finite_homs (T : F.Lev) : {η : F.G → ZMod p | η ∈ T.homs (ZMod p)}.Finite := by
  obtain ⟨s, hs⟩ := (inferInstance : IsFiniteZpModule p T.LevelClassGroup).fg
  choose g hg using fun x : T.LevelClassGroup => QuotientGroup.mk'_surjective (clKer F.G T.set) x
  refine Set.Finite.of_finite_image (f := fun η : F.G → ZMod p => fun x : s => η (g x)) (Set.toFinite _) fun η hη η' hη' e => ?_
  obtain ⟨f, hf⟩ := T.mem_homs_iff.1 hη
  obtain ⟨f', hf'⟩ := T.mem_homs_iff.1 hη'
  let d : F.G → ZMod p := η - η'
  have hd : d ∈ T.homs (ZMod p) := sub_mem hη hη'
  obtain ⟨k, hk⟩ := T.mem_homs_iff.1 hd
  have hdk : ∀ x, d (g x) = (k x).toAdd := fun x => (hk _).trans (by rw [show T.toCl (g x) = x from hg x])
  have hgd : ∀ x ∈ Subgroup.closure (s : Set T.LevelClassGroup), d (g x) = 0 := fun x hx => by
    have : x ∈ k.ker := (Subgroup.closure_le _).2 (fun y hy => by
      have := (hdk y).symm.trans (sub_eq_zero.2 (congrFun e ⟨y, hy⟩))
      exact MonoidHom.mem_ker.2 this) hx
    rw [hdk, MonoidHom.mem_ker.1 this]; rfl
  refine sub_eq_zero.1 (funext fun y => ?_ : d = 0)
  have hc : IsClosed (T.toCl '' {z : F.G | d z = 0}) := by
    have : CompactSpace F.G := isCompact_iff_compactSpace.1 F.K.isClosed.isCompact
    exact ((isClosed_singleton.preimage (T.mem_homs_zmod.1 hd).2.1).isCompact.image (map_continuous T.toCl)).isClosed
  obtain ⟨z, hz, ez⟩ := hc.closure_subset_iff.2 (fun x hx => ⟨g x, hgd x hx, hg x⟩) (hs (T.toCl y))
  exact (homs_toCl hd ez.symm).trans hz

theorem phase1 (hS : S.Full) {ψ₀ : F.G → ZMod p} (h : F.IsStep F' ψ₀) (hψ : ψ₀ ∈ S.homs (ZMod p)) {𝓝 : Set (Ideal S.Λ)}
    (hf : 𝓝.Finite) (h𝓝 : ∀ 𝔭 ∈ 𝓝, IsPlain S 𝔭) :
    ∃ (T₁ : F.Lev), S.DeepLE T₁ ∧ (∀ w ∈ T₁, w ∉ S → w ∈ Allowed S 𝓝) ∧ ∃ ψ φ₀, bar ψ = ψ₀ ∧ Lines T₁ ψ φ₀ ∧
      ∃ g : F.G, ∃ w ∈ T₁, (g : 𝔾 p) ∈ w.D ∧ Van ψ w ∧ bar φ₀ g ≠ 0 ∧ F.ε g = 1 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl g) - 1 ∉ 𝔭 := by
  have hA := allowed_mem hf h𝓝
  obtain ⟨q, hq, hqA, g, hg, eg⟩ := exists_fresh S hA (𝒰 := {g | ψ₀ g = 0})
    ((isOpen_discrete {(0 : ZMod p)}).preimage (S.mem_homs_zmod.1 hψ).2.1) ⟨1, hom_one hψ.1, map_one _⟩
  have hd := hq.deep
  obtain rfl : g = deepPrimeFrobenius hd := Subtype.ext eg
  set T₀ := S.add q.w
  have h0 : S.DeepLE T₀ := ⟨le_add _ _, fun w hw hn => (hqA (hw.resolve_left hn)).1.1⟩
  obtain ⟨⟨ψ₁, hψ₁, rfl⟩, g₁, hg₁, hg₁'⟩ := step_lift hS h hψ
  obtain ⟨w₁, hw₁, -⟩ := hS.witness
  obtain ⟨w₂, hw₂, -⟩ := hS.witnessBar
  have h0' : bar ψ₁ ≠ 0 := fun e => hg₁' (by rw [e]; rfl)
  obtain ⟨T₁, le, hnew, ψ, φ₀, hbar, hl⟩ := exists_level_lines (full_mono hS h0) (homs_mono _ h0.le hψ₁) h0'
    ⟨w₁, hw₁, h.witness w₁ (E.P_subset hw₁)⟩ ⟨w₂, hw₂, h.witness w₂ (E.Pbar_subset_pPlaces hw₂)⟩ _ hA
  have hnew' : ∀ w ∈ T₁, w ∉ S → w ∈ Allowed S 𝓝 := fun w hw hn => by
    by_cases h' : w ∈ T₀
    · exact hqA (h'.resolve_left hn)
    · exact hnew w hw h'
  refine ⟨T₁, ⟨h0.le.trans le, fun w hw hn => (hnew' w hw hn).1.1⟩, hnew', ψ, φ₀, hbar, hl, ?_⟩
  have hqT : q.w ∈ T₁ := le (mem_add_self _ _)
  have v₁ : Van (bar ψ) q.w := hbar ▸ van_marked hψ.1 (S.mem_homs_zmod.1 hψ).2.1 hd (tau_eq_zero hψ hd hq.notMem) hg
  obtain ⟨v, nv⟩ := hl.split q.w hqT v₁
  have t1 : S.toCl (deepPrimeTameGenerator hd) = 1 := toCl_inertia hq.notMem hd.isTau.1.1
  have free : ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl (deepPrimeFrobenius hd)) - 1 ∉ 𝔭 := fun 𝔭 h𝔭 m => by
    refine (hqA (q.w.mem_prime_self _)).2 𝔭 h𝔭 fun x hx => ?_
    exact mem_of_marked (isClosed_fixGroup S 𝔭) hd (show of ℤ_[p] (S.toCl (deepPrimeTameGenerator hd)) - 1 ∈ 𝔭 by simp [t1]) m hx
  by_cases hφ : bar φ₀ (deepPrimeFrobenius hd) = 0
  · refine ⟨deepPrimeFrobenius hd * deepPrimeTameGenerator hd, q.w, hqT, mul_mem (deepPrimeFrobenius_mem_decomposition hd) (deepPrimeTameGenerator_mem_decomposition hd), v, ?_, ?_, fun 𝔭 h𝔭 => ?_⟩
    · intro e
      rw [bar_add hl.hom₀, hφ, zero_add] at e
      exact nv (van_marked (bar_add hl.hom₀) (continuous_bar hl.hom₀) hd e hφ)
    · rw [map_mul, eps_eq_one hd.deep (deepPrimeFrobenius_mem_decomposition hd), eps_eq_one hd.deep (deepPrimeTameGenerator_mem_decomposition hd), one_mul]
    · rw [map_mul, t1, mul_one]; exact free 𝔭 h𝔭
  · exact ⟨deepPrimeFrobenius hd, q.w, hqT, deepPrimeFrobenius_mem_decomposition hd, v, hφ, eps_eq_one hd.deep (deepPrimeFrobenius_mem_decomposition hd), free⟩

end ArtinAllFieldsProofs.TowerMarkedPrimes
