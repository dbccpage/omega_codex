import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic

namespace ArtinSoluble.MatRep
open Matrix Lines Charts

variable {p : ℕ} [Fact p.Prime] {A A' R R' ι ι' ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A']
  [IsAdicComplete (IsLocalRing.maximalIdeal A') A'] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ν] [DecidableEq ν]
  {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {S Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R} {e : ι → ν → R}

variable (A ρ Q ℓ e) in
structure IsDualLines : Prop where
  unram : ∀ i, (Q i).w.I ≤ K
  fixed : ∀ i, ρ (inK K (Q i).φ) *ᵥ e i = e i
  pair : ∀ i (ψ : ℤ_[p] →+* A), ψ ((Q i).w.tame (Q i).τ) • (ℓ i ⬝ᵥ e i) = 1

theorem _root_.ArtinSoluble.Lines.isUnit_tame {q : Marked p} (h : q.IsDeep K) (hu : q.w.I ≤ K) : IsUnit (q.w.tame q.τ) := by
  obtain ⟨t, ht, e⟩ := Place.tame_surjOn h.moving.not_mem_pPlaces 1
  exact isUnit_of_dvd_one (e ▸ h.isTau.2 t ⟨ht, hu ht⟩)

theorem tate_φ {q : Marked p} (h : q.IsDeep K) : ρ.tate A (inK K q.φ) = (ρ (inK K q.φ)⁻¹)ᵀ := by
  rw [tate_apply, epsChar_eq_one (mem_epsKer.1 (h.deep.2 ⟨φ_mem_D h, Subtype.prop _⟩))]; simp

namespace Lined

theorem τ_eq (h : ρ.Lined A E S Z Q ℓ) (i : ι) : ρ (inK K (Q i).τ) = 1 :=
  h.rep.unr _ (τ_mem_inertiaOff (h.new.deep i) (h.new.not_mem i))

theorem exists_dualLines (h : ρ.Lined A E S Z Q ℓ) (hu : ∀ i, (Q i).w.I ≤ K) : ∃ e, ρ.IsDualLines A Q ℓ e := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) h.rep.p_mem
  choose e he hf using fun i => (h.line i).exists_fixed
  choose c hc using fun i => (isUnit_tame (h.new.deep i) (hu i)).exists_right_inv
  exact ⟨fun i => ψ (c i) • e i, hu, fun i => by rw [mulVec_smul, hf], fun i ψ' => by
    rw [padicHom_unique h.rep.p_mem ψ' ψ, dotProduct_smul, he, smul_smul, ← map_mul, hc]; simp⟩

theorem tate (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) : (ρ.tate A).Lined A E.star S (S \ Z) Q e := by
  refine ⟨h.odd, Selmer.balanced_compl h.bal, h.rep.tate h.bal.level.pPlaces_subset, h.new, fun i => ?_⟩
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) h.rep.p_mem
  have h1 := he.pair i ψ
  rw [Algebra.smul_def] at h1
  rw [tate_φ (h.new.deep i)]
  exact ((h.line i).smul (.of_mul_eq_one _ h1)).dual (by simp [← map_mul]) (by rwa [smul_dotProduct]) (he.fixed i)

theorem dual_dual (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) : (ρ.tate A).IsDualLines A Q e ℓ := by
  refine ⟨he.unram, fun i => ?_, fun i ψ => by rw [dotProduct_comm, he.pair]⟩
  have : ℓ i ᵥ* ρ (inK K (Q i).φ) = ℓ i := by simpa using (h.line i).vecMul_φ
  rw [tate_φ (h.new.deep i), mulVec_transpose]
  conv_lhs => rw [← this, vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one]

theorem apply_τ (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) {T} {k : K.toSubgroup → ν → R}
    (hk : k ∈ ρ.cocycles A T) (ψ : ℤ_[p] →+* A) (i : ι) :
    k (inK K (Q i).τ) = sf K Q ℓ k (.inl i) • ψ ((Q i).w.tame (Q i).τ) • e i := by
  refine (h.line i).isBlock.fixed_ext ?_ (by simp [he.fixed]) (by simp only [dotProductBilin_apply_apply, dotProduct_smul, he.pair]; simp)
  simpa [h.τ_eq, sub_eq_zero] using (Lines.rel hk (h.new.deep i)).symm

theorem reciprocity (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) {Z₁ Z₂ : Set (Place p)} (hZ : S ⊆ Z₁ ∪ Z₂)
    {v v' : ι ⊕ ι → R} (hv : v ∈ ρ.lineSpace A S Z₁ Q ℓ) (hv' : v' ∈ (ρ.tate A).lineSpace A S Z₂ Q e) :
    ∑ i, (v (.inl i) * v' (.inr i) - v (.inr i) * v' (.inl i)) = 0 := by
  obtain ⟨k, hk, rfl⟩ := hv
  obtain ⟨k', hk', rfl⟩ := hv'
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) h.rep.p_mem
  have : CA.IsCNL A := {}
  have hd := h.new.deep
  choose c hc using fun i => (isUnit_tame (hd i) (he.unram i)).exists_left_inv
  rw [← Selmer.reciprocity h.odd (E.complex.mono h.bal.le) (balanced_relaxed h.bal Q).level
    (h.rep.mono Set.subset_union_left) hk.1 hk'.1 h.new.isReps (τ := fun i => inK K (Q i).τ) (φ := fun i => inK K (Q i).φ)
    (fun i => by rw [coe_τ (hd i), coe_φ (hd i)]; exact hd i) he.unram
    (fun v hv => (hZ (hv.1.resolve_right hv.2)).imp (fun a z hz => hk.2 z (hz ▸ a)) fun a z hz => hk'.2 z (hz ▸ a))
    ψ c 1 fun i => by rw [coe_τ (hd i), hc]]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (fun x => algebraMap A R (ψ x)) (hc i)
  rw [(h.tate he).τ_eq, h.apply_τ he hk.1 ψ, (h.tate he).apply_τ (h.dual_dual he) hk'.1 ψ]
  simp only [mulVec_smul, (h.dual_dual he).fixed, one_mulVec, smul_dotProduct, dotProduct_smul, sf_inr_eq_dotProduct,
    dotProduct_comm _ (ℓ i), smul_eq_mul]
  simp only [Algebra.smul_def, map_mul, map_one] at h1 ⊢
  grind

theorem _root_.ArtinSoluble.Lines.dot_conj {T} {k : K.toSubgroup → ν → R} (hk : k ∈ ρ.cocycles A T) {l : ν → R} {x y g : K.toSubgroup}
    (hl : l ᵥ* ρ x = l) (hg : g * y = x * g) : l ᵥ* ρ g ⬝ᵥ k y = l ⬝ᵥ k x := by
  have := congrArg (l ⬝ᵥ k ·) hg
  simp only [hk.mul, lin_apply, dotProduct_add, dotProduct_mulVec, hl] at this
  linear_combination this

end Lined

variable (A ρ S Q ℓ e) in
structure IsPolar (c : 𝔾 p) (B : Matrix ν ν R) (σ : ι → ι) : Prop where
  conj_mem : ∀ x ∈ K.toSubgroup, c * x * c⁻¹ ∈ K.toSubgroup
  level : ∀ w, c • w ∈ S → w ∈ S
  equiv : ∀ x y : K.toSubgroup, c * x * c⁻¹ = y → B * ρ y = ρ.tate A x * B
  invol : Function.Involutive σ
  line : ∀ i, ∃ g : K.toSubgroup, (↑g * c) • Q i = ⟨(Q (σ i)).w, (Q (σ i)).τ⁻¹, (Q (σ i)).φ⟩ ∧ e i ᵥ* B = ℓ (σ i) ᵥ* ρ g

namespace Lined

variable {c : 𝔾 p} {B : Matrix ν ν R} {σ : ι → ι} {v v' : ι ⊕ ι → R}

theorem transport_mem_of (h : ρ.Lined A E S Z Q ℓ) {ρ' : MatRep K.toSubgroup ν R}
    (conj_mem : ∀ x ∈ K.toSubgroup, c * x * c⁻¹ ∈ K.toSubgroup) (level : ∀ w, c • w ∈ S → w ∈ S)
    (equiv : ∀ x y : K.toSubgroup, c * x * c⁻¹ = y → B * ρ y = ρ' x * B) (invol : Function.Involutive σ)
    (line : ∀ i, ∃ g : K.toSubgroup, (↑g * c) • Q i = ⟨(Q (σ i)).w, (Q (σ i)).τ⁻¹, (Q (σ i)).φ⟩ ∧ e i ᵥ* B = ℓ (σ i) ᵥ* ρ g)
    {Z₁ Z₂ : Set (Place p)}
    (hZ : ∀ w ∈ Z₂, c • w ∈ Z₁) (hv : v ∈ ρ.lineSpace A S Z₁ Q ℓ) :
    Sum.elim (fun i => -v (.inl (σ i))) (fun i => v (.inr (σ i))) ∈ ρ'.lineSpace A S Z₂ Q e := by
  obtain ⟨k, hk, rfl⟩ := hv
  have a : IsContCocycle A _ _ k := hk.1
  let γ : K.toSubgroup →* K.toSubgroup :=
    ((MulAut.conj c).toMonoidHom.comp K.toSubgroup.subtype).codRestrict _ fun x => conj_mem x x.2
  have hγ : ∀ x, (γ x : 𝔾 p) = c * x * c⁻¹ := fun _ => rfl
  have hB := fun x => equiv x (γ x) rfl
  refine ⟨fun x => B *ᵥ k (γ x), ⟨a.transport γ (Continuous.subtype_mk
    ((IsTopologicalGroup.continuous_conj c).comp continuous_subtype_val) _) ?_ (B.mulVecLin.restrictScalars A)
    (by simp [hB]), fun z hz => ?_⟩, ?_⟩
  · rintro x ⟨w, hw, hx⟩
    refine ⟨c • w, fun b => hw (b.imp (level w) fun b => ?_), Place.conj_mem_I_smul.2 hx⟩
    obtain ⟨i, g, hg, e1⟩ := Set.mem_iUnion.1 b
    obtain ⟨g', e2, -⟩ := line (σ i)
    have e3 : (↑g' * c) • (Q (σ i)).w = (Q i).w := by simpa [invol i] using congrArg Marked.w e2
    have : K.toSubgroup.map (MulAut.conj c).toMonoidHom = K.toSubgroup := by
      have le : K.toSubgroup.map (MulAut.conj c).toMonoidHom ≤ K.toSubgroup := Subgroup.map_le_iff_le_comap.2 conj_mem
      refine le.antisymm (Subgroup.relIndex_eq_one.1 ?_)
      have := Subgroup.relIndex_mul_index le
      rw [Subgroup.index_map_of_bijective (MulAut.conj c).bijective] at this
      exact (Nat.mul_eq_right Subgroup.FiniteIndex.index_ne_zero).1 this
    refine Set.mem_iUnion.2 ⟨σ i, _, Subgroup.mem_map_equiv.1 (this.ge (K.mul_mem hg g'.2)), ?_⟩
    rw [mul_smul] at e3
    simp only [MulAut.conj_symm_apply, mul_smul, e3, e1, inv_smul_smul]
  · obtain ⟨x, hx⟩ := hk.2 _ (hZ z hz)
    refine ⟨B *ᵥ x, fun g (hg : (g : 𝔾 p) • z = z) => ?_⟩
    simp [hx (γ g) (by simp only [Subgroup.smul_def, hγ, mul_smul, inv_smul_smul, hg]), mulVec_sub, hB]
  · have hd := h.new.deep
    ext (i | i) <;> obtain ⟨g, e1, e2⟩ := line i <;>
      simp only [sf_inl_eq_dotProduct, sf_inr_eq_dotProduct, Sum.elim_inl, Sum.elim_inr, dotProduct_mulVec, e2]
    · have h1 : ρ (inK K (Q (σ i)).τ)⁻¹ = 1 := (MonoidHom.ker ρ).inv_mem (h.τ_eq _)
      rw [dot_conj hk.1 (x := (inK K (Q (σ i)).τ)⁻¹) (by simp [h1]), a.inv]
      · simp [h1]
      · have e3 : _ = (Q (σ i)).τ⁻¹ := congrArg Marked.τ e1
        exact Subtype.ext (by simp [hγ, coe_τ (hd _), ← e3, mul_assoc])
    · have e3 : _ = (Q (σ i)).φ := (congrArg Marked.φ e1 :)
      refine dot_conj hk.1 (by simpa using (h.line _).vecMul_φ) (Subtype.ext ?_)
      simp only [Subgroup.coe_mul, hγ, coe_φ (hd _)]
      simp [← e3, mul_assoc]

theorem transport_mem (h : ρ.Lined A E S Z Q ℓ) (hc : ρ.IsPolar A S Q ℓ e c B σ) {Z₁ Z₂ : Set (Place p)}
    (hZ : ∀ w ∈ Z₂, c • w ∈ Z₁) (hv : v ∈ ρ.lineSpace A S Z₁ Q ℓ) :
    Sum.elim (fun i => -v (.inl (σ i))) (fun i => v (.inr (σ i))) ∈ (ρ.tate A).lineSpace A S Z₂ Q e :=
  h.transport_mem_of hc.conj_mem hc.level hc.equiv hc.invol hc.line hZ hv

theorem form_eq_zero (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) (hc : ρ.IsPolar A S Q ℓ e c B σ)
    (hZ : ∀ w ∈ S \ Z, c • w ∈ Z) (hv : v ∈ ρ.lineSpace A S Z Q ℓ) (hv' : v' ∈ ρ.lineSpace A S Z Q ℓ) :
    Charts.form σ v v' = 0 := by
  rw [← h.reciprocity he (by simp) hv (h.transport_mem hc hZ hv')]
  simp only [Charts.form, Sum.elim_inl, Sum.elim_inr, mul_neg, sub_neg_eq_add, Finset.sum_add_distrib, add_right_inj]
  exact Fintype.sum_bijective σ hc.invol.bijective _ _ fun i => by rw [hc.invol]

theorem green_skew (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) (hc : ρ.IsPolar A S Q ℓ e c B σ)
    (hZ : ∀ w ∈ S \ Z, c • w ∈ Z) : IsSkew σ (ρ.green A S Z Q ℓ) := by
  intro z w
  unfold green
  split_ifs with hG
  · have := h.form_eq_zero he hc hZ (hG.choose_spec.ge (frame_mulVec_mem _ _ (Pi.single w 1)))
      (hG.choose_spec.ge (frame_mulVec_mem _ _ (Pi.single (σ z) 1)))
    simpa [Charts.form, Finset.sum_add_distrib, Matrix.one_apply, hc.invol z, eq_neg_iff_add_eq_zero] using this
  · simp

end Lined
end ArtinSoluble.MatRep
