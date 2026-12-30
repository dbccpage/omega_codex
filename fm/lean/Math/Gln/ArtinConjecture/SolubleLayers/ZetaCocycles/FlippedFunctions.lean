import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology Ultra
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} {F : Flip B} {𝒞 : Coeffs B} {S T : Set (Place p)}
  {k : GQ → Finset ℤ} {τ : GQ} {χ : Twist L}

theorem exists_of_fixed (h : IsFixedField L.toSubgroup) : ∃ M : OpenSubgroup GQ, ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ L := by
  have q : IsQuotientMap (toAbsoluteGalois p) := .of_surjective_continuous toAbsGaloisRat_surjective (toAbsoluteGalois p).continuous
  have mem : ∀ g, ofAbsGaloisRat p (toAbsoluteGalois p g) ∈ L.toSubgroup ↔ g ∈ L.toSubgroup := fun g => by
    simpa using L.toSubgroup.mul_mem_cancel_right (h (g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g)) (by simp)) (y := g)
  exact ⟨⟨L.toSubgroup.comap (ofAbsGaloisRat p), q.isOpen_preimage.1 (by convert L.isOpen; exact Set.ext mem)⟩, mem⟩

theorem IsFieldSeq.of_fixed {G : ℕ → Subgroup GQ} (hG : IsFieldSeq L.toSubgroup G) (h : IsFixedField L.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, ∀ g, toAbsoluteGalois p g ∈ G m ↔ g ∈ L := by
  obtain ⟨M, e⟩ := exists_of_fixed h
  have : IsFieldSeq L.toSubgroup fun _ => M.toSubgroup := fun s => (e _).symm.trans (toGQ_ofSeq_mem_iff_eventually M s)
  exact (hG.unique this).mono fun m k => k ▸ e

namespace Base

variable (B)

theorem ev_dec_mem (L : LimitField p) (g : GQ) : ∀ᶠ s in 𝓝 1, B.dec g s ∈ L := (B.isOpen_locSub g L).mem_nhds (one_mem _)

open Classical in
def locChar (χ : Twist L) (g : GQ) (s : PadicHodge.Γ p) : (Qp p)ˣ := if h : ofAbsGaloisRat p (B.loc g s) ∈ L then χ ⟨_, h⟩ else 1

theorem wt_def (χ : Twist L) (g : GQ) : B.wt χ g = P.wt (B.locChar χ g) 1 := rfl

theorem locChar_eq (χ : Twist L) {g s} (h : B.dec g s ∈ L) : B.locChar χ g s = χ ⟨_, h⟩ := dif_pos h

theorem isChar_locChar (χ : Twist L) (g : GQ) : P.IsChar (B.locSub g L) (B.locChar χ g) := by
  refine ⟨fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 ?_⟩
  · rw [B.locChar_eq χ ha, B.locChar_eq χ hb, B.locChar_eq χ ((B.locSub g L).mul_mem ha hb), ← map_mul]
    exact congrArg χ (Subtype.ext (map_mul (B.dec g) a b))
  · exact (Units.continuous_val.comp (χ.continuous.comp (((B.dec g).continuous.comp continuous_subtype_val).subtype_mk
      fun s : B.locSub g L => s.2))).congr fun s => congrArg Units.val (B.locChar_eq χ s.2).symm

theorem wt_incl (h : L₁ ≤ L) (χ : Twist L) : B.wt (χ.comp (incl h)) = B.wt χ := funext fun g =>
  P.wt_congr (B.isOpen_locSub g L₁) fun _ hs => (B.locChar_eq (χ.comp (incl h)) hs).trans (B.locChar_eq χ (h hs)).symm

end Base

theorem Flip.MemTwistComponent.res (h : F.MemTwistComponent k τ S χ) (le : L₁ ≤ L) : F.MemTwistComponent k τ S (χ.comp (incl le)) := by
  obtain ⟨a, i, u, x, x', M, c, h1, h2, h3⟩ := h
  rw [← B.wt_incl le] at x x' h3
  exact ⟨a, i, u.incl le, x, x', M, c, h1, fun g hg => h2 g (le hg), h3⟩

theorem Flip.MemTwistComponent.mono (h : F.MemTwistComponent k τ S χ) (le : S ⊆ T) : F.MemTwistComponent k τ T χ := h.imp fun _ h => { h with unr := h.unr.mono le }

theorem Flip.mix_subset (F : Flip B) : F.mix ⊆ pPlaces p := by
  rintro _ ⟨v, hv, g, -, rfl⟩
  obtain ⟨a, -, rfl⟩ := (B.placesOf_eq _).le hv
  exact Place.smul_mem_pPlaces.2 (B.place_mem a)

def OnCl (S : Set (Place p)) (f : L.toSubgroup → Qp p) : Prop := ∃ g, Continuous g ∧ f = g ∘ toCl _ S

theorem OnCl.of {f : L.toSubgroup → Qp p} (c : Continuous f) (h : ∀ a b, toCl _ S a = toCl _ S b → f a = f b) : OnCl S f := by
  obtain ⟨g, e⟩ := (Function.factorsThrough_iff f).1 fun a b => h a b
  exact ⟨g, (IsQuotientMap.of_surjective_continuous (toCl_surjective _ S) (toCl _ S).continuous).continuous_iff.2 (e ▸ c), e⟩

theorem OnCl.shift {f : L.toSubgroup → Qp p} (h : OnCl S f) (a) : OnCl S fun g => f (a * g) := by
  obtain ⟨f, c, rfl⟩ := h
  exact ⟨fun g => f (toCl _ S a * g), by fun_prop, by ext; simp⟩

variable {A A₁ J : Type} [CommRing A] [CommRing A₁] {X : Family B L A} {X₁ : Family B L₁ A₁} {f : L.toSubgroup → Qp p}

theorem Family.natDegree_H (z : OneFormMeasureTheorem B) {w} (hw : w ∉ X.S₀) : (X.H w).natDegree ≤ X.N := by
  obtain ⟨v, g, hg, e⟩ := exists_ofSeq_mem_prime L w
  rw [← X.H_smul w g hg, e]
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => X.dense _ fun x hx =>
    (X.euler x hx v (by rwa [← e, X.level.stable.smul_mem_iff hg]) i).unique <| HasLim.zero.congr <| (X.rank x hx).mono fun m e =>
      (Polynomial.coeff_eq_zero_of_natDegree_lt ((z.natDegree _ _).trans_lt (e ▸ hi))).symm

theorem Family.OnOpen.isConj {j : A₁ →+* A} (h : X.OnOpen X₁ j Form.IsBC) (hL : IsFixedField L.toSubgroup)
    (hL₁ : IsFixedField L₁.toSubgroup) {a : 𝔾 p} (ha : a ∈ L) (n : ∀ g, a * g * a⁻¹ ∈ L₁ ↔ g ∈ L₁) :
    X.OnOpen X₁ j fun _ π => π.IsConj (toAbsoluteGalois p a) π := h.imp fun d h => ⟨h.1, fun x hx ne => by
  obtain ⟨m, b⟩ := h.2 x hx ne
  refine ⟨m, ?_⟩
  filter_upwards [b, (X.field x hx).of_fixed hL, (X₁.field _ m).of_fixed hL₁] with _ b e e₁
  exact b.isConj ((e a).2 ha) ((toAbsGaloisRat_surjective (p := p)).forall.2 fun g => by rw [← map_inv, ← map_mul, ← map_mul, e₁, e₁, n])⟩

theorem Flipped.bounded (Θ : Flipped X 𝒞 F k) (hS : IsLevel L S) (h0 : X.S₀ ⊆ S) (hχ : F.MemTwistComponent k τ S χ) (hf : OnCl (S \ F.mix) f) :
    ∃ M, ∀ i, ‖Θ.θ i τ S fun g => χ g * f g‖ ≤ M := by
  obtain ⟨a, hχ⟩ := hχ
  obtain ⟨f, hf, rfl⟩ := hf
  obtain ⟨M, h⟩ := Θ.hol τ S hS h0 Empty 1 χ a (fun _ _ _ _ => rfl) 2⁻¹ (by norm_num) (by norm_num)
  obtain ⟨r, hr⟩ := (isCompact_range hf.norm).bddAbove
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm (Qp p) r
  have c0 : 0 < ‖c‖ := ((norm_nonneg _).trans (hr ⟨1, rfl⟩)).trans_lt hc
  refine ⟨‖c‖ * M, fun i => ?_⟩
  obtain ⟨s, -, b, e⟩ := h i (fun g => c⁻¹ * f g) (by fun_prop) fun g => by
    rw [norm_mul, norm_inv, inv_mul_le_one₀ c0]; exact (hr ⟨g, rfl⟩).trans hc.le
  have o : χ * (1 : P.Chars p Empty).comp (1 : Coords L Empty) = χ := mul_one χ
  specialize e 1
  rw [o, P.ev, P.sumAt, tsum_eq_single 0 fun _ h => (h (Subsingleton.elim _ _)).elim] at e
  rw [← inv_mul_le_iff₀ c0, ← norm_inv, ← norm_smul, ← map_smul]
  simp only [Pi.smul_def, smul_eq_mul, mul_left_comm c⁻¹, Function.comp, e hχ isEmptyElim]
  simpa using b 0

section
variable [NormedAddCommGroup J] [NormedSpace 𝒞.C J] {y : A → J} (hy : X.IsLin 𝒞 y) (Θ : Flipped X 𝒞 F k)

abbrev Coeffs.nontriv (𝒞 : Coeffs B) : NontriviallyNormedField 𝒞.C where
  toNormedField := 𝒞.field
  non_trivial := (NormedField.exists_one_lt_norm (Qp p)).elim fun c h => ⟨algebraMap _ _ c, by rwa [norm_algebraMap']⟩

include hy

theorem Family.IsLin.continuous (l : J →ₗ[𝒞.C] 𝒞.C) : Continuous l :=
  letI := 𝒞.nontriv; haveI := 𝒞.bd.complete; haveI := hy.finite; l.continuous_of_finiteDimensional

theorem Family.IsLin.comp (l : J →ₗ[𝒞.C] 𝒞.C) : X.IsLin 𝒞 fun a => l (y a) := by
  refine ⟨inferInstance, by simp [hy.add], fun a b c h => by simp [hy.smul a b c h], fun r hr => ?_⟩
  obtain ⟨d, hd, h⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 ((hy.continuous l).tendsto 0) r hr
  exact (hy.cont d hd).imp fun n k a ha => by simpa using h (y a) (by simpa using k a ha)

theorem Family.IsLin.mul (b : A) : X.IsLin 𝒞 fun a => y (b * a) :=
  ⟨hy.finite, by simp [mul_add, hy.add], fun a d c h => by rw [mul_left_comm, hy.smul _ d c h],
    fun r hr => (hy.cont r hr).imp fun _ h _ ha => h _ (Ideal.mul_mem_left _ b ha)⟩

theorem Family.IsLin.null : Tendsto (fun i => y (Θ.e i)) atTop (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun r hr =>
    (hy.cont r hr).elim fun n h => (Θ.e_null n).mono fun i k => by simpa using h _ k

variable (hS : IsLevel L S) (h0 : X.S₀ ⊆ S) (hχ : F.MemTwistComponent k τ S χ) (hf : OnCl (S \ F.mix) f)
include hS h0 hχ hf

theorem Flipped.hasSum : HasSum (fun i => Θ.θ i τ S (fun g => χ g * f g) • y (Θ.e i)) (Θ.val y τ S χ f) := by
  have := 𝒞.bd.complete; have := hy.finite
  have : IsUltrametricDist 𝒞.C := .of_normedAlgebra (Qp p)
  obtain ⟨M, hM⟩ := Θ.bounded hS h0 hχ hf
  let b := Module.finBasis 𝒞.C J
  refine Summable.hasSum (Summable.congr (summable_sum fun j _ => Summable.smul_const ?_ _) fun i => b.sum_repr _)
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  simpa [Nat.cofinite_eq_atTop] using isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨M, hM⟩) ((hy.comp (b.coord j)).null Θ)

theorem Flipped.val_comp (l : J →ₗ[𝒞.C] 𝒞.C) : Θ.val (fun a => l (y a)) τ S χ f = l (Θ.val y τ S χ f) :=
  HasSum.tsum_eq (by simpa [Function.comp_def] using (Θ.hasSum hy hS h0 hχ hf).map l (hy.continuous l))
end

theorem FlippedJetIdentities.norm_jet [NormedCommRing J] [NormedAlgebra 𝒞.C J] (z : FlippedJetIdentities 𝒞 F) {y : A →+* J} (hy : X.IsLin 𝒞 y) (Θ : Flipped X 𝒞 F k)
    (hS : IsLevel L S) (h0 : X.S₀ ⊆ S) (hχ : F.MemTwistComponent k τ S χ) (hf : OnCl (S \ F.mix) f) {w} (hw : w ∉ S)
    (hf' : OnCl ((S ∪ w.prime L) \ F.mix) f) {φ : L.toSubgroup} (hφ : w.IsFrob L φ) :
    Θ.val y τ (S ∪ w.prime L) χ f = ∑ j ∈ Finset.range (X.N + 1),
      algebraMap (Qp p) 𝒞.C (χ φ) ^ j • (y ((X.H w).coeff j) * Θ.val y τ S χ fun g => f (φ ^ j * g)) := by
  refine Module.eval_apply_injective 𝒞.C (LinearMap.ext fun l => ?_)
  change l _ = l _
  rw [← Θ.val_comp hy (hS.union (w.isPrimeSet_prime _)) (h0.trans Set.subset_union_left) (hχ.mono Set.subset_union_left) hf']
  obtain ⟨f, c, rfl⟩ := id hf
  rw [z.norm _ _ _ _ Θ τ S χ hS h0 hχ w hw φ hφ f c _ (hy.comp l), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← map_pow, algebraMap_smul]
  simp only [map_mul y]
  exact congrArg _ (Θ.val_comp hy hS h0 hχ (hf.shift _) (l ∘ₗ LinearMap.mulLeft _ _))

end ArtinSoluble.Z
