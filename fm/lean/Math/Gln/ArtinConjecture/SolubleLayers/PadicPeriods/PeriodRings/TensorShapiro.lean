import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TateDeRham
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights
open PadicHodge hiding io
open PadicHodge.W (sD_mul nz fZ)
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {H U : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} {s g : Γ p} {x y : BdRScalarExtension p}

def cp (s : Γ p) : BdRScalarExtension p →+* BdR p := (σD s).toRingHom.comp (nz (fZ p) s⁻¹)
theorem component_apply₂ : cp s x = σD s (nz (fZ p) s⁻¹ x) := rfl
@[simp] theorem component_tmul (a : Qp p) (b : BdR p) : cp s (a ⊗ₜ b) = al a * σD s b := by
  change σD s (al (s⁻¹ a) * b) = _; simp
@[simp] theorem component_algebraMap (a : Qp p) : cp s (algebraMap _ _ a) = al a := by simp
@[simp] theorem component_smul (a : Qp p) : cp s (a • x) = al a * cp s x := by rw [Algebra.smul_def, map_mul, component_algebraMap]
theorem component_ext (h : ∀ s, cp s x = cp s y) : x = y := (PadicHodge.W.nz_spec (fZ p)).1 x y fun s => by
  simpa only [component_apply₂, σD_inv, inv_inv] using congrArg (σD s) (h s⁻¹)

def ga (g : Γ p) : BdRScalarExtension p →ₐ[Qp p] BdRScalarExtension p := algClosureTensorMap (σD g)
@[simp] theorem galoisAction_tmul (a : Qp p) (b : BdR p) : ga g (a ⊗ₜ b) = a ⊗ₜ σD g b := rfl
@[simp] theorem component_galoisAction : cp s (ga g x) = cp (s * g) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [sD_mul]
  | add x y a b => simp only [map_add, a, b]

theorem eventually_component_mul (x : BdRScalarExtension p) : ∀ᶠ u in 𝓝 1, ∀ s, cp (u * s) x = σD u (cp s x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact (ev_fix a).mono fun u e s => by simp [sD_mul, e]
  | add x y a b => exact (a.and b).mono fun u e s => by simp only [map_add, e.1, e.2]

def cob (χ : Γ p → (Qp p)ˣ) (g : Γ p) : BdRScalarExtension p →ₗ[Qp p] BdRScalarExtension p := (χ g : Qp p) • (ga g).toLinearMap - .id
theorem cob_apply : cob χ g x = (χ g : Qp p) • ga g x - x := rfl
@[simp] theorem component_coboundary : cp s (cob χ g x) = al (χ g : Qp p) * cp (s * g) x - cp s x := by
  rw [cob_apply, map_sub, component_smul, component_galoisAction]
theorem eventually_dd_component_eq_component_cob (χ : Γ p → (Qp p)ˣ) (s : Γ p) (x : BdRScalarExtension p) : ∀ᶠ g in 𝓝 1, dd χ s g (cp s x) = cp s (cob χ g x) :=
  (eventually_conj_nhds_one s (eventually_component_mul x)).mono fun g e => by rw [component_coboundary, twistedCoboundary_apply, ← e, cj, inv_mul_cancel_right]

theorem exists_idem (o : IsOpen (U : Set (Γ p))) (s : Γ p) : ∃ e, (∀ g ∈ U, cp (s * g) e = 1) ∧ ∀ g ∉ U, cp (s * g) e = 0 := by
  classical
  obtain ⟨V, oV, h⟩ := ex_open (eventually_conj_nhds_one s⁻¹ (ev_open o))
  obtain ⟨e, he⟩ := (PadicHodge.W.nz_spec (fZ p)).2.2 (fun δ => if δ * s ∈ U then 1 else 0) V oV fun u hu δ => by
    simp only [show δ * u * s = δ * s * cj s⁻¹ u by unfold cj; group, U.mul_mem_cancel_right (h u hu)]
  refine ⟨e, ?_, ?_⟩ <;> intro g hg <;> simp [component_apply₂, he, hg]

theorem exists_induce (o : IsOpen (U : Set (Γ p))) (le : U ≤ H) (s : Γ p) : ∃ (ι : Type) (_ : Fintype ι) (q : ι → Γ p) (e : BdRScalarExtension p),
    (∀ i, q i ∈ H) ∧ (∀ t, cp t e ∈ Fil p 0) ∧ ∀ χ, IsChar H χ → ∀ (v : Γ p → BdRScalarExtension p) Z, Z = ∑ i, (χ (q i) : Qp p) • ga (q i) (e * v (q i)⁻¹) →
      (∀ g ∉ H, cp (s * g) Z = 0) ∧ ∀ g ∈ H, ∃ u ∈ U, ∃ k ∈ H, g = u * k ∧
        al (χ g : Qp p) * cp (s * g) Z = al (χ u : Qp p) * cp (s * u) (v k) := by
  obtain ⟨e, e1, e0⟩ := exists_idem o s
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (H ⧸ U.subgroupOf H)
  refine ⟨H ⧸ U.subgroupOf H, this, fun i => i.out.1, e, fun i => i.out.2, (mul_left_surjective s).forall.2 fun g => ?_, ?_⟩
  · by_cases h : g ∈ U
    exacts [mem_of_eq (leadingTerm_tt_one 0).mem ((e1 g h).trans tt_zero.symm), mem_of_eq (zero_mem _) (e0 g h)]
  rintro χ hχ v _ rfl
  simp only [map_sum, component_smul, component_galoisAction, mul_assoc s, map_mul (cp _)]
  refine ⟨fun g hg => Finset.sum_eq_zero fun i _ => ?_, fun g hg => ?_⟩
  · rw [e0 _ fun h => hg ((H.mul_mem_cancel_right i.out.2).1 (le h)), zero_mul, mul_zero]
  obtain ⟨j, hj⟩ : ∃ j, ∀ i : H ⧸ U.subgroupOf H, j = i ↔ g * i.out.1 ∈ U := ⟨((⟨g, hg⟩⁻¹ : H) : H ⧸ U.subgroupOf H), fun i => by
    conv_lhs => rw [← QuotientGroup.out_eq' i, QuotientGroup.eq, inv_inv]
    rfl⟩
  refine ⟨_, (hj j).1 rfl, _, inv_mem j.out.2, (mul_inv_cancel_right ..).symm, ?_⟩
  rw [Fintype.sum_eq_single j fun i n => by rw [e0 _ ((hj i).not.1 n.symm), zero_mul, mul_zero], e1 _ ((hj j).1 rfl),
    hχ.1 g hg _ j.out.2, Units.val_mul, map_mul, one_mul, mul_assoc]

theorem glue (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) {F : AddSubgroup (BdR p)} (hF : ∀ a, ∀ x ∈ F, al a * x ∈ F) {w : Γ p → BdRScalarExtension p}
    (coc : ∀ g ∈ H, ∀ k ∈ H, ∀ s, cp s ((χ g : Qp p) • ga g (w k) - w (g * k) + w g) ∈ F)
    (loc : ∀ q : Γ p ⧸ H, ∃ s : Γ p, ↑s = q ∧ ∃ u, ∀ᶠ g in 𝓝 1, cp s (w g) - dd χ s g u ∈ F) :
    ∃ u, ∀ g ∈ H, ∀ s, cp s (w g - cob χ g u) ∈ F := by
  simp only [map_add, map_sub, component_smul, component_galoisAction] at coc
  have one : ∀ q : Γ p ⧸ H, ∃ u, ∀ s : Γ p, (q ≠ s → cp s u = 0) ∧ (q = s → ∀ g ∈ H, cp s (w g - cob χ g u) ∈ F) := fun q => by
    obtain ⟨s, rfl, u, h⟩ := loc q
    obtain ⟨x, rfl⟩ : ∃ x, cp s x = u := ⟨1 ⊗ₜ σD s⁻¹ u, by simp⟩
    obtain ⟨U, o, hU⟩ := ex_open ((ev_open ho).and (h.and (eventually_dd_component_eq_component_cob χ s x)))
    obtain ⟨ι, _, q, e, -, -, I⟩ := exists_induce (H := H) o (fun g hg => (hU g hg).1) s
    obtain ⟨Z, eZ⟩ : ∃ Z, Z = ∑ i, (χ (q i) : Qp p) • ga (q i) (e * (w (q i)⁻¹ + x)) := ⟨_, rfl⟩
    obtain ⟨z0, z1⟩ := I χ hχ (fun g => w g + x) Z eZ
    have z : ∀ g ∈ H, al (χ g : Qp p) * cp (s * g) Z - cp s (w g) - cp s x ∈ F := fun g hg => by
      obtain ⟨u, hu, k, hk, rfl, e⟩ := z1 g hg
      obtain ⟨a, b, c⟩ := hU u hu
      exact mem_of_eq (sub_mem (coc u a k hk s) b) (by rw [e, c, component_coboundary, map_add]; ring)
    refine ⟨Z, (mul_left_surjective s).forall.2 fun k => ?_⟩
    simp only [ne_eq, QuotientGroup.eq, inv_mul_cancel_left]
    refine ⟨z0 k, fun hk g hg => ?_⟩
    have : al (χ k : Qp p) * cp (s * k) (w g - cob χ g Z) ∈ F :=
      mem_of_eq (add_mem (sub_mem (coc k hk g hg s) (z _ (mul_mem hk hg))) (z k hk))
        (by rw [map_sub, component_coboundary, hχ.1 k hk g hg, Units.val_mul, map_mul, mul_assoc s]; ring)
    simpa only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] using hF ↑(χ k)⁻¹ _ this
  choose u h using one
  have := H.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (Γ p ⧸ H)
  have e : ∀ s : Γ p, cp s (∑ q, u q) = cp s (u s) := fun s => by rw [map_sum]; exact Fintype.sum_eq_single _ fun q => (h q s).1
  exact ⟨∑ q, u q, fun g hg s => by simpa only [map_sub, component_coboundary, e, QuotientGroup.mk_mul_of_mem s hg] using (h s s).2 rfl g hg⟩

def spn (S : Set (BdR p)) : Submodule (Qp p) (BdRScalarExtension p) := .span _ ((fun b => (1 : Qp p) ⊗ₜ[ℤ_[p]] b) '' S)
theorem tmul_mem {S : Set (BdR p)} (a : Qp p) {b} (h : b ∈ S) : a ⊗ₜ b ∈ spn S := by
  simpa [TensorProduct.smul_tmul'] using (spn S).smul_mem a (Submodule.subset_span ⟨b, h, rfl⟩)
theorem mem_spn_iff_exists_sum_tmul {S : Set (BdR p)} : x ∈ spn S ↔ ∃ (n : ℕ) (a : Fin n → Qp p) (b : Fin n → BdR p), (∀ i, b i ∈ S) ∧ x = ∑ i, a i ⊗ₜ b i := by
  refine ⟨fun h => ?_, fun ⟨n, a, b, h, e⟩ => e ▸ sum_mem fun i _ => tmul_mem _ (h i)⟩
  obtain ⟨n, a, f, rfl⟩ := Submodule.mem_span_set'.1 h
  choose b h e using fun i => (f i).2
  exact ⟨n, a, b, h, by simp [← e, TensorProduct.smul_tmul']⟩

theorem mem_plus : x ∈ spn (Bplus p) ↔ ∀ s, cp s x ∈ Fil p 0 := by
  refine ⟨fun h s => ?_, fun h => ?_⟩
  · obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 h
    simp only [map_sum, component_tmul]; exact sum_mem fun i _ => fil_smul _ (fil_σ _ (mem_Bplus.1 (hb i)))
  choose f hf using fun s => mem_Bplus.2 (fil_σ s (h s⁻¹))
  simp only [component_apply₂, σD_inv, inv_inv] at hf
  obtain ⟨U, o, hU⟩ := (PadicHodge.W.nz_spec (fZ p)).2.1 x
  obtain ⟨y, hy⟩ := PadicHodge.G.ev_surj PadicHodge.G.algClosureToBdRPlusAlgHom f U o fun u hu δ => PadicHodge.W.dD_injective (by rw [hf, hf, hU u hu])
  obtain ⟨z, hz, e⟩ : ∃ z ∈ spn (Bplus p), ∀ δ, nz (fZ p) δ z = algebraMap _ _ (PadicHodge.G.ev PadicHodge.G.algClosureToBdRPlusAlgHom δ y) := by
    clear hy
    induction y with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | tmul a b => exact ⟨_, tmul_mem a ⟨b, rfl⟩, fun δ => by rw [PadicHodge.G.ev_tmul, map_mul]; rfl⟩
    | add _ _ a b => exact ⟨_, add_mem a.choose_spec.1 b.choose_spec.1, by simp [a.choose_spec.2, b.choose_spec.2]⟩
  exact mem_of_eq hz ((PadicHodge.W.nz_spec (fZ p)).1 _ _ fun δ => by rw [e, hy, hf])

def one : BdRScalarExtension p ≃ₗ[Qp p] BdRScalarExtension p ⊗[Qp p] Qp p := (TensorProduct.rid _ _).symm
theorem one_apply : one x = x ⊗ₜ 1 := rfl
theorem tmul_eq_one (a : Qp p) : x ⊗ₜ[Qp p] a = one (a • x) := one.symm_apply_eq.1 rfl
theorem one_mem_per {S : Set (BdR p)} : one x ∈ per (Qp p) S ↔ x ∈ spn S := by
  have : per (Qp p) S = (spn S).map one.toLinearMap := le_antisymm
    (Submodule.span_le.2 fun _ ⟨b, h, a, e⟩ => ⟨_, Submodule.smul_mem _ a (tmul_mem 1 h), (e.trans (tmul_eq_one a)).symm⟩)
    (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun _ ⟨b, h, e⟩ => Submodule.subset_span ⟨b, h, 1, e ▸ rfl⟩))
  simp [this]
theorem deRham_one_sub_eq_coboundary : deRhamTensorRep (ofChar χ) g (one x) - one x = one (cob χ g x) := by
  rw [cob_apply, map_sub, ← tmul_eq_one, one_apply, deRhamTensorRep, TensorProduct.map_tmul, ofChar_apply, mul_one]; rfl

theorem hasBePeriod_iff_exists_coboundary_eq_zero : HasBePeriod H (ofChar χ) ↔ ∃ b ∈ spn (BcrisFrobeniusInvariants p), b ≠ 0 ∧ ∀ g ∈ H, cob χ g b = 0 := by
  simp only [HasBePeriod, one.surjective.exists, one_mem_per, ← sub_eq_zero (a := deRhamTensorRep _ _ _), deRham_one_sub_eq_coboundary, ne_eq, one.map_eq_zero_iff]
theorem ker_iff {c : Γ p → Qp p} : KerExpStar H (ofChar χ) x c ↔ ∃ u ∈ spn (Bplus p), ∀ g ∈ H, c g • x = cob χ g u := by
  simp only [KerExpStar, one.surjective.exists, one_mem_per, deRham_one_sub_eq_coboundary, tmul_eq_one, one.injective.eq_iff]
theorem im_iff {c : Γ p → Qp p} : ImExp H (ofChar χ) x c ↔
    ∃ a, ∃ b ∈ spn (BcrisFrobeniusInvariants p), b - x * a ∈ spn (Bplus p) ∧ ∀ g ∈ H, c g • 1 = cob χ g b := by
  simp only [ImExp, IsExp, one.surjective.exists, one_mem_per, deRham_one_sub_eq_coboundary, tmul_eq_one, one.injective.eq_iff,
    show ∀ a, x • one a = one (x * a) from fun _ => rfl, ← map_sub]

end ArtinSoluble.P.DeRhamPeriods₂
