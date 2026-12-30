import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.NormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.TranslationInvariantMass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicInt_torsionFree_multiplicative {x : Multiplicative ℤ_[p]} {n : ℕ} (n0 : n ≠ 0) (e : x ^ n = 1) : x = 1 := by
  have h : (n : ℤ_[p]) * x.toAdd = 0 := by simpa [toAdd_pow, nsmul_eq_mul] using congrArg toAdd e
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (Nat.cast_ne_zero.2 n0)
  · exact toAdd_eq_zero.1 h

theorem surfaceGroup_eq_one_of_pow_p (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (z : Y.Q) (e : z ^ p = 1) : z = 1 := by
  by_contra n
  obtain ⟨f, inj, h⟩ := U.exists_padicInt_embedding_range_eq_centralizer n
  obtain ⟨t, rfl⟩ := (h z).1 (Commute.refl z)
  rw [← map_pow, ← map_one f] at e
  exact n (by rw [padicInt_torsionFree_multiplicative hp.1.ne_zero (inj e), map_one])

omit hp in
theorem H2_of_mulEquiv {N N' : Type} [Group N] [TopologicalSpace N] [Group N'] [TopologicalSpace N'] (e : N ≃* N') (c1 : Continuous e) (c2 : Continuous e.symm)
    (h : H2 p N) : H2 p N' := fun c z => by
  obtain ⟨u, hu⟩ := h (fun a b => c (e a) (e b)) ⟨z.1.comp_continuous (f := fun x : N × N => (e x.1, e x.2)) ((c1.comp continuous_fst).prodMk (c1.comp continuous_snd)),
    fun g h k => by simpa using z.2 (e g) (e h) (e k)⟩
  rw [isCoboundaryOn_top_iff] at hu
  exact ⟨u ∘ e.symm, isCoboundaryOn_top_iff.2 ⟨hu.1.comp_continuous c2, fun g h => by simpa using hu.2 (e.symm g) (e.symm h)⟩⟩

theorem exists_surjective_form_same_ker {E : Type} [Group E] [TopologicalSpace E] (α : E →* Multiplicative ℤ_[p]) (c : Continuous α) (n : α ≠ 1) :
    ∃ (α' : E →* Multiplicative ℤ_[p]) (σ : E), Continuous α' ∧ α' σ = ofAdd 1 ∧ α'.ker = α.ker := by
  classical
  have ex : ∃ v, ∃ e, (α e).toAdd ≠ 0 ∧ (α e).toAdd.valuation = v := by
    obtain ⟨e, he⟩ : ∃ e, α e ≠ 1 := not_forall.1 fun q => n (MonoidHom.ext q)
    exact ⟨_, e, he, rfl⟩
  obtain ⟨σ, s0, sv⟩ := Nat.find_spec ex
  have dv : ∀ e, (α σ).toAdd ∣ (α e).toAdd := fun e => by
    by_cases q : (α e).toAdd = 0
    · rw [q]; exact dvd_zero _
    · have le : (α σ).toAdd.valuation ≤ (α e).toAdd.valuation := sv ▸ Nat.find_min' ex ⟨e, q, rfl⟩
      have a := (PadicInt.mem_span_pow_iff_le_valuation _ q _).2 le
      rw [Ideal.mem_span_singleton] at a
      refine Dvd.dvd.trans ?_ a
      have h2 : (↑(PadicInt.unitCoeff s0) * (p : ℤ_[p]) ^ (α σ).toAdd.valuation) ∣ (p : ℤ_[p]) ^ (α σ).toAdd.valuation := Units.mul_left_dvd.2 dvd_rfl
      rwa [← PadicInt.unitCoeff_spec s0] at h2
  choose a ha using dv
  refine ⟨MonoidHom.mk' (fun e => ofAdd (a e)) fun e e' => ?_, σ, ?_, ?_, ?_⟩
  · rw [← ofAdd_add]
    refine congrArg ofAdd (mul_left_cancel₀ s0 ?_)
    rw [← ha, map_mul, toAdd_mul, ha e, ha e', mul_add]
  · have emb := ((continuous_const.mul continuous_id : Continuous fun x : ℤ_[p] => (α σ).toAdd * x).isClosedEmbedding (mul_right_injective₀ s0))
    refine continuous_ofAdd.comp (emb.isInducing.continuous_iff.2 ?_)
    convert continuous_toAdd.comp c using 1
    funext e
    exact (ha e).symm
  · refine congrArg ofAdd (mul_left_cancel₀ s0 ?_)
    rw [← ha, mul_one]
  · ext e
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · intro h
      have h' : a e = 0 := h
      exact toAdd_eq_zero.1 (by rw [ha, h', mul_zero])
    · intro h
      have h' : (α σ).toAdd * a e = 0 := by rw [← ha, h]; rfl
      exact congrArg ofAdd ((mul_eq_zero.1 h').resolve_left s0)

theorem exists_section_of_surjective_form {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (pr : ProP p E) (α : E →* Multiplicative ℤ_[p]) (c : Continuous α) {σ : E} (s : α σ = ofAdd 1) :
    ∃ θ : Multiplicative ℤ_[p] →* E, Continuous θ ∧ (∀ a, α (θ a) = a) ∧ ∀ a, θ a ∈ (zpowers σ).topologicalClosure := by
  have pz := profinite_of_isClosed₃ (U := (zpowers σ).topologicalClosure) (isClosed_topologicalClosure _)
  have sn : ∀ n : ℤ, (α (σ ^ n)).toAdd = n := fun n => by rw [map_zpow, s, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
  have bij : Function.Bijective (α.comp (zpowers σ).topologicalClosure.subtype) := by
    constructor
    · refine (injective_iff_map_eq_one _).2 fun τ e => by_contra fun ne => ?_
      have e' : α τ.1 = 1 := e
      obtain ⟨U, oU, nU, l⟩ := exists_open_normal_subset₂ (W := {τ.1}ᶜ) isOpen_compl_singleton (fun q => ne (Subtype.ext (Eq.symm q)))
      obtain ⟨m, hm⟩ := pr U oU nU
      have oW : IsOpen {x : E | τ.1⁻¹ * x ∈ U ∧ PadicInt.toZModPow m (α (τ.1⁻¹ * x)).toAdd = 0} :=
        (oU.preimage (continuous_const_mul _)).inter (((isLocallyConstant_toZModPow₇ m).comp_continuous (continuous_toAdd.comp (c.comp (continuous_const_mul _)))).isOpen_fiber 0)
      obtain ⟨x, ⟨x1, x2⟩, n, rfl⟩ := mem_closure_iff.1 (show τ.1 ∈ _root_.closure (zpowers σ : Set E) from τ.2) _ oW (by simp [U.one_mem])
      simp only at x1 x2
      rw [map_mul, map_inv, e', inv_one, one_mul, sn, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at x2
      obtain ⟨k, rfl⟩ := x2
      have x3 : σ ^ (((p ^ m : ℕ) : ℤ) * k) ∈ U := by
        rw [zpow_mul, zpow_natCast, ← hm]
        exact U.zpow_mem (U.pow_index_mem σ) k
      exact l (by simpa using U.mul_mem x3 (U.inv_mem x1)) rfl
    · intro a
      have hC : IsClosed ((fun e => (α e).toAdd) '' ((zpowers σ).topologicalClosure : Set E)) :=
        ((isClosed_topologicalClosure _).isCompact.image (continuous_toAdd.comp c)).isClosed
      obtain ⟨τ, m, e⟩ := hC.closure_subset_iff.2 (by
        rintro _ ⟨n, rfl⟩
        exact ⟨σ ^ n, le_topologicalClosure _ (zpow_mem (mem_zpowers σ) n), sn n⟩) (PadicInt.denseRange_intCast a.toAdd)
      exact ⟨⟨τ, m⟩, e⟩
  let e := MulEquiv.ofBijective _ bij
  have ce : Continuous e.toEquiv := c.comp continuous_subtype_val
  refine ⟨(zpowers σ).topologicalClosure.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp (ce.homeoOfEquivCompactToT2).symm.continuous, fun a => e.apply_symm_apply a, fun a => (e.symm a).2⟩

theorem le_finrank_inf_ker {k V C : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup C] [Module k C] (D : V →ₗ[k] V) (R : V →ₗ[k] C) (A : Submodule k V) [FiniteDimensional k A]
    (sA : ∀ f ∈ A, D f ∈ A) (hK : ∀ f ∈ A, R f = 0 → R (D f) = 0) {m : ℕ} (v : Fin m → V) (vA : ∀ i, v i ∈ A) (vD : ∀ i, R (D (v i)) = 0)
    (li : ∀ c : Fin m → k, R (∑ i, c i • v i) = 0 → c = 0) : m ≤ Module.finrank k (A ⊓ LinearMap.ker D : Submodule k V) := by
  have f1 : FiniteDimensional k (A ⊓ LinearMap.ker R : Submodule k V) := Submodule.finiteDimensional_of_le inf_le_left
  have f2 : FiniteDimensional k (A ⊓ LinearMap.ker D : Submodule k V) := Submodule.finiteDimensional_of_le inf_le_left
  let Φ : (Fin m → k) × (A ⊓ LinearMap.ker R : Submodule k V) →ₗ[k] V := (Fintype.linearCombination k v).coprod (Submodule.subtype _)
  have Φa : ∀ x, Φ x = ∑ i, x.1 i • v i + x.2.1 := fun x => by simp [Φ, Fintype.linearCombination_apply]
  have ΦA : ∀ x, Φ x ∈ A := fun x => by
    rw [Φa]; exact A.add_mem (A.sum_mem fun i _ => A.smul_mem _ (vA i)) x.2.2.1
  have ΦK : ∀ x, (D ∘ₗ Φ) x ∈ (A ⊓ LinearMap.ker R : Submodule k V) := fun x => ⟨sA _ (ΦA x), by
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Φa, map_add, map_add, hK _ x.2.2.1 x.2.2.2]
    simp [map_sum, vD]⟩
  have h1 := ((D ∘ₗ Φ).codRestrict _ ΦK).finrank_range_add_finrank_ker
  rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_le (LinearMap.range ((D ∘ₗ Φ).codRestrict _ ΦK))
  have h3 : Module.finrank k (LinearMap.ker ((D ∘ₗ Φ).codRestrict _ ΦK)) ≤ Module.finrank k (A ⊓ LinearMap.ker D : Submodule k V) :=
    LinearMap.finrank_le_finrank_of_injective (f := (Φ.domRestrict _).codRestrict _ fun x => ⟨ΦA x.1, congrArg Subtype.val (LinearMap.mem_ker.1 x.2)⟩) (by
      refine (injective_iff_map_eq_zero _).2 fun x e => ?_
      have e1 : Φ x.1 = 0 := congrArg Subtype.val e
      have e2 := congrArg R e1
      rw [Φa, map_add, show R x.1.2.1 = 0 from x.1.2.2.2, add_zero, map_zero] at e2
      have e3 := li _ e2
      rw [Φa, e3] at e1
      exact Subtype.ext (Prod.ext e3 (Subtype.ext (by simpa using e1))))
  omega
end ProPGrothendieck.SO.D
