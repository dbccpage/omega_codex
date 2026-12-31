import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Function AnabelianReciprocityLaw

variable {p g : ℕ} {k K G G' : Type} [Field k] [Field K]

section global
variable {l : Filter G} {u v : G → k ≃+* k}

theorem tendsto_globalGalois : Tendsto u l (globalGalois k) ↔ ∀ c, ∀ᶠ i in l, u i c = c :=
  tendsto_iInf.trans (forall_congr' fun _ => tendsto_principal)

theorem eventually_globalGalois_apply (c : k) : ∀ᶠ σ in globalGalois k, σ c = c :=
  tendsto_globalGalois.1 tendsto_id c

theorem eventually_globalGalois {q : (k ≃+* k) → Prop} :
    (∀ᶠ σ in globalGalois k, q σ) ↔ ∃ S : Finset k, ∀ σ : k ≃+* k, (∀ c ∈ S, σ c = c) → q σ := by
  simp [globalGalois, (hasBasis_iInf_principal_finite _).eventually_iff, Set.exists_finite_iff_finset]

theorem hasBasis_globalGalois : (globalGalois k).HasBasis (fun _ : Finset k => True)
    fun S => fixingSubgroup (k ≃+* k) (S : Set k) :=
  ⟨fun s => (eventually_globalGalois (q := (· ∈ s))).trans (by simp [Set.subset_def, mem_fixingSubgroup_iff])⟩

theorem pure_one_le_globalGalois : pure 1 ≤ globalGalois k := le_iInf fun _ => le_principal_iff.2 rfl

instance globalGalois_neBot : (globalGalois k).NeBot := neBot_of_le pure_one_le_globalGalois

theorem tendsto_globalGalois_mul (hu : Tendsto u l (globalGalois k)) (hv : Tendsto v l (globalGalois k)) :
    Tendsto (fun i => u i * v i) l (globalGalois k) := by
  rw [tendsto_globalGalois] at *
  exact fun c => ((hu c).and (hv c)).mono fun i h => (congrArg (u i) h.2).trans h.1

theorem tendsto_globalGalois_inv : Tendsto (·⁻¹) (globalGalois k) (globalGalois k) :=
  tendsto_globalGalois.2 fun c => (eventually_globalGalois_apply c).mono fun σ h => σ.symm_apply_eq.2 h.symm

theorem tendsto_globalGalois_conj (σ₀ : k ≃+* k) :
    Tendsto (fun σ => σ₀⁻¹ * σ * σ₀) (globalGalois k) (globalGalois k) :=
  tendsto_globalGalois.2 fun c => (eventually_globalGalois_apply (σ₀ c)).mono fun _ => σ₀.symm_apply_eq.2

variable (K) in
theorem eventually_globalGalois_of_finite {L : Type} [Field L] [Algebra K L] [Module.Finite K L]
    (ι : L →+* k) : ∀ᶠ σ in globalGalois k,
      (∀ c, σ (ι (algebraMap K L c)) = ι (algebraMap K L c)) → ∀ x, σ (ι x) = ι x := by
  let b := Module.finBasis K L
  filter_upwards [eventually_all.2 fun i => eventually_globalGalois_apply (ι (b i))] with σ hb hK x
  rw [← b.sum_repr x]
  simp only [map_sum, Algebra.smul_def, map_mul, hb, hK]

theorem eventually_globalGalois_numberField [NumberField K] (ι : K →+* k) :
    ∀ᶠ σ in globalGalois k, ∀ x, σ (ι x) = ι x :=
  (eventually_globalGalois_of_finite ℚ ι).mono fun _ h => h (by simp)

theorem nhds_one_eq_comap_globalGalois [Algebra K k] [Algebra.IsAlgebraic K k] :
    𝓝 (1 : Gal(k/K)) = comap AlgEquiv.toRingEquiv (globalGalois k) := by
  refine le_antisymm (Tendsto.le_comap (tendsto_globalGalois.2 fun c =>
    (stabilizer_isOpen_of_isIntegral (K := K) c).mem_nhds (one_mem _))) fun W hW => ?_
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hW
  exact ⟨_, eventually_globalGalois_of_finite K (algebraMap L k), fun σ h => hL (h σ.commutes)⟩

theorem exists_galois_restriction (ι : AlgebraicClosure K →+* k) {σ : k ≃+* k}
    (h : ∀ c, σ (ι (algebraMap K _ c)) = ι (algebraMap K _ c)) :
    ∃ τ : GaloisGroup K, ∀ y, ι (τ y) = σ (ι y) := by
  let _ := ι.toAlgebra
  let _ := (ι.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) k := .of_algebraMap_eq' rfl
  exact ⟨_, (AlgEquiv.ofRingEquiv (R := K) (f := σ) h).restrictNormal_commutes (AlgebraicClosure K)⟩

theorem eventually_exists_galois_restriction [NumberField K] (ι : AlgebraicClosure K →+* k)
    {W : Set (GaloisGroup K)} (hW : W ∈ 𝓝 1) : ∀ᶠ σ in globalGalois k, ∃ τ ∈ W, ∀ y, ι (τ y) = σ (ι y) := by
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hW
  filter_upwards [eventually_globalGalois_numberField (ι.comp (algebraMap K _)),
    eventually_globalGalois_of_finite K (ι.comp (algebraMap L _))] with σ hK h
  obtain ⟨τ, hτ⟩ := exists_galois_restriction ι hK
  exact ⟨τ, hL fun y => ι.injective ((hτ y).trans (h hK y)), hτ⟩

end global

section padic
variable [Fact p.Prime] {l : Filter G} {u v : G → PadicAlgCl p ≃+* PadicAlgCl p}

theorem localGalois_eq :
    localGalois p = globalGalois _ ⊓ 𝓟 {σ : PadicAlgCl p ≃+* PadicAlgCl p | ∀ c : ℚ_[p], σ c = c} := by
  rw [localGalois, nhds_one_eq_comap_globalGalois, map_comap]
  congr 2
  exact Set.ext fun σ => ⟨fun ⟨τ, e⟩ => e ▸ τ.commutes, fun h => ⟨.ofRingEquiv h, rfl⟩⟩

theorem localGalois_le_globalGalois : localGalois p ≤ globalGalois _ := localGalois_eq.trans_le inf_le_left

theorem tendsto_localGalois :
    Tendsto u l (localGalois p) ↔ Tendsto u l (globalGalois _) ∧ ∀ᶠ i in l, ∀ c : ℚ_[p], u i c = c := by
  rw [localGalois_eq, tendsto_inf, tendsto_principal]
  rfl

theorem eventually_localGalois_apply (c : PadicAlgCl p) : ∀ᶠ σ in localGalois p, σ c = c :=
  localGalois_le_globalGalois (eventually_globalGalois_apply c)

theorem eventually_localGalois_padic :
    ∀ᶠ σ : PadicAlgCl p ≃+* PadicAlgCl p in localGalois p, ∀ c : ℚ_[p], σ c = c :=
  (tendsto_localGalois.1 tendsto_id).2

theorem eventually_localGalois {q : (PadicAlgCl p ≃+* PadicAlgCl p) → Prop} :
    (∀ᶠ σ in localGalois p, q σ) ↔ ∃ S : Finset (PadicAlgCl p), ∀ σ : PadicAlgCl p ≃+* PadicAlgCl p,
      (∀ c ∈ S, σ c = c) → (∀ c : ℚ_[p], σ c = c) → q σ := by
  rw [localGalois_eq, eventually_inf_principal, eventually_globalGalois]
  rfl

theorem eventually_localGalois_iff_field {q : (PadicAlgCl p ≃+* PadicAlgCl p) → Prop} :
    (∀ᶠ σ in localGalois p, q σ) ↔ ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p),
      FiniteDimensional ℚ_[p] L ∧ ∀ σ ∈ L.fixingSubgroup, q σ.toRingEquiv :=
  krullTopology_mem_nhds_one_iff _ _ _

theorem pure_one_le_localGalois : pure 1 ≤ localGalois p :=
  map_mono (m := AlgEquiv.toRingEquiv) (pure_le_nhds (1 : Gal(PadicAlgCl p/ℚ_[p])))

instance localGalois_neBot : (localGalois p).NeBot := neBot_of_le pure_one_le_localGalois

theorem tendsto_localGalois_mul (hu : Tendsto u l (localGalois p)) (hv : Tendsto v l (localGalois p)) :
    Tendsto (fun i => u i * v i) l (localGalois p) := by
  rw [tendsto_localGalois] at *
  exact ⟨tendsto_globalGalois_mul hu.1 hv.1,
    (hu.2.and hv.2).mono fun i h c => (congrArg (u i) (h.2 c)).trans (h.1 c)⟩

theorem tendsto_localGalois_inv : Tendsto (·⁻¹) (localGalois p) (localGalois p) :=
  tendsto_localGalois.2 ⟨tendsto_globalGalois_inv.mono_left localGalois_le_globalGalois,
    eventually_localGalois_padic.mono fun σ h c => σ.symm_apply_eq.2 (h c).symm⟩

theorem tendsto_localGalois_conj {σ₀ : PadicAlgCl p ≃+* PadicAlgCl p} (h₀ : ∀ c : ℚ_[p], σ₀ c = c) :
    Tendsto (fun σ => σ₀⁻¹ * σ * σ₀) (localGalois p) (localGalois p) :=
  tendsto_localGalois.2 ⟨(tendsto_globalGalois_conj σ₀).mono_left localGalois_le_globalGalois,
    eventually_localGalois_padic.mono fun σ h c => σ₀.symm_apply_eq.2 (show σ (σ₀ c) = σ₀ c by rw [h₀, h])⟩

end padic

variable {P P' : Type} [Group P] [Group P'] {V : Subgroup P} {V' : Subgroup P'} {α β : MulAut P}

theorem coe_restrictAut (h : ∀ x, x ∈ V ↔ α x ∈ V) (x : V) : (restrictAut V α x : P) = α x := by
  rw [restrictAut, dite_eq_left h]
  rfl

theorem restrictAut_of_not (h : ¬ ∀ x, x ∈ V ↔ α x ∈ V) : restrictAut V α = 1 := dite_eq_right h

@[simp] theorem restrictAut_one : restrictAut V 1 = 1 :=
  MulEquiv.ext fun x => Subtype.ext (coe_restrictAut (α := 1) (fun _ => .rfl) x)

theorem restrictAut_mul (hα : ∀ x, x ∈ V ↔ α x ∈ V) (hβ : ∀ x, x ∈ V ↔ β x ∈ V) :
    restrictAut V (α * β) = restrictAut V α * restrictAut V β := by
  ext x
  simp [coe_restrictAut hα, coe_restrictAut hβ, coe_restrictAut (α := α * β) fun x => (hβ x).trans (hα _)]

@[simp] theorem restrictAut_inv : restrictAut V α⁻¹ = (restrictAut V α)⁻¹ := by
  have : (∀ x, x ∈ V ↔ α⁻¹ x ∈ V) ↔ ∀ x, x ∈ V ↔ α x ∈ V :=
    α.surjective.forall.trans (forall_congr' fun x => by rw [MulAut.inv_apply_self]; exact iff_comm)
  by_cases h : ∀ x, x ∈ V ↔ α x ∈ V
  · rw [eq_inv_iff_mul_eq_one, ← restrictAut_mul (this.2 h) h, inv_mul_cancel, restrictAut_one]
  · rw [restrictAut_of_not h, restrictAut_of_not (this.not.2 h), inv_one]

theorem restrictAut_conj (γ : V) : restrictAut V (MulAut.conj γ.1) = MulAut.conj γ :=
  MulEquiv.ext fun x => Subtype.ext <| coe_restrictAut (α := MulAut.conj γ.1)
    (fun _ => ((mul_mem_cancel_right γ⁻¹.2).trans (mul_mem_cancel_left γ.2)).symm) x

theorem restrictAut_conj_of_normal [hV : V.Normal] (γ : P) :
    restrictAut V (MulAut.conj γ) = MulAut.conjNormal γ :=
  MulEquiv.ext fun x => Subtype.ext <| coe_restrictAut (α := MulAut.conj γ)
    (fun _ => by rw [MulAut.conj_apply, hV.mem_comm_iff, inv_mul_cancel_left]) x

variable [TopologicalSpace P] [TopologicalSpace P']

theorem continuous_restrictAut (V : Subgroup P) (hα : Continuous α) : Continuous (restrictAut V α) := by
  unfold restrictAut
  split
  exacts [(hα.comp continuous_subtype_val).subtype_mk _, continuous_id]

def restrictEquiv (e : P ≃ₜ* P') (h : ∀ x, x ∈ V ↔ e x ∈ V') : V ≃ₜ* V' :=
  .mk' (e.toHomeomorph.subtype h) fun x y => Subtype.ext (map_mul e x.1 y.1)

@[simp] theorem coe_restrictEquiv (e : P ≃ₜ* P') (h : ∀ x, x ∈ V ↔ e x ∈ V') (x : V) :
    (restrictEquiv e h x : P') = e x := rfl

theorem restrictAut_restrictEquiv (e : P ≃ₜ* P') (h : ∀ x, x ∈ V ↔ e x ∈ V') {β' : MulAut P'}
    (hβ : ∀ x, β' (e x) = e (β x)) (x : V) :
    restrictAut V' β' (restrictEquiv e h x) = restrictEquiv e h (restrictAut V β x) := by
  have : (∀ x, x ∈ V' ↔ β' x ∈ V') ↔ ∀ x, x ∈ V ↔ β x ∈ V := e.surjective.forall.trans (by simp [h, hβ])
  by_cases H : ∀ x, x ∈ V ↔ β x ∈ V
  · ext
    simp [coe_restrictAut H, coe_restrictAut (this.2 H), hβ]
  · simp [restrictAut_of_not H, restrictAut_of_not (this.not.2 H)]

namespace AgreeGenerically
variable [Fact p.Prime] {l l₁ : Filter G} {l' : Filter G'} {Φ Ψ Θ : G → MulAut P} {Φ' Ψ' : G → MulAut P'}

theorem of_eventuallyEq (h : Φ =ᶠ[l] Ψ) : AgreeGenerically p V l Φ Ψ :=
  .of_forall fun _ => .of_eventuallyEq (h.fun_comp _)

theorem symm (H : AgreeGenerically p V l Φ Ψ) : AgreeGenerically p V l Ψ Φ :=
  Eventually.mono H fun _ h => h.symm

theorem trans (H : AgreeGenerically p V l Φ Ψ) (H' : AgreeGenerically p V l Ψ Θ) :
    AgreeGenerically p V l Φ Θ := (Eventually.and H H').mono fun _ h => h.1.trans h.2

theorem mono (H : AgreeGenerically p V l Φ Ψ) (le : l₁ ≤ l) : AgreeGenerically p V l₁ Φ Ψ :=
  Eventually.mono H fun _ h => h.mono le

theorem comp (H : AgreeGenerically p V l Φ Ψ) {u : G' → G} (hu : Tendsto u l' l) :
    AgreeGenerically p V l' (Φ ∘ u) (Ψ ∘ u) := Eventually.mono H fun _ h => h.comp hu

theorem transport (H : AgreeGenerically p V l Φ Ψ) (e : P ≃ₜ* P') (h : ∀ x, x ∈ V ↔ e x ∈ V')
    (hΦ : ∀ᶠ σ in l, ∀ x, Φ' σ (e x) = e (Φ σ x)) (hΨ : ∀ᶠ σ in l, ∀ x, Ψ' σ (e x) = e (Ψ σ x)) :
    AgreeGenerically p V' l Φ' Ψ' :=
  ((tendsto_generic_comp (restrictEquiv e h)).eventually H).mono fun _ H =>
    H.transport (restrictEquiv e h) (fun _ => rfl) (hΦ.mono fun _ => restrictAut_restrictEquiv e h)
      (hΨ.mono fun _ => restrictAut_restrictEquiv e h)

theorem conj [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (H : AgreeGenerically p V l Φ Ψ) (hα : Continuous α) {W : Subgroup P} (h : ∀ x, x ∈ V ↔ α x ∈ W) :
    AgreeGenerically p W l (fun σ => α * Φ σ * α⁻¹) fun σ => α * Ψ σ * α⁻¹ :=
  H.transport (continuousAut α hα) h (by simp) (by simp)

end AgreeGenerically

structure TendsToOne (l : Filter G) (Φ : G → MulAut P) : Prop where
  continuous : ∀ᶠ σ in l, Continuous (Φ σ)
  eventually_mem : ∀ N : OpenNormalSubgroup P, ∀ᶠ σ in l, ∀ γ, γ⁻¹ * Φ σ γ ∈ N

namespace TendsToOne
variable {l l₁ : Filter G} {l' : Filter G'} {Φ Ψ : G → MulAut P} (H : TendsToOne l Φ)
include H

theorem comp {u : G' → G} (hu : Tendsto u l' l) : TendsToOne l' (Φ ∘ u) := ⟨hu H.1, fun N => hu (H.2 N)⟩

theorem mono (le : l₁ ≤ l) : TendsToOne l₁ Φ := H.comp (tendsto_id'.2 le)

theorem congr (h : Φ =ᶠ[l] Ψ) : TendsToOne l Ψ :=
  ⟨H.1.mp (h.mono fun _ e h => e ▸ h), fun N => (H.2 N).mp (h.mono fun _ e h => e ▸ h)⟩

theorem mul (H' : TendsToOne l Ψ) : TendsToOne l fun σ => Φ σ * Ψ σ :=
  ⟨(H.1.and H'.1).mono fun _ h => h.1.comp h.2, fun N => ((H.2 N).and (H'.2 N)).mono fun σ h γ => by
    simpa [mul_assoc] using mul_mem (h.2 γ) (h.1 (Ψ σ γ))⟩

theorem transport (e : P ≃ₜ* P') {Φ' : G → MulAut P'} (h : ∀ σ x, Φ' σ (e x) = e (Φ σ x)) :
    TendsToOne l Φ' := by
  refine ⟨H.1.mono fun σ cont => ?_, fun N => ?_⟩
  · simpa [comp_def, ← h] using (map_continuous e).comp (cont.comp (map_continuous e.symm))
  filter_upwards [H.2 ⟨N.toOpenSubgroup.comap e.toMonoidHom e.continuous, N.isNormal'.comap _⟩] with σ hσ
  refine e.surjective.forall.2 fun γ => ?_
  rw [h, ← map_inv, ← map_mul]
  exact hσ γ

theorem fixesCharacter [Fact p.Prime] {t : Character p P} (ht : IsOpen (t.ker : Set P)) :
    ∀ᶠ σ in l, FixesCharacter t (Φ σ) :=
  (H.1.and (H.2 ⟨⟨t.ker, ht⟩, t.normal_ker⟩)).mono fun _ h => ⟨h.1, fun x => t.eq_iff.2 (h.2 x)⟩

theorem agreeProjectively_iff [Fact p.Prime] (H' : TendsToOne l Ψ) {t : Character p P}
    (ht : IsOpen (t.ker : Set P)) : AgreeProjectively t l Φ Ψ ↔
      ∀ᶠ σ in l, ∃ c : PadicAlgCl p, memberAction t (Ψ σ) = c • memberAction t (Φ σ) :=
  ProP.agreeProjectively_iff (H.fixesCharacter ht) (H'.fixesCharacter ht)

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]

theorem inv : TendsToOne l fun σ => (Φ σ)⁻¹ :=
  ⟨H.1.mono fun _ => continuous_mulAut_inv, fun N => (H.2 N).mono fun σ h γ => by
    simpa using inv_mem (h ((Φ σ)⁻¹ γ))⟩

theorem conj (hα : Continuous α) : TendsToOne l fun σ => α * Φ σ * α⁻¹ :=
  H.transport (continuousAut α hα) (by simp)

theorem eventually_mem_nhds {U : Set P} (hU : U ∈ 𝓝 1) : ∀ᶠ σ in l, ∀ γ, γ⁻¹ * Φ σ γ ∈ U :=
  let ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hU)
  (H.2 N).mono fun _ h γ => interior_subset (hN (h γ))

theorem eventually_mem_iff (hV : IsOpen (V : Set P)) : ∀ᶠ σ in l, ∀ x, x ∈ V ↔ Φ σ x ∈ V :=
  (H.eventually_mem_nhds (hV.mem_nhds V.one_mem)).mono fun _ h x => by
    rw [← V.mul_mem_cancel_right (h x), mul_inv_cancel_left]

theorem restrict (hV : IsOpen (V : Set P)) : TendsToOne l (restrictAut V ∘ Φ) := by
  refine ⟨H.1.mono fun _ => continuous_restrictAut V, fun N => ?_⟩
  obtain ⟨U, hU, le⟩ := (mem_nhds_induced _ _ _).1 N.mem_nhds_one
  filter_upwards [H.eventually_mem_iff hV, H.eventually_mem_nhds hU] with σ keeps h γ
  exact le (by simpa [coe_restrictAut keeps] using h γ)

theorem tendstoUniformly {Y : Type*} [UniformSpace Y] {f : P → Y} (hf : Continuous f) :
    TendstoUniformly (fun σ x => f (Φ σ x)) f l := fun u hu => by
  obtain ⟨U, hU, h⟩ := isCompact_univ.mem_uniformity_of_prod (f := fun δ x : P => f (x * δ))
    (hf.comp (continuous_snd.mul continuous_fst)).continuousOn (Set.mem_univ 1) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hU
  exact (H.eventually_mem_nhds hU).mono fun σ hσ x => by simpa using h _ (hσ x) x trivial

theorem tendsto_memberAction [Fact p.Prime] {t : Character p P} (ht : IsOpen (t.ker : Set P))
    [FiniteDimensional (PadicAlgCl p) (cohomology t)] (m : Member t) (f : cohomology t) :
    Tendsto (fun σ => memberAction t (Φ σ) m f) l (𝓝 (m f)) := by
  induction (span_memberClass t).ge (Submodule.mem_top (x := m)) using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    exact ((H.tendstoUniformly f.2.1.1).tendsto_at x).congr'
      ((H.fixesCharacter ht).mono fun _ h => (pullback_apply h.1 h.2 f x).symm)
  | zero => exact tendsto_const_nhds
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.const_mul c

end TendsToOne

variable {X : Extension K}

theorem continuous_conjNormal (e : X.E) : Continuous (MulAut.conjNormal e : MulAut X.Δ) :=
  ((IsTopologicalGroup.continuous_conj e).comp continuous_subtype_val).subtype_mk _

namespace Marking
variable (j : Marking X P)

@[simp] theorem id_hom_apply (γ : X.Δ) : (Marking.id X).hom γ = γ := rfl

theorem isEmbedding : IsEmbedding fun γ => (j.hom γ : X.E) :=
  IsEmbedding.subtypeVal.comp j.isOpenEmbedding.isEmbedding

def restrict (V : Subgroup P) (hV : IsOpen (V : Set P)) : Marking X V :=
  ⟨j.hom.comp V.subtype, j.isOpenEmbedding.comp hV.isOpenEmbedding_subtypeVal⟩

@[simp] theorem restrict_hom_apply (hV : IsOpen (V : Set P)) (γ : V) : (j.restrict V hV).hom γ = j.hom γ := rfl

theorem exists_openNormalSubgroup {W : Set P} (hW : W ∈ 𝓝 1) :
    ∃ N : OpenNormalSubgroup X.E, ∀ δ : X.Δ, δ.1 ∈ N → δ ∈ j.hom '' W := by
  obtain ⟨U, hU, le⟩ := (mem_nhds_induced _ _ _).1 (j.isOpenEmbedding.image_mem_nhds.2 hW)
  rw [map_one] at hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hU)
  exact ⟨N, fun δ h => le (interior_subset (s := U) (hN h))⟩

namespace Induces
variable {j} {ι : AlgebraicClosure K →+* k} {l l₁ : Filter (k ≃+* k)} {Φ Ψ : (k ≃+* k) → MulAut P}

theorem mono (H : j.Induces ι l Φ) (le : l₁ ≤ l) : j.Induces ι l₁ Φ := fun U hU => le (H U hU)

theorem congr (H : j.Induces ι l Φ) (h : Φ =ᶠ[l] Ψ) : j.Induces ι l Ψ :=
  fun U hU => (H U hU).mp (h.mono fun _ e h => e ▸ h)

theorem tendsToOne (H : j.Induces ι l Φ) : TendsToOne l Φ := by
  refine ⟨(H _ univ_mem).mono fun σ ⟨e, _, _, h⟩ => j.isEmbedding.continuous_iff.2 ?_, fun N => ?_⟩
  · exact ((IsTopologicalGroup.continuous_conj e).comp j.isEmbedding.continuous).congr fun γ => (h γ).symm
  obtain ⟨M, hM⟩ := j.exists_openNormalSubgroup N.mem_nhds_one
  filter_upwards [H _ M.mem_nhds_one] with σ ⟨e, he, _, h⟩ γ
  refine j.isOpenEmbedding.injective.mem_set_image.1 (hM _ ?_)
  have : (j.hom γ : X.E)⁻¹ * e * j.hom γ * e⁻¹ ∈ M :=
    M.toSubgroup.mul_mem (M.isNormal'.conj_mem' e he _) (M.toSubgroup.inv_mem he)
  simpa [h, mul_assoc] using this

theorem eventually_eq_conj_mul (H : j.Induces ι l Φ) (H' : j.Induces ι l Ψ) {W : Set P} (hW : W ∈ 𝓝 1) :
    ∀ᶠ σ in l, ∃ w ∈ W, Ψ σ = MulAut.conj w * Φ σ := by
  obtain ⟨N, hN⟩ := j.exists_openNormalSubgroup hW
  filter_upwards [H _ N.mem_nhds_one, H' _ N.mem_nhds_one] with σ ⟨e, he, above, h⟩ ⟨e', he', above', h'⟩
  have : X.proj e' = X.proj e := AlgEquiv.ext fun y => ι.injective ((above' y).trans (above y).symm)
  obtain ⟨w, hw, eq⟩ := hN ⟨e' * e⁻¹, by simp [this]⟩ (N.toSubgroup.mul_mem he' (N.toSubgroup.inv_mem he))
  exact ⟨w, hw, MulEquiv.ext fun γ => j.isEmbedding.injective (by simp [h, h', eq, mul_assoc])⟩

theorem agreeProjectively [Fact p.Prime] (H : j.Induces ι l Φ) (H' : j.Induces ι l Ψ) (t : Character p P) :
    AgreeProjectively t l Φ Ψ := .of_inner (by simpa using H.eventually_eq_conj_mul H' univ_mem)

theorem conj {Ψ : (k ≃+* k) → MulAut X.Δ} (H : (Marking.id X).Induces ι (globalGalois k) Ψ) {e : X.E}
    {σ₀ : k ≃+* k} (he : ∀ y, ι (X.proj e y) = σ₀ (ι y)) : (Marking.id X).Induces ι (globalGalois k)
      fun σ => MulAut.conjNormal e * Ψ (σ₀⁻¹ * σ * σ₀) * (MulAut.conjNormal e)⁻¹ := fun U hU => by
  filter_upwards [(tendsto_globalGalois_conj σ₀).eventually
    (H _ (mem_map.1 ((IsTopologicalGroup.continuous_conj e).tendsto' 1 1 (by simp) hU)))] with σ ⟨d, hd, above, h⟩
  simp only [id_hom_apply] at h
  refine ⟨e * d * e⁻¹, hd, (X.proj e).surjective.forall.2 fun y => by simp [he, above], fun γ => ?_⟩
  simp only [id_hom_apply, MulAut.mul_apply, MulAut.conjNormal_apply, h]
  simp [mul_assoc]

variable [IsTopologicalGroup P]

theorem eventually_memberAction_eq [Fact p.Prime] (H : j.Induces ι l Φ) (H' : j.Induces ι l Ψ)
    {t : Character p P} (ht : IsOpen (t.ker : Set P)) :
    ∀ᶠ σ in l, memberAction t (Φ σ) = memberAction t (Ψ σ) := by
  filter_upwards [H.eventually_eq_conj_mul H' (ht.mem_nhds t.ker.one_mem), H.tendsToOne.fixesCharacter ht]
    with σ ⟨w, (hw : t w = 1), e⟩ h
  rw [e, memberAction_mul (.conj w) h, memberAction_conj, hw, Units.val_one, one_smul, one_mul]

variable [CompactSpace P] [TotallyDisconnectedSpace P]

theorem restrict (H : j.Induces ι l Φ) (hV : IsOpen (V : Set P)) :
    (j.restrict V hV).Induces ι l (restrictAut V ∘ Φ) := fun U hU => by
  filter_upwards [H U hU, H.tendsToOne.eventually_mem_iff hV] with σ ⟨e, he, above, h⟩ keeps
  exact ⟨e, he, above, by simp [coe_restrictAut keeps, h]⟩

theorem agreeGenerically [Fact p.Prime] (H : j.Induces ι l Φ) (H' : j.Induces ι l Ψ)
    (hV : IsOpen (V : Set P)) : AgreeGenerically p V l Φ Ψ :=
  .of_forall ((H.restrict hV).agreeProjectively (H'.restrict hV))

end Induces
end Marking

theorem induces_conjNormal {ι : AlgebraicClosure K →+* k} {l : Filter (k ≃+* k)} {s : (k ≃+* k) → X.E}
    (hs : Tendsto s l (𝓝 1)) (above : ∀ᶠ σ in l, ∀ y, ι (X.proj (s σ) y) = σ (ι y)) :
    (Marking.id X).Induces ι l fun σ => MulAut.conjNormal (s σ) :=
  fun _ hU => ((hs.eventually_mem hU).and above).mono fun σ h => ⟨s σ, h.1, h.2, fun _ => rfl⟩

variable [NumberField K]

variable (X) in
theorem eventually_exists_lift (ι : AlgebraicClosure K →+* k) {U : Set X.E} (hU : U ∈ 𝓝 1) :
    ∀ᶠ σ in globalGalois k, ∃ e ∈ U, ∀ y, ι (X.proj e y) = σ (ι y) := by
  have := (X.proj.isOpenMap_of_sigmaCompact X.surjective X.continuous).image_mem_nhds hU
  rw [map_one] at this
  simpa only [Set.exists_mem_image] using eventually_exists_galois_restriction ι this

namespace IsProSurfaceGroup

theorem isCountablyGenerated_nhds (hΔ : IsProSurfaceGroup p g X.Δ) : (𝓝 (1 : X.E)).IsCountablyGenerated := by
  have : Countable (OpenNormalSubgroup X.Δ) := hΔ.toForms.countable_openNormalSubgroup
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (AlgebraicClosure K) := Set.countable_univ_iff.1 <|
    (Algebraic.countable K _).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  choose M hM using fun N : OpenNormalSubgroup X.Δ => (Marking.id X).exists_openNormalSubgroup N.mem_nhds_one
  let U : OpenNormalSubgroup X.Δ ⊕ AlgebraicClosure K → OpenSubgroup X.E :=
    Sum.elim (M · |>.toOpenSubgroup) fun y => .comap X.proj X.continuous ⟨_, stabilizer_isOpen_of_isIntegral y⟩
  suffices 𝓝 (1 : X.E) = ⨅ i, 𝓟 (U i : Set X.E) from this ▸ inferInstance
  refine le_antisymm (le_iInf fun i => le_principal_iff.2 (U i).mem_nhds_one)
    (le_nhds_of_unique_clusterPt fun e he => ?_)
  have mem (i) : e ∈ U i := isClosed_iff_clusterPt.1 (U i).isClosed e (he.mono (iInf_le _ i))
  let δ : X.Δ := ⟨e, AlgEquiv.ext fun y => mem (.inr y)⟩
  refine congrArg Subtype.val (Forms.Rigidity.eq_of_forall_mk_eq (x := δ) (y := 1) fun N => ?_)
  exact (QuotientGroup.eq_one_iff δ).2 ((Set.image_id _).le (hM N δ (mem (.inl N))))

theorem exists_tendsto_lift (hΔ : IsProSurfaceGroup p g X.Δ) (ι : AlgebraicClosure K →+* k) :
    ∃ s : (k ≃+* k) → X.E, Tendsto s (globalGalois k) (𝓝 1) ∧
      ∀ᶠ σ in globalGalois k, ∀ y, ι (X.proj (s σ) y) = σ (ι y) := by
  have := hΔ.isCountablyGenerated_nhds
  obtain ⟨U, hU, basis⟩ := (closed_nhds_basis (1 : X.E)).exists_antitone_subbasis
  let F (σ : k ≃+* k) : Set X.E := {e | ∀ y, ι (X.proj e y) = σ (ι y)}
  have closed (σ : k ≃+* k) (n : ℕ) : IsClosed (U n ∩ F σ) := (hU n).2.inter <| .preimage X.continuous <|
    Set.Subsingleton.isClosed (s := {τ : GaloisGroup K | ∀ y, ι (τ y) = σ (ι y)})
      fun _ h _ h' => AlgEquiv.ext fun y => ι.injective ((h y).trans (h' y).symm)
  have (σ : k ≃+* k) : ∃ e, ∀ n : {n // (U n ∩ F σ).Nonempty}, e ∈ U n ∩ F σ := by
    cases isEmpty_or_nonempty {n // (U n ∩ F σ).Nonempty}
    · exact ⟨1, isEmptyElim⟩
    exact Set.nonempty_iInter.1 <| IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      (Antitone.directed_ge fun _ _ h => Set.inter_subset_inter_left _ (basis.antitone h)) (·.2)
      (fun n => (closed σ n).isCompact) fun n => closed σ n
  choose s hs using this
  have (n : ℕ) : ∀ᶠ σ in globalGalois k, s σ ∈ U n ∩ F σ :=
    (eventually_exists_lift X ι (hU n).1).mono fun σ h => hs σ ⟨n, h⟩
  exact ⟨s, basis.1.tendsto_right_iff.2 fun n _ => (this n).mono fun _ h => h.1, (this 0).mono fun _ h => h.2⟩

theorem exists_induces (hΔ : IsProSurfaceGroup p g X.Δ) (ι : AlgebraicClosure K →+* k) :
    ∃ Ψ, (Marking.id X).Induces ι (globalGalois k) Ψ :=
  let ⟨_, hs, above⟩ := hΔ.exists_tendsto_lift ι
  ⟨_, induces_conjNormal hs above⟩

end IsProSurfaceGroup
end MainClauses.AnabelianReciprocity.ProP
