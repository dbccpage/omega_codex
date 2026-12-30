import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.GroupRingMinimalModel.Nakayama
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.GroupRingMinimalModel
open IsLocalRing

set_option linter.unusedSectionVars false
variable {A : Type} [CommRing A] [IsLocalRing A] {M : Type} [AddCommGroup M] [Module A M] {P : Type} [Group P]

def red {ι : Type} (bas : Module.Basis (ι × P) A M) : M →ₗ[A] (ι →₀ ResidueField A) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap A (ResidueField A)) ∘ₗ Finsupp.lmapDomain A A Prod.fst ∘ₗ
    bas.repr.toLinearMap

theorem red_bas {ι : Type} (bas : Module.Basis (ι × P) A M) (j : ι) (q : P) :
    red bas (bas (j, q)) = Finsupp.single j 1 := by
  simp [red]

theorem red_act (ρ : P → M →ₗ[A] M) (hρ : IsRAct ρ) {ι : Type} (bas : Module.Basis (ι × P) A M)
    (hb : ∀ j q, bas (j, q) = ρ q (bas (j, 1))) (q : P) (x : M) : red bas (ρ q x) = red bas x := by
  have : red bas ∘ₗ ρ q = red bas := bas.ext fun jq => by
    obtain ⟨j, q'⟩ := jq
    have e : ρ q (bas (j, q')) = bas (j, q' * q) := by
      rw [hb j q', hb j (q' * q), hρ.2]; rfl
    rw [LinearMap.comp_apply, e, red_bas, red_bas]
  exact congr($this x)

theorem red_surj {ι : Type} (bas : Module.Basis (ι × P) A M) : Function.Surjective (red bas) := by
  intro v
  refine ⟨v.sum fun j a => Function.surjInv (residue_surjective (R := A)) a • bas (j, 1), ?_⟩
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [map_smul, red_bas, Finsupp.smul_single, Algebra.smul_def, mul_one]
  congr 1
  exact Function.surjInv_eq (residue_surjective (R := A)) _

theorem ker_red_le (ρ : P → M →ₗ[A] M) {ι : Type} (bas : Module.Basis (ι × P) A M)
    (hb : ∀ j q, bas (j, q) = ρ q (bas (j, 1))) : LinearMap.ker (red bas) ≤ radicalSubmodule ρ ⊤ := by
  intro y hy
  set c := bas.repr y
  set e := Finsupp.mapDomain Prod.fst c
  have he : ∀ j, e j ∈ maximalIdeal A := by
    intro j
    have h0 : red bas y = 0 := hy
    have := congrArg (fun f => f j) h0
    simp only [red, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.lmapDomain_apply,
      LinearEquiv.coe_coe, Finsupp.mapRange_apply, Algebra.linearMap_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    exact (residue_eq_zero_iff _).1 this
  set z : M := e.sum fun j a => a • bas (j, 1)
  have hz : z ∈ maximalIdeal A • (⊤ : Submodule A M) :=
    Submodule.finsuppSum_mem _ _ _ _ fun j _ => Submodule.smul_mem_smul (he j) Submodule.mem_top
  have hz' : z = c.sum fun jq a => a • bas (jq.1, 1) := by
    simp only [z, e]
    rw [Finsupp.sum_mapDomain_index (h := fun j a => a • bas (j, 1)) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  have hy' : y = c.sum fun jq a => a • bas jq := (bas.linearCombination_repr y).symm.trans (by
    rw [Finsupp.linearCombination_apply])
  have hw : y - z ∈ augmentationSubmodule ρ ⊤ := by
    rw [hz', hy', ← Finsupp.sum_sub]
    refine Submodule.finsuppSum_mem _ _ _ _ fun jq _ => ?_
    rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    refine (le_iSup (fun q => (⊤ : Submodule A M).map (ρ q - LinearMap.id)) jq.2) ?_
    refine ⟨bas (jq.1, 1), Submodule.mem_top, ?_⟩
    obtain ⟨j, q⟩ := jq
    simp [hb j q]
  have : y = z + (y - z) := by abel
  rw [this]
  exact Submodule.add_mem_sup hz hw

theorem lift_basis [IsArtinianRing A] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : A)) [Finite P] (pg : IsPGroup p P)
    (ρ : P → M →ₗ[A] M) (hρ : IsRAct ρ) {ι : Type} (bas : Module.Basis (ι × P) A M)
    (hb : ∀ j q, bas (j, q) = ρ q (bas (j, 1))) {T : Type} (x : T → M)
    (hli : LinearIndependent (ResidueField A) (red bas ∘ x))
    (hsp : Submodule.span (ResidueField A) (Set.range (red bas ∘ x)) = ⊤) :
    LinearIndependent A (fun tq : T × P => ρ tq.2 (x tq.1)) ∧
      Submodule.span A (Set.range fun tq : T × P => ρ tq.2 (x tq.1)) = ⊤ := by
  set v : T × P → M := fun tq => ρ tq.2 (x tq.1) with hv
  have hv1 : ∀ t, v (t, 1) = x t := fun t => by simp [v, hρ.1]
  have vρ : ∀ q t q', ρ q (v (t, q')) = v (t, q' * q) := fun q t q' => by simp [v, hρ.2]
  have hsp' : Submodule.span A (Set.range v) = ⊤ := by
    apply eq_top_of_le_sup hp pg ρ hρ
    · intro q
      rw [Submodule.map_span_le]
      rintro _ ⟨⟨t, q'⟩, rfl⟩
      rw [vρ]
      exact Submodule.subset_span ⟨_, rfl⟩
    · intro y _
      have hy : red bas y ∈ Submodule.span (ResidueField A) (Set.range (red bas ∘ x)) := hsp ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
      set s : M := c.sum fun t a => Function.surjInv (residue_surjective (R := A)) a • x t
      have hs : s ∈ Submodule.span A (Set.range v) :=
        Submodule.finsuppSum_mem _ _ _ _ fun t _ =>
          Submodule.smul_mem _ _ (hv1 t ▸ Submodule.subset_span ⟨(t, 1), rfl⟩)
      have hrs : red bas s = red bas y := by
        rw [← hc, map_finsuppSum]
        refine Finsupp.sum_congr fun t _ => ?_
        rw [map_smul, Function.comp_apply, ← algebraMap_smul (ResidueField A)]
        congr 1
        exact Function.surjInv_eq _ _
      have hys : y - s ∈ radicalSubmodule ρ ⊤ := ker_red_le ρ bas hb (by rw [LinearMap.mem_ker, map_sub, hrs, sub_self])
      have : y = s + (y - s) := by abel
      rw [this]
      exact Submodule.add_mem_sup hs hys
  refine ⟨?_, hsp'⟩
  set Φ := Finsupp.linearCombination A v with hΦ
  have Φsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hsp']
  let ρ' : P → (T × P →₀ A) →ₗ[A] (T × P →₀ A) := fun q => Finsupp.lmapDomain A A (fun tq : T × P => (tq.1, tq.2 * q))
  have ρ'single : ∀ q t q' (a : A), ρ' q (Finsupp.single (t, q') a) = Finsupp.single (t, q' * q) a := by
    intro q t q' a; simp [ρ']
  have hρ' : IsRAct ρ' := by
    refine ⟨LinearMap.ext fun z => ?_, fun q q' => LinearMap.ext fun z => ?_⟩
    · simp only [ρ', Finsupp.lmapDomain_apply, mul_one, LinearMap.id_apply]
      exact Finsupp.mapDomain_id
    · simp only [ρ', Finsupp.lmapDomain_apply, LinearMap.comp_apply, ← Finsupp.mapDomain_comp]
      congr 1
      funext tq
      simp [mul_assoc]
  have Φρ : ∀ q z, Φ (ρ' q z) = ρ q (Φ z) := by
    intro q
    have : Φ ∘ₗ ρ' q = ρ q ∘ₗ Φ := Finsupp.lhom_ext' fun tq => LinearMap.ext_ring (by
      obtain ⟨t, q'⟩ := tq
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ρ'single, hΦ, Finsupp.linearCombination_single,
        one_smul, vρ])
    exact fun z => congr($this z)
  set pre : ι → (T × P →₀ A) := fun j => Function.surjInv Φsurj (bas (j, 1))
  set σ : M →ₗ[A] (T × P →₀ A) := bas.constr A fun jq => ρ' jq.2 (pre jq.1)
  have bρ : ∀ q j q', ρ q (bas (j, q')) = bas (j, q' * q) := fun q j q' => by
    rw [hb j q', hb j (q' * q), hρ.2]; rfl
  have Φσ : ∀ y, Φ (σ y) = y := by
    have : Φ ∘ₗ σ = LinearMap.id := bas.ext fun jq => by
      obtain ⟨j, q⟩ := jq
      simp only [LinearMap.comp_apply, σ, Module.Basis.constr_basis, Φρ, pre, Function.surjInv_eq, LinearMap.id_apply]
      exact (hb j q).symm
    exact fun y => congr($this y)
  have σρ : ∀ q y, σ (ρ q y) = ρ' q (σ y) := by
    intro q
    have : σ ∘ₗ ρ q = ρ' q ∘ₗ σ := bas.ext fun jq => by
      obtain ⟨j, q'⟩ := jq
      simp only [LinearMap.comp_apply, bρ, σ, Module.Basis.constr_basis]
      rw [hρ'.2]; rfl
    exact fun y => congr($this y)
  set K := LinearMap.ker Φ with hK
  have Kstab : Stab ρ' K := by
    intro q
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : Φ z = 0 := hz
    show Φ (ρ' q z) = 0
    rw [Φρ, hz0, map_zero]
  let bas' : Module.Basis (T × P) A (T × P →₀ A) := Finsupp.basisSingleOne
  have hb' : ∀ t q, bas' (t, q) = ρ' q (bas' (t, 1)) := by
    intro t q; simp [bas', ρ'single]
  set L := Finsupp.linearCombination (ResidueField A) (red bas ∘ x) with hL
  have redΦ : ∀ z, red bas (Φ z) = L (red bas' z) := by
    have : red bas ∘ₗ Φ = L.restrictScalars A ∘ₗ red bas' := bas'.ext fun tq => by
      obtain ⟨t, q⟩ := tq
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, red_bas, hL, Finsupp.linearCombination_single,
        one_smul, Function.comp_apply]
      show red bas (Φ (Finsupp.single (t, q) 1)) = _
      simp only [hΦ, Finsupp.linearCombination_single, one_smul, v]
      exact red_act ρ hρ bas hb q (x t)
    exact fun z => congr($this z)
  have Kle : K ≤ radicalSubmodule ρ' K := by
    intro z hz
    have hz0 : Φ z = 0 := hz
    have hr : red bas' z = 0 := linearIndependent_iff.1 hli _ (by rw [← hL, ← redΦ, hz0, map_zero])
    have hzr : z ∈ radicalSubmodule ρ' ⊤ := ker_red_le ρ' bas' hb' hr
    set π : (T × P →₀ A) →ₗ[A] (T × P →₀ A) := LinearMap.id - σ ∘ₗ Φ with hπ
    have πz : π z = z := by simp [hπ, hz0]
    have πρ : ∀ q, π ∘ₗ ρ' q = ρ' q ∘ₗ π := fun q => LinearMap.ext fun w => by simp [hπ, Φρ, σρ]
    have πK : (⊤ : Submodule A (T × P →₀ A)).map π ≤ K := by
      rintro _ ⟨w, -, rfl⟩
      show Φ (π w) = 0
      simp [hπ, Φσ]
    have := map_radicalSubmodule_le ρ' ρ' π πρ ⊤ (Submodule.mem_map_of_mem hzr)
    rw [πz] at this
    exact radicalSubmodule_mono ρ' πK this
  have Kbot := eq_bot_of_le_radicalSubmodule hp pg ρ' hρ' Kstab Kle
  rw [linearIndependent_iff]
  intro l hl
  have hlK : l ∈ K := hl
  rw [Kbot] at hlK
  exact (Submodule.mem_bot A).1 hlK

end ArtinAllFieldsProofs.GroupRingMinimalModel
