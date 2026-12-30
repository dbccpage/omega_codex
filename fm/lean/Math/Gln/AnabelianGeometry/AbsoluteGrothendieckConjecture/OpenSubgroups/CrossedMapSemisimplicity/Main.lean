import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.CrossedMapSemisimplicity.AnnihilatingPolynomial

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem generatorPowerAutSemisimple_holds : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.GeneratorPowerAutSemisimple p := by
  intro F _ _ _ _ _ _ x a b φ E hP hF hφ hcont hPro hE hE1 V hV
  classical
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV V.one_mem
  set N : Subgroup F := N0.toSubgroup with hNdef
  haveI hNn : N.Normal := N0.isNormal'
  have hNo : IsOpen (N : Set F) := N0.isOpen'
  have hNV : N ≤ V := fun g hg => hN0 hg
  obtain ⟨n, hn⟩ := hP N hNo hNn
  obtain ⟨j0, hj0⟩ := hPro N hNo hNn
  set j := j0 + n with hj
  set Ph : MulAut F := φ ^ p ^ j with hPhdef
  have htr : Triv (Ph : F → F) N := by
    have : Ph = (φ ^ p ^ j0) ^ p ^ n := by rw [hPhdef, hj, pow_add, pow_mul]
    rw [this]; exact trivial_mod_subgroup_mulAut_pow _ N hj0 _
  have hPhc : Continuous (Ph : F → F) := continuous_mulAut_pow₅ φ hcont _
  have hkeep : Keeps (Ph : F → F) V := fun g => by
    have h1 : g⁻¹ * Ph g ∈ V := hNV (htr g)
    constructor
    · intro hg
      have := V.mul_mem hg (V.inv_mem h1)
      simpa using this
    · intro hg
      have := V.mul_mem hg h1
      simpa using this
  have hxe : ∀ g : F, g ^ (p ^ n) ∈ N := fun g => by
    have h1 : ((g : F ⧸ N)) ^ (Nat.card (F ⧸ N)) = 1 := pow_card_eq_one'
    rw [show Nat.card (F ⧸ N) = p ^ n from hn, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff] at h1
    exact h1
  set T' : Module.End ℤ_[p] (F → F → ℤ_[p]) := LinearMap.funLeft ℤ_[p] (F → ℤ_[p]) (Ph : F → F)
    with hT'
  have hstab : ∀ c ∈ cosetCrossedMaps p V, T' c ∈ cosetCrossedMaps p V := fun c hc =>
    funLeft_mem_cosetCrossedMaps p V N Ph hPhc hNV htr hc
  set W : Finset ℤ_[p] := {0, (a : ℤ_[p]), (b : ℤ_[p])} with hW
  refine ⟨j, W, hkeep, fun lam hlam v hv => ?_⟩
  set Q : ℤ_[p][X] := ∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ j * w))) with hQ
  have hEn : ∀ w : ℕ, E ((p : ℤ_[p]) ^ j * (w : ℤ_[p])) = ((((1 + p ^ 2) ^ w) ^ (p ^ j) : ℕ) : ℤ_[p]) := by
    intro w
    have e1 : (p : ℤ_[p]) ^ j * (w : ℤ_[p]) = ((p ^ j * w : ℕ) : ℤ_[p]) := by push_cast; ring
    rw [e1, isExp_natCast_eq_pow p hE hE1, hE1]
    push_cast
    rw [← pow_mul, mul_comm]
  have hc := crossedMapOfHom_mem p V hV hlam
  set d := aeval T' Q (crossedMapOfHom p V lam) with hd_def
  have hgen : ∀ (g0 : F) (w : ℕ), (w : ℤ_[p]) ∈ W → Ph g0 = g0 ^ (((1 + p ^ 2) ^ w) ^ (p ^ j)) →
      ∀ c ∈ cosetCrossedMaps p V, ∀ t, aeval T' Q c g0 t = 0 := by
    intro g0 w hw hg0 c hc' t
    by_cases hw0 : w = 0
    · subst hw0
      obtain ⟨R, hR⟩ : (X - C (E ((p : ℤ_[p]) ^ j * ((0 : ℕ) : ℤ_[p])))) ∣ Q :=
        Finset.dvd_prod_of_mem (fun w => X - C (E ((p : ℤ_[p]) ^ j * w))) hw
      rw [hEn 0] at hR
      simp only [pow_zero, one_pow, Nat.cast_one] at hR hg0
      rw [hR, map_mul, Module.End.mul_apply]
      exact aeval_funLeft_X_sub_one_apply_of_fixed p Ph (by simpa using hg0) _ t
    · have hne : (0 : ℤ_[p]) ≠ (w : ℤ_[p]) := by exact_mod_cast (Ne.symm hw0)
      have hsub : ({0, (w : ℤ_[p])} : Finset ℤ_[p]) ⊆ W := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [hW]
        · rw [Finset.mem_singleton.mp hz]; exact hw
      have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun w => X - C (E ((p : ℤ_[p]) ^ j * w))) hsub
      rw [Finset.prod_pair hne] at hdvd
      obtain ⟨R, hR⟩ := hdvd
      have h0 : E ((p : ℤ_[p]) ^ j * 0) = 1 := by
        have := hEn 0
        simp only [Nat.cast_zero, pow_zero, one_pow, Nat.cast_one] at this
        exact this
      rw [h0, hEn w] at hR
      obtain ⟨s, hs⟩ := exists_one_add_sq_pow_pow_eq_one_add_mul p w j n (by omega)
      rw [← hQ] at hR
      rw [hR, map_mul, Module.End.mul_apply]
      exact aeval_funLeft_quadratic_apply_eq_zero p V N hNV Ph hstab (hxe g0) hs hg0 (aeval_mem_of_invariant_submodule _ T' hstab R c hc') t
  have hd : d ∈ cosetCrossedMaps p V := aeval_mem_of_invariant_submodule _ T' hstab Q _ hc
  have hx0 : ∀ t, d (x 0) t = 0 := by
    intro t
    refine hgen (x 0) a (by simp [hW]) ?_ _ hc t
    rw [hPhdef, mulAut_pow_apply_of_apply_eq_pow φ _ _ hφ.1 (p ^ j), ← pow_mul]
  have hx1 : ∀ t, d (x 1) t = 0 := by
    intro t
    refine hgen (x 1) b (by simp [hW]) ?_ _ hc t
    rw [hPhdef, mulAut_pow_apply_of_apply_eq_pow φ _ _ hφ.2 (p ^ j), ← pow_mul]
  let K : Subgroup F :=
    { carrier := {g | ∀ t, d g t = 0}
      one_mem' := fun t => crossedMap_one p hd t
      mul_mem' := by
        intro g h hg hh t
        show d (g * h) t = 0
        rw [hd.1, hg t, hh]; ring
      inv_mem' := by
        intro g hg t
        show d g⁻¹ t = 0
        have h1 := hd.1 g⁻¹ g t
        rw [inv_mul_cancel, crossedMap_one p hd, hg] at h1
        linear_combination -h1 }
  have hKc : IsClosed (K : Set F) := by
    have : (K : Set F) = ⋂ t, {g | d g t = 0} := by
      ext g; simp [K]
    rw [this]
    exact isClosed_iInter fun t => isClosed_eq (hd.2.2 t) continuous_const
  have hKtop := eq_top_of_isClosed_of_freeSystem_mem p hP hF K hKc (fun i => by
    fin_cases i
    · exact hx0
    · exact hx1)
  have hdv : d v 1 = 0 := by
    have : v ∈ K := hKtop ▸ Subgroup.mem_top v
    exact this 1
  let ev : (F → F → ℤ_[p]) →ₗ[ℤ_[p]] (F → ℤ_[p]) :=
    { toFun := fun c g => c g 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  set T : Module.End ℤ_[p] (F → ℤ_[p]) := LinearMap.funLeft ℤ_[p] ℤ_[p] (Ph : F → F) with hT
  have hcomm : T.comp ev = ev.comp T' := LinearMap.ext fun c => funext fun g => rfl
  have h1 := congrFun (map_aeval_of_intertwining₂ ev T' T hcomm Q (crossedMapOfHom p V lam)) v
  have h2 : d v 1 = aeval T Q (fun g => crossedMapOfHom p V lam g 1) v := h1
  let S : Submodule ℤ_[p] (F → ℤ_[p]) :=
    { carrier := {f | ∀ u ∈ V, f u = 0}
      add_mem' := fun hf hg u hu => by simp [hf u hu, hg u hu]
      zero_mem' := fun u _ => rfl
      smul_mem' := fun r f hf u hu => by simp [hf u hu] }
  have hS : ∀ f ∈ S, T f ∈ S := fun f hf u hu => hf _ ((hkeep u).mpr hu)
  have hdiff : (fun g => crossedMapOfHom p V lam g 1) - lam ∈ S := fun u hu => by
    simp [c_one_eq p V u hu]
  have h3 := aeval_mem_of_invariant_submodule S T hS Q _ hdiff v hv
  rw [map_sub, Pi.sub_apply, ← h2, hdv] at h3
  linear_combination -h3

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
