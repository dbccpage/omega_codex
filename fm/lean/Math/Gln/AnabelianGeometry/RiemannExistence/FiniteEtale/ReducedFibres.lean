import Gln.AnabelianGeometry.RiemannExistence.FiniteEtale.Statement

noncomputable section

namespace NonPolarizableAndCovers

theorem inv1_exists_pt {C : Type} [CommRing C] [Algebra ℂ C] [Algebra.FiniteType ℂ C]
    (n : Ideal C) (hn : n.IsMaximal) : ∃ ψ : C →ₐ[ℂ] ℂ, RingHom.ker ψ = n := by
  letI : Field (C ⧸ n) := Ideal.Quotient.field n
  haveI : Algebra.FiniteType ℂ (C ⧸ n) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ n) (Ideal.Quotient.mkₐ_surjective ℂ n)
  haveI : Module.Finite ℂ (C ⧸ n) := finite_of_finite_type_of_isJacobsonRing ℂ (C ⧸ n)
  haveI : Algebra.IsIntegral ℂ (C ⧸ n) := Algebra.IsIntegral.of_finite ℂ (C ⧸ n)
  have hsurj : Function.Surjective (algebraMap ℂ (C ⧸ n)) :=
    IsSepClosed.algebraMap_surjective ℂ (C ⧸ n)
  let e : ℂ ≃ₐ[ℂ] C ⧸ n :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (C ⧸ n)) ⟨(algebraMap ℂ (C ⧸ n)).injective, hsurj⟩
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ n), ?_⟩
  ext x
  rw [RingHom.mem_ker]
  show e.symm (Ideal.Quotient.mk n x) = 0 ↔ x ∈ n
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem inv1_pt_eq_of_ker {B : Type} [CommRing B] [Algebra ℂ B] (φ φ' : B →ₐ[ℂ] ℂ)
    (h : RingHom.ker φ ≤ RingHom.ker φ') : φ = φ' := by
  ext b
  have hb : b - algebraMap ℂ B (φ b) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have h2 := h hb
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at h2
  exact h2.symm

theorem inv1_fibre {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C] [Algebra B C]
    [IsScalarTower ℂ B C] [Algebra.FiniteType ℂ C] [Algebra.FiniteType B C] [Algebra.FormallyUnramified B C]
    (hinj : Function.Injective (Pts.res : Pts C → Pts B))
    (m : Ideal B) [hm : m.IsMaximal] (ψ : Pts C) (hψ : RingHom.ker (Pts.res ψ : Pts B).hom = m) (c : C) :
    c - algebraMap ℂ C (ψ.hom c) ∈ Ideal.map (algebraMap B C) m := by
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType B (C ⧸ Ideal.map (algebraMap B C) m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ B _) (Ideal.Quotient.mkₐ_surjective B _)
  haveI : Algebra.FiniteType (B ⧸ m) (C ⧸ Ideal.map (algebraMap B C) m) :=
    Algebra.FiniteType.of_restrictScalars_finiteType B (B ⧸ m) (C ⧸ Ideal.map (algebraMap B C) m)
  haveI : Algebra.FormallyUnramified (B ⧸ m) (C ⧸ Ideal.map (algebraMap B C) m) :=
    Algebra.FormallyUnramified.of_restrictScalars B (B ⧸ m) (C ⧸ Ideal.map (algebraMap B C) m)
  haveI : IsReduced (C ⧸ Ideal.map (algebraMap B C) m) :=
    Algebra.FormallyUnramified.isReduced_of_field (B ⧸ m) (C ⧸ Ideal.map (algebraMap B C) m)
  have hrad : (Ideal.map (algebraMap B C) m).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).2 inferInstance
  haveI : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := ℂ)
  have hjac : (Ideal.map (algebraMap B C) m).jacobson = Ideal.map (algebraMap B C) m := by
    rw [← Ideal.radical_eq_jacobson, hrad.radical]
  rw [← hjac, Ideal.jacobson, Ideal.mem_sInf]
  rintro n ⟨hIn, hn⟩
  obtain ⟨ψ', hψ'⟩ := inv1_exists_pt n hn
  have hker : (Pts.res ψ : Pts B).hom = (Pts.res (A := B) (B := C) ψ').hom := by
    apply inv1_pt_eq_of_ker
    rw [hψ]
    intro b hb
    rw [RingHom.mem_ker]
    show ψ' (algebraMap B C b) = 0
    rw [← RingHom.mem_ker, hψ']
    exact hIn (Ideal.mem_map_of_mem _ hb)
  have heq : (ψ' : Pts C) = ψ := hinj hker.symm
  rw [← hψ', RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [show ψ.hom c = ψ' c from by rw [← heq]; rfl, sub_self]

theorem inv1_proof : FiniteEtaleDef3 := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hBf hC hCf hbij
  haveI := hB; haveI := hBf; haveI := hC; haveI := hCf
  haveI : Algebra.FiniteType ℂ A := inferInstance
  haveI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ A) (inferInstance : Algebra.FiniteType A B)
  haveI : Algebra.FiniteType ℂ C :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ A) (inferInstance : Algebra.FiniteType A C)
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  haveI : Module.Finite B C := Module.Finite.of_restrictScalars_finite A B C
  haveI : Algebra.FormallyEtale B C := Algebra.FormallyEtale.of_restrictScalars (R := A)
  haveI : Algebra.FinitePresentation B C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.Etale B C := ⟨inferInstance, inferInstance⟩
  haveI : Module.Flat B C := inferInstance
  have hpt : ∀ m : Ideal B, m.IsMaximal → ∃ ψ : Pts C, RingHom.ker (Pts.res ψ : Pts B).hom = m := by
    intro m hm
    obtain ⟨φ, hφ⟩ := inv1_exists_pt m hm
    obtain ⟨ψ, hψ⟩ := hbij.2 φ
    exact ⟨ψ, by rw [hψ]; exact hφ⟩
  have hprop : ∀ m : Ideal B, m.IsMaximal → m • (⊤ : Submodule B C) ≠ ⊤ := by
    intro m hm htop
    obtain ⟨ψ, hψ⟩ := hpt m hm
    have h1 : (1 : C) ∈ m • (⊤ : Submodule B C) := by rw [htop]; exact Submodule.mem_top
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h1
    have h2 : Ideal.map (algebraMap B C) m ≤ RingHom.ker ψ.hom := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show (Pts.res ψ : Pts B).hom b = 0
      rw [← RingHom.mem_ker, hψ]
      exact hb
    have h3 := h2 h1
    rw [RingHom.mem_ker, map_one] at h3
    exact one_ne_zero h3
  haveI : Module.FaithfullyFlat B C :=
    { toFlat := inferInstance, submodule_ne_top := hprop }
  refine ⟨FaithfulSMul.algebraMap_injective B C, ?_⟩
  intro c
  let N : Submodule B C := LinearMap.range (Algebra.linearMap B C)
  have hall : ∀ m : Ideal B, m.IsMaximal → ∀ x : C, N.mkQ x ∈ m • (⊤ : Submodule B (C ⧸ N)) := by
    intro m hm x
    haveI := hm
    obtain ⟨ψ, hψ⟩ := hpt m hm
    have hx := inv1_fibre hbij.1 m ψ hψ x
    have hx' : x - algebraMap ℂ C (ψ.hom x) ∈ m • (⊤ : Submodule B C) := by
      rw [Ideal.smul_top_eq_map]; exact hx
    have hN : N.mkQ x = N.mkQ (x - algebraMap ℂ C (ψ.hom x)) := by
      rw [map_sub, eq_comm, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range.2 ⟨algebraMap ℂ B (ψ.hom x), by
        rw [Algebra.linearMap_apply]; exact (IsScalarTower.algebraMap_apply ℂ B C _).symm⟩
    rw [hN]
    refine Submodule.smul_induction_on (p := fun z => N.mkQ z ∈ m • (⊤ : Submodule B (C ⧸ N))) hx'
      (fun r hr y _ => ?_) (fun a b ha hb => ?_)
    · show N.mkQ (r • y) ∈ m • (⊤ : Submodule B (C ⧸ N))
      rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · show N.mkQ (a + b) ∈ m • (⊤ : Submodule B (C ⧸ N))
      rw [map_add]; exact Submodule.add_mem _ ha hb
  have hann : ∀ m : Ideal B, m.IsMaximal → ∃ r : B, r - 1 ∈ m ∧ ∀ q : C ⧸ N, r • q = 0 := by
    intro m hm
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⊤ : Submodule B (C ⧸ N)) (Module.finite_def.1 inferInstance) (by
        rintro q -
        obtain ⟨x, rfl⟩ := N.mkQ_surjective q
        exact hall m hm x)
    exact ⟨r, hr, fun q => hr' q Submodule.mem_top⟩
  have hJ : Module.annihilator B (C ⧸ N) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨r, hr1, hr⟩ := hann M hM
    have hrJ : r ∈ Module.annihilator B (C ⧸ N) := Module.mem_annihilator.2 hr
    have h1 : (1 : B) ∈ M := by
      have h2 := M.sub_mem (hJM hrJ) hr1
      rwa [sub_sub_cancel] at h2
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 h1)
  have h1 : (1 : B) • N.mkQ c = 0 :=
    Module.mem_annihilator.1 (by rw [hJ]; exact Submodule.mem_top) _
  rw [one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨b, hb⟩ := LinearMap.mem_range.1 h1
  exact ⟨b, by rw [← hb, Algebra.linearMap_apply]⟩

end NonPolarizableAndCovers

end
