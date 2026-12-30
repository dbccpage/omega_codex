import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.JacobianCriterion.Jacobian
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.SmoothOfDerivations
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA
variable {O : Type} [CommRing O] [IsCNL O] {σ τ : Type}

def relFib {L R : Type} [CommRing L] [CommRing R] (f : L →+* R) (𝔠 : Ideal L) (I 𝔭 : Ideal R) : Submodule R I :=
  (𝔭 • (⊤ : Submodule R I)) ⊔ Submodule.comap (Submodule.subtype I) (𝔠.map f)

theorem smoothAt_of_der (e : σ → τ) (he : Function.Injective e) (f : Ser O σ →ₐ[O] Ser O τ) (hf : ∀ a, f (Ser.X O a) = Ser.X O (e a))
    (𝔠 : Ideal (Ser O σ)) (I 𝔭 : Ideal (Ser O τ)) [IsCNL (Ser O σ ⧸ 𝔠)] [IsCNL (Ser O τ ⧸ I)] (h𝔭 : 𝔭.IsPrime) (hI : I ≤ 𝔭)
    (hc : 𝔠 ≤ I.comap f) (lam : Ser O τ) (hl : lam ∉ 𝔭) (d : Derivation O (Ser O τ) (I ⧸ relFib f.toRingHom 𝔠 I 𝔭))
    (hd : ∀ a, d (f a) = 0) (hdI : ∀ r : I, d r = lam • Submodule.Quotient.mk r) : SmoothAt f 𝔠 I 𝔭 := by
  classical
  refine ⟨inferInstance, h𝔭, hI, hc, ?_⟩
  set Λ := Ser O σ ⧸ 𝔠
  set R := Ser O τ ⧸ I
  set ℓ : Λ →+* R := Ideal.quotientMap I f.toRingHom hc with hℓ
  have hℓmk : ∀ x, ℓ (Ideal.Quotient.mk 𝔠 x) = Ideal.Quotient.mk I (f x) := fun x => Ideal.quotientMap_mk
  have hXm : ∀ s, Ideal.Quotient.mk I (Ser.X O s) ∈ IsLocalRing.maximalIdeal R := fun s => mk_mem_max (Ser.X_mem s)
  have hℓl : ∀ x ∈ IsLocalRing.maximalIdeal Λ, ℓ x ∈ IsLocalRing.maximalIdeal R := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ IsLocalRing.maximalIdeal (Ser O σ) := by
      by_contra h
      exact (IsLocalRing.notMem_maximalIdeal.2 ((IsLocalRing.notMem_maximalIdeal.1 h).map (Ideal.Quotient.mk 𝔠))) hx
    have hfy : f y ∈ IsLocalRing.maximalIdeal (Ser O τ) := by
      by_contra h
      exact (IsLocalRing.notMem_maximalIdeal.2 (isUnit_of_map_unit f y (IsLocalRing.notMem_maximalIdeal.1 h))) hy
    rw [hℓmk]
    exact mk_mem_max hfy
  have hunitO : ∀ o : O, IsUnit (algebraMap O (Ser O τ) o) → IsUnit o := fun o h => by
    have := h.map (Ser.const O (σ := τ))
    rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
  have hunitO' : ∀ o : O, IsUnit (algebraMap O (Ser O σ) o) → IsUnit o := fun o h => by
    have := h.map (Ser.const O (σ := σ))
    rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
  have hr : ∀ r : R, ∃ c, r - ℓ c ∈ IsLocalRing.maximalIdeal R := by
    intro r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨Ideal.Quotient.mk 𝔠 (algebraMap O _ (Ser.const O b)), ?_⟩
    rw [hℓmk, AlgHom.commutes, ← map_sub]
    exact mk_mem_max (Ser.sub_const_mem_max b)
  obtain ⟨a, π, hπ, hC, hπm⟩ := exists_pres ℓ hℓl hr
  have hπC : ∀ x, π (MvPowerSeries.C x) = ℓ x := fun x => by rw [← hC]; rfl
  set P := MvPowerSeries (Fin a) Λ
  haveI : IsCNL P := {}
  have hCalg : ∀ x : Λ, algebraMap Λ P x = MvPowerSeries.C x := fun x => by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hOP : ∀ o : O, algebraMap O P o = MvPowerSeries.C (Ideal.Quotient.mk 𝔠 (algebraMap O _ o)) := fun o => by
    rw [MvPowerSeries.algebraMap_apply]; rfl
  haveI : IsLocalHom (algebraMap O P) := ⟨fun o ho => by
    rw [hOP, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C] at ho
    exact hunitO' o (isUnit_of_mk ho)⟩
  haveI : IsLocalHom (algebraMap O R) := ⟨fun o ho => by
    have h' : algebraMap O R o = Ideal.Quotient.mk I (algebraMap O (Ser O τ) o) := rfl
    rw [h'] at ho
    exact hunitO o (isUnit_of_mk ho)⟩
  have hCm : ∀ x ∈ IsLocalRing.maximalIdeal Λ, MvPowerSeries.C x ∈ IsLocalRing.maximalIdeal P := fun x hx => by
    rw [maximalIdeal_mvPowerSeries, Ideal.mem_comap, MvPowerSeries.constantCoeff_C]; exact hx
  have hXΛ : ∀ i, Ideal.Quotient.mk 𝔠 (Ser.X O i) ∈ IsLocalRing.maximalIdeal Λ := fun i => mk_mem_max (Ser.X_mem i)
  let pf : τ → P := fun s => if h : ∃ i, e i = s then MvPowerSeries.C (Ideal.Quotient.mk 𝔠 (Ser.X O h.choose))
    else (hπ (Ideal.Quotient.mk I (Ser.X O s))).choose
  have hvalueOnGenerators : ∀ i, pf (e i) = MvPowerSeries.C (Ideal.Quotient.mk 𝔠 (Ser.X O i)) := fun i => by
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    have hc : h.choose = i := he h.choose_spec
    simp only [pf, dif_pos h, hc]
  have hpf_π : ∀ s, π (pf s) = Ideal.Quotient.mk I (Ser.X O s) := fun s => by
    by_cases h : ∃ i, e i = s
    · obtain ⟨i, rfl⟩ := h
      rw [hvalueOnGenerators, hπC, hℓmk, hf]
    · simp only [pf, dif_neg h]; exact (hπ _).choose_spec
  have hmemMaximalAll : ∀ s, pf s ∈ IsLocalRing.maximalIdeal P := fun s => by
    by_cases h : ∃ i, e i = s
    · obtain ⟨i, rfl⟩ := h
      rw [hvalueOnGenerators]; exact hCm _ (hXΛ i)
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have := hXm s
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this
      exact this (hpf_π s ▸ hu.map π)
  obtain ⟨ψ, hψ⟩ := AnalyticLocalRing.ex (O := O) (B := P) pf hmemMaximalAll
  have hπO : ∀ o : O, π (algebraMap O P o) = algebraMap O R o := fun o => by
    rw [hOP, hπC, hℓmk, AlgHom.commutes]; rfl
  let π' : P →ₐ[O] R := AlgHom.mk π hπO
  haveI : IsLocalHom (Ideal.Quotient.mkₐ O I) := (Ser.isLocalHom_iff _).2 hXm
  have hπψ' := Ser.hom_ext (Ideal.Quotient.mkₐ O I) (π'.comp ψ) (fun s => by
    simp only [AlgHom.comp_apply, hψ, Ideal.Quotient.mkₐ_eq_mk]; exact (hpf_π s).symm)
  have hπψ : ∀ b, π (ψ b) = Ideal.Quotient.mk I b := fun b => (congrArg (fun g => g b) hπψ').symm
  let ι : Ser O σ →ₐ[O] P := (IsScalarTower.toAlgHom O Λ P).comp (Ideal.Quotient.mkₐ O 𝔠)
  haveI : IsLocalHom (ψ.comp f) := (Ser.isLocalHom_iff _).2 fun i => by
    rw [AlgHom.comp_apply, hf, hψ, hvalueOnGenerators]; exact hCm _ (hXΛ i)
  have hψf' := Ser.hom_ext (ψ.comp f) ι (fun i => by
    rw [AlgHom.comp_apply, hf, hψ, hvalueOnGenerators]
    show _ = algebraMap Λ P (Ideal.Quotient.mk 𝔠 (Ser.X O i))
    rw [hCalg])
  have hψf : ∀ x, ψ (f x) = MvPowerSeries.C (Ideal.Quotient.mk 𝔠 x) := fun x =>
    (congrArg (fun g => g x) hψf').trans (hCalg (Ideal.Quotient.mk 𝔠 x))
  haveI := h𝔭
  set 𝔮 : Ideal R := 𝔭.map (Ideal.Quotient.mk I)
  haveI h𝔮 : 𝔮.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI)
  set K := RingHom.ker π
  set 𝔭' := 𝔮.comap π
  have hK𝔭 : K ≤ 𝔭' := fun k hk => by
    show π k ∈ 𝔮; rw [(RingHom.mem_ker).1 hk]; exact zero_mem _
  have hψ𝔭 : ∀ p ∈ 𝔭, ψ p ∈ 𝔭' := fun p hp => by
    show π (ψ p) ∈ 𝔮; rw [hπψ]; exact Ideal.mem_map_of_mem _ hp
  have hψI : ∀ r : I, ψ r ∈ K := fun r => by
    rw [RingHom.mem_ker, hπψ, Ideal.Quotient.eq_zero_iff_mem]; exact r.2
  have hkill : ∀ p ∈ 𝔭', ∀ m : K ⧸ (𝔭' • ⊤ : Submodule P K), p • m = 0 := by
    intro p hp m
    induction m using Submodule.Quotient.induction_on with
    | H n =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hp Submodule.mem_top
  let F : I →ₛₗ[ψ.toRingHom] K ⧸ (𝔭' • ⊤ : Submodule P K) :=
    { toFun := fun r => Submodule.Quotient.mk ⟨ψ r, hψI r⟩
      map_add' := fun r r' => by
        rw [← Submodule.Quotient.mk_add]; congr 1; ext; simp
      map_smul' := fun b r => by
        rw [← Submodule.Quotient.mk_smul]; congr 1; ext; simp }
  have hF : relFib f.toRingHom 𝔠 I 𝔭 ≤ LinearMap.ker F := by
    unfold relFib
    refine sup_le ?_ ?_
    · intro r hr
      refine Submodule.smul_induction_on (p := fun z => z ∈ LinearMap.ker F) hr ?_ ?_
      · intro p hp n _
        rw [LinearMap.mem_ker, LinearMap.map_smulₛₗ]
        exact hkill _ (hψ𝔭 p hp) _
      · intro x y hx hy
        rw [LinearMap.mem_ker] at hx hy ⊢; rw [map_add, hx, hy, add_zero]
    · intro r hr
      have h0 : ψ r = 0 := by
        have hr' : (r : Ser O τ) ∈ 𝔠.map f.toRingHom := hr
        have : 𝔠.map f.toRingHom ≤ RingHom.ker ψ := Ideal.map_le_iff_le_comap.2 fun x hx => by
          show ψ (f x) = 0
          rw [hψf, (Ideal.Quotient.eq_zero_iff_mem).2 hx, map_zero]
        exact (RingHom.mem_ker).1 (this hr')
      rw [LinearMap.mem_ker]
      show Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have : (⟨ψ r, hψI r⟩ : K) = 0 := Subtype.ext h0
      rw [this]; exact zero_mem _
  let ψt := (relFib f.toRingHom 𝔠 I 𝔭).liftQ F hF
  have hψt : ∀ r : I, ψt (Submodule.Quotient.mk r) = Submodule.Quotient.mk ⟨ψ r, hψI r⟩ := fun r => rfl
  have hψts : ∀ (b : Ser O τ) m, ψt (b • m) = ψ b • ψt m := fun b m => LinearMap.map_smulₛₗ _ _ _
  choose bx hbx using fun x : P => Ideal.Quotient.mk_surjective (π x)
  have hkx : ∀ x b, Ideal.Quotient.mk I b = π x → x - ψ b ∈ K := fun x b hb => by
    rw [RingHom.mem_ker, map_sub, hπψ, hb, sub_self]
  let L := ψ lam
  let Dfun : P → K ⧸ (𝔭' • ⊤ : Submodule P K) := fun x =>
    ψt (d (bx x)) + L • Submodule.Quotient.mk ⟨x - ψ (bx x), hkx x _ (hbx x)⟩
  have hDeq : ∀ x b (hb : Ideal.Quotient.mk I b = π x),
      Dfun x = ψt (d b) + L • Submodule.Quotient.mk ⟨x - ψ b, hkx x b hb⟩ := by
    intro x b hb
    have hdiff : bx x - b ∈ I := by
      rw [← Ideal.Quotient.eq]; rw [hbx, hb]
    have h1 : d (bx x) = d b + lam • Submodule.Quotient.mk ⟨bx x - b, hdiff⟩ := by
      rw [← hdI ⟨bx x - b, hdiff⟩, ← map_add]; congr 1; simp
    simp only [Dfun, h1, map_add, hψts, hψt, add_assoc]
    congr 1
    simp only [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; simp [L, map_sub, smul_eq_mul]; ring
  have hsm : ∀ (x : P) (m : K ⧸ (𝔭' • ⊤ : Submodule P K)), x • m = ψ (bx x) • m := fun x m => by
    rw [← sub_eq_zero, ← sub_smul]; exact hkill _ (hK𝔭 (hkx x _ (hbx x))) m
  let Dlin : P →ₗ[Λ] K ⧸ (𝔭' • ⊤ : Submodule P K) :=
    { toFun := Dfun
      map_add' := fun x y => by
        have hb : Ideal.Quotient.mk I (bx x + bx y) = π (x + y) := by rw [map_add, hbx, hbx, map_add]
        rw [hDeq _ _ hb]
        have hmk : (Submodule.Quotient.mk ⟨x + y - ψ (bx x + bx y), hkx _ _ hb⟩ : K ⧸ (𝔭' • ⊤ : Submodule P K)) =
            Submodule.Quotient.mk ⟨x - ψ (bx x), hkx x _ (hbx x)⟩ + Submodule.Quotient.mk ⟨y - ψ (bx y), hkx y _ (hbx y)⟩ := by
          rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp; ring
        rw [hDeq x (bx x) (hbx x), hDeq y (bx y) (hbx y), hmk, map_add, map_add, smul_add]
        abel
      map_smul' := fun c x => by
        obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
        have hb : Ideal.Quotient.mk I (f c₀ * bx x) = π (Ideal.Quotient.mk 𝔠 c₀ • x) := by
          rw [map_mul, hbx, MvPowerSeries.smul_eq_C_mul, map_mul, hπC, hℓmk]
        rw [hDeq _ _ hb, RingHom.id_apply]
        have h1 : d (f c₀ * bx x) = f c₀ • d (bx x) := by rw [Derivation.leibniz, hd, smul_zero, add_zero]
        have h2 : (Submodule.Quotient.mk ⟨Ideal.Quotient.mk 𝔠 c₀ • x - ψ (f c₀ * bx x), hkx _ _ hb⟩ :
            K ⧸ (𝔭' • ⊤ : Submodule P K)) =
            (MvPowerSeries.C (Ideal.Quotient.mk 𝔠 c₀) : P) • (Submodule.Quotient.mk (⟨x - ψ (bx x), hkx x _ (hbx x)⟩ : K) :
              K ⧸ (𝔭' • ⊤ : Submodule P K)) := by
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          simp only [Submodule.coe_sub, Submodule.coe_smul, smul_eq_mul, map_mul, hψf]
          rw [MvPowerSeries.smul_eq_C_mul]; ring
        rw [hDeq x (bx x) (hbx x), h1, hψts, hψf, h2, smul_comm L, ← smul_add, ← hCalg, algebraMap_smul] }
  have hleib : ∀ x y, Dlin (x * y) = x • Dlin y + y • Dlin x := by
    intro x y
    have hb : Ideal.Quotient.mk I (bx x * bx y) = π (x * y) := by rw [map_mul, hbx, hbx, map_mul]
    show Dfun (x * y) = x • Dfun y + y • Dfun x
    rw [hDeq _ _ hb, hsm x, hsm y, hDeq x (bx x) (hbx x), hDeq y (bx y) (hbx y)]
    rw [Derivation.leibniz, map_add, hψts, hψts]
    have hmk : (Submodule.Quotient.mk ⟨x * y - ψ (bx x * bx y), hkx _ _ hb⟩ : K ⧸ (𝔭' • ⊤ : Submodule P K)) =
        ψ (bx x) • Submodule.Quotient.mk ⟨y - ψ (bx y), hkx y _ (hbx y)⟩ +
          ψ (bx y) • Submodule.Quotient.mk ⟨x - ψ (bx x), hkx x _ (hbx x)⟩ := by
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
        ← Submodule.Quotient.mk_sub]
      have : (⟨x * y - ψ (bx x * bx y), hkx _ _ hb⟩ - (ψ (bx x) • ⟨y - ψ (bx y), hkx y _ (hbx y)⟩ +
          ψ (bx y) • ⟨x - ψ (bx x), hkx x _ (hbx x)⟩) : K) = (x - ψ (bx x)) • ⟨y - ψ (bx y), hkx y _ (hbx y)⟩ := by
        apply Subtype.ext; simp [map_mul, smul_eq_mul]; ring
      rw [this, Submodule.Quotient.mk_smul]
      exact hkill _ (hK𝔭 (hkx x _ (hbx x))) _
    rw [hmk, smul_add, smul_add, smul_add, smul_comm L (ψ (bx x)), smul_comm L (ψ (bx y))]
    abel
  let D := Derivation.mk' Dlin hleib
  have hD : ∀ k : K, D k = L • Submodule.Quotient.mk k := fun k => by
    have hb : Ideal.Quotient.mk I 0 = π k := by rw [map_zero, (RingHom.mem_ker).1 k.2]
    show Dfun k = _
    rw [hDeq _ _ hb]
    have h0 : d 0 = 0 := map_zero d
    rw [h0, ψt.map_zero, zero_add]
    congr 2; apply Subtype.ext; simp
  have hu : π L ∉ 𝔮 := by
    show π (ψ lam) ∉ 𝔮
    rw [hπψ, Ideal.mem_quotient_iff_mem hI]; exact hl
  exact jacobian_of_der ℓ π hπ hC 𝔮 L hu D hD

end ArtinAllFieldsProofs.SmoothOfDerivations
