import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace Crystallinity.TangentVectorsAtUnit
open UnitaryShimuraModels

theorem isPullback_comp_mono {𝒞 : Type*} [Category 𝒞] {P X Y Z W : 𝒞} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (m : Z ⟶ W) [Mono m] : IsPullback a b (f ≫ m) (g ≫ m) :=
  ⟨⟨by rw [← Category.assoc, h.w, Category.assoc]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => h.lift s.fst s.snd (by
      rw [← cancel_mono m, Category.assoc, Category.assoc]; exact s.condition))
    (fun s => by simp) (fun s => by simp)
    (fun s l h1 h2 => h.hom_ext (by simp [h1]) (by simp [h2]))⟩⟩

theorem smoothAt_of_fib {B C κ : Type} [CommRing B] [CommRing C] [Field κ] [Algebra B C] [Algebra B κ]
    [Module.Flat B C] [Algebra.FinitePresentation B C] (hs : Function.Surjective (algebraMap B κ))
    (qq : Ideal C) [qq.IsPrime] (hq : qq.comap (algebraMap B C) = RingHom.ker (algebraMap B κ))
    (hf : Algebra.FormallySmooth κ (κ ⊗[B] C)) : Algebra.IsSmoothAt B qq := by
  let p : Ideal B := RingHom.ker (algebraMap B κ)
  haveI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hs
  haveI : qq.LiesOver p := ⟨hq.symm⟩
  let eB : κ ≃ₐ[B] p.ResidueField :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B κ) hs).symm.trans
      (AlgEquiv.ofBijective (IsScalarTower.toAlgHom B (B ⧸ p) p.ResidueField)
        p.bijective_algebraMap_quotient_residueField)
  let E : κ ⊗[B] C ≃ₐ[B] p.Fiber C := Algebra.TensorProduct.congr eB AlgEquiv.refl
  have h0 : (algebraMap κ (κ ⊗[B] C)).FormallySmooth := RingHom.formallySmooth_algebraMap.2 hf
  have h1 : (algebraMap p.ResidueField (p.Fiber C)).FormallySmooth := by
    have h2 := RingHom.FormallySmooth.respectsIso.1 _ E.toRingEquiv h0
    have h3 := RingHom.FormallySmooth.respectsIso.2 _ eB.symm.toRingEquiv h2
    convert h3 using 1
    ext x
    simp [E, Algebra.TensorProduct.algebraMap_apply]
  haveI : Algebra.FormallySmooth p.ResidueField (p.Fiber C) := RingHom.formallySmooth_algebraMap.1 h1
  exact Algebra.IsSmoothAt.of_formallySmooth_fiber p qq

theorem fac {S : Type} [CommRing S] {Y : SmallScheme₄} {U : Y.Opens} (hU : IsAffineOpen U) (z : Sp S ⟶ Y)
    (h : ∀ p, z p ∈ U) : ∃ ρ : Γ(Y, U) ⟶ CommRingCat.of S, Spec.map ρ ≫ hU.fromSpec = z := by
  have hr : Set.range z ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact h p
  refine ⟨Spec.preimage (IsOpenImmersion.lift hU.fromSpec z hr), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem smooth_fibre_of_isPullback {κ : Type} [Field κ] {G N A W P : SmallScheme₄} (q : G ⟶ A) (i : N ⟶ G) (s : N ⟶ Sp κ) (e : Sp κ ⟶ A)
    (pb : IsPullback i s q e) [Smooth s] (v : W ⟶ G) [IsOpenImmersion v] {a : P ⟶ W} {b : P ⟶ Sp κ}
    {f : W ⟶ A} {g : Sp κ ⟶ A} (sq : IsPullback a b f g) (hf : f = v ≫ q) (hg : g = e) : Smooth b := by
  subst hf hg
  let m : P ⟶ N := pb.lift (a ≫ v) b (by rw [Category.assoc]; exact sq.w)
  have h1 : m ≫ s = b := pb.lift_snd _ _ _
  have h2 : m ≫ i = a ≫ v := pb.lift_fst _ _ _
  have hL : IsPullback m a i v := IsPullback.of_right (by rw [h1]; exact sq.flip) h2 pb.flip
  haveI : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hL.flip inferInstance
  rw [← h1]
  infer_instance

theorem stalk_fs {κ : Type} [Field κ] {G N A : SmallScheme₄} (q : G ⟶ A) (i : N ⟶ G) (s : N ⟶ Sp κ) (e : Sp κ ⟶ A)
    (fA : A ⟶ Sp κ) (he : e ≫ fA = 𝟙 _) (pb : IsPullback i s q e) [Smooth s] [Flat q]
    [LocallyOfFinitePresentation q] (x : G) (y0 : Sp κ) (hx : q x = e y0) :
    (q.stalkMap x).hom.FormallySmooth := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    A.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    G.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage q.continuous)
  have h1 := q.finitePresentation_appLE hU hV hVU
  have h2 := q.flat_appLE hU hV hVU
  have hsub : ∀ p : Sp κ, p = y0 := fun p => by
    apply PrimeSpectrum.ext
    rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime y0.asIdeal]
  obtain ⟨ε, hε⟩ := fac hU e (fun p => by rw [hsub p, ← hx]; exact hxU)
  have hs : Function.Surjective ε.hom := by
    let c := Spec.preimage (hU.fromSpec ≫ fA)
    have h3 : c ≫ ε = 𝟙 _ := Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hε, he, Spec.map_id])
    intro k
    exact ⟨c.hom k, congr($h3 k)⟩
  have hV' : hV.fromSpec ≫ q = Spec.map (q.appLE U V hVU) ≫ hU.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec q hU hV hVU).symm
  have hp : (hU.primeIdealOf ⟨q x, hVU hxV⟩) = Spec.map ε y0 := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, hε]; exact hx
  algebraize [(q.appLE U V hVU).hom, ε.hom]
  rw [formallySmooth_stalkMap_iff U hU V hV hVU hxV]
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct Γ(A, U) κ Γ(G, V))
  have hb := smooth_fibre_of_isPullback q i s e pb hV.fromSpec (isPullback_comp_mono sq.flip hU.fromSpec) hV'.symm hε
  have hf : Algebra.FormallySmooth κ (κ ⊗[Γ(A, U)] Γ(G, V)) :=
    RingHom.formallySmooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 hb).formallySmooth
  have hq : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.comap (algebraMap Γ(A, U) Γ(G, V)) =
      RingHom.ker (algebraMap Γ(A, U) κ) := by
    have h4 := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV
    rw [hp] at h4
    have h5 := congrArg PrimeSpectrum.asIdeal h4
    refine h5.trans ?_
    change Ideal.comap ε.hom y0.asIdeal = _
    rw [Ideal.eq_bot_of_prime y0.asIdeal]
    rfl
  exact smoothAt_of_fib hs _ hq hf

theorem pt_dn (κ : Type) [Field κ] (p : Sp (DualNumber κ)) :
    ∃ y : Sp κ, spm (TrivSqZeroExt.fstHom κ κ κ).toRingHom y = p := by
  let u := (TrivSqZeroExt.fstHom κ κ κ).toRingHom
  have hs : Function.Surjective u := fun k => ⟨TrivSqZeroExt.inl k, rfl⟩
  have hk : RingHom.ker u ≤ p.asIdeal := fun x hx => p.isPrime.mem_of_pow_mem 2 (by
    have h1 : x.fst = 0 := hx
    have : x ^ 2 = 0 := by
      ext <;> simp [pow_two, h1]
    rw [this]; exact zero_mem _)
  have := (RingHom.ker_isMaximal_of_surjective u hs).eq_of_le p.isPrime.ne_top hk
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
  exact this

theorem lift_tan {κ : Type} [Field κ] {G A : SmallScheme₄} (q : G ⟶ A) [LocallyOfFinitePresentation q] (pG : Sp κ ⟶ G)
    (x : Sp (DualNumber κ) ⟶ A) (hx : spm (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ x = pG ≫ q) (y0 : Sp κ)
    (hsm : (q.stalkMap (pG y0)).hom.FormallySmooth) :
    ∃ y, y ≫ q = x ∧ spm (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ y = pG := by
  obtain ⟨U, hU, V, hV, hVU, hxV, H⟩ := exists_smooth_of_formallySmooth_stalk q _ hsm
  have hsub : ∀ p : Sp κ, p = y0 := fun p => by
    apply PrimeSpectrum.ext
    rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime y0.asIdeal]
  obtain ⟨ψ, hψ⟩ := fac hV pG (fun p => by rw [hsub p]; exact hxV)
  obtain ⟨φ, hφ⟩ := fac hU x (fun p => by
    obtain ⟨y, rfl⟩ := pt_dn κ p
    rw [← Scheme.Hom.comp_apply, hx, hsub y]; exact hVU hxV)
  let fs := CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ κ).toRingHom
  have hc : q.appLE U V hVU ≫ ψ = φ ≫ fs := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hφ,
      IsAffineOpen.SpecMap_appLE_fromSpec q hU hV hVU, ← Category.assoc, hψ]
    exact hx.symm
  letI : Algebra Γ(A, U) Γ(G, V) := (q.appLE U V hVU).hom.toAlgebra
  letI : Algebra Γ(A, U) (DualNumber κ) := φ.hom.toAlgebra
  letI : Algebra Γ(A, U) κ := (φ ≫ fs).hom.toAlgebra
  haveI : Algebra.FormallySmooth Γ(A, U) Γ(G, V) := RingHom.formallySmooth_algebraMap.1 H.formallySmooth
  let f : Γ(G, V) →ₐ[Γ(A, U)] κ := { ψ.hom with commutes' := fun r => congr($hc r) }
  let g : DualNumber κ →ₐ[Γ(A, U)] κ := { fs.hom with commutes' := fun r => rfl }
  have hg : Function.Surjective g := fun k => ⟨TrivSqZeroExt.inl k, rfl⟩
  have hn : IsNilpotent (RingHom.ker (g : DualNumber κ →+* κ)) := by
    have hI : RingHom.ker (g : DualNumber κ →+* κ) * RingHom.ker (g : DualNumber κ →+* κ) = ⊥ := by
      rw [eq_bot_iff, Ideal.mul_le]
      intro r hr s hs
      have h1 : r.fst = 0 := hr
      have h2 : s.fst = 0 := hs
      rw [Ideal.mem_bot]
      ext <;> simp [h1, h2]
    have h2 : RingHom.ker (g : DualNumber κ →+* κ) ^ 2 = ⊥ := by rw [pow_two]; exact hI
    exact ⟨2, h2⟩
  let Lf := Algebra.FormallySmooth.liftOfSurjective f g hg hn
  refine ⟨Spec.map (CommRingCat.ofHom Lf.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · have h3 : q.appLE U V hVU ≫ CommRingCat.ofHom Lf.toRingHom = φ := by
      exact CommRingCat.hom_ext (RingHom.ext fun r => Lf.commutes r)
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec q hU hV hVU, ← Category.assoc, ← Spec.map_comp,
      h3, hφ]
  · have h3 : CommRingCat.ofHom Lf.toRingHom ≫ fs = ψ := by
      exact CommRingCat.hom_ext (RingHom.ext fun r => Algebra.FormallySmooth.liftOfSurjective_apply f g hg hn r)
    rw [← Category.assoc, ← Spec.map_comp]
    exact (congrArg (fun z => Spec.map z ≫ hV.fromSpec) h3).trans hψ
end Crystallinity.TangentVectorsAtUnit
end
end
section
noncomputable section
namespace Crystallinity.KolchinFixedTorsion

section ann
variable {O M : Type} [Ring O] [AddCommGroup M] [Module O M]

theorem pow_smul_compatible_seq (c : O) (y : ℕ → M) (hs : ∀ k, c • y (k + 1) = y k) (j k : ℕ) : c ^ j • y (k + j) = y k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_smul, ← add_assoc, hs, ih]

theorem ann (c q : O) (C J : ℕ) (hc : ∀ b : O, c * b = b * c) (hqc : ∀ b : O, q * b = b * q)
    (hinv : ∀ b : O, (∃ b₁ b₂ : O, b = c * b₁ + q * b₂) ∨
      ∃ b' b₁ b₂ : O, b' * b = c ^ C + c ^ J * b₁ + q * b₂)
    (y : ℕ → M) (hs : ∀ k, c • y (k + 1) = y k) (hz : ∀ k, y (k + 1) ≠ 0) (n : ℕ)
    (hq : ∀ k ≤ n, q • y k = 0) (hJ : ∀ k ≤ n, c ^ J • y k = 0) :
    ∀ b : O, b • y n = 0 → ∃ b₁ b₂ : O, b = c ^ (n - C) * b₁ + q * b₂ := by
  induction n with
  | zero => intro b _; exact ⟨b, 0, by simp⟩
  | succ n ih =>
    intro b hb
    by_cases hn : n + 1 ≤ C
    · exact ⟨b, 0, by simp [Nat.sub_eq_zero_of_le hn]⟩
    have hnC : C ≤ n := by omega
    rcases hinv b with ⟨b₁, b₂, rfl⟩ | ⟨b', b₁, b₂, h⟩
    · have h1 : b₁ • y n = 0 := by
        have e : (c * b₁ + q * b₂) • y (n + 1) = b₁ • y n := by
          rw [add_smul, hqc, hc, mul_smul, mul_smul, hq _ le_rfl, smul_zero, add_zero, hs]
        rwa [e] at hb
      obtain ⟨e₁, e₂, he⟩ := ih (fun k hk => hq k (by omega)) (fun k hk => hJ k (by omega)) b₁ h1
      refine ⟨e₁, c * e₂ + b₂, ?_⟩
      have e3 : c * (q * e₂) = q * (c * e₂) := by rw [← mul_assoc, hc q, mul_assoc]
      rw [he, show n + 1 - C = (n - C) + 1 by omega, pow_succ', mul_add, mul_add, e3, mul_assoc]
      abel
    · exfalso
      have h0 : c ^ C • y (n + 1) = 0 := by
        rw [((Commute.pow_left (show Commute c b₁ from hc b₁) J).eq), hqc b₂] at h
        have e := congrArg (· • y (n + 1)) h
        simp only [mul_smul, add_smul, hb, hJ _ le_rfl, hq _ le_rfl, smul_zero, add_zero] at e
        exact e.symm
      have e2 := pow_smul_compatible_seq c y hs C (n - C + 1)
      rw [show n - C + 1 + C = n + 1 by omega, h0] at e2
      exact hz _ e2.symm

theorem lift (c : O) (p : ℕ) (hp : p.Prime) (T : AddSubgroup M) [Finite T] (x x' : M) (A : ℕ)
    (hA : p ^ A • x = 0) (hT : x' ∈ T) (h : c • x' = x) :
    ∃ x'' ∈ T, c • x'' = x ∧ ∃ A' : ℕ, p ^ A' • x'' = 0 := by
  have ht0 : Nat.card T ≠ 0 := Nat.card_pos.ne'
  have htx : Nat.card T • x' = 0 := by
    have := card_nsmul_eq_zero' (G := T) (x := ⟨x', hT⟩)
    exact congrArg Subtype.val this
  obtain ⟨e, Q, hQ, ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 p hp.ne_one
  have hco : IsCoprime ((p ^ A : ℕ) : ℤ) (Q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left A ((Nat.Prime.coprime_iff_not_dvd hp).2 hQ))
  obtain ⟨u, v, huv⟩ := hco
  have hA' : ((p ^ A : ℕ) : ℤ) • x = 0 := (natCast_zsmul _ _).trans hA
  refine ⟨(v * Q) • x', T.zsmul_mem hT _, ?_, e, ?_⟩
  · rw [smul_comm, h]
    have e1 : (1 : ℤ) • x = (u * ((p ^ A : ℕ) : ℤ) + v * Q) • x := by rw [huv]
    rw [add_smul, mul_smul, hA', smul_zero, zero_add, one_smul] at e1
    exact e1.symm
  · have e1 : ((Nat.card T : ℕ) : ℤ) • x' = 0 := (natCast_zsmul _ _).trans htx
    rw [← natCast_zsmul, ← mul_smul, show (((p ^ e : ℕ) : ℤ)) * (v * Q) = v * ((Nat.card T : ℕ) : ℤ) by
      rw [ht]; push_cast; ring, mul_smul, e1, smul_zero]
end ann

theorem idx {A : Type} [AddCommGroup A] (L K : AddSubgroup A) (h : L ≤ K) (p e Q : ℕ) [hpf : Fact p.Prime]
    (hI : L.index = p ^ e * Q) (hQ : ¬ p ∣ Q)
    (hK : ∀ x ∈ K, ∃ l ∈ L, ∃ y : A, x = l + p ^ e • y) : p ^ e ∣ K.index := by
  have hp := hpf.out
  have hQ0 : Q ≠ 0 := fun h => hQ (h ▸ dvd_zero p)
  have hI0 : L.index ≠ 0 := by rw [hI]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hQ0
  have hrel := AddSubgroup.relIndex_mul_index h
  have hr0 : L.relIndex K ≠ 0 := fun h0 => hI0 (by rw [← hrel, h0, zero_mul])
  have hnot : ¬ p ∣ L.relIndex K := by
    intro hd
    haveI : Finite (K ⧸ L.addSubgroupOf K) := Nat.finite_of_card_ne_zero hr0
    haveI : Finite (A ⧸ L) := Nat.finite_of_card_ne_zero hI0
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := K ⧸ L.addSubgroupOf K) p hd
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
    have hQg : Q • ((⟨x, hx⟩ : K) : K ⧸ L.addSubgroupOf K) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      obtain ⟨l, hl, y, rfl⟩ := hK x hx
      have hy : L.index • y ∈ L := by
        have e1 := card_nsmul_eq_zero' (G := A ⧸ L) (x := (y : A ⧸ L))
        exact (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact e1)
      have e2 : Q • (l + p ^ e • y) = Q • l + L.index • y := by
        rw [hI, smul_add, mul_comm, mul_smul]
      show Q • (l + p ^ e • y) ∈ L
      rw [e2]
      exact L.add_mem (L.nsmul_mem hl _) hy
    exact hQ (hg ▸ addOrderOf_dvd_of_nsmul_eq_zero hQg)
  have hc : Nat.Coprime (p ^ e) (L.relIndex K) :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hnot)
  exact hc.dvd_of_dvd_mul_left ⟨Q, by rw [hrel, hI]⟩

theorem index_mul {O : Type} [Ring O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (x : O) (hx : x ≠ 0) :
    (LinearMap.range (LinearMap.mulLeft ℤ x)).toAddSubgroup.index =
      (LinearMap.det (LinearMap.mulLeft ℤ x)).natAbs := by
  have hinj : Function.Injective (LinearMap.mulLeft ℤ x) := fun a b h => mul_left_cancel₀ hx h
  let e := LinearEquiv.ofInjective _ hinj
  have h1 := Submodule.natAbs_det_equiv (LinearMap.range (LinearMap.mulLeft ℤ x)) e
  have e2 : (LinearMap.range (LinearMap.mulLeft ℤ x)).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e : O →+ LinearMap.range (LinearMap.mulLeft ℤ x)) = LinearMap.mulLeft ℤ x :=
    LinearMap.ext fun a => rfl
  rw [e2] at h1
  rw [h1]; rfl

theorem exists_poly {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : ι → Matrix κ κ ℤ) :
    ∃ P : MvPolynomial ι ℚ, P.IsHomogeneous (Fintype.card κ) ∧ ∀ x : ι → ℤ,
      ((Matrix.det (∑ k, x k • A k) : ℤ) : ℚ) = MvPolynomial.eval (fun i => (x i : ℚ)) P := by
  refine ⟨Matrix.det (Matrix.of fun r s => ∑ k, MvPolynomial.C ((A k r s : ℤ) : ℚ) * MvPolynomial.X k), ?_,
    fun x => ?_⟩
  · rw [Matrix.det_apply']
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have h0 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial ι ℚ) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by simp
    rw [h0]
    have h1 := (MvPolynomial.isHomogeneous_C ι ((Equiv.Perm.sign σ : ℤ) : ℚ)).mul
      (MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i => (Matrix.of fun r s => ∑ k, MvPolynomial.C ((A k r s : ℤ) : ℚ) * MvPolynomial.X k) (σ i) i)
        (fun _ => 1) (fun i _ => ?_))
    · simpa using h1
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
      exact (MvPolynomial.isHomogeneous_C ι _).mul (MvPolynomial.isHomogeneous_X ℚ k)
  · rw [RingHom.map_det]
    have h2 : ((Matrix.det (∑ k, x k • A k) : ℤ) : ℚ) =
        Matrix.det ((Int.castRingHom ℚ).mapMatrix (∑ k, x k • A k)) := by
      rw [← RingHom.map_det]; simp
    rw [h2]
    congr 1
    ext r s
    simp [Matrix.sum_apply, Matrix.smul_apply, -zsmul_eq_mul, mul_comm]

end Crystallinity.KolchinFixedTorsion
end
end
section
noncomputable section
namespace Crystallinity.KolchinFixedTorsion

variable {O M : Type} [Ring O] [AddCommGroup M] [Module O M]

def PowerTorsionSubgroup (M : Type) [AddCommGroup M] [Module O M] (c : O) (n : ℕ) : AddSubgroup M where
  carrier := {x | c ^ n • x = 0}
  add_mem' := fun {x y} hx hy => by
    show c ^ n • (x + y) = 0
    rw [smul_add, show c ^ n • x = 0 from hx, show c ^ n • y = 0 from hy, add_zero]
  zero_mem' := smul_zero _
  neg_mem' := fun {x} hx => by
    show c ^ n • (-x) = 0
    rw [smul_neg, show c ^ n • x = 0 from hx, neg_zero]

theorem seq (c : O) (p : ℕ) [hpf : Fact p.Prime] (hfin : ∀ n, Finite (PowerTorsionSubgroup M c n))
    (hdiv : ∀ x : M, ∃ y, c • y = x) (hp1 : p ∣ Nat.card (PowerTorsionSubgroup M c 1)) :
    ∃ y : ℕ → M, y 0 = 0 ∧ (∀ k, c • y (k + 1) = y k) ∧ (∀ k, y (k + 1) ≠ 0) ∧
      (∀ k, ∃ A : ℕ, p ^ A • y k = 0) ∧ ∀ k, c ^ k • y k = 0 := by
  have hp := hpf.out
  haveI := hfin 1
  obtain ⟨x₁, hx₁⟩ := exists_prime_addOrderOf_dvd_card' (G := PowerTorsionSubgroup M c 1) p hp1
  have h1 : p • (x₁ : M) = 0 := by
    have := addOrderOf_nsmul_eq_zero x₁
    rw [hx₁] at this
    exact congrArg Subtype.val this
  have h2 : (x₁ : M) ≠ 0 := fun h0 => by
    have : x₁ = 0 := Subtype.ext h0
    rw [this, addOrderOf_zero] at hx₁
    exact hp.one_lt.ne hx₁
  have h3 : c • (x₁ : M) = 0 := by
    have := x₁.2
    simpa [PowerTorsionSubgroup] using! this
  have hl : ∀ (n : ℕ) (x : {x : M // x ∈ PowerTorsionSubgroup M c n ∧ ∃ A : ℕ, p ^ A • x = 0}),
      ∃ x' : {x : M // x ∈ PowerTorsionSubgroup M c (n + 1) ∧ ∃ A : ℕ, p ^ A • x = 0}, c • x'.1 = x.1 := by
    rintro n ⟨x, hx, A, hA⟩
    obtain ⟨x', h⟩ := hdiv x
    have hm : x' ∈ PowerTorsionSubgroup M c (n + 1) := by
      show c ^ (n + 1) • x' = 0
      rw [pow_succ, mul_smul, h]; exact hx
    haveI := hfin (n + 1)
    obtain ⟨x'', hm', hc', A', hA'⟩ := lift c p hp (PowerTorsionSubgroup M c (n + 1)) x x' A hA hm h
    exact ⟨⟨x'', hm', A', hA'⟩, hc'⟩
  choose f hf using hl
  let Y : (n : ℕ) → {x : M // x ∈ PowerTorsionSubgroup M c (n + 1) ∧ ∃ A : ℕ, p ^ A • x = 0} := fun n =>
    Nat.rec ⟨x₁, by
      refine ⟨x₁.2, 1, ?_⟩
      rw [pow_one]; exact h1⟩ (fun n z => f (n + 1) z) n
  have hY : ∀ n, c • (Y (n + 1)).1 = (Y n).1 := fun n => hf (n + 1) (Y n)
  have hY0 : ∀ n, (Y n).1 ≠ 0 := by
    intro n
    induction n with
    | zero => exact h2
    | succ n ih => exact fun h0 => ih (by rw [← hY, h0, smul_zero])
  refine ⟨fun n => Nat.casesOn n 0 (fun n => (Y n).1), rfl, ?_, hY0, ?_, ?_⟩
  · intro k
    cases k with
    | zero => exact h3
    | succ k => exact hY k
  · intro k
    cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k => exact (Y k).2.2
  · intro k
    cases k with
    | zero => simp
    | succ k => exact (Y k).2.1

theorem det_pow [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (c : O) (m : ℕ) :
    LinearMap.det (LinearMap.mulLeft ℤ (c ^ m)) = LinearMap.det (LinearMap.mulLeft ℤ c) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, LinearMap.mulLeft_mul, LinearMap.det_comp, ih]

theorem det_ne [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (c : O) (hc0 : c ≠ 0) :
    LinearMap.det (LinearMap.mulLeft ℤ c) ≠ 0 := by
  classical
  intro h0
  let b := Module.Free.chooseBasis ℤ O
  have h1 : (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ c)).det = 0 := by rw [LinearMap.det_toMatrix, h0]
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  have hx : ⇑(b.repr (b.equivFun.symm v)) = v := by
    rw [← b.equivFun_apply]; exact b.equivFun.apply_symm_apply v
  have h2 := LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulLeft ℤ c) (b.equivFun.symm v)
  rw [hx, hv0] at h2
  have h3 : LinearMap.mulLeft ℤ c (b.equivFun.symm v) = 0 := by
    apply b.repr.injective
    apply DFunLike.coe_injective
    rw [← h2]; simp
  have h4 : b.equivFun.symm v = 0 := (mul_eq_zero.1 h3).resolve_left hc0
  apply hv
  rw [← hx, h4]; simp

theorem dvd_card [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (c : O) (hc0 : c ≠ 0)
    (hc : ∀ b : O, c * b = b * c) (p : ℕ) [hpf : Fact p.Prime] (C : ℕ)
    (hinv : ∀ (J : ℕ) (b : O), (∃ b₁ b₂ : O, b = c * b₁ + (p : O) ^ J * b₂) ∨
      ∃ b' b₁ b₂ : O, b' * b = c ^ C + c ^ J * b₁ + (p : O) ^ J * b₂)
    (y : ℕ → M) (hs : ∀ k, c • y (k + 1) = y k) (hz : ∀ k, y (k + 1) ≠ 0)
    (hA : ∀ k, ∃ A : ℕ, p ^ A • y k = 0) (hk : ∀ k, c ^ k • y k = 0) (n : ℕ) :
    p ^ ((n - C) * padicValNat p (LinearMap.det (LinearMap.mulLeft ℤ c)).natAbs) ∣ Nat.card (PowerTorsionSubgroup M c n) := by
  have hp := hpf.out
  choose Af hAf using hA
  set m := n - C with hm
  set Dg := (LinearMap.det (LinearMap.mulLeft ℤ c)).natAbs with hDg
  have hx0 : c ^ m ≠ 0 := pow_ne_zero _ hc0
  have hIdx : (LinearMap.range (LinearMap.mulLeft ℤ (c ^ m))).toAddSubgroup.index = Dg ^ m := by
    rw [index_mul _ hx0, det_pow, Int.natAbs_pow]
  have hD0 : Dg ≠ 0 := Int.natAbs_ne_zero.2 (det_ne c hc0)
  have hI0 : Dg ^ m ≠ 0 := pow_ne_zero _ hD0
  obtain ⟨e, Q, hQ, hI⟩ := Nat.exists_eq_pow_mul_and_not_dvd hI0 p hp.ne_one
  have hQ0 : Q ≠ 0 := fun h => hQ (h ▸ dvd_zero p)
  have he : m * padicValNat p Dg = e := by
    rw [← padicValNat.pow Dg m, hI, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hQ0,
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hQ, add_zero]
  rw [he]
  set J := e + n + ∑ k ∈ Finset.range (n + 1), Af k with hJdef
  set q : O := (p : O) ^ J with hqdef
  have hqs : ∀ v : M, q • v = p ^ J • v := fun v => by
    rw [hqdef, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hqc : ∀ b : O, q * b = b * q := fun b => by
    rw [hqdef, ← Nat.cast_pow]; exact (Nat.cast_commute _ _)
  have hq : ∀ k ≤ n, q • y k = 0 := by
    intro k hkn
    have h1 : Af k ≤ J := by
      have := Finset.single_le_sum (s := Finset.range (n + 1)) (f := Af) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))
      omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
    rw [hqs, hr, add_comm, pow_add, mul_smul, hAf, smul_zero]
  have hJ : ∀ k ≤ n, c ^ J • y k = 0 := by
    intro k hkn
    have h1 : k ≤ J := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
    rw [hr, add_comm, pow_add, mul_smul, hk, smul_zero]
  have hann := ann c q C J hc hqc (hinv J) y hs hz n hq hJ
  let L := (LinearMap.range (LinearMap.mulLeft ℤ (c ^ m))).toAddSubgroup
  let K := L ⊔ (LinearMap.range (LinearMap.mulLeft ℤ q)).toAddSubgroup
  have hidx : p ^ e ∣ K.index := by
    refine idx L K le_sup_left p e Q (hIdx.trans hI) hQ ?_
    intro x hx
    obtain ⟨l, hl, z, ⟨b, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hx
    refine ⟨l, hl, (p : O) ^ (J - e) * b, ?_⟩
    have : p ^ e • ((p : O) ^ (J - e) * b) = q * b := by
      rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, ← pow_add, hqdef]
      congr 2
      omega
    rw [this]; rfl
  let φ : O →+ M := AddMonoidHom.mk' (fun b => b • y n) (fun a b => add_smul a b _)
  have hle : φ.ker ≤ K := by
    intro b hb
    obtain ⟨b₁, b₂, rfl⟩ := hann b hb
    exact AddSubgroup.add_mem_sup ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
  have hr : φ.range ≤ PowerTorsionSubgroup M c n := by
    rintro _ ⟨b, rfl⟩
    show c ^ n • b • y n = 0
    rw [← mul_smul, (Commute.pow_left (show Commute c b from hc b) n).eq, mul_smul, hk, smul_zero]
  have hfin : Nat.card φ.range ∣ Nat.card (PowerTorsionSubgroup M c n) := AddSubgroup.card_dvd_of_le hr
  rw [← AddSubgroup.index_ker] at hfin
  exact hidx.trans ((AddSubgroup.index_dvd_of_le hle).trans hfin)

end Crystallinity.KolchinFixedTorsion
end
end
section
noncomputable section
namespace Crystallinity.KolchinFixedTorsion
open Polynomial Module
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem trace_aeval (x : Module.End F V) (h : ∀ k : ℕ, 0 < k → LinearMap.trace F V (x ^ k) = 0) (r : F[X]) :
    LinearMap.trace F V (aeval x (X * r)) = 0 := by
  rw [aeval_eq_sum_range, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [h i hi, smul_zero]

theorem idem_trace (e : Module.End F V) (he : IsIdempotentElem e) (h : LinearMap.trace F V e = 0) : e = 0 := by
  have hp := LinearMap.IsIdempotentElem.isProj_range e he
  have h1 := hp.trace
  rw [h] at h1
  have h2 : finrank F (LinearMap.range e) = 0 := by exact_mod_cast h1.symm
  have h3 : LinearMap.range e = ⊥ := Submodule.finrank_eq_zero.1 h2
  exact LinearMap.range_eq_bot.1 h3

theorem nil_of_trace (x : Module.End F V) (h : ∀ k : ℕ, 0 < k → LinearMap.trace F V (x ^ k) = 0) :
    IsNilpotent x := by
  have hp : minpoly F x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨q, hq, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly F x) hp 0
  simp only [map_zero, sub_zero] at hq hd
  generalize rootMultiplicity 0 (minpoly F x) = a at hq
  have hc : IsCoprime (X ^ (a + 1) : F[X]) q := ((irreducible_X.coprime_iff_not_dvd).2 hd).pow_left
  obtain ⟨u, w, huw⟩ := hc
  have h0 : aeval x (X ^ a * q) = 0 := by rw [← hq, minpoly.aeval]
  have e1 : w * q = 1 - X * (X ^ a * u) := by linear_combination huw
  have hid : IsIdempotentElem (aeval x (X * (X ^ a * u))) := by
    have e2 : (X * (X ^ a * u) : F[X]) * (X * (X ^ a * u)) = X * (X ^ a * u) - X * u * w * (X ^ a * q) := by
      linear_combination (X * (X ^ a * u)) * e1
    unfold IsIdempotentElem
    rw [← map_mul, e2, map_sub, map_mul _ (X * u * w), h0, mul_zero, sub_zero]
  have he := idem_trace _ hid (trace_aeval x h _)
  refine ⟨a, ?_⟩
  have e3 : (X ^ a : F[X]) = w * (X ^ a * q) + X ^ a * (X * (X ^ a * u)) := by
    linear_combination (-(X ^ a)) * e1
  have := congrArg (aeval x) e3
  rw [map_add, map_mul _ w, map_mul _ (X ^ a) (X * (X ^ a * u)), h0, he, mul_zero, mul_zero, add_zero, map_pow, aeval_X] at this
  exact this

theorem kolchin [Nontrivial V] (S : Submonoid (Module.End F V)) (h : ∀ s ∈ S, IsNilpotent (s - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ s ∈ S, s v = v := by
  let J : Submodule F (Module.End F V) := Submodule.span F ((fun s => s - 1) '' (S : Set (Module.End F V)))
  have tr : ∀ x ∈ J, LinearMap.trace F V x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact (LinearMap.isNilpotent_trace_of_isNilpotent (h s hs)).eq_zero
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  have gen : ∀ s ∈ S, s - 1 ∈ J := fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩
  have mul : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x x' _ _ h1 h2 => rw [add_mul]; exact J.add_mem h1 h2
    | smul a x _ h1 => rw [smul_mul_assoc]; exact J.smul_mem a h1
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => simp
      | add x x' _ _ h1 h2 => rw [mul_add]; exact J.add_mem h1 h2
      | smul a x _ h1 => rw [mul_smul_comm]; exact J.smul_mem a h1
      | mem y hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        have e : (s - 1) * (t - 1) = (s * t - 1) - (s - 1) - (t - 1) := by noncomm_ring
        show (s - 1) * (t - 1) ∈ J
        rw [e]
        exact J.sub_mem (J.sub_mem (gen _ (S.mul_mem hs ht)) (gen _ hs)) (gen _ ht)
  have pw : ∀ x ∈ J, ∀ k : ℕ, 0 < k → x ^ k ∈ J := by
    intro x hx k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hx
    | succ k _ ih => rw [pow_succ]; exact mul _ ih _ hx
  let L : LieSubalgebra F (Module.End F V) :=
    { J with
      lie_mem' := fun {x y} hx hy => by
        rw [Ring.lie_def]
        exact J.sub_mem (mul _ hx _ hy) (mul _ hy _ hx) }
  have nilp : ∀ x : L, IsNilpotent (LieModule.toEnd F L V x) := fun x =>
    nil_of_trace (x : Module.End F V) (fun k hk => tr _ (pw _ x.2 k hk))
  haveI : LieModule.IsNilpotent L V := (LieModule.isNilpotent_iff_forall' (R := F)).2 nilp
  haveI := LieModule.nontrivial_max_triv_of_isNilpotent F L V
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : LieModule.maxTrivSubmodule F L V)
  refine ⟨v, fun h0 => hne (Subtype.ext h0), fun s hs => ?_⟩
  have := hv (⟨s - 1, gen s hs⟩ : L)
  have e : (s - 1) v = 0 := this
  simpa [sub_eq_zero] using e

end Crystallinity.KolchinFixedTorsion
end
end
section
noncomputable section
namespace Crystallinity.KolchinFixedTorsion
open Matrix

theorem kolchin_infinite_fixed_torsion_of_unipotent (M Γ : Type) [AddCommGroup M] [Group Γ] [DistribMulAction Γ M] (l d : ℕ) (H : Subgroup Γ)
    (hl : l.Prime) (hd : 0 < d)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((l ^ n : ℕ) : ℤ)) = (l ^ n) ^ d)
    (hN : ∀ τ ∈ H, ∃ N : ℕ, ∀ (n : ℕ) (x : M), l ^ n • x = 0 → (fun y => τ • y - y)^[N] x = 0) :
    {x : M | (∃ n : ℕ, l ^ n • x = 0) ∧ ∀ τ ∈ H, τ • x = x}.Infinite := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨⟨b⟩, -⟩ := TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l M d hcard
  let ρ := TateModule.rep l M Γ
  let F : Module.End ℤ_[l] (TateModule l M) →+* Module.End ℚ_[l] (Fin d → ℚ_[l]) :=
    (Matrix.toLinAlgEquiv' (R := ℚ_[l]) (n := Fin d)).toRingEquiv.toRingHom.comp
      ((RingHom.mapMatrix (algebraMap ℤ_[l] ℚ_[l])).comp (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom)
  have hnil : ∀ τ ∈ H, IsNilpotent (ρ τ - 1) := by
    intro τ hτ
    obtain ⟨N, hN⟩ := hN τ hτ
    refine ⟨N, ?_⟩
    have h3 : ∀ (k : ℕ) (n : ℕ) (y : TateModule l M), (fun y => τ • y - y)^[k] ((y : ℕ → M) n) =
        ((((ρ τ - 1) ^ k) y : TateModule l M) : ℕ → M) n := by
      intro k n
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [pow_succ, Module.End.mul_apply, ← ih, Function.iterate_succ_apply]; rfl
    ext y n
    rw [← h3]
    exact hN n _ ((natCast_zsmul _ _).symm.trans (TateModule.torsion y n))
  let S : Submonoid (Module.End ℚ_[l] (Fin d → ℚ_[l])) := (H.toSubmonoid.map ρ).map F.toMonoidHom
  have hS : ∀ s ∈ S, IsNilpotent (s - 1) := by
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    have := (hnil τ hτ).map F
    simpa using this
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨v, hv0, hv⟩ := kolchin S hS
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[l]) v
  choose w hw using hs
  have hinj : Function.Injective (algebraMap ℤ_[l] ℚ_[l]) := IsFractionRing.injective ℤ_[l] ℚ_[l]
  have hs0 : algebraMap ℤ_[l] ℚ_[l] (s : ℤ_[l]) ≠ 0 := fun h0 =>
    nonZeroDivisors.coe_ne_zero s (hinj (h0.trans (map_zero _).symm))
  have hw' : ∀ i, algebraMap ℤ_[l] ℚ_[l] (w i) = algebraMap ℤ_[l] ℚ_[l] (s : ℤ_[l]) * v i := fun i => by
    rw [hw i, Algebra.smul_def]
  let t : TateModule l M := b.equivFun.symm w
  have hrt : ⇑(b.repr t) = w := by
    rw [← b.equivFun_apply]; exact b.equivFun.apply_symm_apply w
  have hfix : ∀ τ ∈ H, ρ τ t = t := by
    intro τ hτ
    have h1 : F (ρ τ) v = v := hv _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    have h2 : (LinearMap.toMatrixAlgEquiv b (ρ τ)) *ᵥ w = b.repr (ρ τ t) := by
      rw [← hrt]; exact LinearMap.toMatrix_mulVec_repr b b (ρ τ) t
    have h4 : (LinearMap.toMatrixAlgEquiv b (ρ τ)).map (algebraMap ℤ_[l] ℚ_[l]) *ᵥ v = v := h1
    apply b.repr.injective
    apply DFunLike.coe_injective
    rw [← h2, hrt]
    ext i
    apply hinj
    rw [RingHom.map_mulVec, hw']
    have h5 : (algebraMap ℤ_[l] ℚ_[l]) ∘ w = (algebraMap ℤ_[l] ℚ_[l] (s : ℤ_[l])) • v := by
      ext j; simp [hw']
    rw [h5, Matrix.mulVec_smul, h4]; rfl
  have ht0 : t ≠ 0 := by
    intro h0
    apply hv0
    ext i
    have h1 := hw' i
    rw [show w i = 0 by rw [← hrt, h0]; simp, map_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hs0
  intro hfin
  have hn : ∀ x : {x : M | (∃ n : ℕ, l ^ n • x = 0) ∧ ∀ τ ∈ H, τ • x = x}, ∃ n : ℕ, l ^ n • (x : M) = 0 :=
    fun x => x.2.1
  choose nn hnn using hn
  haveI := hfin.to_subtype
  obtain ⟨K, hK⟩ := (Set.finite_range nn).bddAbove
  have hmem : ∀ m, (t : ℕ → M) m ∈ {x : M | (∃ n : ℕ, l ^ n • x = 0) ∧ ∀ τ ∈ H, τ • x = x} := fun m =>
    ⟨⟨m, (natCast_zsmul _ _).symm.trans (TateModule.torsion t m)⟩, fun τ hτ =>
      congrFun (congrArg Subtype.val (hfix τ hτ)) m⟩
  have hkill : ∀ m, l ^ K • (t : ℕ → M) m = 0 := fun m => by
    have h1 : nn ⟨_, hmem m⟩ ≤ K := hK (Set.mem_range_self _)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
    rw [hr, add_comm, pow_add, mul_smul, hnn ⟨_, hmem m⟩, smul_zero]
  apply ht0
  ext m
  have h1 := TateModule.pow_smul_apply_add_eq t m K
  rw [natCast_zsmul, hkill] at h1
  exact h1.symm

end Crystallinity.KolchinFixedTorsion
end
end
