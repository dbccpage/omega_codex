import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockSection.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.OrdinaryBlockRetract.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TriangularBlockRetract.ScaledPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SmoothOverBlocks.GenericPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TrivialRibbon.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.Components
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TriangularFamilies.GeneralizedMatrixAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TriangularFamilies.PadicUnitOrder
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {b : ℕ} {𝔩 : Ideal (𝔹 O D)} {𝔠 : Cond D.K}

theorem uniserial_ordinaryBlockComponent : Uniserial (ordinaryBlockComponent O D) := ArtinAllFieldsProofs.OrdinaryBlockRetract.uniserial
theorem sat_ordinaryBlockIdeal (q : 𝔩.IsPrime) (l : ordinaryBlockIdeal O D ≤ 𝔩) (h0 : (p : 𝔹 O D) ∉ 𝔩) : sat (ordinaryBlockIdeal O D) 𝔩 = ordinaryBlockComponent O D := ArtinAllFieldsProofs.TriangularBlockRetract.sat_triangularBlocks_eq_ordinaryBlocks q l h0
theorem Uniserial.regAt (h : Uniserial 𝔩) : RegAt (ordinaryBlockComponent O D) 𝔩 ∧ RegAt (blks O D) 𝔩 := by
  have := h.prime
  have le : ordinaryBlockIdeal O D ≤ 𝔩 := ArtinAllFieldsProofs.DecompositionCharacterLifts.triangularBlocks_le_ordinaryBlocks.trans h.ge
  obtain ⟨ht, hb⟩ := ArtinAllFieldsProofs.DecompositionCharacterLifts.regAt_triB_and_regAt_blocks h.char le
  refine ⟨?_, hb⟩
  have hs : ordinaryBlockIdeal O D ≤ sat (ordinaryBlockIdeal O D) 𝔩 := by
    intro r hr
    exact Ideal.subset_span ⟨1, h.prime.one_notMem, by simpa using hr⟩
  simpa only [sat_ordinaryBlockIdeal h.prime le h.char] using ArtinAllFieldsProofs.DecompositionCharacterLifts.regAt_sat hs ht
theorem Uniserial.ordinaryBlockComponent_eq (h : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ordinaryBlockComponent O D = sat (blks O D ⊔ .span (insert (uB O D).w {r | ∃ v : DistinguishedWildPrimes D, (∃ g, r = (uB O D).f v g) ∨
      ∃ i k, Out (up v.1.1) i k ∧ r = (uB O D).c v (γ v) i k})) 𝔩 := by
  classical
  haveI hq : 𝔩.IsPrime := h.prime
  set J : Ideal (𝔹 O D) := blks O D ⊔ .span (insert (uB O D).w {r | ∃ v : DistinguishedWildPrimes D, (∃ g, r = (uB O D).f v g) ∨
      ∃ i k, Out (up v.1.1) i k ∧ r = (uB O D).c v (γ v) i k}) with hJ
  have hc_ent : ∀ (v : DistinguishedWildPrimes D) g (i k : Fin (2 * D.b + 1)),
      (uB O D).c v g i k = (1 : Matrix (Fin (2 * D.b + 1)) (Fin (2 * D.b + 1)) (𝔹 O D)) i k + Ser.X O (BlockCoordinate.c v g i k) :=
    fun v g i k => by simp only [uB, Blk.of, Matrix.add_apply, Matrix.of_apply]
  have hδ_ent : ∀ (v : DistinguishedWildPrimes D) g i, (uB O D).δ v g i = 1 + Ser.X O (BlockCoordinate.δ v g i) := fun _ _ _ => rfl
  have hw_ent : (uB O D).w = Ser.X O (BlockCoordinate.w (D := D)) := rfl
  have hOut_ne : ∀ (u : Bool) (i k : Fin (2 * D.b + 1)), Out u i k → i ≠ k := by
    intro u i k hO e; subst e; cases u <;> simp [Out] at hO
  have hblks_ne : blks O D ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have hblks_max : blks O D ≤ maximalIdeal (𝔹 O D) := IsLocalRing.le_maximalIdeal hblks_ne
  have hq0 : ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} ≤ maximalIdeal (𝔹 O D) := by
    refine sup_le (sup_le hblks_max (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
    · rintro r (rfl | ⟨v, g, i, k, (⟨hO, rfl⟩ | rfl)⟩)
      · rw [SetLike.mem_coe, hw_ent]; exact Ser.X_mem _
      · rw [SetLike.mem_coe, hc_ent, Matrix.one_apply_ne (hOut_ne _ _ _ hO), zero_add]; exact Ser.X_mem _
      · rw [SetLike.mem_coe, hc_ent, hδ_ent, Matrix.one_apply_eq, add_sub_add_left_eq_sub]
        exact Ideal.sub_mem _ (Ser.X_mem (O := O) (BlockCoordinate.c v g i i)) (Ser.X_mem (O := O) (BlockCoordinate.δ v g i))
    · rintro r ⟨v, g, i, k, hik, rfl⟩
      rw [SetLike.mem_coe, hc_ent, Matrix.one_apply_ne hik, zero_add]; exact Ser.X_mem _
  have h1_notin : (1 : 𝔹 O D) ∉ ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} := fun h1 =>
    (IsLocalRing.mem_maximalIdeal _).1 (hq0 h1) isUnit_one
  have htri_ord : ordinaryBlockIdeal O D ≤ ordinaryBlockComponent O D := fun r hr => Ideal.subset_span ⟨1, h1_notin, by rwa [one_mul]⟩
  have htri𝔩 : ordinaryBlockIdeal O D ≤ 𝔩 := htri_ord.trans h.ge
  have hsat := sat_ordinaryBlockIdeal hq htri𝔩 h.char
  have hdiag_tri : ∀ (v : DistinguishedWildPrimes D) g i, (uB O D).c v g i i - (uB O D).δ v g i ∈ ordinaryBlockIdeal O D := fun v g i =>
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, g, i, i, Or.inr rfl⟩))
  have hf_tri : ∀ (v : DistinguishedWildPrimes D) g, (uB O D).f v g ∈ ordinaryBlockIdeal O D := fun v g => by
    have e : (uB O D).f v g = ∑ i, ((uB O D).c v g i i - (uB O D).δ v g i) := by
      rw [Finset.sum_sub_distrib]; rfl
    rw [e]; exact Ideal.sum_mem _ fun i _ => hdiag_tri v g i
  have hJtri : J ≤ ordinaryBlockIdeal O D := by
    refine sup_le le_sup_left (Ideal.span_le.2 ?_)
    rintro r (rfl | ⟨v, (⟨g, rfl⟩ | ⟨i, k, hO, rfl⟩)⟩)
    · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
    · exact hf_tri v g
    · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, γ v, i, k, Or.inl ⟨hO, rfl⟩⟩))
  have hJ𝔩 : J ≤ 𝔩 := hJtri.trans htri𝔩
  apply le_antisymm
  swap
  · rw [← hsat]; exact sat_mono hJtri le_rfl
  rw [← hsat]
  refine LocalRingUniversalProperty.sat_sat hq (sup_le ((le_sup_left : blks O D ≤ J).trans (le_sat hq)) (Ideal.span_le.2 ?_))
  have g0 := LocalRingUniversalProperty.germ_bot hq
  have hne : J.map (algebraMap (𝔹 O D) (Localization.AtPrime 𝔩)) ≠ ⊤ := by
    intro htop
    have : (1 : 𝔹 O D) ∈ sat J 𝔩 := (g0.mem_map bot_le).1 (by rw [map_one, htop]; trivial)
    exact hq.ne_top ((Ideal.eq_top_iff_one _).2 (sat_le hq hJ𝔩 le_rfl this))
  haveI : Nontrivial (Localization.AtPrime 𝔩 ⧸ J.map (algebraMap (𝔹 O D) (Localization.AtPrime 𝔩))) :=
    Ideal.Quotient.nontrivial_iff.2 hne
  have gm := g0.quot (K := J) bot_le
  haveI : IsLocalRing (Localization.AtPrime 𝔩 ⧸ J.map (algebraMap (𝔹 O D) (Localization.AtPrime 𝔩))) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  set φ := (Ideal.Quotient.mk (J.map (algebraMap (𝔹 O D) (Localization.AtPrime 𝔩)))).comp
    (algebraMap (𝔹 O D) (Localization.AtPrime 𝔩)) with hφ
  have hφmax : ∀ r, r ∈ 𝔩 → φ r ∈ maximalIdeal _ := fun r hr =>
    (IsLocalRing.mem_maximalIdeal _).2 (mt gm.unit.1 (not_not.2 hr))
  have hφunit : ∀ r, r ∉ 𝔩 → IsUnit (φ r) := fun r hr => gm.unit.2 hr
  have hφJ : ∀ r ∈ J, φ r = 0 := fun r hr => gm.zero hr
  haveI : IsLocalHom (Ideal.Quotient.mkₐ O (blks O D)) := ⟨fun a ha => by
    by_contra hna
    rw [Ideal.Quotient.mkₐ_eq_mk] at ha
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.1 ha
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : a * b' - 1 ∈ blks O D := Ideal.Quotient.eq.1 (by rw [map_mul, hc, map_one])
    have h2 : a * b' ∈ maximalIdeal (𝔹 O D) := Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    have h3 := (maximalIdeal (𝔹 O D)).sub_mem h2 (hblks_max h1)
    rw [sub_sub_cancel] at h3
    exact (IsLocalRing.mem_maximalIdeal _).1 h3 isUnit_one⟩
  have hP : IsBlk O ((uB O D).map (Ideal.Quotient.mkₐ O (blks O D))) :=
    (blks_le_ker_iff_isBlk _).1 (fun a ha => by rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact ha)
  let φ' := Ideal.Quotient.lift (blks O D) φ (fun a ha => hφJ a (le_sup_left (a := blks O D) ha))
  have hφφ' : ∀ r, φ' (Ideal.Quotient.mkₐ O (blks O D) r) = φ r := fun r => by
    rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.lift_mk _ _ _
  have key : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), (∀ i k, Out (up v.1.1) i k → φ ((uB O D).c v g i k) = 0) ∧
      ∀ i, φ ((uB O D).c v g i i) = φ ((uB O D).δ v g i) := by
    intro v g
    let ρ : Dec v.1.1 → Matrix (Fin (2 * D.b + 1)) (Fin (2 * D.b + 1)) _ := fun g => ((uB O D).c v g).map φ
    let Δ : Fin (2 * D.b + 1) → Dec v.1.1 → _ := fun i g => φ ((uB O D).δ v g i)
    have hρP : ∀ g, ρ g = (((uB O D).map (Ideal.Quotient.mkₐ O (blks O D))).c v g).map φ' := fun g => by
      ext a b; simp only [ρ, Blk.map_c, Matrix.map_apply, hφφ']
    have hΔP : ∀ i g, Δ i g = φ' (((uB O D).map (Ideal.Quotient.mkₐ O (blks O D))).δ v g i) := fun i g => by
      simp only [Δ, Blk.map_δ, hφφ']
    have hmul : ∀ g h, ρ (g * h) = ρ g * ρ h := fun g h => by
      rw [hρP, hρP, hρP, hP.mul, Matrix.map_mul]
    have hΔ : ∀ i g h, Δ i (g * h) = Δ i g * Δ i h := fun i g h => by
      rw [hΔP, hΔP, hΔP, (hP.chr v i).mul, map_mul]
    have htr : ∀ g, (ρ g).trace = ∑ i, Δ i g := fun g => by
      have := hφJ _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, Or.inl ⟨g, rfl⟩⟩)) :
        (uB O D).f v g ∈ J)
      rw [Blk.f, map_sub, AddMonoidHom.map_trace, map_sum, sub_eq_zero] at this
      exact this
    have hγT : ∀ i k, (if up v.1.1 = true then k < i else i < k) → ρ (γ v) i k = 0 := fun i k hO => by
      simp only [ρ, Matrix.map_apply]
      exact hφJ _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, Or.inr ⟨i, k, hO, rfl⟩⟩)))
    have hmod : ∀ i, ρ (γ v) i i - Δ i (γ v) ∈ maximalIdeal _ := fun i => by
      simp only [ρ, Δ, Matrix.map_apply]
      rw [← map_sub]; exact hφmax _ (htri𝔩 (hdiag_tri v (γ v) i))
    let s : ℤ := if up v.1.1 then 1 else -1
    let hw : Fin (2 * D.b + 1) → ℤ := fun i => s * D.κ * (D.b + 0 - (i : ℕ) : ℤ)
    have hwt : ∀ i : Fin (2 * D.b + 1), (blk D 0).wt v i = some (hw i) := fun i => by
      have := i.2
      simp [blk, v.2, hw, s] <;> omega
    let z : Fin (2 * D.b + 1) → ℤ_[p] := fun i => ((D.K.ε (γ v).1 ^ hw i : ℤ_[p]ˣ) : ℤ_[p])
    have hΔγ : ∀ i, Δ i (γ v) = φ (algebraMap O (𝔹 O D) (padicIntHom p O (z i))) := fun i => by
      rw [hΔP, hP.wt v (γ v) i (hw i) (hwt i) (hγ v).1, epow, ← AlgHom.commutes (Ideal.Quotient.mkₐ O (blks O D)), hφφ']
    have hunit : ∀ i, IsUnit (Δ i (γ v)) := fun i => by
      rw [hΔγ]; exact (((Units.isUnit _).map (padicIntHom p O)).map (algebraMap O (𝔹 O D))).map φ
    have hdist : ∀ i k, i ≠ k → IsUnit (Δ i (γ v) - Δ k (γ v)) := fun i k hik => by
      rw [hΔγ, hΔγ, ← map_sub, ← map_sub, ← map_sub]
      have hz : z i - z k ≠ 0 := by
        intro hz0
        have e : D.K.ε (γ v).1 ^ hw i = D.K.ε (γ v).1 ^ hw k := Units.ext (sub_eq_zero.1 hz0)
        have e2 : D.K.ε (γ v).1 ^ (hw i - hw k) = 1 := by rw [zpow_sub, e, mul_inv_cancel]
        refine ArtinAllFieldsProofs.TriangularFamilyTrace.padicInt_units_zpow_ne_one D.K.odd _ ?_ (hγ v).2 ?_ e2
        · exact D.K.mu _ (γ v).1.2
        · have hs : s ≠ 0 := by simp only [s]; split_ifs <;> norm_num
          have hκ : (D.κ : ℤ) ≠ 0 := by exact_mod_cast D.κ_pos.ne'
          have hik' : ((k : ℕ) : ℤ) - (i : ℕ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Fin.val_injective.ne hik.symm)
          have : hw i - hw k = s * D.κ * (((k : ℕ) : ℤ) - (i : ℕ)) := by simp only [hw]; ring
          rw [this]; exact mul_ne_zero (mul_ne_zero hs hκ) hik'
      set u := PadicInt.unitCoeff hz
      set nv := (z i - z k).valuation
      have e : z i - z k = ↑u * ↑p ^ nv := PadicInt.unitCoeff_spec hz
      rw [e, map_mul (padicIntHom p O), map_mul (algebraMap O (𝔹 O D)), map_mul φ, map_pow (padicIntHom p O),
        map_pow (algebraMap O (𝔹 O D)), map_pow φ, map_natCast (padicIntHom p O), map_natCast (algebraMap O (𝔹 O D))]
      exact ((((Units.isUnit u).map (padicIntHom p O)).map (algebraMap O (𝔹 O D))).map φ).mul ((hφunit _ h.char).pow _)
    have hspan : ∀ j j' : Fin (2 * D.b + 1), j'.1 = j.1 + 1 → ∃ S ∈ Submodule.span (Localization.AtPrime 𝔩 ⧸ J.map (algebraMap (𝔹 O D) (Localization.AtPrime 𝔩))) (Set.range ρ), ∃ u, IsUnit u ∧
        ∀ a b, S a b - u * (if up v.1.1 = true then Matrix.single j j' 1 else Matrix.single j' j 1) a b ∈
          maximalIdeal _ := by
      intro j j' hjj
      obtain ⟨s0, hs0, hsp⟩ := h.spans v
      let y : Matrix (Fin (2 * D.b + 1)) (Fin (2 * D.b + 1)) (𝔹 O D) :=
        if up v.1.1 = true then Matrix.single j j' 1 else Matrix.single j' j 1
      have hy : y ∈ Gal.tri _ _ (up v.1.1) := by
        show ∀ i k, Out (up v.1.1) i k → y i k = 0
        intro i k hO
        simp only [y, Out] at hO ⊢
        split_ifs at hO ⊢ with hu
        · rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; have := Fin.lt_def.1 hO; omega
        · rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; have := Fin.lt_def.1 hO; omega
      have hmapspan : ∀ T ∈ Submodule.span (𝔹 O D) (Set.range ((uB O D).c v)), T.map φ ∈
          Submodule.span (Localization.AtPrime 𝔩 ⧸ J.map (algebraMap (𝔹 O D) (Localization.AtPrime 𝔩))) (Set.range ρ) := by
        intro T hT
        induction hT using Submodule.span_induction with
        | mem x hx => obtain ⟨g, rfl⟩ := hx; exact Submodule.subset_span ⟨g, rfl⟩
        | zero => rw [Matrix.map_zero _ (map_zero φ)]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [Matrix.map_add _ (map_add φ)]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
          have : (c • x).map φ = φ c • x.map φ := by ext; simp
          rw [this]; exact Submodule.smul_mem _ _ hx
      obtain ⟨S, hS, Z, hZ, hSZ⟩ := Submodule.mem_sup.1 (hsp y hy)
      refine ⟨S.map φ, hmapspan S hS, φ s0, hφunit _ hs0, fun a b => ?_⟩
      · have hBlock_product_entry : ∀ a b, Z a b ∈ 𝔩 := by
          refine Submodule.smul_induction_on hZ (fun r hr n _ a b => ?_) (fun x y hx hy a b => ?_)
          · rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
          · rw [Matrix.add_apply]; exact Ideal.add_mem _ (hx a b) (hy a b)
        have e1 : S a b - s0 * y a b = - Z a b := by
          have := congrFun (congrFun hSZ a) b
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
          linear_combination this
        have e2 : φ (y a b) = (if up v.1.1 = true then Matrix.single j j' (1 : _) else Matrix.single j' j 1) a b := by
          simp only [y]; split_ifs <;> simp only [Matrix.single_apply] <;> split_ifs <;> simp
        rw [Matrix.map_apply, ← e2, ← map_mul, ← map_sub, e1]
        exact hφmax _ ((Ideal.neg_mem_iff _).2 (hBlock_product_entry a b))
    obtain ⟨h1, h2⟩ := ArtinAllFieldsProofs.TriangularFamilyTrace.triangular_and_diagonal_eq (up v.1.1) ρ Δ (γ v) hmul hΔ htr hγT hmod hunit hdist hspan g
    exact ⟨fun i k hO => by simpa [ρ] using h1 i k hO, fun i => by simpa [ρ, Δ] using h2 i⟩
  rintro r (rfl | ⟨v, g, i, k, (⟨hO, rfl⟩ | rfl)⟩)
  · exact le_sat hq (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
  · exact gm.ker.1 ((key v g).1 i k hO)
  · exact gm.ker.1 (by rw [map_sub, (key v g).2 i, sub_self])
theorem Uniserial.exists_isLocal (h : Uniserial 𝔩) : ∃ V, IsLocal V 𝔩 :=
  ArtinAllFieldsProofs.TrivialRibbonBlocks.exists_isLocal h.prime uniserial_ordinaryBlockComponent.prime

theorem IsUnobstructed₃.comap_blockMap {𝔶 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (s : 𝔠.Std n b) (h0 : ¬ 𝔠.modp)
    (c : ∀ v ∈ DistinguishedWildPrimes D, ∀ j ∈ 𝔠.cut v, v ∉ 𝔠.tie ∧ (j < b ∨ b + 2 * D.b ≤ j)) : (𝔠.locus 𝔶 S).comap (blockMap O D n b) = ordinaryBlockComponent O D := by
  obtain ⟨ge, 𝔩, q, l, hp, le⟩ := ArtinAllFieldsProofs.LocusBlockSection.core U h s h0 c
  have hA := U.at_of_std s
  have qP : ((𝔠.locus 𝔶 S).comap (blockMap O D n b)).IsPrime :=
    haveI := (U.nice hA).prime
    Ideal.IsPrime.comap _
  refine le_antisymm (le.trans (sat_ordinaryBlockIdeal q l hp).le) ?_
  rw [← sat_ordinaryBlockIdeal qP ge fun m => h0 ((U.p_mem hA).1 (by simpa using m))]
  exact sat_le qP ge le_rfl
theorem IsUnobstructed₃.exists_of_vertical {𝔶 Y : Ideal (𝒰 O D.K (2 * D.b))} (U : IsUnobstructed₃ 𝔶 S) (e : Y = (blk D 0).locus 𝔶 S) {r s} (hs : s ∉ Y)
    (H : ∀ d ∈ Tan (mkₐ O Y) Y, (∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d (((uS O _ _).c v g).y i l) = 0) → mkₐ O Y s * d r = mkₐ O Y r * d s) :
    ∃ r', ∃ s' ∉ ordinaryBlockComponent O D, r * blockMap O D _ 0 s' - s * blockMap O D _ 0 r' ∈ Y := by
  subst e
  have st : (blk D 0).Std (2 * D.b) 0 := ArtinAllFieldsProofs.LocalDataOverBlocks.std_blk
  have At := U.at_of_std st
  have pr := U.regAt_core.isPrime_sat
  have py : sat (core O (2 * D.b) D S) 𝔶 ≤ 𝔶 := sat_le U.smooth.prime U.ge le_rfl
  have cp : core O (2 * D.b) D S ≤ sat (core O (2 * D.b) D S) 𝔶 := le_sat U.smooth.prime
  have N := U.nice At
  have cm := U.comap_blockMap (b := 0) (by omega) st (fun m => m) fun v _ j hj => hj.elim
  have Y𝔡 := U.locus_le_diag At
  have diag : (blk D 0).diag.all O (2 * D.b) S ≤ sat (core O (2 * D.b) D S) 𝔶 := by
    refine sup_le (le_trans (le_trans le_sup_left le_sup_left) cp) (FlaggedLoci.diag_ideal.trans_le (sup_le (st.le_core.trans cp) (Ideal.span_le.2 ?_)))
    rintro _ ⟨v, g, i, k, ne, rfl⟩
    exact cp (FlaggedLoci.mem_core (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne))))
  have 𝔡𝔭 : sat ((blk D 0).diag.all O (2 * D.b) S) 𝔶 ≤ sat (core O (2 * D.b) D S) 𝔶 := sat_le pr diag py
  have Yp := Y𝔡.trans 𝔡𝔭
  have h := ArtinAllFieldsProofs.LocalDataOverBlocks.smooth_blockMap U
  have lt : ordinaryBlockIdeal O D ≤ ordinaryBlockComponent O D := h.le.trans ((Ideal.comap_mono N.ge).trans cm.le)
  have h' := h.sup (cm.ge.trans (Ideal.comap_mono Yp))
  rw [sup_eq_right.2 lt] at h'
  have q : (ordinaryBlockComponent O D).IsPrime := cm ▸ N.prime.comap _
  have h0 : (p : 𝔹 O D) ∉ ordinaryBlockComponent O D := fun z => ArtinAllFieldsProofs.LocalDataOverBlocks.p_notMem U At (fun m => m) (Y𝔡 (by
    have := cm.ge z
    rwa [Ideal.mem_comap, map_natCast] at this))
  have m := ArtinAllFieldsProofs.LocalDataOverBlocks.comap_max U
  have P2 := h'.isPrime_sat q h0 m
  have hI := sup_le N.ge (Ideal.map_le_iff_le_comap.2 cm.ge)
  have le2 := sat_le N.prime hI Yp
  have eY := le_antisymm (sat_le P2 (le_sup_left.trans (le_sat pr)) (le2.trans Y𝔡)) le2
  refine h'.exists_of_vertical q h0 m eY hs fun d hd => H d ⟨hd.1, fun a ha => hd.2 a (.inl ha)⟩ fun v vm g i l => ?_
  by_cases o : Out (up v.1) i l
  · exact hd.2 _ (.inl (N.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.tri v g i l o)))))
  · have z := hd.2 (blockMap O D (2 * D.b) 0 (Ser.X O (.c ⟨v, vm⟩ g i l))) (.inr ⟨_, rfl⟩)
    have e : blockMap O D (2 * D.b) 0 (Ser.X O (.c ⟨v, vm⟩ g i l)) =
        ((uS O D.K (2 * D.b)).c v g).y i l - (1 : Mat (2 * D.b) (𝒰 O D.K (2 * D.b))) i l := by
      refine (Ser.ev_X (Rep.block_mem D (P := (uS O D.K (2 * D.b)).toLoc) (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)) (by omega)) (BlockCoordinate.c ⟨v, vm⟩ g i l)).trans ?_
      exact congrArg (· - (1 : Mat (2 * D.b) (𝒰 O D.K (2 * D.b))) i l) (ArtinAllFieldsProofs.LocalDataOverBlocks.block_entry (uS O D.K (2 * D.b)).toLoc ⟨v, vm⟩ g o)
    rw [e, map_sub] at z
    rcases eq_or_ne i l with rfl | ne
    · rwa [Matrix.one_apply_eq, FlaggedLoci.tan_one hd, sub_zero] at z
    · rwa [Matrix.one_apply_ne ne, map_zero, sub_zero] at z

end ArtinAllFields.EF.RankInduction₂
