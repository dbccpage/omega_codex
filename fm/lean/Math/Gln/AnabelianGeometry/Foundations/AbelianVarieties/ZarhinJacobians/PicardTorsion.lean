import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PrimaryComponentEquiv

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem picPrimaryEqJacobianPrimary_of (hPc : GaloisActionFirstClause) (hDvP : ThetaVarieties.Dv) : PicPrimaryEqJacobianPrimary := by
  intro p l _ K K₂ k Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hUm hlp F _ _ F₀ g hF hKf C j e hC hCF hLk
    T Φ d η iJ hJ hOK
  haveI : IsAlgClosed k := hUm.2.1.isAlgClosed
  haveI : IsAlgClosed Ω := hUm.2.2.1
  obtain ⟨-, hUk, hDk, -, -, hdk1, -⟩ := divisorBaseChange_base k F hF
  obtain ⟨-, -, -, -, -, hdΩ1, -⟩ := divisorBaseChange_base Ω C.F hC.1.1
  have hDPk := principalDivisorDegreeZero_holds₃ k F hF
  have hDPΩ := principalDivisorDegreeZero_holds₃ Ω C.F hC.1.1
  obtain ⟨hL1, -, -, hL4, hL5, -, hL7⟩ := hLk
  have he : Function.Injective e := fun v w h => Subtype.ext
    (((hL4 v (e v)).1 rfl).symm.trans (by rw [h]; exact (hL4 w (e w)).1 rfl))
  have hdeg : ∀ D : HDiv k F, HDiv.deg (Finsupp.mapDomain e D : C.Dv) = HDiv.deg D :=
    divisor_deg_mapDomain₂ hdk1 hdΩ1 e
  refine ⟨hdeg, ?_⟩
  let ρ : HDiv k F →+ C.Dv := Finsupp.mapDomain.addMonoidHom e
  let ρb : Pic k F →+ Pic Ω C.F :=
    QuotientAddGroup.map _ _ ρ (fun D hD => mapDomain_mem_Prin j e hL7 D hD)
  let κ : ThetaQuotientGroup T →+ Pic Ω C.F := QuotientAddGroup.lift T.Λ
    ((QuotientAddGroup.mk' (Prin Ω C.F)).comp ((B.DegreeZeroDivisors Ω C.F).subtype.comp iJ.toAddMonoidHom))
    (fun X hX => (QuotientAddGroup.eq_zero_iff _).2 ((hJ.2.2.2.2.1 X).1 hX))
  have hκ : ∀ X, κ (cl T X) = QuotientAddGroup.mk (iJ X : C.Dv) := fun X => rfl
  have hρb : ∀ D, ρb (QuotientAddGroup.mk D) = QuotientAddGroup.mk (Finsupp.mapDomain e D : C.Dv) :=
    fun D => rfl
  have hκinj : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [hκ, QuotientAddGroup.eq_zero_iff] at hy
    exact (QuotientAddGroup.eq_zero_iff _).2 ((hJ.2.2.2.2.1 X).2 hy)
  have hl0 : ∀ m : ℕ, (l : ℤ) ^ m ≠ 0 := fun m => pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hdegT : ∀ (D : HDiv k F) (m : ℕ), l ^ m • D ∈ Prin k F → HDiv.deg D = 0 := by
    intro D m hm
    have h1 := hDPk _ hm
    have h2 : HDiv.deg (l ^ m • D) = (l ^ m : ℕ) • HDiv.deg D := map_nsmul (degHom k F) (l ^ m) D
    rw [h1, nsmul_eq_mul] at h2
    push_cast at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (hl0 m)
  have hdeg0 : ∀ D : HDiv k F, (QuotientAddGroup.mk D : Pic k F) ∈ AddCommGroup.primaryComponent (Pic k F) l →
      HDiv.deg D = 0 := by
    intro D h
    obtain ⟨m, hm⟩ := torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent l _ h
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hm
    exact hdegT D m hm
  have hinj0 : ∀ D : HDiv k F, HDiv.deg D = 0 → (Finsupp.mapDomain e D : C.Dv) ∈ Prin Ω C.F → D ∈ Prin k F :=
    principal_of_mapDomain_principal j e hL7 hUk hDk hdk1 hDPk
  have hdiv0 : ∀ D : HDiv k F, HDiv.deg D = 0 → (Finsupp.mapDomain e D : C.Dv) ∈ B.DegreeZeroDivisors Ω C.F :=
    fun D hD => AddMonoidHom.mem_ker.2 (by change HDiv.deg _ = 0; rw [hdeg, hD])
  have hJdeg : ∀ X : T.M, HDiv.deg (iJ X : C.Dv) = 0 := fun X => AddMonoidHom.mem_ker.1 (iJ X).2
  obtain ⟨τ, hτ⟩ := exists_primaryComponent_addEquiv l ρb κ hκinj
    (by
      intro x hx
      obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine ⟨cl T (iJ.symm ⟨_, hdiv0 D (hdeg0 D hx)⟩), ?_⟩
      rw [hκ, hρb, AddEquiv.apply_symm_apply])
    (by
      intro y hy
      obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨m, hm⟩ := torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent l _ hy
      have hXm : l ^ m • X ∈ T.Λ := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hm
      obtain ⟨D, hD⟩ := zKOfTC_lift hPc hDvP l hp hUm hlp C hC e hL5 he T Φ d η iJ hJ C.g hOK X m hXm
      have hk : κ (cl T X) = ρb (QuotientAddGroup.mk D) := by
        rw [hκ, hρb, QuotientAddGroup.eq]
        have := (Prin Ω C.F).neg_mem hD
        rw [neg_sub] at this
        rw [neg_add_eq_sub]; exact this
      have hD0 : HDiv.deg D = 0 := by
        rw [← hdeg]
        have h1 := hDPΩ _ hD
        have h2 : HDiv.deg ((iJ X : C.Dv) - Finsupp.mapDomain e D) =
            HDiv.deg (iJ X : C.Dv) - HDiv.deg (Finsupp.mapDomain e D : C.Dv) :=
          (degHom Ω C.F).map_sub _ _
        rw [h2, hJdeg] at h1
        linarith
      refine ⟨QuotientAddGroup.mk D, mem_primaryComponent_of_pow_smul_eq_zero l _ m ?_, hk⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      apply hinj0
      · have : HDiv.deg (l ^ m • D) = (l ^ m : ℕ) • HDiv.deg D := map_nsmul (degHom k F) (l ^ m) D
        rw [this, hD0, smul_zero]
      · have h3 : ρb (QuotientAddGroup.mk (l ^ m • D)) = 0 := by
          rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hk, ← map_nsmul, hm,
            map_zero]
        rw [hρb, QuotientAddGroup.eq_zero_iff] at h3
        exact h3)
    (by
      intro x hx h0
      obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [hρb, QuotientAddGroup.eq_zero_iff] at h0
      exact (QuotientAddGroup.eq_zero_iff _).2 (hinj0 D (hdeg0 D hx) h0))
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro x D hxD
    have hx0 : HDiv.deg D = 0 := hdeg0 D (hxD ▸ x.2)
    refine ⟨iJ.symm ⟨_, hdiv0 D hx0⟩, by rw [AddEquiv.apply_symm_apply], ?_⟩
    apply hκinj
    rw [hτ, hxD, hρb, hκ, AddEquiv.apply_symm_apply]
  · intro x D X hX hτX
    obtain ⟨D₀, hD₀⟩ := QuotientAddGroup.mk_surjective (x : Pic k F)
    have h0 : HDiv.deg D₀ = 0 := hdeg0 D₀ (hD₀ ▸ x.2)
    have h1 : HDiv.deg D = 0 := by rw [← hdeg, ← hX]; exact hJdeg X
    have h2 := hτ x
    rw [hτX, hκ, hX, ← hD₀, hρb, QuotientAddGroup.eq] at h2
    rw [← hD₀, QuotientAddGroup.eq]
    apply hinj0
    · have := (degHom k F).map_add (-D₀) D
      change HDiv.deg (-D₀ + D) = HDiv.deg (-D₀) + HDiv.deg D at this
      have h3 : HDiv.deg (-D₀) = -HDiv.deg D₀ := (degHom k F).map_neg D₀
      rw [this, h3, h0, h1]; simp
    · have h4 : (Finsupp.mapDomain e (-D₀ + D) : C.Dv) =
          -(-(Finsupp.mapDomain e D : C.Dv) + Finsupp.mapDomain e D₀) := by
        change ρ (-D₀ + D) = _
        rw [map_add, map_neg]
        change -Finsupp.mapDomain e D₀ + Finsupp.mapDomain e D = _
        abel
      rw [h4]
      exact (Prin Ω C.F).neg_mem h2
  · intro σ dk hdk s hs x y X hy hτX
    obtain ⟨D₀, hD₀⟩ := QuotientAddGroup.mk_surjective (x : Pic k F)
    have hc := autDivisor_comm C hC j F₀ hKf hCF hL1 σ dk hdk s hs
    have hdiv := mapDomain_divisor_push_comm j e hL4 s (C.lift σ) hc D₀
    have h2 := hτ x
    rw [hτX, hκ, ← hD₀, hρb, QuotientAddGroup.eq] at h2
    apply hκinj
    rw [hτ, hy, ← hD₀, hκ]
    have e1 : Pic.push s (QuotientAddGroup.mk D₀ : Pic k F) = QuotientAddGroup.mk (HDiv.push s D₀) := rfl
    rw [e1, hρb, hdiv, hJ.2.2.2.2.2.1 σ X, QuotientAddGroup.eq]
    have h3 := push_mem_Prin (C.lift σ) ((Prin Ω C.F).neg_mem h2)
    convert h3 using 1
    change _ = HDiv.push (C.lift σ) _
    rw [map_neg, map_add, map_neg]
    change -HDiv.push (C.lift σ) (Finsupp.mapDomain e D₀) + HDiv.push (C.lift σ) (iJ X : C.Dv) = _
    abel

end PadicSections.G.ZarhinThetaJacobians
