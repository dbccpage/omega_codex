import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.Main
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.Chevalley
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeightsAlgebra.Eigensystems
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeightsAlgebra.CompleteNoetherianLocal
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeightsAlgebra.DiscreteValuationRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal ArtinAllFieldsProofs.WeightsCommutativeAlgebra

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev}

theorem small_map' {N : ℕ} {Λ O : Type} [CommRing Λ] [CommRing O] {e : Eig N S Λ} (sm : e.Small) (ψ : Λ →+* O)
    [IsLocalHom ψ] : (e.map ψ).Small := by
  refine ⟨fun i h hu => sm.δ i h ?_, fun v i hu => sm.η v i (isUnit_of_map_unit ψ _ hu)⟩
  apply isUnit_of_map_unit ψ
  have hc : ((((e.map ψ).δ i) h : Oˣ) : O) = ψ ((e.δ i) h : Λ) := rfl
  rwa [hc, ← map_one ψ, ← map_sub] at hu

theorem isLocalHom_algebraMap_padicInt {B : Type} [CommRing B] [Algebra ℤ_[p] B] (hp : ¬ IsUnit (p : B)) :
    IsLocalHom (algebraMap ℤ_[p] B) := ⟨fun x hx => by
  by_contra hx'
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.mem_nonunits.mp hx')
  rw [map_mul, map_natCast] at hx
  exact hp (isUnit_of_mul_isUnit_left hx)⟩

set_option maxHeartbeats 4000000 in
theorem poor_of_weights_of_provenance (D : Num F) {A Λ : Type} [CommRing A] [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ]
    [IsDomain Λ] [ArtinSoluble.CA.IsCNL A] {n : ℕ} {P : GPt F n Λ} {e : Eig (n + 1) S Λ} (φ : A →+* Λ) [IsLocalHom φ]
    (inj : Function.Injective φ) (dp : S.IsDeep) (rep : IsRep S P) (of : e.BelongsTo₂ P) (r : D.MultiplicityLowerBound e ⊥)
    {𝔷 : Ideal A} [𝔷.IsPrime] (h0 : (p : A) ∉ 𝔷) (η : ∀ v i, e.η v i ∈ φ '' 𝔷) {k : F.Prime → Fin (n + 1) → ℤ}
    (gap : ∀ v, Wild v → ∀ i j, i < j → if up v then k v j + 2 ≤ k v i else k v i + 2 ≤ k v j)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i, P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (hpt : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O]
      [Module.Finite ℤ_[p] O] (e₂ : Eig (n + 1) S O), IsClassicalPointOrigin φ 𝔷 e e₂ → e₂.Small → e₂.η = 0 → e₂.HasWt k → D.MultiplicityLowerBound e₂ ⊥ →
      D.MultiplicitySumUpperBound ⊤ e₂ ⊥ ∧ D.MultiplicitySumUpperBound ⊥ e₂ ⊥) :
    D.MultiplicitySumUpperBound ⊤ e ⊥ ∧ D.MultiplicitySumUpperBound ⊥ e ⊥ := by
  classical
  have hpΛ : ¬ IsUnit (p : Λ) := rep.p_mem
  let _ : Algebra A Λ := φ.toAlgebra
  have : IsLocalHom (algebraMap A Λ) := ‹IsLocalHom φ›
  have hmult : D.mult ⊥ Set.univ e ⊥ (ArtinAllFields.EF.Sh.top (n + 1) D.K - ((0 : ℕ) : ℤ)) ≠ 0 := by
    have h1 := r ⊥ (Or.inl rfl) 0
    intro h2; rw [h2] at h1; simp at h1
  have hwts : e.weights ⊆ Set.range (algebraMap A Λ) := weights_sub of φ hpΛ η wt
  have hfin : Module.Finite A (Algebra.adjoin A e.values) :=
    Num.finite_values D dp hpΛ of.small (Or.inl rfl) hmult hwts
  have : HenselianLocalRing A := henselian_of_completeNoetherianLocal A
  have : IsLocalRing (Algebra.adjoin A e.values) :=
    FermatProofs.S_HenselianLocalRing_isLocalRing_of_isDomain_of_moduleFinite.solution (R := A)
  have hc0 : ArtinSoluble.CA.IsCNL (Algebra.adjoin A e.values) := isCompleteNoetherianLocal_of_finite (A := A)
  have hzp : ∀ x : ℤ_[p], algebraMap ℤ_[p] Λ x ∈ Algebra.adjoin A e.values := fun x => by
    obtain ⟨a, ha⟩ := algebraMap_padicInt_mem_range φ hpΛ x
    rw [← ha]; exact (Algebra.adjoin A e.values).algebraMap_mem a
  let zp0 : ℤ_[p] →+* Algebra.adjoin A e.values := (algebraMap ℤ_[p] Λ).codRestrict _ hzp
  let _ : Algebra ℤ_[p] (Algebra.adjoin A e.values) := zp0.toAlgebra
  let ι₀ : Algebra.adjoin A e.values →+* Λ := (Algebra.adjoin A e.values).val.toRingHom
  have ι₀inj : Function.Injective ι₀ := Subtype.val_injective
  have : Algebra.IsIntegral A (Algebra.adjoin A e.values) := Algebra.IsIntegral.of_finite A _
  have : IsLocalHom ι₀ := by
    apply isLocalHom_of_integral (R := A) ι₀
    have h1 : ι₀.comp (algebraMap A (Algebra.adjoin A e.values)) = φ := rfl
    have h2 : (IsLocalRing.maximalIdeal Λ).comap φ = IsLocalRing.maximalIdeal A := by
      ext x; simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    rw [h1, h2]
    exact IsLocalRing.maximalIdeal.isMaximal A
  have hp0 : ¬ IsUnit (p : Algebra.adjoin A e.values) := fun h => hpΛ (by simpa using h.map ι₀)
  obtain ⟨e₀, same0, hk0, sm0, hd0, he0⟩ := exists_res ι₀ ι₀inj e
    (fun x hx => ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩)
    (fun v i => by
      obtain ⟨a, -, h⟩ := η v i
      exact ⟨⟨e.η v i, by rw [← h]; exact (Algebra.adjoin A e.values).algebraMap_mem a⟩, rfl⟩) of.small
  have T0 := rich_iff_and_poor_iff_comap D dp hp0 ι₀ same0 hk0 sm0 of.small ⊥
  rw [Ideal.comap_bot_of_injective ι₀ ι₀inj] at T0
  have r0 : D.MultiplicityLowerBound e₀ ⊥ := T0.1.mp r
  have injA : Function.Injective (algebraMap A (Algebra.adjoin A e.values)) := fun a b h => inj (congrArg ι₀ h)
  obtain ⟨z₀, -, hz₀, hover⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral 𝔷 (⊥ : Ideal (Algebra.adjoin A e.values))
    (Ideal.comap_bot_le_of_injective _ injA)
  have r0z : D.MultiplicityLowerBound e₀ z₀ := Num.MultiplicityLowerBound.mono D dp hp0 sm0 r0 bot_le
  let π : Algebra.adjoin A e.values →+* (Algebra.adjoin A e.values ⧸ z₀) := Ideal.Quotient.mk z₀
  have : IsLocalRing (Algebra.adjoin A e.values ⧸ z₀) := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have : Module.Finite A (Algebra.adjoin A e.values ⧸ z₀) := Module.Finite.trans (Algebra.adjoin A e.values) _
  have hcB : ArtinSoluble.CA.IsCNL (Algebra.adjoin A e.values ⧸ z₀) := isCompleteNoetherianLocal_of_finite (A := A)
  have : IsLocalHom π := ⟨fun x hx => by
    by_contra hx'
    have hm : x ∈ IsLocalRing.maximalIdeal _ := hx'
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : x * y' - 1 ∈ z₀ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]; exact sub_eq_zero.mpr hy
    have h2 : x * y' - 1 ∈ IsLocalRing.maximalIdeal _ := IsLocalRing.le_maximalIdeal hz₀.ne_top h1
    have h3 : x * y' ∈ IsLocalRing.maximalIdeal _ := Ideal.mul_mem_right _ _ hm
    have h4 := sub_mem h3 h2
    rw [sub_sub_cancel] at h4
    exact (IsLocalRing.maximalIdeal.isMaximal (Algebra.adjoin A e.values)).ne_top ((Ideal.eq_top_iff_one _).mpr h4)⟩
  have smB : (e₀.map π).Small := small_map' sm0 π
  have T1 := rich_iff_and_poor_iff_comap D dp hp0 π (eR := e₀) (eT := e₀.map π) ⟨fun _ _ => rfl, rfl, rfl⟩ (fun _ _ => rfl) sm0 smB ⊥
  have hkerπ : (⊥ : Ideal (Algebra.adjoin A e.values ⧸ z₀)).comap π = z₀ := by
    rw [← RingHom.ker_eq_comap_bot]; exact Ideal.mk_ker
  rw [hkerπ] at T1
  have rB : D.MultiplicityLowerBound (e₀.map π) ⊥ := T1.1.mpr r0z
  have hpB : ¬ IsUnit (p : Algebra.adjoin A e.values ⧸ z₀) := fun h => hp0 (isUnit_of_map_unit π _ (by rw [map_natCast]; exact h))
  have hlzB : IsLocalHom (algebraMap ℤ_[p] (Algebra.adjoin A e.values ⧸ z₀)) := isLocalHom_algebraMap_padicInt hpB
  have hmultB := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by rw [Nat.choose_zero_right]; exact Nat.one_pos) (rB ⊥ (Or.inl rfl) 0))
  have hwB : (e₀.map π).weights ⊆ Set.range (algebraMap ℤ_[p] (Algebra.adjoin A e.values ⧸ z₀)) := by
    rintro r (⟨v, j, rfl⟩ | ⟨w, hw, g, hg, i, rfl⟩)
    · refine ⟨0, ?_⟩
      obtain ⟨a, ha, h⟩ := η v j
      have h1 : e₀.η v j = algebraMap A _ a := ι₀inj (by rw [he0]; exact h.symm)
      show algebraMap ℤ_[p] _ 0 = π (e₀.η v j)
      rw [map_zero, h1, eq_comm, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hover]; exact ha
    · obtain ⟨hv, -⟩ := loc_wild S hw hg.1 hg.2
      obtain ⟨a, ha, x, hx⟩ := delta_form of φ wt hw hg.1 hg.2 i
      have h1 : ((e₀.δ i (S.loc w g) : (Algebra.adjoin A e.values)ˣ) : Algebra.adjoin A e.values) =
          algebraMap A _ a + zp0 x := ι₀inj (by rw [hd0, part_loc S hv, hx]; rfl)
      refine ⟨x - 1, ?_⟩
      show algebraMap ℤ_[p] _ (x - 1) = π ((e₀.δ i (S.loc w g) : (Algebra.adjoin A e.values)ˣ) : _) - 1
      have hz : π (algebraMap A _ a) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [← Ideal.mem_comap, hover]; exact ha)
      rw [h1, map_add, hz, zero_add, map_sub, map_one]
      rfl
  have hfinB : Module.Finite ℤ_[p] (Algebra.adjoin ℤ_[p] (e₀.map π).values) := by
    have : ArtinSoluble.CA.IsCNL ℤ_[p] := isCompleteNoetherianLocal_padicInt p
    exact Num.finite_values D dp hpB smB (Or.inl rfl) hmultB hwB
  have hB0 : ∀ v i, (e₀.map π).η v i = 0 := fun v i => by
    obtain ⟨a, ha, h⟩ := η v i
    have h1 : e₀.η v i = algebraMap A _ a := ι₀inj (by rw [he0]; exact h.symm)
    show π (e₀.η v i) = 0
    rw [h1, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hover]; exact ha
  have : HenselianLocalRing ℤ_[p] := padicInt_henselianLocalRing p
  have : IsLocalRing (Algebra.adjoin ℤ_[p] (e₀.map π).values) :=
    FermatProofs.S_HenselianLocalRing_isLocalRing_of_isDomain_of_moduleFinite.solution (R := ℤ_[p])
  have hc1 : ArtinSoluble.CA.IsCNL (Algebra.adjoin ℤ_[p] (e₀.map π).values) := by
    have : ArtinSoluble.CA.IsCNL ℤ_[p] := isCompleteNoetherianLocal_padicInt p
    exact isCompleteNoetherianLocal_of_finite (A := ℤ_[p])
  have : IsNoetherianRing (Algebra.adjoin ℤ_[p] (e₀.map π).values) := hc1.isNoetherianRing
  let ι₁ : Algebra.adjoin ℤ_[p] (e₀.map π).values →+* (Algebra.adjoin A e.values ⧸ z₀) :=
    (Algebra.adjoin ℤ_[p] (e₀.map π).values).val.toRingHom
  have ι₁inj : Function.Injective ι₁ := Subtype.val_injective
  have : Algebra.IsIntegral ℤ_[p] (Algebra.adjoin ℤ_[p] (e₀.map π).values) := Algebra.IsIntegral.of_finite _ _
  have : IsLocalHom ι₁ := by
    apply isLocalHom_of_integral (R := ℤ_[p]) ι₁
    have h1 : ι₁.comp (algebraMap ℤ_[p] (Algebra.adjoin ℤ_[p] (e₀.map π).values)) =
        algebraMap ℤ_[p] (Algebra.adjoin A e.values ⧸ z₀) := rfl
    have h2 : (IsLocalRing.maximalIdeal (Algebra.adjoin A e.values ⧸ z₀)).comap (algebraMap ℤ_[p] _) =
        IsLocalRing.maximalIdeal ℤ_[p] := by
      ext x; simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2]; exact IsLocalRing.maximalIdeal.isMaximal _
  have hp1 : ¬ IsUnit (p : Algebra.adjoin ℤ_[p] (e₀.map π).values) := fun h =>
    hpB (by have := h.map ι₁; rwa [map_natCast] at this)
  obtain ⟨e₁, same1, hk1, sm1, hd1, he1⟩ := exists_res ι₁ ι₁inj (e₀.map π)
    (fun x hx => ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩) (fun v i => ⟨0, by rw [map_zero, hB0]⟩) smB
  have T2 := rich_iff_and_poor_iff_comap D dp hp1 ι₁ same1 hk1 sm1 smB ⊥
  rw [Ideal.comap_bot_of_injective ι₁ ι₁inj] at T2
  have r1 : D.MultiplicityLowerBound e₁ ⊥ := T2.1.mp rB
  have hpne : (p : Algebra.adjoin ℤ_[p] (e₀.map π).values) ≠ 0 := by
    intro h
    have h1 : ι₁ (p : Algebra.adjoin ℤ_[p] (e₀.map π).values) = 0 := by rw [h, map_zero]
    rw [map_natCast] at h1
    apply h0
    have h2 : π (algebraMap A (Algebra.adjoin A e.values) (p : A)) = 0 := by rw [map_natCast, map_natCast]; exact h1
    rw [← hover, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]; exact h2
  obtain ⟨O, _, _, _, _, _, _, ψ, ψinj⟩ := exists_injective_discreteValuationRing_finite_padicInt (Algebra.adjoin ℤ_[p] (e₀.map π).values) hpne
  have : Algebra.IsIntegral ℤ_[p] O := Algebra.IsIntegral.of_finite _ _
  let ψr : Algebra.adjoin ℤ_[p] (e₀.map π).values →+* O := ψ
  have : IsLocalHom ψr := by
    apply isLocalHom_of_integral (R := ℤ_[p]) ψr
    have h1 : ψr.comp (algebraMap ℤ_[p] (Algebra.adjoin ℤ_[p] (e₀.map π).values)) = algebraMap ℤ_[p] O :=
      ψ.comp_algebraMap
    rw [h1]
    exact CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (IsLocalRing.maximalIdeal O)
  have sm2 : (e₁.map ψr).Small := small_map' sm1 ψr
  have T3 := rich_iff_and_poor_iff_comap D dp hp1 ψr (eR := e₁) (eT := e₁.map ψr) ⟨fun _ _ => rfl, rfl, rfl⟩ (fun _ _ => rfl)
    sm1 sm2 ⊥
  rw [Ideal.comap_bot_of_injective ψr ψinj] at T3
  have r2 : D.MultiplicityLowerBound (e₁.map ψr) ⊥ := T3.1.mpr r1
  have hη2 : (e₁.map ψr).η = 0 := by
    funext v i
    show ψr (e₁.η v i) = 0
    have h1 : e₁.η v i = 0 := ι₁inj (by rw [he1, hB0, map_zero])
    rw [h1, map_zero]
  have key1 : ∀ v : F.Prime, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i,
      ((e₁.δ i (S.loc v.place g) : (Algebra.adjoin ℤ_[p] (e₀.map π).values)ˣ) : Algebra.adjoin ℤ_[p] (e₀.map π).values) =
        algebraMap ℤ_[p] _ ↑(F.ε g ^ k v i) := by
    intro v hv g hg i
    have hv' : Wild (F.prime v.place) := by rw [show F.prime v.place = v from Quotient.out_eq v]; exact hv
    have hD : g ∈ Dec v := Subgroup.mem_subgroupOf.mpr (ArtinSoluble.Place.I_le_D _ hg)
    obtain ⟨a, ha, h⟩ := wt v hv g hg i
    have h0' : ((e₀.δ i (S.loc v.place g) : (Algebra.adjoin A e.values)ˣ) : Algebra.adjoin A e.values) =
        algebraMap A _ a + zp0 ↑(F.ε g ^ k v i) := ι₀inj (by
      rw [hd0, part_loc S hv', of.δ v hv g hD i]
      show P.δ v i g = φ a + algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i)
      rw [h]; ring)
    have hz : π (algebraMap A _ a) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [← Ideal.mem_comap, hover]; exact ha)
    apply ι₁inj
    rw [hd1, part_loc S hv']
    show π ((e₀.δ i (S.loc v.place g) : (Algebra.adjoin A e.values)ˣ) : Algebra.adjoin A e.values) = _
    rw [h0', map_add, hz, zero_add]
    rfl
  have hwt2 : (e₁.map ψr).HasWt k := ⟨gap, fun v hv g hg u hu i => by
    have hu' : u = Units.map (algebraMap ℤ_[p] O : ℤ_[p] →* O) (F.ε g) := Units.ext (by simpa using hu)
    have heq : (e₁.map ψr).δ i (S.loc v.place ↑g) = u ^ k v i := by
      apply Units.ext
      rw [hu', ← map_zpow, Units.coe_map]
      show ψr ↑(e₁.δ i (S.loc v.place ↑g)) = _
      rw [key1 v hv g hg i]
      exact ψ.commutes _
    rw [heq, div_self']
    exact IsOfFinOrder.one⟩
  have hRA : ∀ x ∈ valRing e, x ∈ Algebra.adjoin A e.values := by
    intro x hx
    refine (Subring.closure_le (t := (Algebra.adjoin A e.values).toSubring)).mpr (Set.union_subset ?_ ?_) hx
    · intro y hy; exact Algebra.subset_adjoin hy
    · rintro _ ⟨y, rfl⟩; exact hzp y
  let ρ0 : valRing e →+* Algebra.adjoin A e.values :=
    { toFun := fun x => ⟨x.1, hRA x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let T : Subring Λ := ((Algebra.adjoin ℤ_[p] (e₀.map π).values).toSubring.comap π).map ι₀
  have hvT : valRing e ≤ T := by
    refine (Subring.closure_le).mpr (Set.union_subset ?_ ?_)
    · intro x hx
      refine ⟨⟨x, Algebra.subset_adjoin hx⟩, ?_, rfl⟩
      show π ⟨x, Algebra.subset_adjoin hx⟩ ∈ Algebra.adjoin ℤ_[p] (e₀.map π).values
      apply Algebra.subset_adjoin
      rcases hx with (⟨v, j, hx⟩ | ⟨i, a, hx⟩) | ⟨v, hv, j, hx⟩
      · have h1 : (⟨x, Algebra.subset_adjoin (Or.inl (Or.inl ⟨v, j, hx⟩))⟩ : Algebra.adjoin A e.values) = e₀.s v j :=
          ι₀inj (by show x = ι₀ (e₀.s v j); rw [← hx, same0.s]; rfl)
        exact Or.inl (Or.inl ⟨v, j, by rw [h1]; rfl⟩)
      · have h1 : (⟨x, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, a, hx⟩))⟩ : Algebra.adjoin A e.values) =
            ((e₀.δ i (S.part {u : S.primes | Wild (u : F.Prime)} a) : (Algebra.adjoin A e.values)ˣ) : Algebra.adjoin A e.values) :=
          ι₀inj (by show x = ι₀ _; rw [hd0, part_part, hx])
        exact Or.inl (Or.inr ⟨i, a, by rw [h1]; rfl⟩)
      · have h1 : (⟨x, Algebra.subset_adjoin (Or.inr ⟨v, hv, j, hx⟩)⟩ : Algebra.adjoin A e.values) = (e₀.hecke v).coeff j :=
          ι₀inj (by show x = ι₀ ((e₀.hecke v).coeff j); rw [← hx, hk0 v hv, Polynomial.coeff_map])
        exact Or.inr ⟨v, hv, j, by rw [h1]; show (Polynomial.map π (e₀.hecke v)).coeff j = _; rw [Polynomial.coeff_map]⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨zp0 y, ?_, rfl⟩
      show π (zp0 y) ∈ Algebra.adjoin ℤ_[p] (e₀.map π).values
      exact Subalgebra.algebraMap_mem _ y
  have hmem : ∀ x : valRing e, π (ρ0 x) ∈ Algebra.adjoin ℤ_[p] (e₀.map π).values := by
    intro x
    obtain ⟨y, hy, hyx⟩ := hvT x.2
    have : y = ρ0 x := Subtype.ext hyx
    rw [← this]; exact hy
  let ρ : valRing e →+* Algebra.adjoin ℤ_[p] (e₀.map π).values := (π.comp ρ0).codRestrict _ hmem
  have hprov : IsClassicalPointOrigin φ 𝔷 e (e₁.map ψr) := by
    refine ⟨ψr.comp ρ, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have h1 : ρ ⟨algebraMap ℤ_[p] Λ x, mem_valRing e x⟩ = algebraMap ℤ_[p] _ x := Subtype.ext rfl
      show ψr (ρ _) = _
      rw [h1]; exact ψ.commutes x
    · intro a h
      have h1 : ρ0 ⟨φ a, h⟩ = algebraMap A (Algebra.adjoin A e.values) a := Subtype.ext rfl
      constructor
      · intro h2
        have h3 : ρ ⟨φ a, h⟩ = 0 := ψinj (by rw [map_zero]; exact h2)
        have h4 : π (ρ0 ⟨φ a, h⟩) = 0 := congrArg Subtype.val h3
        rw [h1, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hover] at h4; exact h4
      · intro h2
        have h4 : π (ρ0 ⟨φ a, h⟩) = 0 := by
          rw [h1, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hover]; exact h2
        have h3 : ρ ⟨φ a, h⟩ = 0 := Subtype.ext h4
        show ψr (ρ _) = 0
        rw [h3, map_zero]
    · intro v hv j h
      have h1 : ρ0 ⟨_, h⟩ = (e₀.hecke v).coeff j := ι₀inj (by
        show (e.hecke v).coeff j = ι₀ ((e₀.hecke v).coeff j)
        rw [hk0 v hv, Polynomial.coeff_map])
      have h2 : ρ ⟨_, h⟩ = (e₁.hecke v).coeff j := ι₁inj (by
        show π (ρ0 ⟨_, h⟩) = ι₁ ((e₁.hecke v).coeff j)
        rw [h1, ← Polynomial.coeff_map ι₁, ← hk1 v hv]
        exact (Polynomial.coeff_map π j).symm)
      show (Polynomial.map ψr (e₁.hecke v)).coeff j = ψr (ρ _)
      rw [Polynomial.coeff_map, h2]
    · intro i h hx
      have h1 : ρ0 ⟨_, hx⟩ = ((e₀.δ i (S.part {u : S.primes | Wild (u : F.Prime)} h) : (Algebra.adjoin A e.values)ˣ) : Algebra.adjoin A e.values) :=
        ι₀inj (by show _ = ι₀ _; rw [hd0, part_part]; rfl)
      have h2 : ρ ⟨_, hx⟩ = ((e₁.δ i h : (Algebra.adjoin ℤ_[p] (e₀.map π).values)ˣ) : Algebra.adjoin ℤ_[p] (e₀.map π).values) :=
        ι₁inj (by show π (ρ0 ⟨_, hx⟩) = ι₁ _; rw [h1, hd1]; rfl)
      show ψr _ = ψr (ρ _)
      rw [h2]
    ·
      intro m
      obtain ⟨M₁, hM₁⟩ := ChevalleyLemma.chevalley_comap_maximalIdeal_pow_le ι₁ ι₁inj m
      obtain ⟨M, hM⟩ := ChevalleyLemma.chevalley_comap_maximalIdeal_pow_le ι₀ ι₀inj M₁
      refine ⟨M, fun x hx => ?_⟩
      obtain ⟨z, hz, u, hu, hzu⟩ := (Ext.mem_near _ _).1 hx
      obtain ⟨y, hy, hyz⟩ : ∃ y ∈ z₀, ι₀ y = z := by
        clear hzu
        induction hz using AddSubgroup.closure_induction with
        | mem w hw =>
          obtain ⟨a, ha, y, hy, rfl⟩ := hw
          refine ⟨algebraMap A _ a * ⟨y, hRA y hy⟩, Ideal.mul_mem_right _ _ ?_, rfl⟩
          rw [← Ideal.mem_comap, hover]; exact ha
        | zero => exact ⟨0, zero_mem _, map_zero _⟩
        | add a b _ _ ha hb =>
          obtain ⟨c, hc, rfl⟩ := ha; obtain ⟨d, hd, rfl⟩ := hb
          exact ⟨c + d, add_mem hc hd, map_add _ _ _⟩
        | neg a _ ha =>
          obtain ⟨c, hc, rfl⟩ := ha
          exact ⟨-c, neg_mem hc, map_neg _ _⟩
      have h1 : ρ0 x - y ∈ IsLocalRing.maximalIdeal (Algebra.adjoin A e.values) ^ M₁ := by
        refine hM ?_
        rw [Ideal.mem_comap, map_sub, hyz]
        show (x : Λ) - z ∈ _
        rw [← hzu, add_sub_cancel_left]
        exact hu
      have h2 := ChevalleyLemma.map_mem_pow π h1
      rw [map_sub, show π y = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hy, sub_zero] at h2
      have h3 : ι₁ (ρ x) = π (ρ0 x) := rfl
      exact ChevalleyLemma.map_mem_pow ψr (hM₁ (by rw [Ideal.mem_comap, h3]; exact h2))
  obtain ⟨p1, p2⟩ := hpt O (e₁.map ψr) hprov sm2 hη2 hwt2 r2
  have back : ∀ 𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos D.K), (𝒜 = ⊥ ∨ 𝒜 = ⊤) → D.MultiplicitySumUpperBound 𝒜 (e₁.map ψr) ⊥ → D.MultiplicitySumUpperBound 𝒜 e ⊥ := by
    intro 𝒜 h𝒜 h
    have h1 : D.MultiplicitySumUpperBound 𝒜 e₁ ⊥ := (T3.2 𝒜 h𝒜).mp h
    have h2 : D.MultiplicitySumUpperBound 𝒜 (e₀.map π) ⊥ := (T2.2 𝒜 h𝒜).mpr h1
    have h3 : D.MultiplicitySumUpperBound 𝒜 e₀ z₀ := (T1.2 𝒜 h𝒜).mp h2
    have h4 : D.MultiplicitySumUpperBound 𝒜 e₀ ⊥ := Num.MultiplicitySumUpperBound.anti D dp hp0 sm0 h𝒜 h3 bot_le
    exact (T0.2 𝒜 h𝒜).mpr h4
  exact ⟨back ⊤ (Or.inr rfl) p1, back ⊥ (Or.inl rfl) p2⟩

end ArtinAllFieldsProofs.ClassicalPointWeights
