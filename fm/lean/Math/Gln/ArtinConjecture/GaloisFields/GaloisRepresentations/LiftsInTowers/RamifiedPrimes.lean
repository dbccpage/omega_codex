import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.TrivializingField
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem nat_under {A : Fld} {Q : Ideal Zb} {m : ℕ} : (m : 𝓞 A) ∈ Q.under (𝓞 A) ↔ (m : Zb) ∈ Q := by
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem inertia_fixes_cmField_and_sqrt (d9 : I9 d8) {P : Ideal Zb} (hP : P.IsMaximal) {g : AbsGaloisRat} (hg : g ∈ Ine P ⊓ Gal d9.F) :
    g ∈ Gal (d2.k ⊔ d9.F) ∧ g ∈ Gal d2.k ∧ g (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) := by
  have hfix : ∀ x ∈ Kf d7 d9.F ⊔ d6.Mt, g x = x := d9.large.1 P hP g hg
  have g2 : g ∈ Gal (d2.k ⊔ d9.F) := mem_gal.2 fun x hx => hfix x (kF_le_Kf d9 hx)
  have g3 : g ∈ Gal d2.k := gal_anti le_sup_left g2
  refine ⟨g2, g3, mem_gal.1 g3 _ ?_⟩
  have hEk : d2.E ≤ d2.k := le_sup_left.trans le_sup_left
  exact hEk (IntermediateField.mem_adjoin_simple_self ℚ _)

theorem r1_iff {d9 : I9 d8} {E : LocalLiftingRing.Cf p} {r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)} (hL : Lifts d9 E r₀ r₁) {g : AbsGaloisRat}
    (hg : g ∈ Gal (d2.k ⊔ d9.F)) : r₁ g = 1 ↔ d4.r g = 1 := by
  obtain ⟨h, X, hX⟩ := hL.i1
  rw [← castRank_eq_one_iff h d4.r g]
  have e := hX g hg
  constructor
  · intro h1
    have e1 : LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁ g = 1 := by simp only [LocalLiftingRing.push, h1, map_one]
    rw [e1] at e
    have e2 := e.symm
    rw [mul_inv_eq_one, mul_eq_left] at e2
    exact e2
  · intro h1
    rw [h1, mul_one, mul_inv_cancel] at e
    refine Units.ext (Matrix.ext fun i j => toPadicClosure_injective ?_)
    have := congrArg (fun Y : GL (Fin p) (Ql p) => Y.val i j) e
    simp only [LocalLiftingRing.push, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
    rw [this, Units.val_one]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem r1_fin (hPi : PiLoc) {d9 : I9 d8} {E : LocalLiftingRing.Cf p} {r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)} (hL : Lifts d9 E r₀ r₁)
    {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∉ P) :
    (r₁ '' ((Ine P : Set AbsGaloisRat) ∩ (Gal d9.F : Set AbsGaloisRat))).Finite := by
  obtain ⟨h, X, hX⟩ := hL.i1
  obtain ⟨Z, hZ⟩ := (hPi p d1 d2 d3 d4).2.2.2.2.1
  have hfin : (castRepDimension h d4.r '' ((Ine P ⊓ Gal d2.k : Subgroup AbsGaloisRat) : Set AbsGaloisRat)).Finite :=
    (finite_image_castRank_iff h d4.r _).2 (hZ P hP hpP).1
  let ι : GL (Fin p) (LocalLiftingRing.OE E) → GL (Fin p) (Ql p) := Matrix.GeneralLinearGroup.map (ArtinGalois.Lift.toPadicAlgClosure E)
  have hι : Function.Injective ι := fun a b hab => by
    refine Units.ext (Matrix.ext fun i j => toPadicClosure_injective ?_)
    have := congrArg (fun Y : GL (Fin p) (Ql p) => Y.val i j) hab
    simpa [ι] using this
  have hsub : r₁ '' ((Ine P : Set AbsGaloisRat) ∩ (Gal d9.F : Set AbsGaloisRat)) ⊆
      ι ⁻¹' ((fun v => X * v * X⁻¹) '' (castRepDimension h d4.r '' ((Ine P ⊓ Gal d2.k : Subgroup AbsGaloisRat) : Set AbsGaloisRat))) := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g2, g3, -⟩ := inertia_fixes_cmField_and_sqrt d9 hP ⟨hg.1, hg.2⟩
    exact ⟨castRepDimension h d4.r g, ⟨g, ⟨hg.1, g3⟩, rfl⟩, (hX g g2).symm⟩
  exact ((hfin.image _).preimage hι.injOn).subset hsub

theorem r1_ram (hPi : PiLoc) (hBel : UnramifiedSatakeCompatibility) (d9 : I9 d8) {E : LocalLiftingRing.Cf p} {r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)}
    (hL : Lifts d9 E r₀ r₁) :
    ∃ Lr : Finset ℕ, (∀ l ∈ Lr, l.Prime ∧ l ≠ p ∧ l ∉ d5.T ∧ ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∀ l ∈ Lr, (l : Zb) ∉ P) →
        ∀ g ∈ Ine P ⊓ Gal d9.F, r₁ g = 1 := by
  obtain ⟨Z, hZ⟩ := (hPi p d1 d2 d3 d4).2.2.2.2.1
  let lOf : Ideal Zb → ℕ := fun P => if h : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∈ P then Classical.choose h else 0
  have hlOf : ∀ P : Ideal Zb, P.IsMaximal → (lOf P).Prime ∧ ((lOf P : ℕ) : Zb) ∈ P := fun P hP => by
    have h : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∈ P := CharactersWithLocalConditions.exists_prime_under P
    have e : lOf P = Classical.choose h := dif_pos h
    rw [e]; exact Classical.choose_spec h
  let wit : Ideal Zb → Prop := fun P₀ => ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ LieOverSamePlace d2.k P P₀
  let f0 : Ideal Zb → Finset ℕ := fun P₀ => if h : wit P₀ then {lOf (Classical.choose h)} else ∅
  refine ⟨(Z.biUnion f0).filter (· ∉ d5.T), fun l hl => ?_, fun P hP hpP hLr g hg => ?_⟩
  · obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    obtain ⟨P₀, -, hl3⟩ := Finset.mem_biUnion.1 hl1
    by_cases h : wit P₀
    · have e : f0 P₀ = {lOf (Classical.choose h)} := dif_pos h
      rw [e, Finset.mem_singleton] at hl3
      obtain ⟨hm, hpm, -⟩ := Classical.choose_spec h
      obtain ⟨hpr, hin⟩ := hlOf _ hm
      refine ⟨hl3 ▸ hpr, fun hlp => hpm ?_, hl2, Classical.choose h, hm,
        (congrArg (fun x : ℕ => (x : Zb) ∈ Classical.choose h) hl3).mpr hin⟩
      have e2 : p = lOf (Classical.choose h) := hlp.symm.trans hl3
      have e3 : (p : Zb) = ((lOf (Classical.choose h) : ℕ) : Zb) := congrArg Nat.cast e2
      exact (congrArg (fun x : Zb => x ∈ Classical.choose h) e3).mpr hin
    · have e : f0 P₀ = ∅ := dif_neg h
      rw [e] at hl3; simp at hl3
  · obtain ⟨g2, g3, -⟩ := inertia_fixes_cmField_and_sqrt d9 hP hg
    rw [r1_iff hL g2]
    have := d4.cm
    have hbel := d4.linked.bel
    by_cases hT : ∃ l ∈ d5.T, (l : Zb) ∈ P
    · obtain ⟨l, hlT, hlP⟩ := hT
      let v : RamanujanSelberg.Pl d2.k := ⟨P.under (𝓞 d2.k), Ideal.IsPrime.under _ _, fun h0 => by
        have : ((l : ℕ) : 𝓞 d2.k) ∈ P.under (𝓞 d2.k) := nat_under.2 hlP
        rw [h0, Ideal.mem_bot] at this
        exact (d5.prime l (Finset.mem_union_left _ hlT)).ne_zero (by exact_mod_cast this)⟩
      have hu := d5.unrπ l hlT v (nat_under.2 hlP)
      obtain ⟨-, ψ, hψ, hψ0, a, ha⟩ := hu
      have := (hBel p d2.k d3.ι d4.f d4.r P v a hbel hP rfl ⟨ψ, hψ, hψ0, ha⟩).1 hpP
      exact this.1 g ⟨hg.1, g3⟩
    · push Not at hT
      by_cases hw : ∀ P₀ ∈ Z, ¬ LieOverSamePlace d2.k P P₀
      · exact (hZ P hP hpP).2 hw g ⟨hg.1, g3⟩
      · push Not at hw
        obtain ⟨P₀, hP₀, hs⟩ := hw
        have h : wit P₀ := ⟨P, hP, hpP, hs⟩
        obtain ⟨hm, -, hs'⟩ := Classical.choose_spec h
        obtain ⟨hpr, hin⟩ := hlOf _ hm
        have hinP : ((lOf (Classical.choose h) : ℕ) : Zb) ∈ P := by
          rw [← nat_under (A := d2.k)] at hin ⊢
          unfold LieOverSamePlace at hs hs'
          rw [hs, ← hs']; exact hin
        exfalso
        refine hLr _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨P₀, hP₀, ?_⟩, fun hT' => hT _ hT' hinP⟩) hinP
        have e : f0 P₀ = {lOf (Classical.choose h)} := dif_pos h
        rw [e]; exact Finset.mem_singleton_self _

end ArtinGaloisProofs.B3pre2
