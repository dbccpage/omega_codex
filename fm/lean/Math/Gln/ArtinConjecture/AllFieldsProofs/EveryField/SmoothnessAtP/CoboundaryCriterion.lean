import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.PrincipalUnitRoots
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem exists_Q (A : D.Cls) (S₀ : D.K.Lev) :
    ∃ Q : Finset D.K.Prime, (∀ v ∈ Q, v.place ∈ A.set) ∧
      ∀ a ∈ S₀.homs (ZMod p), (∀ v ∈ Q, a (frob v) = 0) → ∀ g : D.K.G, D.K.ε g = 1 → a g = 0 := by
  classical
  let _ := Fintype.ofFinite (S₀.homs (ZMod p))
  have ex (a : S₀.homs (ZMod p)) : ∃ v : D.K.Prime, v.place ∈ A.set ∧ ((∃ g, D.K.ε g = 1 ∧ a.1 g ≠ 0) → a.1 (frob v) ≠ 0) := by
    by_cases h : ∃ g, D.K.ε g = 1 ∧ a.1 g ≠ 0
    · obtain ⟨g, e, n⟩ := h
      obtain ⟨v, m, -, hv⟩ := StableLevel.exists_frob A S₀ e
      exact ⟨v, m, fun _ => by rw [hv a]; exact n⟩
    · obtain ⟨v, m, -⟩ := StableLevel.exists_frob A S₀ (g := 1) (map_one _)
      exact ⟨v, m, fun h' => (h h').elim⟩
  choose v hv1 hv2 using ex
  refine ⟨Finset.univ.image v, fun w hw => ?_, fun a ha hQ g e => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw; exact hv1 a
  · by_contra n
    exact hv2 ⟨a, ha⟩ ⟨g, e, n⟩ (hQ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem vanish (S₀ : D.K.Lev) (Q : Finset D.K.Prime)
    (hQ : ∀ a ∈ S₀.homs (ZMod p), (∀ v ∈ Q, a (frob v) = 0) → ∀ g : D.K.G, D.K.ε g = 1 → a g = 0)
    {B κ : Type} [CommRing B] [IsCNL B] [IsDomain B] [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ]
    (hp : (p : B) ∈ maximalIdeal B) (f : ℤ_[p] →+* B) (hχ : IsCont B fun g : D.K.G => f (D.K.ε g))
    (y : D.K.G → κ) (mul : ∀ g h, y (g * h) = y g + f (D.K.ε g) • y h) (cont : IsCont B y)
    (ram : ∀ w, w ∉ pPlaces p → ∀ g : D.K.G, (g : 𝔾 p) ∈ w.I → y g = 0)
    (fr : ∀ v ∈ Q, y (frob v) = 0) (fre : ∀ v ∈ Q, D.K.ε (frob v) = 1) :
    ∃ x : κ, ∀ g, y g = f (D.K.ε g) • x - x := by
  have hp2 : p ≠ 2 := D.K.odd
  have ha : 1 ≤ D.a := D.a_pos
  have inK (g : D.K.G) : (p : ℤ_[p]) ^ D.a ∣ (D.K.ε g : ℤ_[p]) - 1 := D.K_mu g g.2
  have surj (u : ℤ_[p]ˣ) (hu : (p : ℤ_[p]) ^ D.a ∣ (u : ℤ_[p]) - 1) : ∃ g : D.K.G, D.K.ε g = u := by
    obtain ⟨g, hg, e⟩ := D.eps_onto u
    exact ⟨⟨g, D.mem_K g hg (e ▸ hu)⟩, e⟩
  have pa : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ D.a := dvd_pow_self _ (by omega)
  have unit : IsUnit (1 + (p : ℤ_[p]) ^ D.a) := by
    have lt := (PadicInt.norm_lt_one_iff_dvd _).2 pa
    rw [PadicInt.isUnit_iff, PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact lt.ne'), norm_one]
    exact max_eq_left lt.le
  obtain ⟨σ, hσ⟩ := surj unit.unit (by simp)
  have hσ' : (D.K.ε σ : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ D.a := by rw [hσ, IsUnit.unit_spec]
  set χ : D.K.G → B := fun g => f (D.K.ε g) with hχdef
  have χmul (g h : D.K.G) : χ (g * h) = χ g * χ h := by simp [χ, map_mul]
  have hpJ : (p : B) ∈ Ring.jacobson B := by rw [ringJacobson_eq_maximalIdeal]; exact hp
  have χm (g : D.K.G) : χ g - 1 ∈ Ring.jacobson B := by
    obtain ⟨r, hr⟩ := (dvd_pow_self (p : ℤ_[p]) (by omega : D.a ≠ 0)).trans (inK g)
    have e := congrArg f hr
    rw [map_sub, map_one, map_mul, map_natCast] at e
    show f (D.K.ε g) - 1 ∈ _
    rw [e]; exact Ideal.mul_mem_right _ _ hpJ
  have χ1 (g : D.K.G) (e : D.K.ε g = 1) : χ g = 1 := by simp [χ, e]
  have cne : algebraMap B κ (χ σ) - 1 ≠ 0 := by
    show algebraMap B κ (f (D.K.ε σ)) - 1 ≠ 0
    rw [hσ', map_add, map_one, map_pow, map_natCast, map_add, map_one, map_pow, map_natCast, add_sub_cancel_left]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  set x0 : κ := y σ / (algebraMap B κ (χ σ) - 1) with hx0
  set y' : D.K.G → κ := fun g => y g - (χ g - 1) • x0 with hy'
  have mul' (g h : D.K.G) : y' (g * h) = y' g + χ g • y' h := by
    simp only [hy', mul g h, χmul, smul_sub, sub_smul, one_smul, mul_smul]
    show y g + χ g • y h - (χ g • χ h • x0 - x0) = y g - (χ g • x0 - x0) + (χ g • y h - (χ g • χ h • x0 - χ g • x0))
    abel
  have yσ : y' σ = 0 := by
    simp only [hy']
    rw [Algebra.smul_def, map_sub, map_one, hx0, mul_div_cancel₀ _ cne, sub_self]
  have cont' : IsCont B y' := by
    have a : IsCont B fun g => (χ g - 1) • x0 := by
      have := (hχ.add (IsCont.const (-1 : B))).map (LinearMap.toSpanSingleton B κ x0)
      simpa [sub_eq_add_neg] using this
    have e : y' = fun t => y t + (-1 : ℤ) • ((χ t - 1) • x0) := funext fun t => by simp [hy', sub_eq_add_neg]
    rw [e]; exact cont.add (a.const_smul (-1 : ℤ))
  have ram' (w : Place p) (hw : w ∉ pPlaces p) (g : D.K.G) (hg : (g : 𝔾 p) ∈ w.I) : y' g = 0 := by
    have e : D.K.ε g = 1 := Place.eps_eq_one_of_mem_I hw hg
    simp only [hy', ram w hw g hg, χ1 g e, sub_self, zero_smul]
  have fr' (v : D.K.Prime) (hv : v ∈ Q) : y' (frob v) = 0 := by
    simp only [hy', fr v hv, χ1 _ (fre v hv), sub_self, zero_smul]
  obtain ⟨W, fgW, memW, contW⟩ := cont'
  have step (j : ℕ) : ∀ g, y' g ∈ Ring.jacobson B ^ j • W := by
    induction j with
    | zero => intro g; rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact memW g
    | succ j ih =>
      set M := Ring.jacobson B ^ j • W with hM
      set N' := (Ring.jacobson B ^ (j + 1) • W).comap M.subtype with hN'
      have key (b : B) (hb : b ∈ Ring.jacobson B) (z : κ) (hz : z ∈ M) : b • z ∈ Ring.jacobson B ^ (j + 1) • W := by
        rw [pow_succ', Submodule.mul_smul]; exact Submodule.smul_mem_smul hb hz
      let h : D.K.G → M ⧸ N' := fun g => Submodule.Quotient.mk ⟨y' g, ih g⟩
      have hz (g : D.K.G) (e : y' g = 0) : h g = 0 := by
        simp only [h]; rw [show (⟨y' g, ih g⟩ : M) = 0 from Subtype.ext e, Submodule.Quotient.mk_zero]
      have hmem (g : D.K.G) : h g = 0 ↔ y' g ∈ Ring.jacobson B ^ (j + 1) • W := by
        simp only [h]; rw [Submodule.Quotient.mk_eq_zero, hN', Submodule.mem_comap]; rfl
      have hmul (g g' : D.K.G) : h (g * g') = h g + h g' := by
        simp only [h, ← Submodule.Quotient.mk_add]
        rw [Submodule.Quotient.eq, hN', Submodule.mem_comap]
        show y' (g * g') - (y' g + y' g') ∈ _
        rw [mul' g g', show y' g + χ g • y' g' - (y' g + y' g') = (χ g - 1) • y' g' by rw [sub_smul, one_smul]; abel]
        exact key _ (χm g) _ (ih g')
      have hV (v : M ⧸ N') : p • v = 0 := by
        induction v using Submodule.Quotient.induction_on with
        | H z =>
          rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hN', Submodule.mem_comap]
          show p • (z : κ) ∈ _
          rw [← Nat.cast_smul_eq_nsmul B]
          exact key _ hpJ _ z.2
      letI : Module (ZMod p) (M ⧸ N') := AddCommGroup.zmodModule hV
      let bas := Module.Basis.ofVectorSpace (ZMod p) (M ⧸ N')
      have hN (g : D.K.G) (e : D.K.ε g = 1) : h g = 0 := by
        rw [← bas.forall_coord_eq_zero_iff]
        intro i
        show (bas.coord i).toAddMonoidHom (h g) = 0
        set φ : (M ⧸ N') →+ ZMod p := (bas.coord i).toAddMonoidHom
        have mem : (fun g => φ (h g)) ∈ S₀.homs (ZMod p) := by
          refine S₀.mem_homs_zmod.2 ⟨fun g g' => by simp only [hmul, map_add], continuous_iff_continuousAt.2 fun t => ?_,
            fun w hw g hg => ?_⟩
          · refine (continuousAt_const (y := φ (h t))).congr ((contW (j + 1) t).mono fun t' ht' => ?_)
            show φ (h t) = φ (h t')
            congr 1
            simp only [h]
            rw [Submodule.Quotient.eq, hN', Submodule.mem_comap]
            show y' t - y' t' ∈ _
            rw [← neg_sub]; exact Submodule.neg_mem _ ht'
          · rw [hz g (ram' w (fun hp' => hw (S₀.isLevel.pPlaces_subset hp')) g hg), map_zero]
        exact hQ _ mem (fun v hv => by simp only [hz _ (fr' v hv), map_zero]) g e
      have hall := hom_eq_zero hp2 D.K.ε ha inK surj hV h hmul hN hσ' (hz σ yσ)
      exact fun g => (hmem g).1 (hall g)
  refine ⟨x0, fun g => ?_⟩
  have h0 : y' g = 0 := IsCont.krull fgW fun n => step n g
  have : y g = (χ g - 1) • x0 := sub_eq_zero.1 h0
  rw [this, sub_smul, one_smul]

end ArtinAllFieldsProofs.LiftingAtP
