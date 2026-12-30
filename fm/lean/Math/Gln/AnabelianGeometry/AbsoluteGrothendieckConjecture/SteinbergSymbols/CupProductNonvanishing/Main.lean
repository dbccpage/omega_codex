import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProductNonvanishing.HilbertNinety
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProductNonvanishing.KummerDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProductNonvanishing.Orthogonality
namespace AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "𝒢" => PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

theorem intermediateField_norm_eq_norm_coe (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : E) :
    ‖x‖ = ‖(x : PadicAlgCl p)‖ := rfl

theorem nz_isom (σ : 𝒢) (y : PadicAlgCl p) : ‖σ y‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv σ y).symm

section kum
variable {E : IntermediateField ℚ_[p] (PadicAlgCl p)} {m : ℕ} {ζ : E}
  {A : UnitsModPowers E m →+ (E.fixingSubgroup → ZMod m)}

theorem nz_A_one (hA : IsKummerCharacterMod p E m ζ A) (x : UnitsModPowers E m) : A x 1 = 0 := by
  have h := hA.hom x 1 1
  rw [mul_one] at h
  exact (add_eq_left.1 h.symm)

theorem nz_A_inv (hA : IsKummerCharacterMod p E m ζ A) (x : UnitsModPowers E m) (σ : E.fixingSubgroup) : A x σ⁻¹ = - A x σ := by
  have h := hA.hom x σ⁻¹ σ
  rw [inv_mul_cancel, nz_A_one hA] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem nz_A_pow (hA : IsKummerCharacterMod p E m ζ A) (x : UnitsModPowers E m) (σ : E.fixingSubgroup) (n : ℕ) :
    A x (σ ^ n) = n * A x σ := by
  induction n with
  | zero => simp [nz_A_one hA]
  | succ n ih => rw [pow_succ, hA.hom, ih]; push_cast; ring

theorem nz_A_conj (hA : IsKummerCharacterMod p E m ζ A) (x : UnitsModPowers E m) (s h : E.fixingSubgroup) :
    A x (s⁻¹ * h * s) = A x h := by
  rw [hA.hom, hA.hom, nz_A_inv hA]; ring

end kum

variable (p) in
theorem nz_of (hK : KummerCharacters p) : CupProductNonzero p := by
  intro E _ ρ e ζ hF
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨A, hA⟩ := hK E p ζ hp.pos hF.prim
  obtain ⟨om, hom, hom0, -⟩ := hF.top
  have hpe : 1 ≤ p * e := Nat.mul_pos hp.pos hF.e_pos
  obtain ⟨x, hx, rfl⟩ := (SteinbergSymbolBasics.mem_U hF.pos hF.lt hpe).1 hom
  have hxl : ‖x‖ < 1 := hx.trans_lt (pow_lt_one₀ hF.pos.le hF.lt (by omega))
  have hu0 := SteinbergSymbolBasics.one_sub_ne hxl
  let u : Eˣ := Units.mk0 (1 - x) hu0
  have hom_u : cl p (1 - x) = cls p u := SteinbergSymbolBasics.cl_of_ne hu0
  have hnp : ∀ b : E, b ^ p ≠ 1 - x := fun b hb => hom0 ((SteinbergSymbolBasics.cl_eq_zero_iff hu0).2 ⟨b, hb⟩)
  have hζΩ : IsPrimitiveRoot (ζ : PadicAlgCl p) p :=
    hF.prim.map_of_injective (algebraMap E (PadicAlgCl p)).injective
  have hζn : ‖(ζ : PadicAlgCl p) - 1‖ = ρ ^ e := hF.zeta
  have hζ0 : (ζ : PadicAlgCl p) ≠ 0 := hζΩ.ne_zero hp.ne_zero
  have hζfix : ∀ σ ∈ E.fixingSubgroup, σ (ζ : PadicAlgCl p) = ζ := fun σ hσ =>
    (IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ _ ζ.2
  obtain ⟨α, hα, hα1⟩ := nz_root_near hp.pos hζΩ (pow_pos hF.pos e) (x : PadicAlgCl p)
    (by rw [← pow_mul, mul_comm]; exact hx)
  have hαu : α ^ p = ((u : E) : PadicAlgCl p) := by rw [hα]; simp [u]
  have hαu' : α ^ p = ((1 - x : E) : PadicAlgCl p) := hαu
  obtain ⟨s0, hs0⟩ : ∃ s0 : E.fixingSubgroup, A (cls p u) s0 ≠ 0 := by
    by_contra hc
    push Not at hc
    have hmem : α ∈ IntermediateField.fixedField E.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have h1 := hA.act u α hαu ⟨σ, hσ⟩
      rw [hc, ZMod.val_zero, pow_zero, one_mul] at h1
      exact h1
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    exact hnp ⟨α, hmem⟩ (Subtype.ext (by simp [hα]))
  let s : E.fixingSubgroup := s0 ^ (A (cls p u) s0)⁻¹.val
  have has : A (cls p u) s = 1 := by
    rw [nz_A_pow hA, ZMod.natCast_zmod_val, inv_mul_cancel₀ hs0]
  have hsE : ∀ y ∈ E, s.1 y = y := (IntermediateField.mem_fixingSubgroup_iff E s.1).1 s.2
  obtain ⟨π, hπ⟩ := hF.unif
  have hπ0 : π ≠ 0 := by rintro rfl; rw [norm_zero] at hπ; exact hF.pos.ne hπ
  let πu : Eˣ := Units.mk0 π hπ0
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((π : E) : PadicAlgCl p) hp.pos
  have hβu : β ^ p = ((πu : E) : PadicAlgCl p) := hβ
  refine ⟨cls p u, cls p πu, fun cupProductCompat => ?_⟩
  obtain ⟨T, hTlc, hT⟩ := (hA.cup _ _).1 cupProductCompat
  let H : Subgroup 𝒢 := (nz_K E α).fixingSubgroup
  have hHE : ∀ g ∈ H, g ∈ E.fixingSubgroup := fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff E g).2 ((nz_mem_fix E α g).1 hg).1
  let ι : H → E.fixingSubgroup := fun h => ⟨h.1, hHE _ h.2⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have haH : ∀ h : H, A (cls p u) (ι h) = 0 := fun h =>
    (hA.uniq u α (ι h) 0 hαu (by rw [ZMod.val_zero, pow_zero, one_mul]; exact ((nz_mem_fix E α _).1 h.2).2)).symm
  have hmemH : ∀ g : E.fixingSubgroup, A (cls p u) g = 0 → g.1 ∈ H := fun g hg =>
    (nz_mem_fix E α g.1).2 ⟨(IntermediateField.mem_fixingSubgroup_iff E g.1).1 g.2,
      by rw [hA.act u α hαu g, hg, ZMod.val_zero, pow_zero, one_mul]⟩
  let f : H → PadicAlgCl p := fun h => (ζ : PadicAlgCl p) ^ (T (ι h)).val
  have hflc : IsLocallyConstant f :=
    (hTlc.comp_continuous hι).comp (fun k : ZMod p => (ζ : PadicAlgCl p) ^ k.val)
  have hf0 : ∀ σ, f σ ≠ 0 := fun σ => pow_ne_zero _ hζ0
  have hfc : ∀ σ τ, f (σ * τ) = f σ * σ.1 (f τ) := by
    intro σ τ
    show (ζ : PadicAlgCl p) ^ (T (ι σ * ι τ)).val = (ζ : PadicAlgCl p) ^ (T (ι σ)).val *
      σ.1 ((ζ : PadicAlgCl p) ^ (T (ι τ)).val)
    rw [hT, haH σ, zero_mul, add_zero, nz_pow_val hζΩ.pow_eq_one, map_pow, hζfix σ.1 (hHE _ σ.2)]
  have : FiniteDimensional ℚ_[p] (nz_K E α) := nz_findim E α
  obtain ⟨δ, hδ0, hδ⟩ := hilbertNinetyOpenSubgroups_holds p H (nz_K E α).fixingSubgroup_isOpen f hflc hf0 hfc
  let η : PadicAlgCl p := s.1 δ * β / δ
  have hηfix : ∀ g ∈ H, g η = η := by
    intro g hg
    let h' : E.fixingSubgroup := ⟨g, hHE g hg⟩
    let g' : E.fixingSubgroup := s⁻¹ * h' * s
    have ha' : A (cls p u) h' = 0 := haH ⟨g, hg⟩
    have hcg : A (cls p πu) g' = A (cls p πu) h' := nz_A_conj hA _ s h'
    have hg'H : g'.1 ∈ H := hmemH g' ((nz_A_conj hA _ s h').trans ha')
    have hrel : h' * s = s * g' := by simp only [g']; group
    have hTg : T g' + A (cls p πu) h' = T h' := by
      have h1 := hT h' s
      rw [hrel, hT s g', has, one_mul, hcg, ha', zero_mul, add_zero] at h1
      linear_combination h1
    have e1 : g (s.1 δ) = (ζ : PadicAlgCl p) ^ (T g').val * s.1 δ := by
      have h1 : g (s.1 δ) = s.1 (g'.1 δ) := by
        have := congrArg (fun k : E.fixingSubgroup => k.1 δ) hrel
        exact this
      rw [h1, hδ ⟨g'.1, hg'H⟩, map_mul]
      show s.1 ((ζ : PadicAlgCl p) ^ (T g').val) * s.1 δ = _
      rw [map_pow, hζfix s.1 s.2]
    have e2 : g β = (ζ : PadicAlgCl p) ^ (A (cls p πu) h').val * β := hA.act πu β hβu h'
    have e3 : g δ = (ζ : PadicAlgCl p) ^ (T h').val * δ := hδ ⟨g, hg⟩
    have hz1 : (ζ : PadicAlgCl p) ^ (T g').val ≠ 0 := pow_ne_zero _ hζ0
    have hz2 : (ζ : PadicAlgCl p) ^ (A (cls p πu) h').val ≠ 0 := pow_ne_zero _ hζ0
    show g (s.1 δ * β / δ) = s.1 δ * β / δ
    rw [map_div₀, map_mul, e1, e2, e3, ← hTg, nz_pow_val hζΩ.pow_eq_one]
    field_simp
  have hηK : η ∈ IntermediateField.adjoin E {α} := nz_fixed E α η hηfix
  have hβn : ‖β‖ ^ p = ρ := by rw [← norm_pow, hβ]; exact hπ
  have hηn : ‖η‖ ^ p = ρ := by
    show ‖s.1 δ * β / δ‖ ^ p = ρ
    rw [norm_div, norm_mul, nz_isom, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hδ0), hβn]
  have hζ1 : (ζ : PadicAlgCl p) - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hζn; exact (pow_pos hF.pos e).ne' hζn.symm
  let t : PadicAlgCl p := (α - 1) / ((ζ : PadicAlgCl p) - 1)
  have htK : t ∈ IntermediateField.adjoin E {α} :=
    div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self E α) (one_mem _))
      (sub_mem (IntermediateField.algebraMap_mem _ ζ) (one_mem _))
  have htn : ‖t‖ ≤ 1 := by
    show ‖(α - 1) / ((ζ : PadicAlgCl p) - 1)‖ ≤ 1
    rw [norm_div, hζn, div_le_one (pow_pos hF.pos e)]; exact hα1
  have hlt := nz_orth E hF.pos hF.lt (fun y hy => hF.disc y hy) _ (nz_finrank E α (1 - x) hαu' hnp)
    η hηK hηn t htK htn s.1 hsE (nz_isom s.1)
  have hsα : s.1 α = ζ * α := by rw [hA.act u α hαu s, has, ZMod.val_one, pow_one]
  have hst : s.1 t - t = α := by
    show s.1 ((α - 1) / ((ζ : PadicAlgCl p) - 1)) - (α - 1) / ((ζ : PadicAlgCl p) - 1) = α
    rw [map_div₀, map_sub, map_sub, map_one, hsα, hζfix s.1 s.2]
    field_simp
    ring
  have hαn : ‖α‖ = 1 := by
    have h1 : ‖1 - α‖ < 1 := by
      rw [norm_sub_rev]; exact hα1.trans_lt (pow_lt_one₀ hF.pos.le hF.lt (by have := hF.e_pos; omega))
    have := SteinbergSymbolBasics.norm_one_sub h1
    rwa [sub_sub_cancel] at this
  rw [hst, hαn] at hlt
  exact lt_irrefl _ hlt

end
end AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
