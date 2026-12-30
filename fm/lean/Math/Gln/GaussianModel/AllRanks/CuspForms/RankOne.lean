import Gln.GaussianModel.AllRanks.Statement
import Gln.GaussianModel.AllRanks.CuspForms.CentralCharacter
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Existence
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open FormsOfAllRanks
open scoped Classical

theorem isForm_of_eigenform {n} {E : Type} [Field E] [NumberField E] (f : Statement.Eigenform n E) : IsForm f.S f.α f.φ := ⟨(isCuspForm_iff.1 f.cusp).2, f.satake⟩

theorem eigenformsExist : Statement.EigenformsExist := fun E _ _ n => by
  obtain ⟨I, m⟩ := Ideal.exists_maximal (𝓞 E)
  obtain ⟨φ, α, c, s⟩ := formsExist n E ⟨I, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField E)⟩
  obtain ⟨ψ, c, -, -, h⟩ := exists_central c s
  obtain ⟨S, e⟩ := (eventually_cofinite.1 h).exists_finset
  choose! β h using fun p o => not_not.1 ((e p).not.1 o)
  exact ⟨ψ, S, β, c, h⟩

theorem rankOne : Statement.RankOne := fun E _ _ f => by
  have c := isForm_of_eigenform f
  obtain ⟨ω, e⟩ := exists_character f.S f.α
  obtain ⟨g, ne⟩ := Function.ne_iff.1 f.cusp.ne_zero
  have value {z x} (h : f.φ (Spectrum.centre z * g) = x * f.φ g) : (ω z : ℂ) = x := mul_right_cancel₀ ne ((e _ c z g).symm.trans h)
  obtain ⟨χ, same⟩ : ∃ χ : Class E →ₜ* Circle, ∀ p u, χ (IdeleClassGroup.ofAdicCompletion _ _ p u) = ω (atFin p u) :=
    ⟨⟨QuotientGroup.lift _ ω.toMonoidHom (by rintro _ ⟨a, rfl⟩; exact Circle.ext (value (by rw [Spectrum.centre_diag, c.left]; simp))),
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ω.continuous⟩, fun _ _ => rfl⟩
  choose ϖ unif using exists_uniformiser (E := E)
  have satake {p} (o : p ∉ f.S) (u : (p.adicCompletion E)ˣ) (h : Valued.v u.1 = WithZero.exp (-1 : ℤ)) : (ω (atFin p u) : ℂ) = f.α p 0 :=
    value (by rw [Spectrum.apply_uniformiser (f.satake p o) h, Fin.prod_univ_one])
  obtain ⟨Z, k, τ, d, l, zeros, euler⟩ := GaussianFoundations.Main.hecke_ideles.1 E χ ϖ unif
  generalize h : {v : Place E | ∀ u, Valued.v u.val = 1 → χ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E v u) = 1} = U at euler
  have good {p} (o : p ∉ f.S) : p ∈ U := h.le fun u h => by
    have := (satake o (ϖ p * u) (by rw [Units.val_mul, map_mul, h, mul_one, unif])).trans (satake o _ (unif p)).symm
    rw [same]; simpa using this
  let P (s : ℂ) (p : Place E) := if p ∈ U then 1 - ω (atFin p (ϖ p)) / (pnorm p : ℂ) ^ s else 1
  have nz {s : ℂ} (l : 0 < s.re) (p) : P s p ≠ 0 := by
    have := Real.one_lt_rpow (one_lt_pnorm' p) l
    simp only [P]
    split_ifs
    · refine sub_ne_zero.2 (ne_of_apply_ne norm ?_)
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm p).pos]
      simpa using this.ne'
    · exact one_ne_zero
  refine ⟨fun s => Z s * ∏ p ∈ f.S, P s p, k, τ, l, d.mul (.fun_finsetProd fun p _ => ?_), fun s l => ?_,
    fun s l => mul_ne_zero (zeros s l) (Finset.prod_ne_zero_iff.2 fun p _ => nz (by linarith) p)⟩
  · have : (pnorm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (one_lt_pnorm p).ne_bot
    simp only [P]
    split_ifs
    exacts [((differentiable_const _).div (differentiable_id.const_cpow (.inl this)) fun _ => by simp [this]).const_sub 1, differentiable_const _]
  · have := ((hasProd_subtype_iff_mulIndicator (f := fun p => (P s p)⁻¹)).1 ((euler s l).congr_fun fun p => by rw [same]; simp [P])).mul
      (hasProd_subtype_iff_mulIndicator.1 (f.S.hasProd (P s)))
    rw [div_mul_eq_mul_div] at this
    refine ((hasProd_subtype_iff_mulIndicator (s := {p | p ∉ f.S}) (f := fun p => (P s p)⁻¹)).2 (this.congr_fun fun p => ?_)).congr_fun fun p => ?_
    · rw [Set.mulIndicator_apply_eq_self (s := U) |>.2 fun o => by simp [P, o]]
      by_cases o : p ∈ f.S <;> simp [o, nz (one_pos.trans l) p]
    · simp [Statement.Eigenform.factor, P, good p.2, satake p.2 _ (unif _)]

end Grand.Cusp
