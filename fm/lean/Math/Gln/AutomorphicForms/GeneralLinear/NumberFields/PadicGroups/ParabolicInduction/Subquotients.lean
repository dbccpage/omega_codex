import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.FrobeniusReciprocity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace InduceLc
omit [AdeleTopologyProperties K]
variable {n : ℕ} {π σ Q : Adm v n}
theorem sub_or_quot (f : σ.ρ.IntertwiningMap π.ρ) (g : π.ρ.IntertwiningMap Q.ρ) (hg : ∀ x, g x = 0 → ∃ y, f y = x) (ρ : Irr v n) (a : π.Subquotient ρ.toAdm) :
    σ.Subquotient ρ.toAdm ∨ Q.Subquotient ρ.toAdm := by
  obtain ⟨S, p, hp⟩ := a
  let j : (σ.sub (Adm.comapSub f S)).ρ.IntertwiningMap S.toRepresentation := ⟨f.toLinearMap.restrict fun _ h => h, fun g => LinearMap.ext fun x => Subtype.ext (f.isIntertwining _ _ g x)⟩
  by_cases c : (p.comp j).toLinearMap = 0
  · obtain ⟨l, hl⟩ := exists_factor (g.toLinearMap ∘ₗ S.toSubmodule.subtype) p.toLinearMap fun x d => by
      obtain ⟨y, b⟩ := hg x d
      exact (congrArg p (Subtype.ext b.symm)).trans (LinearMap.congr_fun c ⟨y, show f y ∈ _ from b ▸ x.2⟩)
    refine .inr ⟨Adm.mapSub g S, ⟨l ∘ₗ Submodule.subtype _, fun u => LinearMap.ext ?_⟩, fun y => ?_⟩
    · rintro ⟨_, x, b, rfl⟩
      exact (congrArg l (g.isIntertwining _ _ u x).symm).trans ((hl (S.toRepresentation u ⟨x, b⟩)).trans ((p.isIntertwining _ _ u _).trans (congrArg _ (hl ⟨x, b⟩).symm)))
    · obtain ⟨x, rfl⟩ := hp y
      exact ⟨⟨_, x, x.2, rfl⟩, hl x⟩
  · exact .inl ⟨_, p.comp j, ρ.surjective ((p.comp j).isIntertwining _ _) c⟩
theorem simple (π ρ : Irr v n) (a : π.Subquotient ρ.toAdm) : π.Iso ρ := by
  obtain ⟨S, p, hp⟩ := a
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.V)
  obtain ⟨x, rfl⟩ := hp y
  have t := sub_eq_top.1 (π.eq_top (S := S) (sub_ne_bot.2 ⟨x, x.2, fun c => hy (by rw [show x = 0 from Subtype.ext c, map_zero])⟩))
  exact Irr.iso_of_ne_zero (f := p.toLinearMap ∘ₗ LinearMap.id.codRestrict _ t) (fun g z => p.isIntertwining _ _ g ⟨z, t z⟩) fun c => hy (LinearMap.congr_fun c x)
theorem support {π : Irr v n} {S} (a : π.Support S) : ∃ J : Adm v n, J.Product S ∧ π.Into J := by
  induction a with
  | cusp ρ a => exact ⟨_, .leaf ρ a, .id _, Function.injective_id⟩
  | step h π τ τ' S S' a _ _ i j =>
    obtain ⟨J₁, b, i⟩ := i
    obtain ⟨J₂, c, j⟩ := j
    obtain ⟨J, l, H⟩ := exists_induced h J₁ J₂
    obtain ⟨I, l', H'⟩ := exists_induced h τ.toAdm τ'.toAdm
    obtain ⟨F, hF⟩ := into H' H i j
    obtain ⟨ℓ, d, a⟩ := a
    obtain ⟨f, hf⟩ := frobenius H' π.toAdm ℓ a
    exact ⟨J, .node h J J₁ J₂ l S S' H b c, F.comp f, hF.comp (π.injective (f := f.toLinearMap) (f.isIntertwining _ _) fun z => d (LinearMap.ext fun x =>
      (hf x).symm.trans ((congrArg l' (LinearMap.congr_fun z x)).trans (map_zero _))))⟩
theorem exists_product (S : Multiset (Σ d, Irr v d)) (a : S ≠ 0) (b : ∀ ρ ∈ S, ρ.2.Supercuspidal) : ∃ J : Adm v (S.map (·.1)).sum, J.Product S := by
  suffices ∀ n, (S.map (·.1)).sum = n → ∃ J : Adm v n, J.Product S from this _ rfl
  induction S using Multiset.induction_on with
  | empty => exact (a rfl).elim
  | cons ρ S ih =>
    intro n h
    have c := Adm.Product.leaf ρ.2 (b ρ (by simp))
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    obtain rfl | d := eq_or_ne S 0
    · obtain rfl : ρ.1 = n := by simpa using h
      exact ⟨_, c⟩
    · obtain ⟨J', P⟩ := ih d (fun r i => b r (by simp [i])) _ rfl
      obtain ⟨J, l, H⟩ := exists_induced h ρ.2.toAdm J'
      exact ⟨J, Multiset.singleton_add ρ S ▸ .node h J _ _ l _ _ H c P⟩
end InduceLc
open InduceLc

theorem c_induce (L : Pairs.Place v) : St_induce v where
  ex _ _ _ h τ τ' := exists_induced h τ τ'
  onto _ _ _ _ _ _ _ _ _ H _ a _ b := onto_fixed H (tmul_mem a b)
  exact _ _ _ _ _ _ _ _ _ _ _ _ H H' := ⟨into H' H, subquotient H H'⟩
  order _ _ _ _ := ⟨fun ⟨f, a⟩ => .of_injective f a, .trans⟩
  quotient _ π _ f := ⟨_, π.proj f.range, π.proj_surjective _, fun _ => π.proj_eq_zero _, sub_or_quot f _ fun _ => (π.proj_eq_zero _).1⟩
  simple _ π ρ := ⟨simple π ρ, Irr.Iso.subquotient⟩
  support _ _ _ := support
  product S _ := ⟨fun ⟨_, P⟩ => product_shape P, fun ⟨a, b, c⟩ => c ▸ exists_product S a b⟩

end GeneralLinearForms.LocalBijection
