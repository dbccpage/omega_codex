import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.ArtinSum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix
open SemidirectProduct (inr rightHom)
open AlgEquiv (restrictNormalHom)
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.MainStatements₂.GoodArtin
open GeneralLinearForms.LanglandsGroupStatements (IsFr Fits s_fr GaloisGroup)
variable {K : Type} [Field K] [NumberField K]

theorem eq_one {ι : Type} {d : ℕ} (s : Finset ι) (U : ι → ComplexUnitaryGroup₂ d) (h : ∑ i ∈ s, (U i).val.trace = s.card * d) : ∀ i ∈ s, U i = 1 := fun i hi => by
  have e i : (((U i).val - 1)ᴴ * ((U i).val - 1)).trace = 2 * d - (U i).val.trace - star (U i).val.trace := by
    simp [sub_mul, mul_sub, show (U i).valᴴ * (U i).val = 1 from (U i).2.1]
    ring
  refine Subtype.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => (posSemidef_conjTranspose_mul_self ((U j).val - 1)).trace_nonneg).1 ?_ i hi)))
  simp only [e, Finset.sum_sub_distrib, ← star_sum, h]
  simp
  ring

variable (r : Artin K)

theorem inertia (Q : Pl r.N) {a : Multiset ℂ} (c : a.card = r.d) (z : 0 ∉ a)
    (fa : ∀ j, 0 < j → (r.frobenius Q j).card * powerSum j a = ∑ σ ∈ r.frobenius Q j, (r.ρ σ).val.trace) : ∀ σ ∈ r.frobenius Q 0, r.ρ σ = 1 := by
  have F := s_fr K r.N
  obtain ⟨g, hg⟩ := F.ex Q
  have n := orderOf_pos g
  have one : IsFr Q 1 (1 : Gal(r.N/K)) := fun x => by simp
  have e j : r.frobenius Q (orderOf g * j) = r.frobenius Q 0 := Finset.ext fun σ => by
    have p := F.pow Q _ g (orderOf g * j) (zero_lt_two.trans_le (LanglandsGroupStatements.cross_two _)) hg
    rw [pow_mul g, pow_orderOf_eq_one, one_pow] at p
    rw [r.mem_frobenius, r.mem_frobenius, pow_zero]
    exact ⟨fun h => by simpa using F.div Q _ _ _ h p, fun h => by simpa only [one_mul, mul_one] using! F.mul Q _ _ _ _ one_pos h p⟩
  let J : Subgroup Gal(r.N/K) := ⟨⟨⟨{τ | IsFr Q 1 τ}, F.mul Q 1 1 _ _ one_pos⟩, one⟩, fun h => by simpa using F.div Q 1 _ _ one h⟩
  have hJ σ : σ ∈ r.frobenius Q 0 ↔ σ ∈ J := by rw [r.mem_frobenius, pow_zero]; rfl
  have w : ∀ x ∈ a, x ^ orderOf g = 1 := fun x hx => by
    obtain ⟨y, y0, -, h⟩ := MainTheorems₃.MaassForms₂.eigen_inv ((unitaryGroup (Fin r.d) ℂ).subtype.comp r.ρ) J 1 (by simp) (β := a.map (· ^ orderOf g)) (fun j => by
      have := fa _ (mul_pos n j.succ_pos)
      rw [e, Finset.sum_subtype _ hJ, ← Fintype.subtype_card _ hJ] at this
      convert this <;> simp [LanglandsGroupStatements.FunctorialLifts₂.ps, powerSum, pow_mul]) (Multiset.mem_map_of_mem _ hx) (pow_ne_zero _ fun k => z (k ▸ hx))
    exact smul_left_injective ℂ y0 (by simpa using h.symm)
  have := fa _ (mul_pos n one_pos)
  rw [e, mul_one, powerSum, Multiset.map_congr rfl w] at this
  exact eq_one _ _ (by simpa [c] using this.symm)

theorem exact (A : IsobaricSumProperties K) {R} (fu : GoodFieldModel.FunctorialOnAdmissible K R) : ∃ P, r.Exact P ∧ P.rank = r.d := by
  obtain ⟨Y, γ, hY, rk, s, fa, -⟩ := (fu r.N (MainTheorems₃.bare K r.N) fun i => i.elim).2 _ (r.ρ.comp rightHom) (continuous_const (y := r.ρ 1))
  obtain ⟨-, rank, lr, sat⟩ := A.max _ Y γ hY (A.ex γ (Local.LocalInverseRoots.wa (main.1.2 K).1 hY))
  refine ⟨ofRoots γ, Artin.exact_of A fun Q a G x y b => ⟨fun h => ?_, fun h => (A.sat ..).2 (sat _ _ ((s Q a G x y b).2 h))⟩, rank ▸ rk⟩
  obtain ⟨-, c, u⟩ := Local.LocalInverseRoots.sat (main.1.2 K).1 (A.has _).1 h
  have hb := ((A.sat ..).1 h).2
  have i τ (k : IsFr Q 1 τ) : r.ρ τ = 1 := inertia r Q (c.trans ((A.max _ _ _ (A.has _).1 .rfl).2.1.trans (rank ▸ rk))) (fun k => by simpa using u 0 k)
    (fun j hj => hb ▸ lr ▸ fa Q a j _ inr x hj (r.mem_frobenius Q j) fun σ h => ⟨⟨(r.mem_frobenius ..).1 h, fun i => i.elim⟩, rfl⟩) τ (by rwa [r.mem_frobenius, pow_zero])
  exact ⟨hb.symm.trans (sat _ _ ((s Q a G x y _).2 ⟨rfl, i⟩)).2, i⟩

theorem simple (ir : LanglandsGroupStatements.ArtinIrreducible K) (f : Form K) {a : Pl K → Multiset ℂ} (s : ∀ᶠ v in cofinite, Sat v f.φ (a v)) (n : f.n = r.d)
    (fit : ∀ᶠ v in cofinite, Fits r.ρ v (a v)) : Simple fun σ => (r.ρ σ).val := by
  obtain ⟨N, d, ρ⟩ := r
  subst n
  let i : N →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let := i.toAlgebra
  have := IsScalarTower.of_algHom i
  let t : GaloisGroup K →* GL (Fin f.n) ℂ := (Unitary.toUnits.comp ρ).comp (restrictNormalHom N)
  have c : Continuous t := continuous_of_continuousAt_one t (continuousAt_const.congr (f := fun _ => 1) ?_)
  · refine ⟨f.pos, fun V hV => ir f (eventually_cofinite.1 s).toFinset a ⟨t, c⟩ (fun v k => by simpa using k)
      ((Set.finite_range (Unitary.toUnits.comp ρ)).subset (Set.range_subset_iff.2 fun σ => ⟨restrictNormalHom N σ, rfl⟩)) (fit.mono fun v h 𝔓 _ hv σ => ?_) V fun g => hV _⟩
    have e : (𝔓.under (𝓞 N)).under (𝓞 K) = v.asIdeal := by rw [Ideal.under_under, ← hv.over]
    let Q : Pl N := ⟨𝔓.under (𝓞 N), inferInstance, fun h0 => v.ne_bot (by rw [← e, h0, Ideal.under_bot])⟩
    have down n (h : ∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ n ∈ 𝔓) : IsFr Q n (restrictNormalHom N σ) := fun x => Ideal.mem_comap.2 <| by
      rw [map_sub, map_pow, show algebraMap (𝓞 N) _ (restrictNormalHom N σ • x) = σ • algebraMap (𝓞 N) (𝓞 (AlgebraicClosure K)) x from
        RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ N (x : N))]
      exact h _
    obtain ⟨p, q⟩ := h Q (IsDedekindDomain.HeightOneSpectrum.ext e) (restrictNormalHom N σ)
    exact ⟨fun k => (congrArg Unitary.toUnits (p (down 1 (by simpa using k)))).trans (map_one _),
      fun k => q (down _ k) ▸ (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _)⟩
  · have : FiniteDimensional K i.fieldRange := Module.Finite.equiv (AlgEquiv.ofInjectiveField i).toLinearEquiv
    filter_upwards [i.fieldRange.fixingSubgroup_isOpen.mem_nhds (one_mem _)] with σ h
    rw [← map_one (Unitary.toUnits.comp ρ)]
    exact congrArg _ (AlgEquiv.ext fun x => i.injective ((AlgEquiv.restrictNormal_commutes σ N x).trans (h ⟨_, x, rfl⟩)).symm)

theorem of_clauses (L : CuspidalRepLevelProperties K) (A : IsobaricSumProperties K) {R B} (fu : GoodFieldModel.FunctorialOnAdmissible K R) (sa : MainTheorems₃.StrongArtin R B K) (po : MainTheorems₃.PolesOfArtin K)
    (ir : LanglandsGroupStatements.ArtinIrreducible K) : ∃! P, r.Gives P := by
  obtain ⟨P, h, rk⟩ := exact r A fu
  refine ⟨P, h.gives A sa po fun c => ?_, fun Q k => h.unique A Q (.inl k.unramified)⟩
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 c
  exact simple r ir π.form ((L.invariants π).unramified.mono fun v k => (L.sat ..).2 ⟨k.1, rfl⟩) (by simpa [Isobaric.rank] using rk)
    (by simpa [Isobaric.roots] using h.fits A)

theorem core [Footing] (K : Type) [Field K] [NumberField K] (g : GoodFieldModel.GoodField K) (L : CuspidalRepLevelProperties K) (A : IsobaricSumProperties K) (r : Artin K) : ∃! P, r.Gives P :=
  have ⟨x, _, _, _, y⟩ := Footing.fields
  of_clauses r L A (y K g).1.functoriality.1 (y K g).1.artin.1 (y K g).2.artin.1 (x.2.2.2.2 K g).1.artinType.1

end GeneralLinearForms.MainStatements₂.GoodArtin
