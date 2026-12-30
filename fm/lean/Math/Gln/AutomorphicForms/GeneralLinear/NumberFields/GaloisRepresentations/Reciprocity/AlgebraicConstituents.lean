import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.MotiveRepresentation

open NumberField Filter RamanujanSelberg Matrix Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
open FiniteCoverTheory.Join (Identifies under)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems MotiveRepresentation

namespace Back
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {k : IntermediateField ℚ Qbar} [NumberField k] {e : k ≃+* K}
  {g : GaloisGroup K ≃ₜ* k.fixingSubgroup}

theorem motive (t : AdelicTransferComparison.Transfers) (e : k ≃+* K) {S : System k ℓ} {ι} (U : Motive S ι) :
    ∃ (α : Sys K) (n a : ℕ), Algebraic α n a ∧ FiniteCoverTheory.Join.Matches e α a U.char := by
  obtain ⟨-, -, An, R, A, P⟩ := MainTheorems₃.partial_all_number_fields_of_transfers t
  obtain ⟨L, _, _, Θ, Z, N, ι, hE, hA, hI⟩ := P.group
  obtain ⟨-, -, hw, hc⟩ := P.covers K
  obtain ⟨⟨Λ⟩, -⟩ := hc.group L Θ Z N hE hA
  obtain ⟨L', _, _, _, T, -, m, named⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := T.ground.large
  obtain ⟨Λ', n⟩ := named K k e
  obtain ⟨a, w, α, M, d, ρ, still, eig⟩ := FiniteCoverTheory.Join.exists_carried U n
  obtain ⟨z, c, -, eq, same⟩ := FiniteCoverTheory.Join.exists_relabel (FiniteCoverTheory.Join.symm_id m) Λ' Λ
  refine ⟨α, d, a, ((hw hE hA hI Λ).2 α d a).1 ⟨ρ.comp c, (FiniteCoverTheory.Main.integral hE hA hI K Λ d a _ α (same eig) (fun s x h => still s (c x) ?_)
    (.inl (M.isWeil w))).1, same eig⟩, M⟩
  rw [eq, h, ← Z.real_comm, mul_inv_cancel_right]

theorem densityOne {s : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 k))} (h : s ∈ cofinite) : DensityOne s := by
  refine Densities.densityOne_iff.2 (usual_le_atTop ?_)
  obtain ⟨B, b⟩ := ((mem_cofinite.1 h).image normOf).bddAbove
  filter_upwards [eventually_gt_atTop B] with p l 𝔭 e
  exact by_contra fun n => (b ⟨𝔭, n, e⟩).not_gt l

theorem system (h : Identifies e g) {n : ℕ} (V : Rep K ℚ_[ℓ] n) (i : IntegralTraces 0 V) : ∃ S : System k ℓ, ∀ σ, (S.ρ (g σ)).trace = (V σ).val.trace := by
  obtain ⟨u, b, i⟩ := i
  let ρ : k.fixingSubgroup →ₜ* Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
    ContinuousMonoidHom.comp ⟨Units.coeHom _, Units.continuous_val⟩ (V.comp (g.symm : _ →ₜ* GaloisGroup K))
  have hρ σ : ρ (g σ) = (V σ).val := congrArg (fun x => (V x).val) (g.symm_apply_apply σ)
  have c := (under e).symm.injective.tendsto_cofinite
  refine (GaussianFoundations.Fourth.basics.semisimplify k ℓ n ρ ?_ ⟨b, 1, densityOne ?_⟩).imp fun S s σ => (s.2 _).1.trans (congrArg _ (hρ σ))
  · filter_upwards [c.eventually u] with 𝔭 ⟨P, u⟩ σ m
    obtain ⟨v, rfl⟩ := (under e).surjective 𝔭
    obtain ⟨σ, rfl⟩ := g.surjective σ
    rw [Equiv.symm_apply_apply] at u
    obtain ⟨𝔓, p, l, x⟩ := (h v σ 1).2 (by simp only [pow_one]; exact m)
    rw [hρ, (u 𝔓 p l σ).1 (by simpa only [pow_one] using x), Units.val_one]
  · filter_upwards [c.eventually i] with 𝔭 i σ f
    obtain ⟨v, rfl⟩ := (under e).surjective 𝔭
    obtain ⟨σ, rfl⟩ := g.surjective σ
    rw [Equiv.symm_apply_apply] at i
    obtain ⟨a, tr, l⟩ := i σ ((frob_iff h v σ).2 f)
    refine ⟨a, by rw [hρ, ← tr, pow_zero, one_mul], ?_⟩
    rw [one_mul, Real.rpow_natCast, FiniteCoverTheory.Join.normOf_under]; exact_mod_cast l

def carry (j : PadicAlgCl ℓ ≃+* ℂ) (g : GaloisGroup K ≃ₜ* k.fixingSubgroup) {d : ℕ} (r : GaloisGroup K →* GL (Fin d) (PadicAlgCl ℓ)) :
    k.fixingSubgroup →* Matrix (Fin d) (Fin d) ℂ :=
  ((j : PadicAlgCl ℓ →+* ℂ).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (r.comp g.toMulEquiv.symm.toMonoidHom)

theorem carry_apply (j : PadicAlgCl ℓ ≃+* ℂ) {d : ℕ} (r : GaloisGroup K →* GL (Fin d) (PadicAlgCl ℓ)) (σ) :
    carry j g r (g σ) = (r σ).val.map (j : PadicAlgCl ℓ →+* ℂ) :=
  congrArg (fun x => (r x).val.map (j : PadicAlgCl ℓ →+* ℂ)) (g.symm_apply_apply σ)

end Back
open Back

theorem s_back (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : St_back K j := by
  rintro d r ⟨u, n, V, i, d', r', occ⟩
  obtain ⟨k, _, ⟨e⟩⟩ := FiniteCoverTheory.Join.exists_subfield K
  obtain ⟨g, hg⟩ := FiniteCoverTheory.Join.exists_identifies e
  obtain ⟨S, s⟩ := system hg V i
  have c := isChar_char (carry j g r.toMonoidHom)
  have c' := isChar_char (carry j g r')
  have sum : S.char (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) = char (carry j g r.toMonoidHom) + char (carry j g r') := by
    funext σ
    by_cases m : σ ∈ k.fixingSubgroup
    · lift σ to k.fixingSubgroup using m
      obtain ⟨σ, rfl⟩ := g.surjective σ
      rw [System.char, S.f_eq_char, Pi.add_apply, char_coe, char_coe, char_coe, carry_apply, carry_apply]
      refine (congrArg _ (s σ)).trans ((congrArg j (occ σ)).trans ?_)
      simp [trace]
    · rw [(S.isChar _).eq_zero m, (c.add c').eq_zero m]
  obtain ⟨l, hl⟩ := Quot.exists_rep (pieces k.fixingSubgroup (char (carry j g r.toMonoidHom)))
  have key (i : Fin l.length) : ∃ (α : Sys K) (n a : ℕ), Algebraic α n a ∧ FiniteCoverTheory.Join.Matches e α a l[i.1] := by
    obtain ⟨U, h⟩ := (Links.mem_pieces (S := S) (ι := j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) (u := l[i.1])).1 <| by
      rw [sum, c.pieces_add c', ← hl]; exact Multiset.mem_add.2 (.inl (List.getElem_mem _))
    exact h ▸ motive t e U
  choose α m a alg M using key
  refine ⟨_, α, m, a, alg, ?_⟩
  filter_upwards [u, eventually_all.2 M] with v ⟨P, u⟩ M 𝔓 p o σ
  refine ⟨(u 𝔓 p o σ).1, fun x => ?_⟩
  have f := (frob_iff hg v σ).1 ⟨𝔓, p, o, x⟩
  have := c.eigen_eq_bind (g σ).2
  rw [eigen_char, carry_apply, charpoly_map, ← hl] at this
  rw [charpoly_eq j]
  congr 2
  refine this.trans ?_
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => M i _ f)
  rw [Fin.sum_univ_fun_getElem l fun x => eigen x (g σ).1]
  simp [Multiset.bind, Multiset.join]

end GeneralLinearForms.Reciprocity
