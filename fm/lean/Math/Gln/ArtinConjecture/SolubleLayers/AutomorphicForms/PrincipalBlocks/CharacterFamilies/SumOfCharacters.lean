import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
noncomputable section
namespace ArtinSoluble.X.PrincipalBernsteinBlock.Blk
open Module Polynomial Matrix LocalCorrespondence LocalCorrespondence.LF

theorem eq_one {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {A : End ℂ V} (ss : A.IsSemisimple) {c : ℂ}
    (h : ∀ k : ℕ, LinearMap.trace ℂ V (A ^ k) = c) : A = 1 := by
  have ex {f g : End ℂ V} (e : ∀ μ v, A.HasEigenvector μ v → f v = g v) : f = g := LinearMap.eqLocus_eq_top.1 <| top_unique <|
    ss.iSup_eigenspace_eq_top.ge.trans <| iSup_le fun μ v m => (eq_or_ne v 0).elim (fun z => by simp [z]) fun z => e μ v ⟨m, z⟩
  have tr (p : ℂ[X]) : LinearMap.trace ℂ V (aeval A p) = p.eval 1 * c := by simp [aeval_eq_sum_range, eval_eq_sum_range, h, Finset.sum_mul]
  obtain ⟨p, hp⟩ : ∃ p : ℂ[X], ∀ μ ∈ insert 1 A.finite_hasEigenvalue.toFinset, p.eval μ = if μ = 1 then 0 else 1 :=
    ⟨_, fun _ m => Lagrange.eval_interpolate_at_node (fun μ : ℂ => if μ = 1 then (0 : ℂ) else 1) (Set.injOn_id _) m⟩
  have ev {μ v} (e : A.HasEigenvector μ v) : aeval A p v = (if μ = 1 then (0 : ℂ) else 1) • v := by
    rw [End.aeval_apply_of_hasEigenvector e, hp _ (by simp [End.hasEigenvalue_of_hasEigenvector e])]
  have z : aeval A p = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
    (ex fun μ v e => by rw [End.mul_apply, ev e, map_smul, ev e]; split_ifs <;> simp) (by rw [tr, hp] <;> simp)
  refine ex fun μ v e => ?_
  by_cases o : μ = 1
  · simp [e.apply_eq_smul, o]
  · exact (e.2 (by simpa [z, o] using (ev e).symm)).elim

variable {x : LF} {n : ℕ}
theorem exists_char (V : WD x n) {b : Fin n → ℂ} (b0 : b ≠ 0) (h : ∀ w, ∃ c : ℂ, V.ρ w *ᵥ b = c • b) : ∃ U : WD x 1, U.N = 0 ∧ ∀ w, V.ρ w *ᵥ b = U.ρ w 0 0 • b := by
  choose c h using h
  have one w (e : V.ρ w = 1) : c w = 1 := smul_left_injective ℂ b0 (by simp [← h, e])
  have mul u w : c (u * w) = c u * c w := smul_left_injective ℂ b0 (by beta_reduce; rw [← h, map_mul, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, mul_comm])
  let ρ : x.W →* Mat 1 := (scalar (Fin 1)).toMonoidHom.comp ⟨⟨c, one _ (map_one _)⟩, mul⟩
  refine ⟨⟨ρ, 0, Subgroup.isOpen_mono (H₁ := V.ρ.ker) (H₂ := ρ.ker) (fun w e => by simp [ρ, one w e]) V.smooth, .zero, by simp, fun w => ?_⟩, rfl, by simpa [ρ] using h⟩
  rw [show (ρ w).mulVecLin = c w • LinearMap.id from LinearMap.ext fun v => by simp [ρ]]
  exact End.IsSemisimple_smul (c w) End.isSemisimple_id

theorem exists_sum (V : WD x n) (χ : Fin n → x.W →* ℂˣ) (h : ∀ u, deg u = 0 → (V.ρ u).trace = ∑ i, (χ i u : ℂ)) :
    ∃ U : Fin n → WD x 1, WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy V) := by
  let f : x.W →* End ℂ (Fin n → ℂ) := toLinAlgEquiv'.toMulEquiv.toMonoidHom.comp V.ρ
  have cm a b : Commute (f a) (f b) := by
    have t {A : Type} [CommGroup A] (c : x.W →* A) (k : ℕ) : c (((a * b)⁻¹ * (b * a)) ^ k) = 1 := by
      simp only [map_pow, map_mul, map_inv, mul_comm (c b), inv_mul_cancel, one_pow]
    have : f ((a * b)⁻¹ * (b * a)) = 1 := eq_one (V.ss _) (c := n) fun k => by
      rw [← map_pow]
      refine (trace_toLin'_eq _).trans ((h _ (congrArg Multiplicative.toAdd (t ((MonoidHom.snd _ _).comp x.W.subtype) k))).trans ?_)
      simp only [t]; simp
    rw [commute_iff_eq, ← map_mul, ← map_mul, ← mul_inv_cancel_left (a * b) (b * a), map_mul f (a * b), this, mul_one]
  have sp : Submodule.span ℂ {b | ∀ w, ∃ c : ℂ, V.ρ w *ᵥ b = c • b} = ⊤ := top_unique <|
    (End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f (fun a b _ => cm a b) fun _ => End.iSup_maxGenEigenspace_eq_top _).ge.trans <|
      iSup_le fun c b m => Submodule.subset_span fun w => ⟨c w, End.mem_eigenspace_iff.1
        (((V.ss w).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).le ((Submodule.mem_iInf _).1 m w))⟩
  have := Submodule.exists_fun_fin_finrank_span_eq ℂ {b | ∀ w, ∃ c : ℂ, V.ρ w *ᵥ b = c • b}
  rw [sp, finrank_top, finrank_fin_fun] at this
  obtain ⟨b, m, s, li⟩ := this
  choose U N e using fun i => exists_char V (li.ne_zero i) (m i)
  refine ⟨U, by simp, fun i => replicateCol _ (b i), top_unique (s.ge.trans (Submodule.span_le.2 ?_)), fun i => ⟨by simp [ArtinGalois.ParahoricJacquetModule.forgetMonodromy, N], fun w => ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨1, by ext; simp [mulVec, dotProduct]⟩
  · ext j k
    exact (congrFun (e i w) j).trans (by simp [nrm, mul_apply, Fin.fin_one_eq_zero k, mul_comm])

theorem multiset_eq {G : Type} [Monoid G] (c d : Fin n → G →* ℂ) (h : ∀ g, ∑ i, c i g = ∑ i, d i g) : Finset.univ.val.map c = Finset.univ.val.map d := by
  have := (linearIndependent_monoidHom G ℂ).restrict_scalars' ℕ (a₁ := ∑ i, .single (c i) 1) (a₂ := ∑ i, .single (d i) 1) (by ext g; simpa using h g)
  have e (c : Fin n → G →* ℂ) : (∑ i, Finsupp.single (c i) 1).toMultiset = Finset.univ.val.map c := by
    simp only [map_sum, Finsupp.toMultiset_single, one_smul]; exact Multiset.bind_singleton ..
  rw [← e, this, e]
end ArtinSoluble.X.PrincipalBernsteinBlock.Blk
