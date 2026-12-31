import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.Algebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.SpecialPoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Crossing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Pencil
import Gln.ArtinConjecture.AllFields.GaloisPoints.Cone
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLifting
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

section
variable {R R' : Type} [CommRing R] [CommRing R'] (P : GPt F (n + 1) R)
open Polynomial

theorem det_quot [IsDomain R] (h0 : P.t (.last n) = 0) {g : F.G} (inv : P.χ (.last _) g⁻¹ * P.χ (.last _) g = 1) {r : Fin (n + 2) → R}
    (e : (P.mat g).charpoly = ∏ i, (X - Polynomial.C (r i))) (ne : ∀ i : Fin (n + 1), P.χ (.last _) g ≠ r i.castSucc) :
    (P.quot g - 1).det ∣ ∏ i : Fin (n + 1), (r (.last _) - r i.castSucc) := by
  obtain ⟨M, hM⟩ : ∃ M, M = toMat (Fin.init P.t) ((P.x g).y.submatrix Fin.castSucc Fin.castSucc) := ⟨_, rfl⟩
  have row (i : Fin (n + 1)) : P.mat g (.last _) i.castSucc = 0 :=
    mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (.last n)) (by simp [h0, i.is_le])) _
  have sub : (P.mat g).charmatrix.submatrix Fin.castSucc Fin.castSucc = M.charmatrix := Matrix.ext fun i k => by
    have : P.mat g i.castSucc k.castSucc = M i k := by
      rw [hM, GPt.mat, toMat_apply, toMat_apply, wt, Fin.prod_univ_castSucc, if_neg (by simp [i.is_le]), mul_one]; rfl
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, this]
  have e' : (P.mat g).charpoly = (X - Polynomial.C (P.χ (.last _) g)) * M.charpoly := by
    rw [Matrix.charpoly, Matrix.det_succ_row _ (.last _), Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun i _ => by simp [(Fin.castSucc_lt_last i).ne', row], Fin.succAbove_last, sub]
    simp [Matrix.charpoly, GPt.mat, toMat_apply, GPt.χ]
  rw [e', Fin.prod_univ_castSucc, mul_comm] at e
  have last : P.χ (.last _) g = r (.last _) := by
    simpa [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, ne] using congrArg (Polynomial.eval (P.χ (.last _) g)) e.symm
  rw [last] at e inv
  have := congrArg (Polynomial.eval (r (.last _))) (mul_right_cancel₀ (X_sub_C_ne_zero _) e)
  simp only [eval_prod, eval_sub, eval_X, eval_C, Matrix.eval_charpoly] at this
  refine Dvd.intro_left ((-r (.last _)) ^ Fintype.card (Fin (n + 1))) ?_
  rw [← this, ← Matrix.det_smul, GPt.quot, ← hM, neg_smul, smul_sub, smul_smul, mul_comm, inv, one_smul, neg_sub,
    Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

theorem lastTriple_mem (c : R →+* R') {d : R} (h : ∀ v : T.primes, ¬ Wild v.1 → (P.quot (frob v.1) - 1).det ∣ d) (a : T.H) :
    c d * (P.map c).lastTriple T a ∈ c.range := by
  have m := c.mem_range_self
  have col (g i) : (P.map c).col g i ∈ c.range := mul_mem (m _) (m _)
  have row (y : Mat (n + 1) R) (i) : (P.map c).lastRow (y.map c) i ∈ c.range := mul_mem ⟨_, map_wt (Fin.init P.t) c _ _⟩ (m _)
  rw [GPt.lastTriple, triple, Finset.mul_sum]
  refine sum_mem fun v _ => ?_
  rw [thetaAt, mul_sub]
  refine sub_mem (mul_mem (m _) (mul_mem (m _) (m _))) ?_
  split_ifs
  · refine mul_mem (m _) (sum_mem fun i _ => mul_mem (c.range.neg_mem ?_) (col _ _))
    have := row (uinv P.t (P.k v)) i
    rwa [map_unipotentInverse] at this
  rw [← smul_eq_mul, ← dotProduct_smul]
  refine sum_mem fun i _ => mul_mem (c.range.mul_mem (m _) (row _ _)) ?_
  rw [GPt.colSplit]
  split_ifs with w
  · exact c.range.mul_mem (m _) (neg_mem (m _))
  obtain ⟨d, rfl⟩ := h v w
  have : (P.map c).quot (frob v.1) = c.mapMatrix (P.quot (frob v.1)) := by
    ext i k; simp [GPt.quot, toMat_apply, map_wt]; rfl
  rw [this, ← c.mapMatrix.map_one, ← map_sub, Matrix.inv_def, ← c.map_det, ← c.map_adjugate, Matrix.smul_mulVec, smul_smul,
    map_mul, mul_right_comm]
  refine c.range.mul_mem (mul_mem ?_ (m _)) (by rw [Matrix.mulVec, dotProduct]; exact sum_mem fun k _ => mul_mem (m _) (col _ _))
  by_cases u : IsUnit (c (P.quot (frob v.1) - 1).det)
  · rw [Ring.mul_inverse_cancel _ u]; exact one_mem _
  · rw [Ring.inverse_non_unit _ u, mul_zero]; exact zero_mem _
end

variable {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} (𝒱 : View (Th := Th) T (Fin.last n) 𝒜 z.ker)

theorem exists_maps : ∃ (ω : 𝒱.σ.Λ →+* 𝒱.W) (κ : 𝒱.e.D →+* 𝒱.C), (∀ x, κ (𝒱.e.ρ x) = 𝒱.k x) ∧ (∀ x, κ (𝒱.e.ψ x) = 𝒱.c (ω x)) ∧
    ∀ y, 𝒱.image y = y.comap ω := by
  have bot : Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ici (Fin.last n)) = ⊥ := by simp [t_last]
  obtain ⟨ω, hω⟩ := CollisionDescent.exists_factor ((RingHom.injective_iff_ker_eq_bot _).2 (Ideal.mk_ker.trans bot)) 𝒱.ω
    fun _ => Ideal.Quotient.mk_surjective _
  have comm (x) : 𝒱.k (𝒱.e.φ x) = 𝒱.c (ω (𝒱.σ.π x)) := by
    have := 𝒱.comm x _ (hω _).symm
    rwa [bot, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at this
  have le : 𝒱.σ.I ⊔ 𝒱.σ.subsequentParameterIdeal ≤ RingHom.ker 𝒱.σ.π := by
    rw [𝒱.σ.ker, Spot.I, Spot.subsequentParameterIdeal, ← Ideal.map_sup]
    exact le_sup_of_le_left (le_sup_of_le_right (Ideal.map_mono (le_sup_of_le_right
      (sup_le (le_iSup₂_of_le _ le_rfl le_rfl) (biSup_mono fun _ => le_of_lt)))))
  obtain ⟨κ, hκ⟩ : ∃ κ : 𝒱.e.D →+* 𝒱.C, ∀ x, κ (𝒱.e.ρ x) = 𝒱.k x :=
    ⟨𝒱.e.ρ.liftOfSurjective 𝒱.e.onto ⟨𝒱.k, 𝒱.e.ker.le.trans (Ideal.map_le_iff_le_comap.2 fun x h => by
      simp [comm, RingHom.mem_ker.1 (le h)])⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  refine ⟨ω, κ, hκ, 𝒱.σ.onto.forall.2 fun x => by rw [← 𝒱.e.comm, hκ, comm], fun y => Ideal.ext fun x => ?_⟩
  rw [View.image, Ideal.mem_comap, ← hω, Ideal.mem_quotient_iff_mem (bot.le.trans bot_le), Ideal.mem_comap]

variable {y : Ideal 𝒱.W} [pr : y.IsPrime]

theorem det_notMem (free : 𝒱.σ.NoDeep (𝒱.image y)) (v : T.primes) (hv : ¬ Wild v.1) :
    ((𝒜.P.map 𝒱.f).quot (frob v.1) - 1).det ∉ y := fun mem => by
  obtain ⟨ω, κ, hκ, comm, im⟩ := exists_maps 𝒱
  have deep : Deep v.1 := (𝒱.σ.deep _ (T.mem_primes.1 v.2)).resolve_left hv
  have chars := (𝒱.sends.torus.chars 𝒜.isLocPt.p_mem).1
  have := Box.frame_isDomain 𝒱.coord.isFrame
  obtain ⟨r, hr⟩ : ∃ r : F.G → Fin (n + 2) → 𝒱.W, ∀ (g : F.G) i, ω (𝒱.σ.π (𝒱.σ.δ.chr (T.emb i (T.loc v.1.place g)))) = r g i :=
    ⟨_, fun _ _ => rfl⟩
  have cr (g : F.G) (i) : (((𝒱.σ.δ.map 𝒱.e.φ).map 𝒱.k).chr (T.emb i (T.loc v.1.place g))).1 = 𝒱.c (r g i) := by
    rw [← hr, ← comm, ← 𝒱.e.comm, hκ]; rfl
  have chart (i) : r (tau v.1) i = 1 + ∑ a, 𝒱.f (𝒜.P.η v a) * (r (frob v.1) i ^ b.deg v - 1) ^ a.1 := c_injective 𝒱 <| by
    simp only [map_add, map_one, map_sum, map_mul, map_pow, map_sub, ← cr]
    exact chars.chart v v.2 deep i
  have coll {y : Ideal 𝒱.W} {i} (h : r (frob v.1) (.last _) - r (frob v.1) i ∈ y) : 𝒱.σ.coll v i ≤ (y.comap ω).comap 𝒱.σ.π := by
    rw [← Ideal.Quotient.eq] at h
    apply coll_le_of_deep deep <;>
    · rw [Ideal.mem_comap, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      simp only [Spot.u, map_sub, hr, chart, map_add, map_sum, map_mul, map_pow, Fin.succ_last, h, sub_self]
  obtain ⟨χ, hχ⟩ := letI := 𝒱.f.toAlgebra
    IsFlagged.exists_last (A := 𝒜.A) (P := 𝒜.P.map 𝒱.f) (t_last 𝒱) (𝒜.isLocPt.1.1.map (.id _) le_rfl 𝒱.f fun _ => rfl)
  refine (pr.prod_mem_iff.1 (y.mem_of_dvd (det_quot (𝒜.P.map 𝒱.f) (t_last 𝒱) (r := r (frob v.1)) ?_ ?_ fun i e => ?_) mem)).elim
    fun i h => free v deep _ i.castSucc_lt_last (im y ▸ coll h.2)
  · rw [← (hχ _).1, ← (hχ _).1, map_inv, Units.inv_mul]
  · refine Polynomial.map_injective _ (c_injective 𝒱) ?_
    rw [← Matrix.charpoly_map, ← GPt.mat_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← cr]
    exact chars.roots v v.2 deep
  · refine not_coll_seed (v := v) 𝒱.e i.castSucc_lt_last ((coll (y := (maximalIdeal _).comap 𝒱.c) ?_).trans
      fun x h u => h (comm _ ▸ u.map κ))
    rw [← e, Ideal.mem_comap, map_sub, ← cr]
    exact 𝒱.sends.order v v.2 deep _

theorem reg_of_form {f : 𝒱.e.X} {U : Type} {γ : U → 𝒱.e.X} (reg : ∀ a, 𝒱.Reg y (γ a))
    (h : ∀ k : ℕ, ∃ s ∉ 𝒱.image y, ∃ Q : MvPolynomial U 𝒱.σ.Λ,
      (𝒱.σ.eis.p : 𝒱.e.D) ^ k ∣ 𝒱.e.ψ s * 𝒱.e.ρ f - Q.eval₂ 𝒱.e.ψ (𝒱.e.ρ ∘ γ)) : 𝒱.Reg y f := fun k => by
  obtain ⟨ω, κ, hκ, comm, im⟩ := exists_maps 𝒱
  obtain ⟨s, hs, Q, d⟩ := h k
  rw [im] at hs
  have d := map_dvd κ d
  rw [𝒱.σ.p_eq, map_pow, map_natCast, map_sub, map_mul, comm, hκ, MvPolynomial.eval₂_comp_left, ← map_natCast 𝒱.c] at d
  refine RegAux.regMod_of_congr (MvPolynomial.eval₂_mem (fun _ _ => ?_) fun a => ?_) hs
    (Ideal.mem_of_dvd _ d (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))) k))
  · rw [RingHom.comp_apply, comm]; exact RegAux.map_mem_regMod _
  · simp only [Function.comp, hκ]; exact reg a k

theorem map_L (P : Th.ComplexesTheorems) {σ : Spot Th S j} (e : σ.Seed) : e.ψ σ.eis.L = 0 ∧ e.ψ σ.eis.L' = 0 := by
  obtain ⟨g, h, -⟩ := e.flat P
  constructor <;> rw [← h, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp)), map_zero]

variable (H : Imports F Th n) {a : T.U₀} {w : 𝒱.Wˣ} (hw : (𝒜.P.map (𝒱.c.comp 𝒱.f)).lastTriple T a = 𝒱.c w)
include H hw

theorem isUnit_derivative_L : IsUnit (𝒱.e.ψ (𝒱.σ.eis.dL a)) := by
  have good := 𝒱.e.good H.one
  obtain ⟨γ, h⟩ := 𝒱.fam.exists_triple (ψ := 𝒱.e.ψ) (by simp [Eis.plus, Ideal.span_le, Set.subset_def, map_L H.one 𝒱.e]) good
  obtain ⟨γ, rfl⟩ := 𝒱.e.onto.comp_left γ
  obtain ⟨c, e⟩ := 𝒱.triple_eq H h
  obtain ⟨c', d⟩ := h.mod_p good
  have u : IsUnit (γ a) := .of_map 𝒱.k _ (by rw [e, hw]; exact c.isUnit.mul (w.isUnit.map _))
  have hp := good.le (Ideal.subset_span (.inl rfl))
  rw [Ideal.mem_comap, map_natCast, 𝒱.σ.p_eq] at hp
  by_contra k
  exact (Submodule.sub_mem_iff_left _ ((maximalIdeal _).mul_mem_left _ k)).1 (Ideal.mem_of_dvd _ (d a) hp) (u.map 𝒱.e.ρ)

theorem reg_of_close (le : 𝒱.𝔱 ≤ y) (free : 𝒱.σ.NoDeep (𝒱.image y)) {γ : T.U₀ → 𝒱.e.X} {γ'} (one : γ a = 1)
    (h : 𝒱.fam.IsTriple 𝒱.e.ψ γ') (cl : Close 𝒱.σ.eis.p (𝒱.image y) 𝒱.e.ψ (𝒱.e.ρ ∘ γ) γ') (x) : 𝒱.Reg y (γ x) := by
  classical
  obtain ⟨ω, κ, hκ, comm, im⟩ := exists_maps 𝒱
  obtain ⟨γ', rfl⟩ := 𝒱.e.onto.comp_left γ'
  obtain ⟨c, e⟩ := 𝒱.triple_eq H h
  obtain ⟨d, hd, dv⟩ : ∃ d ∉ y, ∀ v : T.primes, ¬ Wild v.1 → ((𝒜.P.map 𝒱.f).quot (frob v.1) - 1).det ∣ d :=
    ⟨∏ v : T.primes with ¬ Wild v.1, ((𝒜.P.map 𝒱.f).quot (frob v.1) - 1).det,
      y.primeCompl.prod_mem fun v hv => det_notMem 𝒱 free v (Finset.mem_filter.1 hv).2, fun v hv => Finset.dvd_prod_of_mem _ (by simpa)⟩
  choose β hβ using show ∀ a : T.U₀, ∃ w, 𝒱.c w = 𝒱.c d * (𝒜.P.map (𝒱.c.comp 𝒱.f)).lastTriple T a from
    fun a => lastTriple_mem (𝒜.P.map 𝒱.f) 𝒱.c dv a
  have cl := cl.map ω κ comm (im y).ge 1 (𝒱.c d * ↑c⁻¹)
  simp only [Function.comp, hκ, e, one_mul, mul_assoc, Units.inv_mul_cancel_left, ← hβ, 𝒱.σ.p_eq] at cl
  have hp : (p : 𝒱.W) ∈ 𝒱.𝔱 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  intro k
  obtain ⟨s, hs, r, m⟩ := Close.regAt (γ' := β) (le hp) cl (a := a) (by rw [one, map_one]) (by
    rwa [show β a = d * w from c_injective 𝒱 (by rw [hβ, hw, map_mul]), Ideal.mul_unit_mem_iff_mem _ w.isUnit]) x k
  exact ⟨s, hs, r, Ideal.pow_right_mono (by simpa using Ideal.mem_map_of_mem 𝒱.c hp) k m⟩

end ArtinAllFields.EisensteinContinuation₃.ContinuationLifting
