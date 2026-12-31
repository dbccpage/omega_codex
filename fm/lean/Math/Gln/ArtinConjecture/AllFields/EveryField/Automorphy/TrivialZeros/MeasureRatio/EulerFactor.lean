import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Taylor.MeasureSeries
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.Line
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.Primitivity
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.Eigenvalues
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} [Fact (7 ≤ p)]
  {σ : Site k u} {a : CommonLineData N σ} {τ : Line k S}
open IsLocalRing
open Iwasawa (of push IsPrimitive)
open An.MeasureTaylorSeries (tay)
local notation "𝐙" => Multiplicative ℤ_[p]

theorem prim (τ : Line k S) {T} (e : τ.T = T) (l : T.LevelClassGroup →ₜ* 𝐙) (one : (l (T.toCl (frob τ.q.1))).toAdd = 1) {γ : T.LevelClassGroup →ₜ* 𝐙}
    (h : IsPrimitive (push _ γ (MC.Xi D.B k.t k.j (1 : MatRep D.K.G Unit O) T))) : IsPrimitive (MC.Xi D.B k.t k.j (1 : MatRep D.K.G (Fin 1) O) τ.T') := by
  subst e
  obtain ⟨n, h, ne⟩ := ((RetractionPrimitivity.prim_line γ l (.inl h)).and (Nat.cast_injective.tendsto_cofinite.eventually (eventually_cofinite_ne (-(γ (τ.T.toCl (frob τ.q.1))).toAdd)))).exists
  have := RetractionPrimitivity.prim_up (RetractionPrimitivity.small_one τ.ne) (RetractionPrimitivity.prim_rep h (.id O) (RetractionPrimitivity.small_one (ι := Fin 1) τ.ne)) τ.le'.le fun v m f => ne <| by
    obtain rfl := Finset.mem_singleton.1 (τ.new.le (by convert m))
    simpa [one, eq_neg_iff_add_eq_zero] using congrArg Multiplicative.toAdd f.eq_one'
  exact this.of_push _

theorem exists_nu (τ : Line k S) {E : Scal O} {R : ArtinLocalAlgebra E.κ} {Q : Polynomial R} {α} (s : Simple Q α) : ∃ ν : 𝐙 →* R, IsCont E.Λ ν ∧
    R.r (ν (.ofAdd 1)) = (if k.dual then algebraMap _ E.κ α else (algebraMap _ E.κ α)⁻¹) ∧ ∀ g, τ.twist 1 Q α g = ν (τ.lam g) := by
  obtain ⟨c, ker, -, rt⟩ := (τ.twist_eq_iff (χ := 1) (fun _ => by simp) s _).1 rfl
  generalize τ.twist 1 Q α = ψ at *
  obtain ⟨i, e⟩ := IsFiniteZpModule.exists_zpow (p := p) (τ.T'.toCl (frob τ.q.1))
  have (z : 𝐙) : τ.lam (i z) = z := Multiplicative.toAdd.injective <| (RetractionPrimitivity.hom_lin (τ.lam.comp i).toMonoidHom z).trans <| by
    change _ * (τ.lam (i _)).toAdd = _; rw [e, τ.lam_frob, mul_one]
  refine ⟨ψ.comp i.toMonoidHom, c.comp (map_continuous i), ?_, fun g => ?_⟩
  · change R.r (ψ (i _)) = _; rw [e, ← rt]; split_ifs
    exacts [rfl, eq_inv_of_mul_eq_one_left (by simp only [← map_mul, mul_inv_cancel, map_one])]
  replace ker := ker (τ.T'.out (g / i (τ.lam g)))
  rw [τ.T'.toCl_out, map_div, this, div_self', MonoidHom.one_apply, Units.val_one, map_one] at ker
  conv_lhs => rw [← div_mul_cancel g (i (τ.lam g)), map_mul, ker rfl, one_mul]
  rfl

section
open Polynomial
variable {Λ : Type} [CommRing Λ] [IsDomain Λ] {α β : Λ}

theorem factor {f : Λ[X]} (h : f.rootMultiplicity α = 1) : ∃ Q : Λ[X], f = (X - .C α) * Q ∧ Q.eval α ≠ 0 := by
  simpa [h, dvd_iff_isRoot] using f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (by rintro rfl; simp at h) α

theorem simple {E : Scal O} {R : ArtinLocalAlgebra E.κ} (x : Tay E (PlainUniversalRingEmpty O D n) R) (q : TamePrime D.K) {α} (sm : α - 1 ∈ maximalIdeal E.Λ)
    (h : (RetractionPrimitivity.mx x.pt (frob q.1)).charpoly.rootMultiplicity α = 1) : Simple (x.sol.dat.Q q) α := by
  obtain ⟨Q, h, ne⟩ := factor h
  have e : (x.sol.dat.Q q).map (R.r : R →+* E.κ) = ((RetractionPrimitivity.mx x.pt (frob q.1)).charpoly.comp (X + 1)).map (algebraMap _ _) := by
    rw [show x.sol.dat.Q q = _ from (NearRatio.xQ_eq_map_dat_Q (q := q) x.f).symm.trans (RetractionPrimitivity.xQ_eq_charpoly_comp x.f q)]
    simp only [map_comp, ← Matrix.charpoly_map, RetractionPrimitivity.map_pointMatrix]; simp only [RingHom.coe_coe, x.res, Polynomial.map_add, map_X, Polynomial.map_one]
  have key {f : R[X]} {g : E.Λ[X]} (e : f.map (R.r : R →+* E.κ) = g.map (algebraMap _ _)) : R.r (f.eval (algebraMap _ R α - 1)) = algebraMap _ _ (g.eval (α - 1)) := by
    rw [← eval_map_apply (algebraMap E.Λ E.κ), ← e]
    exact (eval_map_apply (R.r : R →+* E.κ) _).symm.trans (by simp [IsScalarTower.algebraMap_apply E.Λ E.κ R])
  have d := congrArg derivative e
  rw [derivative_map, derivative_map] at d
  exact ⟨sm, by rw [key e]; simp [h], by rw [key d]; simpa [h]⟩

theorem factor_rev (ρ : MatRep D.K.G (Fin (n + 1)) Λ) {x : D.K.G → Mat n Λ} (e : ∀ g, ρ g = k.rep x g) {g} (h : (x g).charpoly.rootMultiplicity α = 1)
    (b : if k.dual then β = α else β * α = 1) : ∃ Q : Λ[X], (ρ g).charpolyRev = (X - .C β) * Q ∧ Q.eval β ≠ 0 := by
  obtain ⟨Q, h, ne⟩ := factor h
  split_ifs at b with d
  · have u : ρ g * (x g)ᵀ = 1 := by rw [← map_one ρ, ← mul_inv_cancel g, map_mul, e g⁻¹, Kind.rep, if_pos d, inv_inv]
    refine ⟨Q * .C (-ρ g).det, ?_, by rw [eval_mul, eval_C, b]; exact mul_ne_zero ne (Matrix.det_ne_zero_of_right_inverse ((neg_mul_neg ..).trans u))⟩
    rw [b, ← mul_assoc, ← h, ← Matrix.charpoly_transpose, mul_comm, RingHom.map_det, Matrix.charpoly, ← Matrix.det_mul, Matrix.charmatrix, mul_sub, ← map_mul, neg_mul, u, Matrix.charpolyRev,
      map_neg, map_neg, map_one, neg_mul, neg_sub_neg, Matrix.smul_eq_mul_diagonal]; rfl
  let _ : Invertible α := ⟨β, b, (mul_comm ..).trans b⟩
  refine ⟨.C (-α) * Q.reverse, ?_, by rw [eval_mul, eval_C]; exact mul_ne_zero (neg_ne_zero.2 (right_ne_zero_of_mul_eq_one b)) (mt (eval₂_reverse_eq_zero_iff (.id Λ) α Q).1 ne)⟩
  rw [e, Kind.rep, if_neg d, ← Matrix.reverse_charpoly, h, reverse_mul_of_domain, ← mul_assoc, sub_mul, ← C_mul, mul_neg, b, sub_eq_add_neg, ← C_neg, reverse_add_C]
  congr 1; simp [reverse]; ring

theorem tay_euler [CA.IsCNL Λ] [PComplete p Λ] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (hβ : algebraMap Λ (𝕆 Λ) β - 1 ∈ maximalIdeal _)
    {ρ : MatRep D.K.G (Fin (n + 1)) Λ} {Q} (h : (ρ (frob τ.q.1)).charpolyRev = (X - .C β) * Q) {T} (e : τ.T = T) (π : T.LevelClassGroup →ₜ* G × 𝐙) (fr : π (T.toCl (frob τ.q.1)) = (1, .ofAdd 1))
    (Θ : MC.Sys D.K Λ) (norm : MC.down τ.le'.le (Θ τ.T') = MC.euler ρ τ.T τ.T' * Θ τ.T) :
    (tay p G hβ (push _ (π.comp (RetractionPrimitivity.low (e.ge.trans τ.le'.le))) (Θ τ.T'))).coeff 1 = Q.eval β • (tay p G hβ (push _ π (Θ T))).coeff 0 := by
  subst e
  obtain ⟨Q', k⟩ := X_sub_C_dvd_sub_C_eval (a := β) (p := Q)
  have key {W : Type} [CommRing W] [Algebra Λ W] (y : W) : (1 - y • (algebraMap Λ W).mapMatrix (ρ (frob τ.q.1))).det =
      (y - algebraMap Λ W β) * ((y - algebraMap Λ W β) * aeval y Q' + algebraMap Λ W (Q.eval β)) := by
    trans aeval y (ρ (frob τ.q.1)).charpolyRev
    · rw [Matrix.charpolyRev, AlgHom.map_det, map_sub, map_one]; congr 2; ext; simp [mul_comm y]
    · rw [h, map_mul, congrArg (aeval y) (eq_add_of_sub_eq k)]; simp only [map_mul, map_add, map_sub, aeval_X, aeval_C]
  have v : tay p G hβ (push _ π (of (𝕆 Λ) (τ.T.toCl (frob τ.q.1)) - algebraMap Λ _ β)) = .X := by
    rw [map_sub (push _ π), Iwasawa.push_of, fr, IsScalarTower.algebraMap_apply Λ (𝕆 Λ) (MC.𝔸 Λ τ.T.LevelClassGroup), AlgHom.commutes]; exact An.MeasureTaylorSeries.tay_var hβ
  rw [← Iwasawa.push_push, show push _ (RetractionPrimitivity.low τ.le'.le) (Θ τ.T') = _ from norm, TrivialZeroProductFormula.euler_eq, key, IsScalarTower.algebraMap_apply Λ (𝕆 Λ) (MC.𝔸 Λ τ.T.LevelClassGroup) (Q.eval β)]
  simp only [map_mul (push _ π), map_add, RingHom.map_mul, v, AlgHom.commutes, mul_assoc, PowerSeries.coeff_succ_X_mul, add_mul, PowerSeries.coeff_zero_X_mul, zero_add]
  rw [← An.MeasureTaylorSeries.inl_alg, An.MeasureTaylorSeries.tay_inl, PowerSeries.coeff_C_mul, ← Algebra.smul_def, algebraMap_smul]
end

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
