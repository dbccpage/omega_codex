import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemLemmas
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.DefectHeightLoss
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.TorsionOfCuts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP ValLat
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Gw
variable {L : Type} [Field L] [NumberField L]
def lm (K : Type) [Field K] (a : 𝓞 L) : Matrix (B L) (B L) K :=
  fun b' b => ((RingOfIntegers.basis L).repr (a * RingOfIntegers.basis L b) b' : ℤ)
structure Qd (K : Type) [Field K] {k : Type} [Field k] (ρ : 𝓞 L →+* k) (p : ℕ) : Type 1 where
  rp : FieldMatrixRepresentation K k
  q : Matrix rp.B (B L) K
  surj : Function.Surjective ρ
  int : ∀ a, q * lm K a = rp.r (ρ a) * q
  fac : ∀ a, (∀ x, ρ x = 0 → (p : 𝓞 L) ∣ a * x) → ∃ R : Matrix (B L) rp.B K, lm K a = R * q
  card : Nat.card k = p ^ card rp.B
abbrev ResidueQuotientAtPlace (v : Plc L) := Qd (Kbar v.p) v.ρ v.p.1
theorem rho_zero (v : Plc L) {x} : v.ρ x = 0 ↔ x ∈ v.I := Ideal.Quotient.eq_zero_iff_mem
theorem rho_surj (v : Plc L) : Function.Surjective v.ρ := Ideal.Quotient.mk_surjective
section
variable {p : ℕ} [Fact p.Prime] {K k J : Type} [Field K] [Field k] [Algebra (ZMod p) k] [Fintype J] [DecidableEq J]
  (β : Module.Basis J (ZMod p) k) (φ : ZMod p →+* K) (ρ : 𝓞 L →+* k)
theorem sum_repr_basis_mul_leftMul_comm (a b c) : ∑ x, φ (β.repr (ρ (RingOfIntegers.basis L x)) c) * lm K a x b =
    ∑ x, φ (Algebra.leftMulMatrix β (ρ a) c x) * φ (β.repr (ρ (RingOfIntegers.basis L b)) x) := by
  have e := congrArg φ (congrFun (Algebra.leftMulMatrix_mulVec_repr β (ρ a) (ρ (RingOfIntegers.basis L b))) c)
  rw [← map_mul, ← (RingOfIntegers.basis L).sum_repr (a * _)] at e
  simp only [mulVec, dotProduct, map_sum, map_zsmul, Finsupp.finset_sum_apply, Finsupp.smul_apply] at e
  simp only [map_mul, zsmul_eq_mul] at e
  exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans e.symm
omit [DecidableEq J] [NumberField L] in
theorem residue_sub_sum_repr_eq_zero {s : J → 𝓞 L} (hs : ∀ c, ρ (s c) = β c) (y) : ρ (y - ∑ c, (β.repr (ρ y) c).val • s c) = 0 := by
  rw [map_sub, map_sum, sub_eq_zero]
  refine (β.sum_repr (ρ y)).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [map_nsmul, hs, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
omit [DecidableEq J] in
theorem cast_additive_mul_eq_sum (f : 𝓞 L →+ ℤ) (n : J → ZMod p) (s : J → 𝓞 L) {a y} (h : (p : 𝓞 L) ∣ a * (y - ∑ c, (n c).val • s c)) :
    (f (a * y) : K) = ∑ c, (f (a * s c) : K) * φ (n c) := by
  obtain ⟨w, hw⟩ := h
  rw [mul_sub, sub_eq_iff_eq_add, ← nsmul_eq_mul, Finset.mul_sum] at hw
  rw [hw]
  simp only [mul_smul_comm, map_add, map_sum, map_nsmul]
  simp only [nsmul_eq_mul]
  push_cast
  rw [← map_natCast φ, ZMod.natCast_self, map_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm, ← map_natCast φ, ZMod.natCast_zmod_val]
end
theorem qd₀ (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k] [CharP K p] [CharP k p] [Finite k] (ρ : 𝓞 L →+* k)
    (h : Function.Surjective ρ) : ∃ (rp : FieldMatrixRepresentation K k) (q : Matrix rp.B (B L) K), (∀ a, q * lm K a = rp.r (ρ a) * q) ∧
    (∀ a, (∀ x, ρ x = 0 → (p : 𝓞 L) ∣ a * x) → ∃ R : Matrix (B L) rp.B K, lm K a = R * q) ∧ Nat.card k = p ^ card rp.B := by
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  let β := Module.finBasis (ZMod p) k
  let φ : ZMod p →+* K := ZMod.castHom dvd_rfl _
  haveI := β.index_nonempty
  choose s hs using fun c => h (β c)
  refine ⟨⟨_, φ.mapMatrix.comp (Algebra.leftMulMatrix β).toRingHom⟩, fun c b => φ (β.repr (ρ (RingOfIntegers.basis L b)) c),
    fun a => Matrix.ext fun c b => sum_repr_basis_mul_leftMul_comm β φ ρ a b c, fun a h => ⟨fun b c => ((RingOfIntegers.basis L).repr (a * s c) b : ℤ),
      Matrix.ext fun b b' => cast_additive_mul_eq_sum φ ((RingOfIntegers.basis L).coord b).toAddMonoidHom _ s (h _ (residue_sub_sum_repr_eq_zero β ρ hs _))⟩, ?_⟩
  rw [Nat.card_congr β.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
theorem qd (v : Plc L) : Nonempty (ResidueQuotientAtPlace v) := by
  haveI : Fact v.p.1.Prime := ⟨v.p.2⟩
  haveI : Finite v.k := Ideal.finiteQuotientOfFreeOfNeBot v.I fun h => by
    have := v.mem; rw [h, Ideal.mem_bot] at this; exact v.p.2.ne_zero (by exact_mod_cast this)
  have p0 : (v.p.1 : v.k) = 0 := by rw [← map_natCast v.ρ]; exact (rho_zero v).2 v.mem
  haveI : CharP v.k v.p.1 := (CharP.charP_iff_prime_eq_zero v.p.2).2 p0
  obtain ⟨rp, q, a, b, c⟩ := qd₀ v.p.1 (Kbar v.p) v.k v.ρ (rho_surj v)
  exact ⟨⟨rp, q, rho_surj v, a, b, c⟩⟩

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
section
open Classical
variable {K β β' : Type} [Field K] [Fintype β] [Fintype β'] (q : Matrix β' β K)
def bk (ι : Type) : Matrix (ι × β') (ι × β) K := fun x y => if x.1 = y.1 then q x.2 y.2 else 0
omit [Fintype κ] [Fintype β'] in
theorem block_matrix_mul_apply (t : Matrix (ι × β) κ K) (x y) : (bk q ι * t) x y = ∑ b, q x.2 b * t (x.1, b) y := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, bk]
omit [Fintype κ] [Fintype β] in
theorem mul_blockMatrix_apply (t : Matrix κ (ι × β') K) (x y) : (t * bk q ι) x y = ∑ b, t x (y.1, b) * q b y.2 := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, bk]
omit [Fintype β'] in
theorem blockMatrix_mul₃ {β'' : Type} (q' : Matrix β β'' K) : bk (q * q') ι = bk q ι * bk q' ι := by
  ext x y; rw [block_matrix_mul_apply]; by_cases e : x.1 = y.1 <;> simp [bk, e, Matrix.mul_apply]
omit [Fintype β'] in
theorem act_blockMatrix_apply {W : Type} [AddCommGroup W] [Module K W] (x : ι × β → W) (y) : act W (bk q ι) x y = ∑ b, q y.2 b • x (y.1, b) := by
  simp [act_apply, bk, Fintype.sum_prod_type, ite_smul]
theorem blockMatrix_mul_projection (E : ι → Prop) : bk q ι * pj K (fun x : ι × β => E x.1) = pj K (fun x : ι × β' => E x.1) * bk q ι := by
  ext ⟨a', c⟩ ⟨a, b⟩
  rw [block_matrix_mul_apply, mul_blockMatrix_apply]
  by_cases e : a' = a <;> simp [pj, e, ite_and]
omit [Fintype ι] in
theorem representation_diagonal_zero {k : Type} [Field k] (ρ : FieldMatrixRepresentation K k) : ρ.m (diagonal fun _ : ι => (0 : k)) = 0 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [FieldMatrixRepresentation.m]
omit [Fintype ι] in
theorem cast_integer_projection (E : ι → Prop) : intCastMatrix₂ K (PeriodBoundJetGap.Gq.pz E) = pj K E := by
  ext a b; simp [intCastMatrix₂, PeriodBoundJetGap.Gq.pz, pj]
def sc (ι : Type) (a : 𝓞 L) : Matrix (ι × B L) (ι × B L) ℤ := zM (diagonal fun _ => a)
omit [Fintype ι] in
theorem cast_scalar_eq_blockMatrix (a : 𝓞 L) : intCastMatrix₂ K (sc ι a) = bk (lm K a) ι := by
  ext x y
  by_cases e : x.1 = y.1 <;> simp [e, intCastMatrix₂, sc, zM, bk, lm]
end
variable {K : Type} [Field K] {k : Type} [Field k] {ρ : 𝓞 L →+* k} {p : ℕ} (D : Qd K ρ p)
def Qd.Q (ι : Type) : Matrix (ι × D.rp.B) (ι × B L) K := bk D.q ι
theorem Q_int (θ : Matrix κ ι (𝓞 L)) : D.Q κ * intCastMatrix₂ K (zM θ) = D.rp.m (θ.map ρ) * D.Q ι := Matrix.ext fun x y =>
  (block_matrix_mul_apply _ _ _ _).trans ((congrFun (congrFun (D.int (θ x.1 y.1)) x.2) y.2).trans (mul_blockMatrix_apply D.q (D.rp.m (θ.map ρ)) x y).symm)
open Classical in
theorem Q_sc (a : 𝓞 L) : D.Q ι * intCastMatrix₂ K (sc ι a) = D.rp.m (diagonal fun _ => ρ a) * D.Q ι := by
  rw [sc, Q_int, diagonal_map (map_zero _)]; rfl
theorem Q_fac {a : 𝓞 L} (h : ∀ x, ρ x = 0 → (p : 𝓞 L) ∣ a * x) :
    ∃ R : Matrix (ι × B L) (ι × D.rp.B) K, intCastMatrix₂ K (sc ι a) = R * D.Q ι :=
  let ⟨R, hR⟩ := D.fac a h
  ⟨bk R ι, (cast_scalar_eq_blockMatrix a).trans ((congrArg (bk · ι) hR).trans (blockMatrix_mul₃ _ _))⟩

theorem mm {R : Type} [CommRing R] {M : PP.{0} R} {μ : Type} [Fintype μ] {s : Matrix μ κ R} {t : Matrix κ ι R} {s' : Matrix μ ν R}
    {t' : Matrix ν ι R} (h : s * t = s' * t') (X : M.Sub ι) : (X.map t).map s = (X.map t').map s' := by
  rw [Sub.map_map, Sub.map_map, h]
def IsStableUnderIntegers {W : LeveledPartitionPartyModel K} (X : W.M.Sub (ι × B L)) : Prop := ∀ a, X.map (intCastMatrix₂ K (sc ι a)) ≤ X
variable {W : LeveledPartitionPartyModel K} {X Y : W.M.Sub (ι × B L)}
theorem IsStableUnderIntegers.sup (a : IsStableUnderIntegers X) (b : IsStableUnderIntegers Y) : IsStableUnderIntegers (X ⊔ Y) := fun c => (Sub.map_sup _ _ _).trans_le (sup_le_sup (a c) (b c))
theorem IsStableUnderIntegers.pj (a : IsStableUnderIntegers X) (E : ι → Prop) : IsStableUnderIntegers (W := W) (X.map (pj _ fun x => E x.1)) := fun c => by
  have := a c
  rw [cast_scalar_eq_blockMatrix] at this ⊢
  exact (mm (blockMatrix_mul_projection _ E) X).trans_le (Sub.map_mono _ this)
theorem IsStableUnderIntegers.ker (a : IsStableUnderIntegers X) : IsStableUnderIntegers (X ⊓ Sub.comap (D.Q ι) ⊥) := fun c => le_inf ((Sub.map_mono _ inf_le_left).trans (a c))
  (Sub.map_le_iff.1 ((mm (Q_sc D c) _).trans_le (by rw [Sub.map_inf_comap, inf_bot_eq, Sub.map_bot])))
theorem IsStableUnderIntegers.stable_of_stable_under_integers (a : IsStableUnderIntegers X) : D.rp.Stb (W := W) (X.map (D.Q ι)) := fun α => by
  obtain ⟨c, rfl⟩ := D.surj α
  exact (mm (Q_sc D c) X).ge.trans (Sub.map_mono _ (a c))
theorem sc_ker {c} (h : ρ c = 0) : X.map (intCastMatrix₂ K (sc ι c)) ≤ Sub.comap (D.Q ι) ⊥ :=
  Sub.map_le_iff.1 ((mm (Q_sc D c) X).trans_le (by rw [h, representation_diagonal_zero]; exact (Sub.map_zero_matrix _).le))
theorem sc_one {c} (h : ρ c = 1) : (X.map (intCastMatrix₂ K (sc ι c))).map (D.Q ι) = X.map (D.Q ι) := by
  classical
  refine (mm (Q_sc D c) X).trans ?_
  rw [h]
  exact (congrArg (Sub.map · _) (FieldMatrixRepresentation.m_one _)).trans (Sub.map_one _)

end Gw
end PeriodBoundConeSystems
