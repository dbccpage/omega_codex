import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.B3large
variable {p : ℕ} [Fact p.Prime]

section tens
variable {E E' : Cf p} [hEE : Fact (E ≤ E')]

instance algOO : Algebra (OE E) (OE E') := (LocalLiftingRing.inc hEE.out).toAlgebra

theorem algebraMap_integers_apply (o : OE E) : algebraMap (OE E) (OE E') o = LocalLiftingRing.inc hEE.out o := rfl

instance instIsScalarTowerSubtypeQlMemSubringOE : IsScalarTower (OE E) (OE E') (Ql p) := .of_algebraMap_eq fun _ => rfl

theorem module_finite_integers_extension (fd : FiniteDimensional ℚ_[p] E) (fd' : FiniteDimensional ℚ_[p] E') :
    Module.Finite (OE E) (OE E') := by
  have := LocalLiftingRing.complO fd (a := (p : OE E)) (by simpa using LocalLiftingRing.l_ne) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have := LocalLiftingRing.complO fd' (a := algebraMap (OE E) (OE E') p) (by simpa using LocalLiftingRing.l_ne)
    (by simpa using LocalLiftingRing.norm_l)
  obtain ⟨s, hs⟩ := LocalLiftingRing.net fd' (norm_pos_iff.2 (LocalLiftingRing.l_ne (l := p)))
  exact LocalLiftingRing.A.fin_of (p : OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h => ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (LocalLiftingRing.dvd_of_norm (by simpa using LocalLiftingRing.l_ne) (by simpa using h.2.le))⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra

abbrev TT (B : CompleteNoetherianLocalAlgebra E) : Type := OE E' ⊗[OE E] B.R

variable (fd : FiniteDimensional ℚ_[p] E) (fd' : FiniteDimensional ℚ_[p] E')
include fd fd'

theorem tt_fin (B : CompleteNoetherianLocalAlgebra E) : Module.Finite B.R (TT (E' := E') B) := by
  have := module_finite_integers_extension fd fd'
  exact .equiv (Algebra.TensorProduct.commRight (OE E) B.R (OE E')).toLinearEquiv

theorem tt_noeth (B : CompleteNoetherianLocalAlgebra E) : IsNoetherianRing (TT (E' := E') B) := by
  have := tt_fin fd fd' B
  exact Algebra.FiniteType.isNoetherianRing B.R _

def MM (B : CompleteNoetherianLocalAlgebra E) : Ideal (TT (E' := E') B) :=
  (maximalIdeal (OE E')).map (algebraMap _ (TT (E' := E') B)) ⊔
    (maximalIdeal B.R).map (algebraMap B.R (TT (E' := E') B))

omit fd fd' in
theorem tt_res (B : CompleteNoetherianLocalAlgebra E) : ∀ t : TT (E' := E') B, ∃ o : OE E', t - algebraMap _ _ o ∈ MM B := fun t => by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by convert add_mem ha hb using 1; rw [map_add]; ring⟩
  | tmul a r =>
    obtain ⟨o, ho⟩ := B.res r
    refine ⟨o • a, Ideal.mem_sup_right ?_⟩
    convert ((maximalIdeal B.R).map (algebraMap B.R (TT (E' := E') B))).mul_mem_left (a ⊗ₜ 1)
      (Ideal.mem_map_of_mem _ ho) using 1
    change _ - (o • a) ⊗ₜ 1 = (a ⊗ₜ 1) * (1 ⊗ₜ _)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]

omit fd fd' in
theorem tt_rad (B : CompleteNoetherianLocalAlgebra E) : MM (E' := E') B ≤ ((maximalIdeal B.R).map (algebraMap B.R (TT (E' := E') B))).radical :=
  sup_le (Ideal.map_le_iff_le_comap.2 fun o ho => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (LocalLiftingRing.l_ne (l := p))) (LocalLiftingRing.mem_lam.1 ho)
    obtain ⟨c, hc⟩ := LocalLiftingRing.dvd_of_norm (a := (p : OE E')) (b := o ^ N) (by simpa using LocalLiftingRing.l_ne)
      (by simpa using hN.le)
    refine ⟨N, ?_⟩
    rw [← map_pow, hc, map_mul, map_natCast, ← map_natCast (algebraMap B.R (TT (E' := E') B))]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (LocalLiftingRing.A.l_mem B))) Ideal.le_radical

theorem tt_nontriv (B : CompleteNoetherianLocalAlgebra E) : Nontrivial (TT (E' := E') B) := by
  let : Algebra (OE E) (kl p) := (rs E).toAlgebra
  exact (Algebra.TensorProduct.productMap (R := OE E) (S := kl p) ⟨rs E', fun _ => rfl⟩
    ⟨LocalLiftingRing.A.rr B, LocalLiftingRing.A.residueMap_algebraMap₃ B⟩).domain_nontrivial

theorem tt_key (B : CompleteNoetherianLocalAlgebra E) (N : Ideal (TT (E' := E') B)) (hN : N.IsMaximal) : N = MM B := by
  have := tt_fin fd fd' B
  have h1 : (maximalIdeal B.R).map (algebraMap B.R (TT (E' := E') B)) ≤ N :=
    Ideal.map_le_iff_le_comap.2 (eq_maximalIdeal
      (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := B.R) N)).ge
  have h2 : MM B ≤ N := (tt_rad B).trans (hN.isPrime.radical_le_iff.2 h1)
  refine le_antisymm (fun t ht => ?_) h2
  obtain ⟨o, ho⟩ := tt_res B t
  have h3 : o ∈ maximalIdeal (OE E') := fun hu => hN.ne_top
    (N.eq_top_of_isUnit_mem (by simpa using N.sub_mem ht (h2 ho)) (hu.map (algebraMap _ _)))
  simpa using (MM B).add_mem ho (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h3))

theorem tt_local (B : CompleteNoetherianLocalAlgebra E) : IsLocalRing (TT (E' := E') B) := by
  have := tt_nontriv fd fd' B
  obtain ⟨N, hN⟩ := Ideal.exists_maximal (TT (E' := E') B)
  exact .of_unique_max_ideal ⟨N, hN, fun N' h' => (tt_key fd fd' B _ h').trans (tt_key fd fd' B _ hN).symm⟩

def baseChangeCompleteLocal (B : CompleteNoetherianLocalAlgebra E) : CompleteNoetherianLocalAlgebra E' :=
  have := tt_noeth fd fd' B
  have := tt_local fd fd' B
  have e : maximalIdeal (TT (E' := E') B) = MM B := tt_key fd fd' B _ (maximalIdeal.isMaximal _)
  { R := TT (E' := E') B
    complete := by
      have := B.complete
      have := tt_fin fd fd' B
      have : IsPrecomplete ((maximalIdeal B.R).map (algebraMap B.R (TT (E' := E') B))) (TT (E' := E') B) :=
        IsPrecomplete.map_algebraMap_iff.2 (LocalLiftingRing.A.prec_fin _)
      obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (tt_rad (E' := E') B) (Ideal.fg_of_isNoetherianRing _)
      have : IsPrecomplete (maximalIdeal (TT (E' := E') B)) (TT (E' := E') B) :=
        e ▸ LocalLiftingRing.prec_cof k ((Ideal.pow_le_pow_right k.le_succ).trans hk) le_sup_right
      exact ⟨⟩
    lam := fun o ho => e ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (LocalLiftingRing.mem_lam.2 ho))
    res := e ▸ tt_res (E' := E') B }

theorem tens_max (B : CompleteNoetherianLocalAlgebra E) (b : B.R) (hb : b ∈ maximalIdeal B.R) :
    (algebraMap B.R (TT (E' := E') B) b : (baseChangeCompleteLocal (E' := E') fd fd' B).R) ∈ maximalIdeal (baseChangeCompleteLocal (E' := E') fd fd' B).R := by
  have := tt_local fd fd' B
  have e : maximalIdeal (TT (E' := E') B) = MM B := tt_key fd fd' B _ (maximalIdeal.isMaximal _)
  show _ ∈ maximalIdeal (TT (E' := E') B)
  rw [e]; exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hb)

omit fd fd' in
theorem tens_alg (B : CompleteNoetherianLocalAlgebra E) (o : OE E) :
    algebraMap B.R (TT (E' := E') B) (algebraMap (OE E) B.R o) =
      algebraMap (OE E') (TT (E' := E') B) (LocalLiftingRing.inc hEE.out o) := by
  show (1 : OE E') ⊗ₜ[OE E] algebraMap (OE E) B.R o = LocalLiftingRing.inc hEE.out o ⊗ₜ[OE E] (1 : B.R)
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

omit fd fd' in
def ptT (B : CompleteNoetherianLocalAlgebra E) (x : B.R →ₐ[OE E] OE E) : TT (E' := E') B →ₐ[OE E'] OE E' :=
  Algebra.TensorProduct.lift (Algebra.ofId (OE E') (OE E')) ((Algebra.ofId (OE E) (OE E')).comp x)
    fun _ _ => Commute.all _ _

omit fd fd' in
theorem tensorPoint_algebraMap (B : CompleteNoetherianLocalAlgebra E) (x : B.R →ₐ[OE E] OE E) (b : B.R) :
    ptT B x (algebraMap B.R (TT (E' := E') B) b) = LocalLiftingRing.inc hEE.out (x b) := by
  show ptT B x ((1 : OE E') ⊗ₜ b) = _
  rw [ptT, Algebra.TensorProduct.lift_tmul]
  simp [algebraMap_integers_apply]

end tens
end ArtinGaloisProofs.B3large
