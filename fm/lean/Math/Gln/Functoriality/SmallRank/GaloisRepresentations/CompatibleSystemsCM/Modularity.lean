import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G TotallyRealModularity.ResidualCompatibleSystem
noncomputable section
namespace DerivedPatching.CompatibleSystemTheoremCM
variable {l : ℕ} [Fact l.Prime]

def SystemMemberProperties (F M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l]) (r : G → GL (Fin 2) ℤ_[l]) : Prop :=
  DworkFamily.St.IsRep F (FontaineMazurStatements.ext r) ∧ (∀ g ∈ DworkFamily.St.Gal F, (FontaineMazurStatements.ext r g).val.det * DworkFamily.St.eps l g = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → (l : Zb) ∉ P → (∀ g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal F, r g = 1) ∧
      ∀ s, DworkFamily.St.IsFrob F P s → (FontaineMazurStatements.ext r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P))) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, DworkFamily.St.Ind j P →
      DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) ∧
      DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) ∧
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) 1 {0, 1}

variable {F M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {r : G → GL (Fin 2) ℤ_[l]}

theorem isRep_of_systemMemberProperties (h : SystemMemberProperties F M a B lam r) : IsRep (Gal F) (repOverIntegralClosure r) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · have e : r (x * y) = r x * r y := generalLinearGroup_map_jq_injective (by rw [map_mul]; exact h.1.1 x hx y hy)
    show Matrix.GeneralLinearGroup.map _ _ = _
    rw [e, map_mul]; rfl
  · rw [gen_ext]; exact h.1.2

theorem mb1 (h : SystemMemberProperties F M a B lam r) (fd : FiniteDimensional ℚ F) : CrystallineSystemMemberOddWeight 1 F M a B lam r := by
  refine ⟨isRep_of_systemMemberProperties h, fun g hg => jq_injective ?_, fun P hP off hl => ⟨(h.2.2.1 P hP off hl).1, fun φ hφ =>
    (algebraMap ℚ_[l] (Ql l)).injective ((ext_tr r _).symm.trans ((h.2.2.1 P hP off hl).2 φ hφ))⟩, fun P hP hl => ?_⟩
  · rw [map_mul, map_pow, pow_one, map_one, ← ext_det]; exact h.2.1 g hg
  · have hloc : PadicHodge.Loc l F P (repOverIntegralClosure r) := ⟨fd, hP, hl, fun x hx y hy => (isRep_of_systemMemberProperties h).1 x hx.2 y hy.2,
      (isRep_of_systemMemberProperties h).2.mono fun x hx => hx.2⟩
    have e : ∀ j, PadicHodge.localPullbackRep j (repOverIntegralClosure r) = DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r) := fun j => funext fun γ => congrFun (gen_ext r) _
    refine ⟨⟨hloc, fun j hj => ?_⟩, hloc, fun j hj => ?_⟩
    · rw [e]; exact (h.2.2.2 P hP hl j hj).1
    · rw [e]; exact (h.2.2.2 P hP hl j hj).2

theorem geometric_of_systemMemberProperties (h : SystemMemberProperties F M a B lam r) : ModularityOverCMFields.WithoutGenericity.IsCrystallineWeightsZeroOne F (repOverIntegralClosure r) := by
  refine ⟨by rw [adjoin_eta_dense_ext]; exact h.1, ⟨insert l B, fun P hP off g hg => ?_⟩, fun g hg => ?_, fun P hP hl j hj => ?_⟩
  · have o1 : DworkFamily.St.Off B P := fun p hp pp => off p (Finset.mem_insert_of_mem hp) pp
    have o2 : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) Fact.out
    show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [(h.2.2.1 P hP o1 o2).1 g hg, map_one]
  · rw [adjoin_eta_dense_ext]; exact h.2.1 g hg
  · rw [adjoin_eta_dense_ext]; exact ⟨(h.2.2.2 P hP hl j hj).1, (h.2.2.2 P hP hl j hj).2.2⟩

theorem ram_bound {t : ℂ} {q : ℕ} (q0 : 0 < q)
    (h : ∀ α : ℂ, α ^ 2 - t * α + (q : ℂ) = 0 → ‖α‖ = √(q : ℝ)) : ∃ x : ℝ, t = x ∧ x ^ 2 ≤ 4 * (q : ℝ) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * q) (n := 2) two_pos
  have a1 := h ((t + s) / 2) (by linear_combination hs / 4)
  have a2 := h ((t - s) / 2) (by linear_combination hs / 4)
  generalize hα : (t + s) / 2 = α at a1
  generalize hβ : (t - s) / 2 = β at a2
  have sq : ((q : ℝ) : ℂ) = (q : ℂ) := by simp
  have nα : ((‖α‖ : ℝ) : ℂ) ^ 2 = q := by
    rw [a1, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), sq]
  have cα : α * (starRingEnd ℂ) α = q := by rw [Complex.mul_conj', nα]
  have eb : α * β = q := by subst hα hβ; linear_combination -hs / 4
  have α0 : α ≠ 0 := fun e => by
    rw [e, zero_mul] at eb
    exact (Nat.cast_ne_zero.2 q0.ne') eb.symm
  have e2 : β = (starRingEnd ℂ) α := mul_left_cancel₀ α0 (eb.trans cα.symm)
  have et : t = α + β := by subst hα hβ; ring
  refine ⟨2 * α.re, by rw [et, e2, Complex.add_conj], ?_⟩
  have : α.re ^ 2 + α.im ^ 2 = q := by
    have := Complex.sq_norm α
    rw [Complex.normSq_apply, a1, Real.sq_sqrt (by positivity)] at this
    linarith
  nlinarith [sq_nonneg α.im]

theorem off_of {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : (p : Zb) ∈ P) : (q : Zb) ∉ P := fun h2 => by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 ne)
  have e2 : (u : Zb) * p + v * q = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (e2 ▸ P.add_mem (P.mul_mem_left _ h) (P.mul_mem_left _ h2)))

theorem q_pos [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) : 0 < DworkFamily.St.qN F P := by
  have ne : P.under (𝓞 F) ≠ ⊥ := by
    have := (WeilDeligneTheory.ptP F inferInstance P hP).ov
    exact this ▸ (WeilDeligneTheory.ptP F inferInstance P hP).v.ne_bot
  exact Nat.pos_of_ne_zero fun e => ne (Ideal.absNorm_eq_zero_iff.1 (show Ideal.absNorm (P.under (𝓞 F)) = 0 from e))
end DerivedPatching.CompatibleSystemTheoremCM
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G TotallyRealModularity.ResidualCompatibleSystem DerivedPatching.CompatibleSystemTheoremCM
noncomputable section
namespace DerivedPatching.K

theorem sysOfM : DerivedPatching.K.SysOf := by
  intro hF D Mu Two Gn F M N _ _ _ _ a B b hint hpure hnot hsys σ
  have fdF : FiniteDimensional ℚ F := inferInstance
  have fdM : FiniteDimensional ℚ M := inferInstance
  have fdN : FiniteDimensional ℚ N := inferInstance
  have sys : ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ r, SystemMemberProperties F M a B lam r :=
    fun l _ lam hl sp => hsys l lam hl sp
  have dat : Dat F M N a B b := ⟨⟨inferInstance, inferInstance⟩, fdM, fdN, hint, hpure, fun l _ lam hl sp => by
    obtain ⟨r, h⟩ := sys l lam hl sp
    exact ⟨r, mb1 h fdF⟩⟩
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)).1 (N ⊔ (F ⊔ M)) B (fd_sup fdN (fd_sup fdF fdM))
  by_cases H : ∀ b' : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]), b' < l ∧ SplC l F ∧
      (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧ MemberResiduallyReducible F M a B l lam
  · obtain ⟨B', Φ, μ, al⟩ := Mu F M N a B b c dat H
    exact Or.inr (Two F M N a B B' b Φ μ dat al σ)
  left
  obtain ⟨b1, h1⟩ := not_forall.1 H
  obtain ⟨b2, h2⟩ := D F M N a B b dat fun ⟨K, q, B', h⟩ => hnot ⟨K, q.le, by
    have := q.fd
    exact (relfinrank_eq q.le).1.trans (TotallyRealModularity.StableLatticeIwasawa.relIndex_gal_eq_two q), B', h⟩
  obtain ⟨b3, h3⟩ := Gn F M N a B b dat
  obtain ⟨C, hC⟩ := hF
  obtain ⟨l, hl, hlb, hsp, hcl⟩ := hc (b + b1 + b2 + b3 + C)
  have fl : Fact l.Prime := ⟨hl⟩
  have s1 : SplC l N := fun P x y => (hsp P x y).trans (Gal_anti le_sup_left)
  have s2 : SplC l F := fun P x y => (hsp P x y).trans (Gal_anti (le_sup_left.trans le_sup_right))
  have s3 : SplC l M := fun P x y => (hsp P x y).trans (Gal_anti (le_sup_right.trans le_sup_right))
  obtain ⟨lam⟩ := TotallyRealModularity.ResidualImagePowerSums.ex_lam fdM s3
  obtain ⟨r, sy⟩ := sys l lam (by omega) s1
  have mb := mb1 sy fdF
  have fu := (h2 l lam (by omega) s2 r mb).resolve_right fun borel₂ => h1 ⟨l, fl, lam, by omega, s2, hcl, borel₂⟩
  obtain ⟨ι₀⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨θ, hθ⟩ := AutomorphicRepresentationsGL.aut_ext (ι₀.toRingHom.comp ((algebraMap ℚ_[l] (Ql l)).comp lam)) σ
  have ea : ∀ P, (ι₀.trans θ).toRingHom (algebraMap ℚ_[l] (Ql l) (lam (a P))) = σ (a P) := fun P => hθ (a P)
  obtain ⟨φ, cusp, inf, B', hB'⟩ := hC l F (ι₀.trans θ) (repOverIntegralClosure r) (by omega) s2 (geometric_of_systemMemberProperties sy) (large_of fu)
    (h3 l lam (by omega) r mb) fun B₀ => by
      obtain ⟨p, hp1, pp⟩ := Nat.exists_infinite_primes (B₀.sup id + B.sup id + l + 1)
      obtain ⟨P, hP, hpP⟩ := AutomorphyLiftingStatement.exists_over pp
      have off : ∀ A : Finset ℕ, A.sup id < p → DworkFamily.St.Off A P := fun A hA q hq qp =>
        off_of pp qp (fun e => by
          have := Finset.le_sup (f := id) hq
          simp only [id] at this
          omega) hP hpP
      have hlP : (l : Zb) ∉ P := off_of pp hl (by omega) hP hpP
      have oB := off B (by omega)
      refine ⟨P, hP, off B₀ (by omega), fun s hs => ?_⟩
      obtain ⟨x, hx, hx2⟩ := ram_bound (q_pos hP) (hpure P hP oB σ)
      refine ⟨x, ?_, hx2⟩
      rw [adjoin_eta_dense_ext, (sy.2.2.1 P hP oB hlP).2 s hs, ← hx]
      exact ea P
  refine ⟨φ, cusp, fun τ => by simpa only [Nat.cast_one] using inf τ, insert l (B' ∪ B), fun P v hP off hv => ?_⟩
  have oB' : DworkFamily.St.Off B' P := fun p hp pp => off p (by simp [hp]) pp
  have oB : DworkFamily.St.Off B P := fun p hp pp => off p (by simp [hp]) pp
  have hl' : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) fl.out
  obtain ⟨A, sat, hcp⟩ := hB' P v hP oB' hv
  obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.1 sat.1
  refine ⟨α, β, sat, ?_⟩
  obtain ⟨s, hs⟩ := EllipticTateModule.ine.2.2.1 F P fdF hP
  have c := hcp s hs
  have et : (AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P)) := by
    rw [adjoin_eta_dense_ext]; exact (sy.2.2.1 P hP oB hl').2 s hs
  have ed : (AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) s⁻¹).val.det = ((normOfPlaceUnder F P ^ 1 : ℕ) : Ql l) := by
    rw [adjoin_eta_dense_ext, ext_det, det_frob fdF mb hP hl' hs, map_natCast]
  have qe : RamanujanSelberg.q v = (normOfPlaceUnder F P : ℝ) := by
    show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) = _
    rw [hv]; rfl
  have q0 : ((normOfPlaceUnder F P : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (q_pos (F := F) hP).ne'
  have hs2 : ((Real.sqrt (RamanujanSelberg.q v) : ℝ) : ℂ) ^ 2 = (normOfPlaceUnder F P : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by rw [qe]; positivity), qe]; simp
  rw [Matrix.charpoly_fin_two, et, ed] at c
  generalize ((Real.sqrt (RamanujanSelberg.q v) : ℝ) : ℂ) = w at c hs2 ⊢
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, ea, map_natCast] at c
  have e0 := congrArg (Polynomial.eval 0) c
  have e1 := congrArg (Polynomial.eval 1) c
  simp at e0 e1
  have Q0 : w ^ 2 ≠ 0 := by rw [hs2]; exact q0
  refine ⟨mul_left_cancel₀ Q0 ?_, ?_⟩
  · linear_combination -e0 - hs2
  · linear_combination e1 - e0
end DerivedPatching.K
end
end
