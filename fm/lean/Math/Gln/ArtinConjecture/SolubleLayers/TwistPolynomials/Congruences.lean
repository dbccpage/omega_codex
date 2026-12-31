import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Ramification
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.TwistPolynomials.GaloisInvariance
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem A_comp (f : ι' → ι) (e) : C.A L χ (w ∘ f) e = part f (C.A L χ w e) := by
  funext J; simp only [A, part, Finset.coe_image, Set.image_comp]
theorem P_comp (j : C.O →+* B) (f : ι' → ι) (e) : C.P L j χ (w ∘ f) e = part f (C.P L j χ w e) := by
  funext J; simp only [P, A_comp, part]
theorem Reg.conj (r : C.Reg L χ) (hχ : C.IsChar L χ) {g} (hg : g ∈ D.K) (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (h : ∀ x ∈ L, χ' (g * x * g⁻¹) = χ x)
    (t : ∀ i, C.Through L χ (w i)) : C.Reg L χ' ∧ (∀ i, C.Through L χ' (g • w i)) ∧ C.A L χ' (fun i => g • w i) = C.A L χ w := by
  have y : Calc.Sym D L g 1 := ⟨r.1, fun x => ⟨fun k => by
    obtain ⟨_ | m, m0, hm⟩ := Char.exists_pow_mem L g
    · exact (m0 rfl).elim
    refine (Char.conj_iff hm x).1 ?_
    clear hm m0
    induction m with
    | zero => simpa using k
    | succ m ih => rw [pow_succ']; simpa [mul_assoc] using n _ ih, n x⟩, .inl ⟨hg, rfl⟩⟩
  have k : ∀ x ∈ L, χ' (g * x * g⁻¹) = χ x ^ (1 : ℤ) := by simpa using h
  have key := fun m (z : Fin m → Place p) => y.transport (w := z) k r hχ fun T hT hR _ => ⟨∅, isPrimeSet_empty _, nofun, by
    rw [Set.union_empty]
    intro T' ψ t e
    have : ψ.comp (Cl.conj (L := L.toSubgroup) (K := L.toSubgroup) g n fun w => (t.mem w).1) = .id _ := y.ext fun x hx =>
      (congrArg ψ (Cl.conj_cl _ _ (n x hx))).trans ((t.eq _ (n x hx)).trans (zpow_one _))
    rw [← C.I.conj e L r.1 g hg n T T' t.mem hT hR, Iwasawa.push_push, this, Iwasawa.push_id]⟩
  refine ⟨(key 0 Fin.elim0 nofun nofun).1, fun i => y.through k (t i), funext₂ fun e J => ?_⟩
  obtain ⟨m, z, rep⟩ := (isPrimeSet_primesOf L.toSubgroup ((J.finite_toSet.image w).image _)).exists_reps
  choose a aJ ha using fun i => Calc.mem_primesOf.1 (rep.mem i)
  have eq : ∀ g, Fld.NormalisesLimitField L g → ∀ χ, C.A L χ (fun i => g • w i) e J = C.A L χ (fun i => g • z i) e .univ := fun g n χ => by
    refine congrArg (fun J => Classical.epsilon (C.IsCoeff L e χ J)) (Set.ext fun v => ?_)
    rw [Calc.mem_primesOf, Calc.mem_primesOf]
    exact ⟨fun ⟨i, hi, h⟩ => (rep.surj _ (Calc.mem_primesOf.2 ⟨i, hi, Place.mem_prime_self _ _⟩)).imp fun j k => ⟨by simp, Fld.tr h (n.prime k)⟩,
      fun ⟨j, _, h⟩ => ⟨_, aJ j, Fld.tr h (n.prime (ha j))⟩⟩
  rw [eq g y.nm, (key m z (fun i j ⟨g, a, b⟩ => rep.inj i j g a b) fun i =>
    let ⟨x, hx, e⟩ := ha i; e ▸ (t _).smul r.1.le_K (.inl hχ) hx).2]
  simpa using (eq 1 (fun _ => by simp) χ).symm
theorem Passes.fe (r : C.Passes L χ w) (hL : IsFld D L) (hw : Lines D L w c) (h : ∀ x ∈ L, χ' (D.c * x * D.c⁻¹) = (χ x)⁻¹) :
    C.Passes L χ' w ∧ ∀ e (J : Finset ι), C.A L χ' w e (J.image c) = (-1) ^ J.card * C.A L χ w e J := by
  have y := Calc.sym_c hL
  have k : ∀ x ∈ L, χ' (D.c * x * D.c⁻¹) = χ x ^ (-1 : ℤ) := by simpa using h
  obtain ⟨r', key⟩ := y.transport k r.reg r.twist.isChar (fun T hT hR dp => Calc.exists_inv hL r.twist.isChar r.reg.2 hT hR fun v a n =>
    (em (v ∈ D.R)).elim (fun h => (D.R_deep v h).mono hL.1.le_K) fun h => (r.twist.deep n).elim (dp v a (·.elim n h)) id) hw.distinct r.through
  obtain ⟨S, f, pt⟩ := r.twist.isChar
  obtain ⟨_, _, t⟩ := y.exists_tr' S
  replace pt := y.point k t pt
  obtain ⟨T, hT, tor⟩ := r.twist.torus
  obtain ⟨T', ψ, t⟩ := y.exists_tr' T
  refine ⟨⟨⟨⟨_, _, pt⟩, ⟨T', y.level t hT, y.all fun x hx fin => ?_⟩, fun v i => ?_⟩, r', (hw.invol hL).surjective.forall.2 fun i => ?_⟩, fun e J => ?_⟩
  · have : IsOfFinOrder (ψ _) := ψ.toMonoidHom.isOfFinOrder fin
    rw [h x hx, tor x hx (by simpa [t.eq x hx] using this), inv_one]
  · have ⟨x, hx, e⟩ := i
    exact by_contra fun n => (Calc.ram pt).stable x hx v n (e ▸ y.unr k (r.twist.unr v i))
  · obtain ⟨x, hx, e⟩ := Fld.sy (hw.conj i)
    exact e ▸ (y.through k (r.through i)).smul hL.1.le_K r'.isChar' hx
  · have := key e J
    rw [A_congr_prime (w := w ∘ c) hw.conj, A_comp] at this
    simpa [part] using this
end Ctx
end ArtinSoluble.G
