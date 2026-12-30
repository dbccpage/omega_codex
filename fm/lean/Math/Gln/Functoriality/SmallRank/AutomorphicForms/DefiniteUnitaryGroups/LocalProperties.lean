import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup
section
variable (n : ℕ) {E : Type} [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E))

structure Setup where
  F : Frame n B C S
  Q : Hk F
  L : ∀ w ∈ S, LocDiv n B w
  D : Datum B n C S
  N : ReducedNormProperties n E B
  H : FrameFacts F
  fc : ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ k ∈ F.K, x = γ * a * k
  fs : ∀ x : FiniteAdelicUnitaryGroup₄ B C, {k | k ∈ F.K ∧ x * k * x⁻¹ ∈ RationalPoints B C}.Finite
  hyp : ∀ w, conjPlace E w = w → HypFacts n B C w
  unr : ∀ w : Pl E, conjPlace E w = w → IsUnramifiedOverRat w
  ns : ∀ y : Ad E, y * C.c y = 1 → (∃ g : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y) ∧
    ((∀ w, Valued.v (y w) = 1) → ∃ g ∈ F.K, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y)
  nc : ∀ w ∉ S, conjPlace E w ≠ w →
    ¬ IsCompact {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1}

variable {n B C S}
theorem mkSetup (T : DefiniteUnitaryStatements) (hn : n.Prime) (h2 : n ≠ 2) (D : Datum B n C S)
    (unr : ∀ w : Pl E, conjPlace E w = w → IsUnramifiedOverRat w) : Nonempty (Setup n B C S) := by
  have N := T.reducedNorm₂ n E B hn.pos D.central D.dim
  have L : ∀ w ∈ S, Nonempty (LocDiv n B w) := fun w hw => T.div n E B w hn D.central D.dim N (D.div w hw)
  have hy : ∀ w, conjPlace E w = w → HypFacts n B C w := fun w hw =>
    T.hyp n E B C w (hn.odd_of_ne_two h2) N hw (unr w hw) (D.split w fun h => (D.spl w h).1 hw)
  obtain ⟨F⟩ := T.frame n E B C S hn.pos D N L fun w hw => (hy w hw).ex
  have H := T.facts n E B C S F
  obtain ⟨⟨Q⟩, a, b⟩ := T.hk n E B C S F hn.two_le D N H (T.spl n E B) L hy
  obtain ⟨c, d⟩ := T.fin n E B C S F hn.pos D N H
  exact ⟨⟨F, Q, fun w hw => (L w hw).some, D, N, H, c, d, hy, unr, a, b⟩⟩

variable (Z : Setup n B C S)
theorem Setup.unit_of_K {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ Z.F.K) {u : Pl E} (hu : u ∈ S) :
    Valued.v (reducedNorm₂ n (Ew E u) (prG C u g : LocalAlgebraAt B u)) = 1 := by
  have a := (Z.F.O_div u hu _).1 ((Z.H.mem_K _).1 hg u)
  have b := (Z.F.O_div u hu _).1 ((Z.H.mem_K _).1 (inv_mem hg) u)
  have c : Valued.v (reducedNorm₂ n (Ew E u) (prG C u g : LocalAlgebraAt B u)) *
      Valued.v (reducedNorm₂ n (Ew E u) (prG C u g⁻¹ : LocalAlgebraAt B u)) = 1 := by
    rw [← map_mul, ← Z.N.mul, ← Units.val_mul, ← map_mul]; simp [Z.N.one]
  exact le_antisymm a (by
    by_contra! h
    exact (mul_lt_one_of_lt_of_le h b).ne c)

theorem Setup.KD_eq_inf_Gv {u : Pl E} (hu : u ∈ S) :
    LocalReducedNormUnitSet B n C u = (Z.F.K ⊓ LocalUnitarySubgroup₂ B C u : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  ext g
  refine ⟨fun ⟨h1, h2⟩ => ⟨(Z.H.mem_K _).2 fun w => ?_, h1⟩, fun h => ⟨h.2, Z.unit_of_K h.1 hu⟩⟩
  by_cases a : w = u
  · subst a; exact (Z.F.O_div _ hu _).2 h2.le
  by_cases b : w = conjPlace E u
  · subst b
    have c : Valued.v (reducedNorm₂ n (Ew E u) (prG C u g : LocalAlgebraAt B u)) *
        Valued.v (reducedNorm₂ n (Ew E u) (prG C u g⁻¹ : LocalAlgebraAt B u)) = 1 := by
      rw [← map_mul, ← Z.N.mul, ← Units.val_mul, ← map_mul]; simp [Z.N.one]
    rw [h2, one_mul] at c
    have := Z.F.stab u _ ((Z.F.O_div _ hu (prG C u g⁻¹ : LocalAlgebraAt B u)).2 c.le)
    have e : dag B (adc C) ((g⁻¹ : FiniteAdelicUnitaryGroup₄ B C).1 : Ad E ⊗[E] B) = g.1 := by
      have := (g⁻¹).2
      exact Units.mul_inv_eq_one.1 this
    exact (congrArg (fun z => pr B (conjPlace E u) z ∈ Z.F.O _) e).mp this
  · rw [mem_Gv'.1 h1 w a b]; exact one_mem _

include Z in
theorem Setup.nS {w : Pl E} (hw : conjPlace E w = w) : w ∉ S := fun h => (Z.D.spl w h).1 hw
include Z in
theorem Setup.cS {w : Pl E} (hw : w ∉ S) : conjPlace E w ∉ S := fun h => hw (cPl_cPl w ▸ (Z.D.spl _ h).2)

theorem Setup.hyperspecial_level_inf_localUnitarySubgroup {w : Pl E} (hw : conjPlace E w = w) : Hyp B n C w (Z.F.K ⊓ LocalUnitarySubgroup₂ B C w) := by
  refine ⟨Z.F.ψ w (Z.nS hw), fun x hx => ?_, fun g => ?_⟩
  · rw [← Z.F.O_spl] at hx ⊢
    have := Z.F.stab w x hx
    rwa [hw] at this
  · rw [← Z.F.O_spl]
    refine ⟨fun h => ⟨h.2, (Z.H.mem_K _).1 h.1 w⟩, fun h => ⟨(Z.H.mem_K _).2 fun u => ?_, h.1⟩⟩
    by_cases a : u = w
    · exact a ▸ h.2
    · rw [mem_Gv'.1 h.1 u a (hw.symm ▸ a)]; exact one_mem _

noncomputable def Setup.idx (w : Pl E) (h : w ∉ S) (h' : conjPlace E w ≠ w) : HeckeOperatorIndex₃ Z.F :=
  ⟨⟨w, Z.F.ψ w h, (exists_unif w).choose⟩, h, h', Z.F.O_spl w h, (exists_unif w).choose_spec⟩
end

section rp
variable {H : Type} [Group H]
def IsHeckeSumScalarOnFixed (σ : Rp H) (K : Subgroup H) (J : Finset H) (t : ℂ) : Prop :=
  ∀ y : σ.Y, (∀ k ∈ K, σ.π k y = y) → ∑ j ∈ J, σ.π j y = t • y
theorem IsHeckeSumScalarOnFixed.aut {σ σ' : Rp H} {K J t} {s : ℂ ≃+* ℂ} (e : IsConjugateRep s σ σ') (h : IsHeckeSumScalarOnFixed σ K J t) :
    IsHeckeSumScalarOnFixed σ' K J (s t) := fun y hy => by
  obtain ⟨e, e1, e2⟩ := e
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← e1, ← h y fun k hk => e.injective (by rw [e2, hy k hk]), map_sum]
  simp [e2]
theorem isConjugateRep_refl_of_iso {σ σ' : Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : IsConjugateRep (RingEquiv.refl ℂ) σ σ' :=
  let ⟨e, h⟩ := e; ⟨e.toAddEquiv, fun c y => e.map_smul c y, h⟩
theorem fixes_aut {σ σ' : Rp H} {K} {s : ℂ ≃+* ℂ} (e : IsConjugateRep s σ σ') (h : AutomorphicRepresentationsGL.Fixes σ K) :
    AutomorphicRepresentationsGL.Fixes σ' K := by
  obtain ⟨e, -, e2⟩ := e
  obtain ⟨y, y0, h⟩ := h
  exact ⟨e y, by simpa using y0, fun k hk => by rw [← e2, h k hk]⟩
theorem IsHeckeSumScalarOnFixed.uniq {σ : Rp H} {K J t t'} (f : AutomorphicRepresentationsGL.Fixes σ K) (h : IsHeckeSumScalarOnFixed σ K J t) (h' : IsHeckeSumScalarOnFixed σ K J t') : t = t' :=
  let ⟨y, y0, hy⟩ := f; smul_left_injective ℂ y0 ((h y hy).symm.trans (h' y hy))
theorem repIso_symm₇ {σ σ' : Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : AutomorphicRepresentationsGL.IsIsomorphicRep σ' σ :=
  let ⟨e, h⟩ := e; ⟨e.symm, fun g y => e.injective (by simp [h])⟩
theorem repIso_trans₆ {σ σ' σ'' : Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (f : AutomorphicRepresentationsGL.IsIsomorphicRep σ' σ'') : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ'' :=
  let ⟨e, h⟩ := e; let ⟨f, h'⟩ := f; ⟨e.trans f, fun g y => by simp [h, h']⟩
end rp
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' σ'' : Rp (AutomorphicComparison.GLv (Fin n) w)}
theorem UT_iff_exists_unramified_character_twist : IsUnramifiedTwist σ σ' ↔ ∃ χ : (Ew E w)ˣ →* ℂˣ, (∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) ∧
    ∃ e : σ.Y ≃ₗ[ℂ] σ'.Y, ∀ g y,
      e (σ.π g y) = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • σ'.π g (e y) := Iff.rfl
theorem IsUnramifiedTwist.of_iso (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : IsUnramifiedTwist σ σ' :=
  let ⟨e, h⟩ := e; UT_iff_exists_unramified_character_twist.2 ⟨1, fun _ _ => rfl, e, fun g y => by simp [h]⟩
theorem IsUnramifiedTwist.symm (h : IsUnramifiedTwist σ σ') : IsUnramifiedTwist σ' σ := by
  obtain ⟨χ, a, e, h⟩ := UT_iff_exists_unramified_character_twist.1 h
  refine UT_iff_exists_unramified_character_twist.2 ⟨χ⁻¹, fun u hu => by simp [a u hu], e.symm, fun g y => e.injective ?_⟩
  simp [h, smul_smul]
theorem IsUnramifiedTwist.trans (h : IsUnramifiedTwist σ σ') (h' : IsUnramifiedTwist σ' σ'') : IsUnramifiedTwist σ σ'' := by
  obtain ⟨χ, a, e, h⟩ := UT_iff_exists_unramified_character_twist.1 h
  obtain ⟨χ', a', e', h'⟩ := UT_iff_exists_unramified_character_twist.1 h'
  exact UT_iff_exists_unramified_character_twist.2 ⟨χ * χ', fun u hu => by simp [a u hu, a' u hu], e.trans e', fun g y => by
    simp [h, h', smul_smul]⟩
end

section
variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (c : Coef B n C S l) (ι : Ql l ≃+* ℂ)
  (Z : Setup n B C S)
def Loc (k : Fld) [NumberField k] (n : ℕ) : Prop := ∀ (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) w,
  Pi.IsLoc w (Pi.loc w) ∧ ∀ σ, Pi.IsLoc w σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ (Pi.loc w)

noncomputable def tS (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) (i : HeckeOperatorIndex₃ Z.F) : ℂ :=
  Classical.epsilon (IsHeckeSumScalarOnFixed (Pi.loc i.1.1) (SymplecticTransfer.IntegralGLSubgroup _ _) ((Z.Q.J i).image (splitPlaceProjection C i.1.2.1)))

theorem heckeEigenvalue_eq_sum_satake (T : FirstHeckeOperatorFrobeniusTrace) (hn : 0 < n) (hL : Loc k n) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) (i : HeckeOperatorIndex₃ Z.F)
    (h : (Pi.loc i.1.1).Sph) : IsHeckeSumScalarOnFixed (Pi.loc i.1.1) (SymplecticTransfer.IntegralGLSubgroup _ _) ((Z.Q.J i).image (splitPlaceProjection C i.1.2.1)) (tS Z Pi i) ∧
    ∀ P hP ho, tS Z Pi i =
      (SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.rec' (pt i.1.1 P hP ho) _ ((Pi.loc i.1.1).tw ((1 - (n : ℂ)) / 2)))).sum := by
  have a : ∀ P hP ho, IsHeckeSumScalarOnFixed (Pi.loc i.1.1) (SymplecticTransfer.IntegralGLSubgroup _ _) ((Z.Q.J i).image (splitPlaceProjection C i.1.2.1))
      (SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.rec' (pt i.1.1 P hP ho) _ ((Pi.loc i.1.1).tw ((1 - (n : ℂ)) / 2)))).sum :=
    fun P hP ho => T (pt i.1.1 P hP ho) n _ _ _ _ hn (hL Pi _).1.1 h i.2.2.2.2 (Z.Q.eq i) (Z.Q.repsL i)
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k i.1.1
  have b := Classical.epsilon_spec ⟨_, a P hP ho⟩
  exact ⟨b, fun P hP ho => b.uniq h (a P hP ho)⟩

variable {c ι}
def Same' (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (∀ j, Fin (c.d j)) → ℂ)) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop :=
  ∀ w ∉ S, conjPlace k w ≠ w → ∀ ψ : Spl B n w, ∃ σ, Comp (c.τ ι) π ψ σ ∧ Pi.IsLoc w σ

theorem descend (hL : Loc k n) {π Pi} (hπ : Const (RationalPoints B C) (c.τ ι) π)
    (h1 : ∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) (h2 : Same' (ι := ι) π Pi)
    (h3 : ∀ w, conjPlace k w = w → IsUnramifiedOverRat w → (∃ σ, Pi.IsLoc w σ ∧ σ.Sph) →
      ∃ H, Hyp B n C w H ∧ HasNonzeroFixedVector (c.τ ι) π H) (T₀ : Set (Pl k))
    (hs : ∀ w ∉ T₀, w ∉ S → (Pi.loc w).Sph) : HasNonzeroFixedVector (c.τ ι) π (Z.F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  refine Z.H.glob hπ T₀ fun w hw => ?_
  by_cases hS : w ∈ S
  · rcases (c.St_spec w).1 hS with h | h
    · exact Z.KD_eq_inf_Gv hS ▸ h1 w h
    · rw [← localUnitarySubgroup_conjPlace]; exact Z.KD_eq_inf_Gv (Z.D.spl w hS).2 ▸ h1 _ h
  by_cases hc : conjPlace k w = w
  · obtain ⟨H, a, f, hf, f0, b⟩ := h3 w hc (Z.unr w hc) ⟨_, (hL Pi w).1, hs w hw hS⟩
    obtain ⟨g, -, hg⟩ := (Z.hyp w hc).conj _ _ a (Z.hyperspecial_level_inf_localUnitarySubgroup hc)
    refine ⟨_, hπ.2.2.1 g f hf, fun e => f0 ?_, fun x hx => ?_⟩
    · simpa [← Module.End.mul_apply, ← map_mul] using congrArg (act (c.τ ι) g⁻¹) e
    · conv_rhs => rw [← b _ ((hg x).1 hx)]
      simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
  · obtain ⟨σ, a, b⟩ := h2 w hS hc (Z.F.ψ w hS)
    exact hasFixedVector_of_spherical_component Z.H Z.Q (Z.idx w hS hc) a (fixes_aut (isConjugateRep_refl_of_iso (repIso_symm₇ ((hL Pi w).2 σ b)))
      (hs w hw hS))

theorem ascend (hL : Loc k n) {π Pi} (hπ : Const (RationalPoints B C) (c.τ ι) π) (h : IsCuspidalBaseChange c ι π Pi) {w : Pl k}
    (hS : w ∉ S) (hf : HasNonzeroFixedVector (c.τ ι) π (Z.F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) : (Pi.loc w).Sph := by
  by_cases hc : conjPlace k w = w
  · obtain ⟨σ, a, b⟩ := h.2.2.2.1 w hc (Z.unr w hc) ⟨_, Z.hyperspecial_level_inf_localUnitarySubgroup hc, hf⟩
    exact fixes_aut (isConjugateRep_refl_of_iso ((hL Pi w).2 σ a)) b
  · obtain ⟨σ, a, b⟩ := h.2.1 w hS hc (Z.F.ψ w hS)
    exact fixes_aut (isConjugateRep_refl_of_iso ((hL Pi w).2 σ b)) (sph_of Z.H Z.Q hπ (Z.idx w hS hc) a hf)

theorem eigen (T : FirstHeckeOperatorFrobeniusTrace) (hn : 0 < n) (hL : Loc k n) {π Pi} (hπ : Const (RationalPoints B C) (c.τ ι) π)
    (h : Same' (ι := ι) π Pi) (i : HeckeOperatorIndex₃ Z.F) (hs : (Pi.loc i.1.1).Sph) {v} (hv : v ∈ π)
    (hf : ∀ k ∈ Z.F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1, act (c.τ ι) k v = v) :
    ∑ j ∈ Z.Q.J i, act (c.τ ι) j v = tS Z Pi i • v := by
  obtain ⟨σ, a, b⟩ := h _ i.2.1 i.2.2.1 i.1.2.1
  exact hecke_scalar Z.H Z.Q hπ i a _ ((heckeEigenvalue_eq_sum_satake Z T hn hL Pi i hs).1.aut
    (isConjugateRep_refl_of_iso (repIso_symm₇ ((hL Pi _).2 σ b)))) hv hf
end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms Place IsHecke cyc)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

section hk
variable {G O : Type} [Group G] [CommRing O] {K : Subgroup G} {θ : K →* O}
theorem reps_perm {V : Type} [AddCommMonoid V] {L : Subgroup G} {g : G} {J : Finset G} (h : IsReps L g J)
    (f : G → V) (hf : ∀ x, ∀ k ∈ L, f (x * k) = f x) {u : G} (hu : u ∈ L) :
    ∑ j ∈ J, f (u * j) = ∑ j ∈ J, f j := by
  have ex : ∀ u ∈ L, ∀ j ∈ J, ∃! j', j' ∈ J ∧ j'⁻¹ * (u * j) ∈ L := fun u hu j hj => by
    obtain ⟨a, ha, b, hb, rfl⟩ := h.1 j hj
    simpa only [mul_assoc] using h.2 (u * a) (mul_mem hu ha) b hb
  choose! p hp hp' using ex
  have inv : ∀ u ∈ L, ∀ j ∈ J, p u⁻¹ (p u j) = j := fun u hu j hj =>
    (hp' u⁻¹ (inv_mem hu) _ (hp u hu j hj).1 j ⟨hj, by
      simpa [mul_assoc] using inv_mem (hp u hu j hj).2⟩).symm
  refine Finset.sum_nbij' (p u) (p u⁻¹) (fun j hj => (hp u hu j hj).1)
    (fun j hj => (hp _ (inv_mem hu) j hj).1) (inv u hu) (fun j hj => by
      simpa using inv u⁻¹ (inv_mem hu) j hj) fun j hj => ?_
  rw [← hf (p u j) _ (hp u hu j hj).2]; simp

def heckeOp (Γ : Subgroup G) (p : Place K θ) {g : G} {J : Finset G} (hg : g ∈ p.loc)
    (h : IsReps (K ⊓ p.loc) g J) : Module.End O (forms Γ K θ) where
  toFun f := ⟨fun x => ∑ j ∈ J, f.1 (x * j), fun γ hγ x => by simp only [mul_assoc, f.2.1 γ hγ],
    fun x k => by
      obtain ⟨u, hu, c, hc, e, e'⟩ := CellEstimates.HeckeCongruences.split' p k
      rw [e', Finset.mul_sum, ← reps_perm h (fun j => θ c * f.1 (x * j)) (fun y a ha => by
        have := f.2.2 (x * y) ⟨a, ha.1⟩
        rw [p.triv ⟨a, ha.1⟩ ha.2, one_mul] at this
        simp only [← mul_assoc, this]) hu]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := h.1 j hj
      rw [← f.2.2, e, mul_assoc x, mul_assoc u, ← p.comm _ (mul_mem (mul_mem ha.2 hg) hb.2) _ hc]
      simp only [mul_assoc]⟩
  map_add' _ _ := Subtype.ext (funext fun x => by simp [Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (funext fun x => by simp [Finset.mul_sum])
end hk

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

variable (B C) in
noncomputable def jG : unitary B →* FiniteAdelicUnitaryGroup₄ B C :=
  ((Units.map (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom.toMonoidHom).comp
    Unitary.toUnits).codRestrict _ fun b => by
      change dag B _ (1 ⊗ₜ b.1) * (1 ⊗ₜ b.1) = 1
      simp [dagger_tmul₂, Algebra.TensorProduct.one_def]

theorem incl_inj : Function.Injective
    (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)) := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 E)
  let w : Pl E := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩
  have : Nontrivial (Ad E) := (ev w).toRingHom.domain_nontrivial
  have : Nontrivial (Ad E ⊗[E] B) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    E (Ad E) B (algebraMap E B).injective
  exact RingHom.injective (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom

theorem range_jG_eq_rationalPoints : (jG B C).range = RationalPoints B C := by
  ext g
  refine ⟨fun ⟨b, e⟩ => ⟨Unitary.toUnits b, congrArg Subtype.val e⟩, fun ⟨b, e⟩ => ?_⟩
  have e' : (1 : Ad E) ⊗ₜ[E] (b : B) = g.1 := congrArg Units.val e
  have : star (b : B) * b = 1 := incl_inj (E := E) (by
    have := g.2
    change dag B _ g.1.1 * g.1.1 = 1 at this
    rw [← e'] at this
    simpa [dagger_tmul₂, Algebra.TensorProduct.one_def] using this)
  exact ⟨⟨b, this, mul_eq_one_comm.1 this⟩, Subtype.ext (Units.ext e')⟩

variable (Z : Setup n B C S)
include Z
noncomputable def Setup.Nrd : FiniteAdelicUnitaryGroup₄ B C →* (Ad E)ˣ := MonoidHom.toHomUnits
  { toFun := fun g => reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B)
    map_one' := Z.N.one _
    map_mul' := fun _ _ => Z.N.mul _ _ _ }
theorem Setup.Nrd_val (g) : (Z.Nrd g : Ad E) = reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) := rfl
theorem Setup.Nrd_at (g) (w) : (Z.Nrd g : Ad E) w = reducedNorm₂ n (Ew E w) (prG C w g : LocalAlgebraAt B w) :=
  (Z.N.map _ _ (ev w) _).symm
theorem Setup.Nrd_mem (g) : Z.Nrd g ∈ U1 C := mem_U1.2 (Units.ext (by
  have := congrArg (reducedNorm₂ n (Ad E)) (g.2 : dag B _ g.1.1 * g.1.1 = 1)
  rw [Z.N.mul, Z.N.dag, Z.N.one, mul_comm] at this
  exact this))
theorem Setup.reducedNorm_mul_global (a b : B) : reducedNorm₂ n E (a * b) = reducedNorm₂ n E a * reducedNorm₂ n E b := by
  have := Z.N.mul E ((1 : E) ⊗ₜ a) (1 ⊗ₜ b)
  simpa [Z.N.rat] using this
noncomputable def Setup.unitaryReducedNorm₂ : unitary B →* Eˣ := MonoidHom.toHomUnits
  { toFun := fun g => reducedNorm₂ n E (g : B)
    map_one' := by simpa [Algebra.TensorProduct.one_def, Z.N.rat] using Z.N.one E
    map_mul' := fun _ _ => Z.reducedNorm_mul_global _ _ }
theorem Setup.Nrd_j (b) : Z.Nrd (jG B C b) = FiniteAdeleRing.unitEmbedding (𝓞 E) E (Z.unitaryReducedNorm₂ b) :=
  Units.ext (Z.N.rat _ _)

theorem Setup.hasse (hK : KneserNormOneLemma) (a : Eˣ) (ha : (a : E) * IsCMField.complexConj E a = 1)
    (h : ∀ φ : E →+* ℂ, ∃ x ∈ Matrix.unitaryGroup (Fin n) ℂ, x.det = φ a) : ∃ b, Z.unitaryReducedNorm₂ b = a := by
  obtain ⟨x, h1, h2⟩ := hK n E B C Z.D.central Z.D.dim a ha
    (Z.ns _ (by rw [C.ext, ← map_mul, ha, map_one])).1 fun φ c hc => by
      letI := φ.toAlgebra
      obtain ⟨x, hx, e⟩ := h φ
      obtain ⟨ψ, a1, a2⟩ := Z.D.definite φ
      obtain ⟨Ψ, hΨ⟩ := Z.N.cx φ ψ a1
      have d : ∀ y, Ψ (dag B c y) = (Ψ y)ᴴ := fun y => by
        induction y using TensorProduct.inductionOn with
        | add a b ha hb => simp [ha, hb]
        | tmul z b => simp [dagger_tmul₂, hΨ, hc, a2]
      refine ⟨Units.map Ψ.symm.toRingEquiv.toRingHom.toMonoidHom (Unitary.toUnits ⟨x, hx⟩),
        Ψ.injective ?_, ?_⟩
      · simpa [d, Matrix.star_eq_conjTranspose] using hx.1
      · rw [(Z.N.cp ℂ Ψ _).2, ← e]; simp
  exact ⟨⟨x, mul_eq_one_comm.1 h1, h1⟩, Units.ext h2⟩

omit Z in
theorem integralGLSubgroup_range {w : Pl E} (x : GL (Fin n) (Ew E w)) : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ↔
    x ∈ (Matrix.GeneralLinearGroup.map (n := Fin n)
      (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))).range := by
  have nv : ∀ y : Ew E w, ‖y‖ ≤ 1 ↔ y ∈ w.adicCompletionIntegers E := fun y =>
    Valued.toNormedField.norm_le_one_iff
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · have inj : Function.Injective (RingHom.mapMatrix (m := Fin n)
        (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) :=
      fun _ _ h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
    exact ⟨⟨Matrix.of fun i j => ⟨_, (nv _).1 (a i j)⟩, Matrix.of fun i j => ⟨_, (nv _).1 (b i j)⟩,
      inj (by rw [map_mul, map_one]; exact x.mul_inv), inj (by rw [map_mul, map_one]; exact x.inv_mul)⟩,
      Units.ext rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨fun i j => (nv _).2 (y.val i j).2, fun i j => (nv _).2 (y⁻¹.val i j).2⟩

theorem Setup.ex_iota (i : HeckeOperatorIndex₃ Z.F) : ∃ j : GL (Fin n) (Ew E i.1.1) →* FiniteAdelicUnitaryGroup₄ B C,
    j.range = LocalUnitarySubgroup₂ B C i.1.1 ∧ ∀ x, splitPlaceProjection C i.1.2.1 (j x) = x := by
  obtain ⟨j, -, h1, h2, -⟩ := Z.H.iota _ i.2.2.1
  refine ⟨j.comp (Units.map i.1.2.1.symm.toRingEquiv.toRingHom.toMonoidHom), ?_, fun x => ?_⟩
  · rw [← h1]
    ext g
    refine ⟨fun ⟨x, e⟩ => ⟨_, e⟩, fun ⟨x, e⟩ =>
      ⟨Units.map i.1.2.1.toRingEquiv.toRingHom.toMonoidHom x, e ▸ congrArg j (by ext; simp)⟩⟩
  · ext : 1; simp [splitPlaceProjection, h2]

theorem Setup.reducedNorm_apply_eq_det_splitMatrixComponent {w : Pl E} (ψ : Spl B n w) (g : FiniteAdelicUnitaryGroup₄ B C) :
    (Z.Nrd g : Ad E) w = (splitPlaceProjection C ψ g).val.det := (Z.Nrd_at g w).trans (Z.N.cp _ ψ _).2

theorem Setup.Nrd_loc {w : Pl E} (hw : conjPlace E w ≠ w) {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) {y}
    (hy : IsIdeleSupportedAt w ((Z.Nrd g : Ad E) w) y) : Z.Nrd g = y * (C.u y)⁻¹ := by
  have h1 := mem_U1.1 (Z.Nrd_mem g)
  rw [eq_mul_inv_iff_mul_eq]
  refine Units.ext (FiniteAdeleRing.ext _ fun u => ?_)
  change (Z.Nrd g : Ad E) u * C.c y u = y.val u
  by_cases a : u = conjPlace E w
  · subst a
    rw [c_loc C rfl hy.1, hy.2 _ hw]
    exact congrArg (fun z : (Ad E)ˣ => z.val (conjPlace E w)) h1
  have : C.c y u = 1 := by
    rw [c_loc C (cPl_cPl u) (y := 1) (hy.2 _ fun e => a (by rw [← e, cPl_cPl])), map_one]; rfl
  rw [this, mul_one]
  by_cases b : u = w
  · subst b; exact hy.1.symm
  · rw [hy.2 u b, Z.Nrd_at, mem_Gv'.1 hg u b a]; exact Z.N.one _

variable {O : Type} [CommRing O] (θ : Z.F.K →* O) (hθ : ∀ k : Z.F.K, (∀ w ∈ S, prG C w k.1 = 1) → θ k = 1)
noncomputable def Setup.place (i : HeckeOperatorIndex₃ Z.F) : Place Z.F.K θ where
  loc := LocalUnitarySubgroup₂ B C i.1.1
  away := Z.F.K ⊓ TrivialComponentsSubgroup B C {i.1.1, conjPlace E i.1.1}
  away_le := inf_le_left
  comm g hg c hc := Z.H.cm _ g hg c hc.2
  split k hk := by
    obtain ⟨a, ha, b1, b2, -⟩ := Z.H.dec' i.1.1 k
    exact ⟨a, ha, _, ⟨Z.F.K.mul_mem hk (Z.F.K.inv_mem (b2 hk)), b1⟩, by rw [Z.H.cm _ a ha _ b1]; simp⟩
  triv k hk := hθ k fun w hw => mem_Gv'.1 hk w (fun e => i.2.1 (e ▸ hw)) fun e => Z.cS i.2.1 (e ▸ hw)
noncomputable def Setup.T (i : HeckeOperatorIndex₃ Z.F) : Module.End O (forms (jG B C).range Z.F.K θ) :=
  heckeOp _ (Z.place θ hθ i) (Z.Q.mem i) (Z.Q.reps i)

set_option maxHeartbeats 1600000 in
theorem Setup.adelic (hK : KneserNormOneLemma) (hS : StrongApproximationSpecialUnitary) (h2 : 2 ≤ n) {t₁ t₂ : ℕ} {ζ : ℂ} (θ : Z.F.K →* cyc ζ)
    (hθ : ∀ k : Z.F.K, (∀ w ∈ S, prG C w k.1 = 1) → θ k = 1) (hp : ∀ k, θ k ^ (t₁ * t₂) = 1)
    (V : Finset (Pl E)) (hV : ∀ w ∈ V, w ∉ S ∧ conjPlace E w ≠ w)
    (comm : ∀ i i', Z.T θ hθ i * Z.T θ hθ i' = Z.T θ hθ i' * Z.T θ hθ i) :
    ∃ A : Adelic n t₁ t₂ ζ E C V B (FiniteAdelicUnitaryGroup₄ B C), Nonempty (A.alg ≃ₐ[cyc ζ]
      Algebra.adjoin (cyc ζ) (Set.range (Z.T θ hθ))) := by
  choose ι h1 h3 using Z.ex_iota
  have hm : ∀ i x, ι i x ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun i x => h1 i ▸ ⟨x, rfl⟩
  refine ⟨{
    central := Z.D.central, dim := Z.D.dim
    second_kind := fun a => by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]; rfl
    top := Z.H.top, j := jG B C
    j_inj := fun a b h => Subtype.ext (incl_inj (E := E) (congrArg (fun g : FiniteAdelicUnitaryGroup₄ B C => g.1.1) h))
    K := Z.F.K, K_open := Z.H.K_open, θ := θ, θ_pow := hp
    finite_cosets := range_jG_eq_rationalPoints (B := B) (C := C) ▸ Z.fc
    finite_stab := range_jG_eq_rationalPoints (B := B) (C := C) ▸ Z.fs
    I := HeckeOperatorIndex₃ Z.F, p := Z.place θ hθ, g := Z.Q.g, J := Z.Q.J, T := Z.T θ hθ
    hecke := fun i => ⟨Z.Q.mem i, (Z.Q.reps i).1, (Z.Q.reps i).2, fun _ _ => rfl⟩
    comm := comm
    inv_mem := fun i => by
      obtain ⟨i', a, b⟩ := Z.Q.inv i
      have r := Z.Q.reps i'
      rw [a, localUnitarySubgroup_conjPlace, b] at r
      exact ⟨Z.Q.J i', Z.T θ hθ i', ⟨inv_mem (Z.Q.mem i), r.1, r.2, fun _ _ => rfl⟩,
        Algebra.subset_adjoin ⟨_, rfl⟩⟩
    ι := fun w hw => ι (Z.idx w (hV w hw).1 (hV w hw).2)
    ι_inj := fun w hw => Function.LeftInverse.injective (g := splitPlaceProjection C (Z.F.ψ w (hV w hw).1))
      (h3 (Z.idx w (hV w hw).1 (hV w hw).2))
    idx := fun w hw => Z.idx w (hV w hw).1 (hV w hw).2
    loc_eq := fun w hw => (h1 _).symm
    K_loc := fun w hw x => (Z.Q.KL (Z.idx w (hV w hw).1 (hV w hw).2) _ (hm _ x)).trans 
      ((iff_of_eq (congrArg (· ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (h3 (Z.idx w (hV w hw).1 (hV w hw).2) x))).trans
        (integralGLSubgroup_range x))
    g_eq := fun w hw => ⟨_, _, (Z.idx w (hV w hw).1 (hV w hw).2).2.2.2.2,
      Z.Q.inj _ (Z.Q.mem _) (hm _ _) (h3 _ _).symm, Z.Q.eq _⟩
    Nrd := Z.Nrd, Nrd_mem := Z.Nrd_mem, reducedNorm₂ := Z.unitaryReducedNorm₂, Nrd_j := Z.Nrd_j
    Nrd_ι := fun w hw x y hy => Z.Nrd_loc (hV w hw).2 (hm (Z.idx w (hV w hw).1 (hV w hw).2) x) (by
      have := (Z.reducedNorm_apply_eq_det_splitMatrixComponent _ _).trans (congrArg (fun z : GL (Fin n) (Ew E w) => z.val.det)
        (h3 (Z.idx w (hV w hw).1 (hV w hw).2) x))
      exact (congrArg (fun z => IsIdeleSupportedAt w z y) this).mpr hy)
    Nrd_K := fun y hy hu =>
      let ⟨g, a, b⟩ := (Z.ns y (congrArg Units.val (mem_U1.1 hy))).2 hu; ⟨g, a, Units.ext b⟩
    hasse := Z.hasse hK
    approx := fun w hw x hx => ?_ }, ⟨(AlgEquiv.refl : Algebra.adjoin (cyc ζ) (Set.range (Z.T θ hθ)) ≃ₐ[cyc ζ]
      Algebra.adjoin (cyc ζ) (Set.range (Z.T θ hθ)))⟩⟩
  refine closure_mono ?_ (hS n E B C w h2 Z.D.central Z.D.dim (Z.nc w (hV w hw).1 (hV w hw).2) x
    (congrArg Units.val hx))
  rintro _ ⟨γ, hγ, s, hs, a, b, rfl⟩
  obtain ⟨γ, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge hγ
  obtain ⟨s, rfl⟩ := (h1 (Z.idx w (hV w hw).1 (hV w hw).2)).ge hs
  refine ⟨γ, s, Units.ext ((algebraMap E (Ew E w)).injective ?_), ?_, rfl⟩
  · have := congrArg (fun z : (Ad E)ˣ => z.val w) (Z.Nrd_j γ)
    simp only [Z.Nrd_val, a] at this
    exact this.symm.trans (map_one _).symm
  · have := Z.reducedNorm_apply_eq_det_splitMatrixComponent (Z.idx w (hV w hw).1 (hV w hw).2).1.2.1 (ι _ s)
    rw [h3, Z.Nrd_val, b] at this
    exact this.symm

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms Place IsHecke StabTriv)
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem mono_pick {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J] {d : J → ℕ}
    (τ : ∀ j, Γ →* Mat (d j) ℂ) (i₀ : ∀ j, Fin (d j)) (𝓕 : Set (Γ → (∀ j, Fin (d j)) → ℂ)) (N : Set Γ)
    (st : ∀ g ∈ N, ∀ f ∈ 𝓕, act (piHom τ) g f ∈ 𝓕)
    (h : ∀ j i, ∃ g ∈ N, (∀ b, τ j g (i₀ j) b = if b = i then 1 else 0) ∧ ∀ j' ≠ j, τ j' g = 1)
    {f} (hf : f ∈ 𝓕) (f0 : f ≠ 0) : ∃ f' ∈ 𝓕, ∃ x, f' x i₀ ≠ 0 := by
  have : ∀ T : Finset J, ∃ f' ∈ 𝓕, ∃ x a, f' x a ≠ 0 ∧ ∀ j ∈ T, a j = i₀ j := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := Function.ne_iff.1 f0
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
      exact ⟨f, hf, x, a, ha, by simp⟩
    | insert j T _ ih =>
      obtain ⟨f', h1, x, a, h2, h3⟩ := ih
      obtain ⟨g, hg, g1, g2⟩ := h j (a j)
      refine ⟨_, st g hg f' h1, x * g⁻¹, Function.update a j (i₀ j), ?_, fun j' hj' => ?_⟩
      · change (piHom τ g *ᵥ f' (x * g⁻¹ * g)) _ ≠ 0
        have : ∀ b, piHom τ g (Function.update a j (i₀ j)) b = if b = a then 1 else 0 := fun b => by
          have e : ∀ j', τ j' g (Function.update a j (i₀ j) j') (b j') = if b j' = a j' then 1 else 0 :=
            fun j' => by
              by_cases e : j' = j
              · subst e; simp [g1]
              · simp [g2 j' e, Function.update_of_ne e, Matrix.one_apply, eq_comm]
          change ∏ j', τ j' g _ _ = _
          simp only [e, Finset.prod_boole, funext_iff, Finset.mem_univ, true_imp_iff]
        simpa [Matrix.mulVec, dotProduct, this] using h2
      · by_cases e : j' = j
        · subst e; simp
        · rw [Function.update_of_ne e]; exact h3 j' ((Finset.mem_insert.1 hj').resolve_left e)
  obtain ⟨f', h1, x, a, h2, h3⟩ := this Finset.univ
  exact ⟨f', h1, x, (funext fun j => h3 j (Finset.mem_univ j) : a = i₀) ▸ h2⟩

section
variable {G O : Type} [Group G] [CommRing O] [Algebra O ℂ] {Γ K : Subgroup G} {θ : K →* O}
abbrev formsC (Γ : Subgroup G) (θ : K →* O) := forms Γ K ((algebraMap O ℂ).toMonoidHom.comp θ)
theorem formsC_fin (fc : ∃ X : Finset G, ∀ x, ∃ γ ∈ Γ, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k) :
    FiniteDimensional ℂ (formsC Γ θ) := by
  obtain ⟨X, hX⟩ := fc
  let r : formsC Γ θ →ₗ[ℂ] (X → ℂ) := ⟨⟨fun f a => f.1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine FiniteDimensional.of_injective r ((injective_iff_map_eq_zero r).2 fun f hf => ?_)
  ext x
  obtain ⟨γ, h1, a, h2, k, h3, rfl⟩ := hX x
  have := f.2.2 (γ * a) ⟨k, h3⟩
  rw [f.2.1 γ h1, show f.1 a = 0 from congrFun hf ⟨a, h2⟩] at this
  simpa using this
theorem formsC_span (H : StabTriv Γ K θ)
    (fc : ∃ X : Finset G, ∀ x, ∃ γ ∈ Γ, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k) {v} (hv : v ∈ formsC Γ θ) :
    v ∈ Submodule.span ℂ {u | ∃ f ∈ forms Γ K θ, u = algebraMap O ℂ ∘ f} := by
  obtain ⟨X, hX⟩ := fc
  have : Finite (CellEstimates.HeckeCongruences.DoubleCosetSpace₂ Γ K) := Finite.of_surjective (fun a : X => DoubleCoset.mk Γ K a.1) fun q => by
    obtain ⟨γ, h1, a, h2, k, h3, e⟩ := hX q.out
    exact ⟨⟨a, h2⟩, by
      beta_reduce; rw [← CellEstimates.HeckeCongruences.mk_eq h1 a h3, ← e]; exact DoubleCoset.out_eq' q⟩
  let _ := Fintype.ofFinite (CellEstimates.HeckeCongruences.DoubleCosetSpace₂ Γ K)
  have e : v = ∑ a : CellEstimates.HeckeCongruences.DoubleCosetSpace₂ Γ K, v a.out • (algebraMap O ℂ ∘ (CellEstimates.HeckeCongruences.ext H (Pi.single a 1)).1) := by
    ext x
    obtain ⟨k, γ, hγ, h⟩ := CellEstimates.HeckeCongruences.exists_dec Γ K x
    generalize DoubleCoset.mk Γ K x = a at h
    subst h
    obtain ⟨h1, h2⟩ := CellEstimates.HeckeCongruences.cc_spec H hγ a k
    rw [hv.2, hv.1 γ hγ]
    simp [CellEstimates.HeckeCongruences.ext, h1, h2, Pi.single_apply, apply_ite (algebraMap O ℂ), mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, (CellEstimates.HeckeCongruences.ext H _).2, rfl⟩)
end

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] {c : Coef B n C S l} {ι : Ql l ≃+* ℂ}
  (Z : Setup n B C S)

theorem Setup.J_mem (i : HeckeOperatorIndex₃ Z.F) : ∀ j ∈ Z.Q.J i, j ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun j hj => by
  obtain ⟨a, ha, b, hb, rfl⟩ := (Z.Q.reps i).1 j hj
  exact mul_mem (mul_mem ha.2 (Z.Q.mem i)) hb.2

include Z in
theorem Setup.localUnitarySubgroup_mul_comm {u w : Pl k} (hu : u ∈ S) (hw : w ∉ S) {a b : FiniteAdelicUnitaryGroup₄ B C} (ha : a ∈ LocalUnitarySubgroup₂ B C u)
    (hb : b ∈ LocalUnitarySubgroup₂ B C w) : a * b = b * a := Z.H.comm fun v => by
  by_cases h : v ∈ S
  · exact .inr (mem_Gv'.1 hb v (fun e => hw (e ▸ h)) fun e => Z.cS hw (e ▸ h))
  · exact .inl (mem_Gv'.1 ha v (fun e => h (e ▸ hu)) fun e => h (e ▸ (Z.D.spl u hu).2))

theorem Setup.norm_K {u : Pl k} (hu : u ∈ S) {g x : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C u) (hx : x ∈ Z.F.K) :
    g⁻¹ * x * g ∈ Z.F.K := (Z.H.mem_K _).2 fun w => by
  by_cases h : w ∈ S
  · rw [Z.F.O_div w h]
    have c : reducedNorm₂ n (Ew k w) (prG C w g⁻¹ : LocalAlgebraAt B w) * reducedNorm₂ n (Ew k w) (prG C w g : LocalAlgebraAt B w) = 1 := by
      rw [← Z.N.mul, ← Units.val_mul, ← map_mul]; simp [Z.N.one]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Z.N.mul, Z.N.mul, mul_right_comm, c, one_mul]
    exact (Z.unit_of_K hx h).le
  · have := mem_Gv'.1 hg w (fun e => h (e ▸ hu)) fun e => h (e ▸ (Z.D.spl u hu).2)
    simpa [this] using (Z.H.mem_K _).1 hx w

set_option maxHeartbeats 800000 in
theorem core63 (T : FirstHeckeOperatorFrobeniusTrace) (hn : 0 < n) (hL : Loc k n) (h1 : SmoothAlgebraicForms (RationalPoints B C) (c.τ ι) ≤
      sSup {π | Const (RationalPoints B C) (c.τ ι) π})
    {O : Type} [CommRing O] [Algebra O ℂ] [FaithfulSMul O ℂ] (θ : Z.F.K →* O)
    (hθ : ∀ x : Z.F.K, (∀ w ∈ S, prG C w x.1 = 1) → θ x = 1) (st : StabTriv (jG B C).range Z.F.K θ)
    (i₀ : ∀ j, Fin (c.d j)) (tv : ∀ w ∉ S, ∀ g ∈ LocalUnitarySubgroup₂ B C w, c.τ ι g = 1)
    (dg : ∀ x ∈ Z.F.K, ∀ a b, a ≠ b → c.τ ι x a b = 0)
    (en : ∀ x : Z.F.K, c.τ ι x i₀ i₀ * algebraMap O ℂ (θ x) = 1)
    (mo : ∀ j i, ∃ g, (g = 1 ∨ ∃ u ∈ S, g ∈ LocalUnitarySubgroup₂ B C u) ∧
      (∀ b, c.fac ι j g (i₀ j) b = if b = i then 1 else 0) ∧ ∀ j' ≠ j, c.fac ι j' g = 1)
    (A : AutomorphicRepresentationsGL.Cusp k (Fin n) → Prop) (sph : ∀ Pi, A Pi → ∀ w ∉ S, (Pi.loc w).Sph)
    (up : ∀ π, Const (RationalPoints B C) (c.τ ι) π → HasNonzeroFixedVector (c.τ ι) π Z.F.K → ∃ Pi, A Pi ∧ Same' (ι := ι) π Pi)
    (down : ∀ Pi, A Pi → ∃ π, Const (RationalPoints B C) (c.τ ι) π ∧ HasNonzeroFixedVector (c.τ ι) π Z.F.K ∧ Same' (ι := ι) π Pi) :
    (∀ i i', Z.T θ hθ i * Z.T θ hθ i' = Z.T θ hθ i' * Z.T θ hθ i) ∧ (∃ Pi, A Pi) ∧
    (∀ φ : Algebra.adjoin O (Set.range (Z.T θ hθ)) →ₐ[O] ℂ, ∃ Pi, A Pi ∧
      ∀ i, φ ⟨Z.T θ hθ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = tS Z Pi i) ∧
    ∀ Pi, A Pi → ∃ φ : Algebra.adjoin O (Set.range (Z.T θ hθ)) →ₐ[O] ℂ,
      ∀ i, φ ⟨Z.T θ hθ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = tS Z Pi i := by
  have := Z.H.top
  have fc := Z.fc
  rw [← range_jG_eq_rationalPoints] at fc
  let T' : HeckeOperatorIndex₃ Z.F → Module.End ℂ (FiniteAdelicUnitaryGroup₄ B C → ℂ) := fun i =>
    { toFun := fun f x => ∑ j ∈ Z.Q.J i, f (x * j)
      map_add' := fun _ _ => by ext; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext; simp [Finset.mul_sum] }
  let p : (FiniteAdelicUnitaryGroup₄ B C → (∀ j, Fin (c.d j)) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ℂ) :=
    ⟨⟨fun F x => F x i₀, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have pT : ∀ i F, T' i (p F) = p (∑ j ∈ Z.Q.J i, act (c.τ ι) j F) := fun i F => by
    ext x
    simp only [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    change _ = (c.τ ι j *ᵥ F (x * j)) i₀
    rw [tv _ i.2.1 j (Z.J_mem i j hj), Matrix.one_mulVec]; rfl
  have pV : ∀ F ∈ SmoothAlgebraicForms (RationalPoints B C) (c.τ ι), (∀ x ∈ Z.F.K, act (c.τ ι) x F = F) →
      p F ∈ formsC (jG B C).range θ := fun F h h' => ⟨fun γ hγ x =>
        congrFun (smoothAlgebraicForms_left_invariant h γ ((range_jG_eq_rationalPoints (B := B) (C := C)).le hγ) x) i₀, fun x y => by
    have := congrFun (congrFun (h' y y.2) x) i₀
    change ∑ b, c.τ ι y i₀ b * F (x * y) b = _ at this
    rw [Finset.sum_eq_single i₀ (fun b _ hb => by rw [dg y y.2 _ _ hb.symm, zero_mul]) (by simp)] at this
    change F (x * y) i₀ = algebraMap O ℂ (θ y) * F x i₀
    rw [← this, ← mul_assoc, mul_comm _ (c.τ ι y i₀ i₀), en, one_mul]⟩
  have hM : ∀ f ∈ forms (jG B C).range Z.F.K θ, algebraMap O ℂ ∘ f ∈ Submodule.span ℂ
      {v | v ∈ formsC (jG B C).range θ ∧ ∃ t ∈ {t | ∃ Pi, A Pi ∧ t = tS Z Pi}, ∀ i, T' i v = t i • v} := by
    intro f hf
    let F : FiniteAdelicUnitaryGroup₄ B C → (∀ j, Fin (c.d j)) → ℂ := fun x => Pi.single i₀ (algebraMap O ℂ (f x))
    have fx : ∀ x ∈ Z.F.K, act (c.τ ι) x F = F := fun x hx => by
      ext y a
      change (c.τ ι x *ᵥ Pi.single i₀ (algebraMap O ℂ (f (y * x)))) a = Pi.single (M := fun _ => ℂ) i₀ _ a
      rw [Matrix.mulVec_single, hf.2 y ⟨x, hx⟩]
      by_cases e : a = i₀
      · subst e
        simp only [Pi.smul_apply, Matrix.col_apply, Pi.single_eq_same, map_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, ← mul_assoc, en ⟨x, hx⟩, one_mul]
      · simp [dg x hx _ _ e, e]
    have hF : F ∈ SmoothAlgebraicForms (RationalPoints B C) (c.τ ι) := Submodule.subset_span ⟨fun γ hγ x => by
      simp only [F, hf.1 γ ((range_jG_eq_rationalPoints (B := B) (C := C)).ge hγ)], Z.F.K, Z.H.K_open, Z.H.K_cpt, fx⟩
    have := split_sup _ (fun π h => h.2.2.1) (fun π h f hf => isOpen_stabilizer_of_mem_SF (h.1 hf)) Z.F.K Z.H.K_cpt 1 isOpen_setOf_one_hom_eq_one
      (h1 hF) (mem_iso1.2 fx)
    have e : algebraMap O ℂ ∘ f = p F := by ext; simp [p, F]
    rw [e]
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap p _)).2 ?_ this)
    rintro u ⟨a, π, hπ, b⟩
    by_cases u0 : u = 0
    · simp [u0]
    obtain ⟨Pi, c1, c2⟩ := up π hπ ⟨u, b, u0, mem_iso1.1 a⟩
    refine Submodule.subset_span ⟨pV u (hπ.1 b) (mem_iso1.1 a), _, ⟨Pi, c1, rfl⟩, fun i => ?_⟩
    rw [pT, eigen Z T hn hL hπ c2 i (sph _ c1 _ i.2.1) b fun x hx => mem_iso1.1 a x hx.1, map_smul]
  obtain ⟨a, b, d⟩ := tEig O _ _ _ (Z.T θ hθ) T' _ _ (formsC_fin fc)
    (fun i f => by ext x; exact (map_sum (algebraMap O ℂ) _ _).symm) hM
  refine ⟨a, ?_, fun φ => ?_, fun Pi h => ?_⟩
  · obtain ⟨_, ⟨-, _, ⟨Pi, h, -⟩, -⟩, -⟩ := ex_ne (fun e => by
      have := congrFun e (1 * (DoubleCoset.mk (jG B C).range Z.F.K 1).out * (1 : Z.F.K))
      simp only [CellEstimates.HeckeCongruences.ext, Function.comp_apply, (CellEstimates.HeckeCongruences.cc_spec st (one_mem _) _ 1).2] at this
      simp at this) (hM _ (CellEstimates.HeckeCongruences.ext st 1).2)
    exact ⟨Pi, h⟩
  · obtain ⟨_, ⟨Pi, h, rfl⟩, h'⟩ := b φ
    exact ⟨Pi, h, h'⟩
  · obtain ⟨π, hπ, ⟨f, hf, f0, fx⟩, sm⟩ := down Pi h
    obtain ⟨f', ⟨g1, g2⟩, x, hx⟩ := mono_pick (c.fac ι) i₀
      {f | f ∈ π ∧ ∀ x ∈ Z.F.K, act (c.τ ι) x f = f} {g | g = 1 ∨ ∃ u ∈ S, g ∈ LocalUnitarySubgroup₂ B C u}
      (fun g hg f hf => ⟨hπ.2.2.1 g f hf.1, fun x hx => by
        have : g⁻¹ * x * g ∈ Z.F.K := by
          rcases hg with rfl | ⟨u, hu, hg⟩
          · simpa using hx
          · exact Z.norm_K hu hg hx
        change _ = act (c.τ ι) g f
        conv_rhs => rw [← hf.2 _ this]
        change act (c.τ ι) x (act (c.τ ι) g f) = _
        simp [← Module.End.mul_apply, ← map_mul, mul_assoc]⟩) mo ⟨hf, fx⟩ f0
    refine d (p f') _ (fun e => hx (congrFun e x)) (formsC_span st fc (pV _ (hπ.1 g1) g2)) fun i => ?_
    rw [pT, eigen Z T hn hL hπ sm i (sph _ h _ i.2.1) g1 fun x hx => g2 x hx.1, map_smul]

end DefiniteUnitaryGroup
end
