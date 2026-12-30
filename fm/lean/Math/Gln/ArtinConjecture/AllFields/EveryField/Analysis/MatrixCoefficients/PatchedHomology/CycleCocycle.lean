import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Reduction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.StandardPlaces
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh IsLocalRing
open ArtinSoluble.L.Op (Witt)
attribute [local irreducible] Find.cx Find.op
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {A Λ B : Type} [CommRing A] [CommRing Λ] [Ring B] {U : Std 𝔫}
  {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} {dual : Bool} {𝔷 : MC.OperatorMeasure 𝔫}

open MC.Th in
theorem null_push_zet_op_sub [Algebra ℤ_[p] Λ] [Algebra (Witt p) Λ] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (φ : Λ →+* A) (wi : φ.comp (algebraMap (Witt p) _) = algebraMap _ _)
    (nil : IsNilpotent (p : Λ)) {c : MC.ThetaCoefficientIndex D.K} {L} (h : MC.Mod 𝔬.X c.S) (lev : ArtinAllFields.Cx.IsLev p L) (le : L ⊆ 𝔫.lev c.S 0) : ((𝔬.patchedTheta.op Λ n L c).push φ L - 𝔬.patchedTheta.op A n L c).Null := by
  have e {B : Type 1} [Ring B] (a b c : B) : a - b + -1 * (c - b) * 1 = a - c := by noncomm_ring
  have z := (adm_fixed 𝔬 h lev le).isZeta (Im.nil nil) (𝔬.nonempty_cyc (Im p Λ) (Im.nil nil)).some n
  have a := (adm_fixed 𝔬 h lev le).push (n := n) (Im.nil nil) (φ.comp (Im.ι p Λ)) (by rw [RingHom.comp_assoc, Im.ι_comp, wi]) 1 c.k
  have b := op_null (A := A) (n := n) 𝔬 (by simpa using nil.map φ) h lev le
  rw [coeffReading_one, coeffReading_one, gop_eq_zop_ker (Im.nil nil), push_zop_eq_zop_comp z le _ _ le_rfl,
    show (φ.comp (Im.ι p Λ)).toAddMonoidHom = φ.toAddMonoidHom.comp (Im.ι p Λ).toAddMonoidHom from rfl, AddMonoidHom.comp_assoc] at a
  rw [MC.Th.op_eq] at b
  have := a.add (b.sandwich (-1) 1)
  rw [e] at this
  rwa [op_eq_zop_witt_image 𝔬 nil h lev le, push_zop_eq_zop_comp z le _ _ le_rfl]

section
variable {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, IsSt p (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1)

theorem kind_push [∀ j, Algebra (Witt p) (R j)] [∀ j, Algebra (Witt p) (R' j)] (kind : IsKind 𝔬 dual 𝔷) (nil : ∀ j, IsNilpotent (p : R j))
    (wi : ∀ i, (φ i).comp (algebraMap (Witt p) _) = algebraMap _ _) {c : MC.ThetaCoefficientIndex D.K} {c'} (le : 𝔷.X ⊔ S ≤ c.S) (t : c.Terms c') :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ((𝔷.op (R i.1) n (𝔫.lev S i.2) (c' i.2)).push (φ i) _ - 𝔷.op (R' i.1) n (𝔫.lev S i.2) (c' i.2)).Null := by
  refine MC.Th.ae fun j => (MC.Th.isSeq 𝔬 (S := S) (by cases kind <;> exact le) t).mono fun m h => ?_
  have k : ((𝔬.patchedTheta.op (R j) n (𝔫.lev S m) (c' m)).push (φ (j, m)) _ - 𝔬.patchedTheta.op (R' j) n (𝔫.lev S m) (c' m)).Null := by
    exact null_push_zet_op_sub (φ (j, m)) (wi (j, m)) (nil j) h.1 (𝔫.isLev S m) h.2
  cases kind
  · exact k
  have := k.flip
  rwa [map_sub, ← Oper.push_flip] at this
  all_goals first | exact 𝔫.isLev S m | exact nil j | rfl
end

variable (n Λ U) in
structure Fam where
  M : ∀ (R : Type) [CommRing R], (Λ →+* R) → ∀ u, LocalMonoidModule (n + 1) R (U.pr u).K
  good : ∀ (R : Type) [CommRing R] a, IsNilpotent (p : R) → U.V.Good (M R a)
  bc : ∀ (R R' : Type) [CommRing R] [CommRing R'] a (f : R →+* R'), IsNilpotent (p : R) → ∀ u, Nonempty (LocalMonoidModule.LocalModuleBaseChange f (M R a u) (M R' (f.comp a) u))

theorem Fam.smooth (𝓜 : Fam n Λ U) {I : Ideal Λ} {e : ℕ} (nil : (p : Λ) ^ e ∈ I) :
    ∃ h ≥ e, ∀ (R : Type) [CommRing R] (a : Λ →+* R), (∀ b ∈ I, a b = 0) → ∀ u, ∀ g ∈ An.lev _ _ h, (𝓜.M R a u).A g = 1 := by
  have := U.fin
  have z : IsNilpotent (p : Λ ⧸ I) := ⟨e, by simpa using Ideal.Quotient.eq_zero_iff_mem.2 nil⟩
  choose h k using (𝓜.good _ (Ideal.Quotient.mk I) z).2
  obtain ⟨H, le⟩ := Finite.exists_le h
  refine ⟨H + e, by omega, fun R _ a l u g m => ?_⟩
  obtain ⟨η, ⟨_, b, b', e⟩, act⟩ : Nonempty (LocalMonoidModule.LocalModuleBaseChange _ _ (𝓜.M R a u)) := 𝓜.bc _ _ (Ideal.Quotient.mk I) (Ideal.Quotient.lift I a l) z u
  exact b'.ext fun i => by rw [← e, ← act, show (𝓜.M _ (Ideal.Quotient.mk I) u).A g = 1 from k u g (basis_lev.antitone ((le u).trans le_self_add) m)]; rfl

variable [IsLocalRing Λ]

abbrev Fam.st (𝓜 : Fam n Λ U) : LocalModuleFamily (n + 1) (TruncatedStageRing Λ) U.V := fun i => 𝓜.M (TruncatedStageRing Λ i.1) (algebraMap _ _)

theorem Gives.coef [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] [Algebra (Witt p) Λ] [ArtinSoluble.CA.IsCNL A] [ArtinSoluble.PComplete p A] {y : Datum (n + 1) Λ S} {x : StageRingProduct (TruncatedStageRing Λ) →+* A} {𝓜 : Fam n Λ U} {d 𝒵 θ}
    {L : DualCohomology₂ ((cx U.V y.st x).obj (ind 𝓜.st)) d} (gv : Gives 𝒵 θ L) (ok : y.st.Ok) (ae : FactorsThroughGerm x) {f : Λ →+* A} (hf : x.comp (algebraMap _ _) = f)
    (sm : ∀ i h, f (y.δ i h) - 1 ∈ maximalIdeal A) (tw : IsTower U.V.set (ind 𝓜.st)) {u} [Algebra (NormalClosureIntegers (U.pr u).K)[X] A] [Algebra (NormalClosureIntegers (U.pr u).K)[X] B] {ρ : GL _ (U.pr u).K → B}
    {j : NormalClosureIntegers (U.pr u).K →+* Λ} {w k} (witt : ∀ (a : NormalClosureIntegers (U.pr u).K) (b : Witt p), (a.1 : ℂ_[p]) = b → j a = algebraMap _ _ b) (al : algebraMap _ A = f.comp (Polynomial.eval₂RingHom j w))
    (acts : ∀ (R : Type) [CommRing R] (a : Λ →+* R), (∀ b, f b = 0 → a b = 0) → Acts ρ (𝓜.M R a u) k (a.comp j) (a w)) {eig : _ → ℕ → A → Prop}
    (he : ∀ g m b, eig g m b → IwahoriModuleEnd.T g ∈ IwahoriModuleEnd.ring (An.mon _ _) ∧ (m : A) • onCo y.st x 𝓜.st (fun i => U.V.hecke (𝓜.st i) u (.T g)) L = b • L) (kind : IsKind 𝔬 dual 𝔷) {T} (le : 𝔷.X ⊔ S ≤ T) {Θ}
    (sys : ∀ c : MC.ThetaCoefficientIndex D.K, c.S = T → (∀ a, IsOfFinOrder a → a ∈ c.U) → ∃ c', c.Terms c' ∧ (fun i => 𝔷.op _ n _ (c' i.2)) ∈ 𝒵 ∧ c.of Θ = θ fun i => 𝔷.op _ n _ (c' i.2)) (e : ℕ) :
    Nonempty (Coef S U u ρ eig 𝔷 T Θ k (maximalIdeal A ^ (e + 1))) := by
  have pm : (p : A) ∈ maximalIdeal A := ArtinSoluble.PComplete.mem_maximalIdeal p A
  have fin (i h) := Ideal.Quotient.eq.2 (SModEq.sub_mem.1 (SModEq.pow_pow_add_one pm (SModEq.sub_mem.2 (sm i h)) e))
  replace pm := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow pm (e + 1))
  have nt := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self (n := e + 1) e.succ_ne_zero))
  generalize maximalIdeal A ^ (e + 1) = I at fin pm nt
  obtain ⟨R, _, st, φ, x', ae', hx, su, ker, eq⟩ := exists_quot (p := p) Λ (ae.comp (Ideal.Quotient.mk I)) ok.ring
  rw [RingHom.comp_assoc, hf] at ker
  let a (j) := (φ j).comp (algebraMap Λ _)
  replace eq {b c} (h : Ideal.Quotient.mk I (f b) = Ideal.Quotient.mk I (f c)) (j) : a j b = a j c := eq b c (by subst hf; exact h) j
  have z (j b) (h : b ∈ RingHom.ker ((Ideal.Quotient.mk I).comp f)) : a j b = 0 := (eq (c := 0) (by rwa [f.map_zero]) j).trans (a j).map_zero
  obtain ⟨r, g, hg⟩ : ∃ (n : ℕ) (g : Fin n → Λ), Ideal.span (Set.range g) = RingHom.ker ((Ideal.Quotient.mk I).comp f) :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian _)
  replace pm : (p : Λ) ^ (e + 1) ∈ RingHom.ker ((Ideal.Quotient.mk I).comp f) := by simpa using pm
  obtain ⟨h, l, lev⟩ := 𝓜.smooth pm
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le l
  have _ (j) := ((a j).comp (algebraMap ℤ_[p] _)).toAlgebra
  obtain ⟨_, wi⟩ : ∃ _ : ∀ j, Algebra (Witt p) (R j), ∀ j, (a j).comp (algebraMap (Witt p) _) = algebraMap _ _ := ⟨fun j => ((a j).comp (algebraMap (Witt p) _)).toAlgebra, fun _ => rfl⟩
  have nil (j) := (ok.ring j).nil
  have bc (i : StageIndex₂) (u) := (𝓜.bc _ _ (algebraMap _ _) (φ i.1) (nil _) u).some
  have good (i : StageIndex₂) := 𝓜.good _ (a i.1) (st _).nil
  obtain ⟨v, gv⟩ := gv
  obtain ⟨v', ℓ, k₁, k₂⟩ := reduce (R := TruncatedStageRing Λ) (V := U.V) (fun i => φ i.1) ok U.set_le tw (fun i => 𝓜.good _ _ (nil _)) good bc (fun i => su i.1) (G := fun k => algebraMap _ _ (g k))
    (fun i => by rw [ker, ← hg, Ideal.map_span, ← Set.range_comp]; rfl) ae' hx v L
  refine ⟨⟨R, _, RankInduction₂.InductionComplexes.datum_valid_map ok st _, x', ae', _, good, fun i u => (bc i u).2.elim fun _ ⟨_, b, _⟩ => .of_basis b, fun i => (a i.1).comp j, fun i => a i.1 w,
    fun i b c e => (congrArg (a i.1) (witt b c e)).trans (RingHom.congr_fun (wi _) c), fun Q => ?_, fun i => acts _ _ fun b h => z _ b (congrArg (Ideal.Quotient.mk I) h), e + 1 + h,
    fun j => pow_eq_zero_of_le l (by simpa using z j _ pm), fun i h => ?_, fun i => lev _ _ (z _), d, v', ℓ,
    fun c e t => (sys c e t).imp fun c' ⟨t, m, h⟩ => ⟨t, ?_⟩, fun g m b h => k₂ u _ (he g m b h).1 m b (he g m b h).2⟩⟩
  · simp only [← Polynomial.hom_eval₂]; rw [al, ← hf]; exact RingHom.congr_fun hx _
  · rw [pow_add, pow_mul]
    exact (congrArg (· ^ _) (Units.ext (funext fun l => ((a l.1).map_pow (y.δ i h) _).symm.trans ((eq (c := 1)
      (by rw [pow_succ, pow_mul, f.map_pow, RingHom.map_pow, f.map_pow, fin]; simp) _).trans (a _).map_one)))).trans (one_pow _)
  · rw [h, ← gv _ m]; exact k₁ _ _ (kind_push (R := TruncatedStageRing Λ) (fun i => φ i.1) kind nil (fun i => wi i.1) (e ▸ le) t)

end ArtinAllFields.EF.An.Find
