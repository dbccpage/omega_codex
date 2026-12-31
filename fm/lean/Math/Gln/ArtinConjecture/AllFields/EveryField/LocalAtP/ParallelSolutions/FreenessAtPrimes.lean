import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.MatrixRepresentation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
open ArtinSoluble ArtinSoluble.CA Function Gal RankInduction₂ IsLocalRing Polynomial
variable {U κ k G : Type} [CommRing U] [Field κ] [Field k] {n : ℕ} {𝔭 𝔮 : Ideal U}

def toFrac (𝔭 : Ideal U) : U →+* FractionRing (U ⧸ 𝔭) := (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)
theorem toFrac_eq_zero {a} : toFrac 𝔭 a = 0 ↔ a ∈ 𝔭 := (IsFractionRing.to_map_eq_zero_iff (R := U ⧸ 𝔭)).trans Ideal.Quotient.eq_zero_iff_mem

theorem spans_nakayama {f : G → Mat n U} (q : 𝔭.IsPrime) (h : SpansAt f ⊤ 𝔭) : ∃ u ∉ 𝔭, ∀ y, u • y ∈ Submodule.span U (Set.range f) := by
  obtain ⟨u, nu, h⟩ := h
  generalize Submodule.span U (Set.range f) = N at *
  have : ⟨𝔭, q⟩ ∉ Module.support U (Mat n U ⧸ N) := fun m => nu <| Module.annihilator_le_of_mem_support
    ((Module.support_quotient (M := Mat n U ⧸ N) 𝔭).ge ⟨m, fun _ => id⟩) <| Module.mem_annihilator.2 fun y => by
      obtain ⟨y, rfl⟩ := (Submodule.mkQ_surjective _).comp N.mkQ_surjective y
      refine (Submodule.Quotient.mk_eq_zero _).2 (?_ : u • y ∈ Submodule.comap N.mkQ (𝔭 • ⊤))
      rw [← N.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'', Submodule.comap_map_mkQ]; exact h y trivial
  obtain ⟨v, a, b⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 this)
  exact ⟨v, b, fun y => (Submodule.Quotient.mk_eq_zero _).1 (Module.mem_annihilator.1 a (N.mkQ y))⟩

theorem spans_field {f : G → Mat n U} (q : 𝔭.IsPrime) (h : SpansAt f ⊤ 𝔭) (φ : U →+* κ) (ker : ∀ a, φ a = 0 → a ∈ 𝔭) :
    Submodule.span κ (Set.range fun g => (f g).map φ) = ⊤ := by
  obtain ⟨u, nu, h⟩ := spans_nakayama q h
  refine eq_top_iff.2 fun m _ => Matrix.induction_on' m (zero_mem _) (fun _ _ => add_mem) fun i j x => ?_
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h (.single i j 1))
  rw [show Matrix.single i j x = (x / φ u) • ∑ g ∈ c.support, φ (c g) • (f g).map φ by
    ext a b
    have := congrArg φ (congrFun₂ e a b)
    simp [Finsupp.sum, Matrix.sum_apply] at this
    simp [Matrix.sum_apply, this, Matrix.single_apply, apply_ite φ, mt (ker u) nu]]
  exact Submodule.smul_mem _ _ (sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩))

theorem sep_iff {P : U[X]} (m : P.Monic) (f : U →+* κ) : (P.map f).Separable ↔ f (P.resultant P.derivative) ≠ 0 := by
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := f) (p := P.derivative))
  rw [← resultant_map_map, e, resultant_add_right_deg _ _ _ _ _ le_rfl, ← m.natDegree_map f, (m.map f).coeff_natDegree, one_pow, one_mul,
    ← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime (m.map f), Separable, derivative_map]

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)}

theorem map_scaledStructureConst {R : Type} [CommRing R] (f : U →+* R) (P : Pl D J n U) (i m k) : f (scaledStructureConst d P.t P.l i m k) = scaledStructureConst d (P.map f).t (P.map f).l i m k := by
  simp only [scaledStructureConst, map_mul, map_cst, map_prod, map_pow]; rfl

theorem scaledStructureConst_zero (ok : d.Ok) {P : Pl D J n U} {i m k} (e : P.mul d (.single i m 1) (.single m k 1) = 0) : scaledStructureConst d P.t P.l i m k = 0 :=
  ((tw ok P.t P.l).c_eq i m k).trans (congrFun₂ e i k)

theorem free_surj {Λ B R : Type} [CommRing Λ] [IsCNL Λ] [CommRing B] [Nontrivial B] [CommRing R] [Algebra B R] (f : Λ →+* B) (s : Surjective f)
    (pm : (p : Λ) ∈ maximalIdeal Λ) (P : Pl D J n R) :
    ∃ _ : Algebra Λ R, (∀ a, algebraMap Λ R a = algebraMap B R (f a)) ∧ ∀ S 𝔫, P.Free d H Λ S 𝔫 ↔ P.Free d H B S 𝔫 := by
  have := isCNL_of_surjective_of_nontrivial f s
  algebraize_only [f, (algebraMap B R).comp f]
  have : IsLocalHom (algebraMap Λ B) := .of_surjective f s
  exact ⟨inferInstance, fun _ => rfl, fun S 𝔫 => by simp only [Pl.Free, Pl.coadjointTateDual, epsChar_extend (B := B) pm, Gal.Det.isCont_surj (A := Λ) (B := B) s]⟩

theorem exists_fam (h : Std D d H) {𝔞 : Ideal (PlainUniversalRing O D J n)} (l : plainSolutionIdeal O d H S ≤ 𝔞) (ne : 𝔞 ≠ ⊤) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (π : PlainUniversalRing O D J n →+* Λ), Surjective π ∧ (∀ a ∈ 𝔞, π a = 0) ∧ Fam d H S ((uP O D J n).map π) ∧
      ∀ 𝔮 : Ideal _, 𝔮.IsPrime → 𝔞 ≤ 𝔮 → ∃ _ : Algebra Λ (FractionRing (_ ⧸ 𝔮)), (∀ a, algebraMap Λ (FractionRing (_ ⧸ 𝔮)) (π a) ≠ 0 ↔ a ∉ 𝔮) ∧
        ((uP O D J n).map π).map (algebraMap Λ _) = atP 𝔮 ∧ ∀ S 𝔫, (atP 𝔮).Free d H Λ S 𝔫 ↔ (atP 𝔮).Free d H (_ ⧸ 𝔮) S 𝔫 := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := h.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  have cnl := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective l)
  have loc : IsLocalHom (Ideal.Quotient.mk 𝔞) := .of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mkₐ O 𝔞) := ⟨loc.1⟩
  have := AnalyticLocalRing.loc (O := O) (B := PlainUniversalRing O D J n)
  have pm : (p : _ ⧸ 𝔞) ∈ maximalIdeal _ := by
    simpa only [map_natCast] using map_nonunit (Ideal.Quotient.mk 𝔞) _ (map_nonunit (algebraMap O (PlainUniversalRing O D J n)) _ (IsScal.p_mem (p := p) (O := O)))
  refine ⟨_, _, cnl, Ideal.Quotient.mk 𝔞, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.2,
    ⟨h.1, h.grp, pm, (h.plainSolutionIdeal_le (Ideal.Quotient.mkₐ O 𝔞)).1 fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (l m), fun g i k => ?_⟩, fun 𝔮 q le => ?_⟩
  · change ((Ideal.Quotient.mk 𝔞).mapMatrix (1 + .of _) - 1 : Mat n _) i k ∈ _
    rw [map_add, map_one, add_sub_cancel_left]
    exact map_nonunit (Ideal.Quotient.mk 𝔞) _ (Ser.X_mem _)
  obtain ⟨a, e, f⟩ := free_surj (d := d) (H := H) _ (Ideal.Quotient.factor_surjective le) pm (atP 𝔮)
  exact ⟨a, fun x => by rw [e]; exact toFrac_eq_zero.not, by rw [_root_.funext e]; rfl, f⟩

end ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
