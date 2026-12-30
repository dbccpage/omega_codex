import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.WeakToStrongLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
section
open NumberField
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F
theorem ex_gen {D : Type} [Group D] {d : ℕ} (hd : d.Prime) (ζ : D →* Multiplicative (ZMod d)) :
    ∃ g, (∀ g', ∃ N : ℕ, ζ (g' * (g ^ N)⁻¹) = 1) ∧ (g = 1 ∨ ζ g = Multiplicative.ofAdd 1) := by
  have := Fact.mk hd
  by_cases h : ∀ g, ζ g = 1
  · exact ⟨1, fun g => ⟨0, h _⟩, .inl rfl⟩
  push Not at h
  obtain ⟨g, hg⟩ := h
  have pw (a b : Multiplicative (ZMod d)) (h : a ≠ 1) : ∃ N : ℕ, b = a ^ N :=
    ⟨(b.toAdd / a.toAdd).val, Multiplicative.toAdd.injective (by
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ (show a.toAdd ≠ 0 from h)])⟩
  obtain ⟨N, hN⟩ := pw _ (Multiplicative.ofAdd 1) hg
  rw [← map_pow] at hN
  refine ⟨g ^ N, fun g' => (pw (ζ (g ^ N)) (ζ g') (by rw [← hN]; exact one_ne_zero (α := ZMod d))).imp fun M e => ?_,
    .inr hN.symm⟩
  rw [map_mul, map_inv, map_pow, e, mul_inv_cancel]
theorem fix_gen {D A B : Type} [Group D] [Field A] [Field B] [Algebra A B] [FiniteDimensional A B] [IsGalois A B]
    (r : D →* (B ≃ₐ[A] B)) (rs : Function.Surjective r) {g} (h : ∀ g', ∃ N : ℕ, r (g' * (g ^ N)⁻¹) = 1) (b) :
    r g b = b ↔ b ∈ (algebraMap A B).range :=
  ⟨fun e => (IsGalois.mem_range_algebraMap_iff_fixed b).2 fun t => by
    obtain ⟨g', rfl⟩ := rs t
    obtain ⟨N, hN⟩ := h g'
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at hN
    rw [hN]
    clear hN
    induction N with
    | zero => rw [pow_zero, AlgEquiv.one_apply]
    | succ N ih => rw [pow_succ, AlgEquiv.mul_apply, e, ih], by rintro ⟨a, rfl⟩; exact (r g).commutes a⟩
theorem exists_cyclic_generator_compatible_or_eq_one {x y : Pt} (le : x.IsLocalExtension y) {d : ℕ} (hd : d.Prime) {s : G} (ms : s ∈ Gal x.k)
    (ξ : Gal x.k →* Multiplicative (ZMod d)) (x1 : ∀ g, ξ g = 1 ↔ (g : G) ∈ Gal y.k)
    (x2 : ξ ⟨s, ms⟩ = Multiplicative.ofAdd 1) : ∃ f τ, Cyc x y f τ ∧
      ((∀ a b : y.k, (b : Qb) = s a → τ (algebraMap y.k y.K a) = algebraMap y.k y.K b) ∨ τ = 1) := by
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext x y le).exists
  let ζ : x.D →* Multiplicative (ZMod d) := ξ.comp (Subgroup.inclusion inf_le_right)
  have z (g : x.D) : ζ g = 1 ↔ (g : G) ∈ y.D := (x1 _).trans ⟨fun h => ⟨le.2 ▸ g.2.1, h⟩, fun h => h.2⟩
  have nm : ∀ g ∈ x.D, ∀ h ∈ y.D, g * h * g⁻¹ ∈ y.D := fun g hg h hh => by
    obtain ⟨h', rfl⟩ : ∃ h' : x.D, h = h' := ⟨⟨h, WeilDeligneTheory.L.D_le le hh⟩, rfl⟩
    obtain ⟨g', rfl⟩ : ∃ g' : x.D, g = g' := ⟨⟨g, hg⟩, rfl⟩
    have := (z (g' * h' * g'⁻¹)).1 (by simp [(z h').2 hh])
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at this
  obtain ⟨g, a, b⟩ := ex_gen hd ζ
  have b' : g = 1 ∨ ∀ a : y.k, s a = (g : G) a := b.imp_right fun b a => by
    have := (x1 ((⟨s, ms⟩ : Gal x.k)⁻¹ * Subgroup.inclusion inf_le_right g)).1 (by
      rw [map_mul, map_inv, x2, ← b, inv_mul_eq_one]; rfl)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion] at this
    exact ((AlgEquiv.symm_apply_eq s).1 (mem_Gal.1 this _ a.2)).symm
  simp only [z] at a
  let _ := f.toAlgebra
  have := fin_ext le.1 hf
  obtain ⟨g1, r, rs, rk, -, rp⟩ := ClassFieldsTheory.locGal x y le nm f hf
  refine ⟨f, (r g).toRingEquiv, ⟨le, hf, fix_gen r rs fun g' => (a g').imp fun N => (rk _).2⟩, b'.symm.imp
    (fun e a b e' => rp g a b (e'.trans (e a))) fun e => RingEquiv.ext fun b => ?_⟩
  show r g b = b
  rw [e, map_one, AlgEquiv.one_apply]
theorem ex_cyc {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (P hP) : ∃ f τ, Cyc (ptk k P hP) (ptk k' P hP) f τ ∧
      ((∀ a : k', τ (AdelicSymplecticBasics.toV (ptk k' P hP).v a) = AdelicSymplecticBasics.toV (ptk k' P hP).v (σ a)) ∨ τ = 1) :=
  let ⟨ξ, x1, x2⟩ := C.hom
  let ⟨f, τ, a, b⟩ := exists_cyclic_generator_compatible_or_eq_one (x := ptk k P hP) (y := ptk k' P hP) ⟨C.le, rfl⟩ hd C.mem ξ x1 x2
  ⟨f, τ, a, b.imp_left fun h a => h a (σ a) (C.res a)⟩
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
end
end
section
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement BadulescuRenardClassification Loc
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {P Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)}
theorem IsGKModuleIso.maps (h : IsGKModuleIso P Q) (i : IsIrreducibleAdmissibleLieKModule P) : Maps (MonoidHom.id _) P Q := by
  obtain ⟨T, a, b⟩ := h
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 i.2.1
  exact ⟨T, a, f, hf, fun e => f0 (b.injOn hf P.zero_mem (e.trans (map_zero T).symm))⟩
theorem ex_comp {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {V} {S : Set (H → ℂ)} (ne : ∃ φ ∈ S, φ ≠ 0)
    (h : ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ S ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j M V T ∧ (∀ f ∈ M, T f ∈ S) ∧ φ ∈ M.map T}) :
    ∃ M, Comp j V M := by
  obtain ⟨M, i, h⟩ := h
  refine ⟨M, i, by_contra fun c => ?_⟩
  obtain ⟨φ, a, b⟩ := ne
  refine b (Submodule.span_le (p := ⊥).2 ?_ (h a))
  rintro _ ⟨T, t, -, f, hf, rfl⟩
  exact by_contra fun z => c ⟨T, t, f, hf, z⟩
end
def InducedCuspidalComponentsUnitary : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (Q : IC K n), 0 < n →
  (∀ v, LocalHarmonicAnalysis.Ms.Un (Q.loc v).π) ∧ (∀ w X, Q.IsRealPlaceComponent w X → IsIrreducibleAdmissibleLieKModule X) ∧ ∀ w X, Q.IsComplexPlaceComponent w X → IsIrreducibleAdmissibleLieKModule X
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem parR_comp (L : Langlands) (I : T.LocInf) {π : Cusp K (Fin n)} {w M} (h : Comp (jR w) π.1 M) :
    HasRealParameter (MonoidHom.id _) M (π.parR w) := by
  obtain ⟨φ, ⟨β, a, ε, p, q, e, m⟩, -⟩ := (L n).1.1 M h.1
  rw [← (((I K n π).1 w).1 φ).1 ⟨β, a, ε, p, q, e, maps_comp h.1 m h.2⟩]
  exact ⟨β, a, ε, p, q, e, m⟩
theorem complexParameter_of_component (L : Langlands) (I : T.LocInf) {π : Cusp K (Fin n)} {w M} (h : Comp (jC w) π.1 M) :
    HasComplexParameter (MonoidHom.id _) M (π.parC w) := by
  obtain ⟨φ, ⟨a, q, e, m⟩, -⟩ := (L n).2.1 M h.1
  rw [← (((I K n π).2 w).1 φ).1 ⟨a, q, e, maps_comp h.1 m h.2⟩]
  exact ⟨a, q, e, m⟩
variable (R : ArchimedeanGLClassification) (F : FlathTheorem) (I : T.LocInf) (A : InducedCuspidalComponentsUnitary) (Q : IC K n) (hn : 0 < n)
include R F I A hn
theorem exists_realPlaceComponent_parameter_sum (U : U4 ℝ) (w) : ∃ X, Q.IsRealPlaceComponent w X ∧ IsIrreducibleAdmissibleLieKModule X ∧ HasRealParameter (MonoidHom.id _) X (∑ i, (Q.c i).parR w) := by
  choose M hM using fun i => ex_comp (F K _ (Q.c i)).ne ((F K _ (Q.c i)).re w)
  refine ⟨_, ⟨M, hM, rfl⟩, (A K n Q hn).2.1 w _ ⟨M, hM, rfl⟩, ?_⟩
  rw [parR_eq]
  refine par_ind (discreteSeries_list_real R.2.2.2) R.1 U (fun x => ∃ c : Cusp K (Fin x.1), c.Unitary ∧ Comp (jR w) c.1 x.2)
    (fun _ ⟨_, h⟩ => h.2.1) (fun n β d o hn h => ?_) hn Q.β M Q.o _ fun i =>
      ⟨⟨Q.c i, Q.un i, hM i⟩, by rw [← parR_eq]; exact parR_comp (langlands R) I (hM i)⟩
  choose c u h using h
  exact (A K n ⟨β, _, o, c, u⟩ hn).2.1 w _ ⟨_, h, rfl⟩
theorem exists_complexPlaceComponent_parameter_sum (U : U4 ℂ) (w) : ∃ X, Q.IsComplexPlaceComponent w X ∧ IsIrreducibleAdmissibleLieKModule X ∧ HasComplexParameter (MonoidHom.id _) X (∑ i, (Q.c i).parC w) := by
  choose M hM using fun i => ex_comp (F K _ (Q.c i)).ne ((F K _ (Q.c i)).co w)
  refine ⟨_, ⟨M, hM, rfl⟩, (A K n Q hn).2.2 w _ ⟨M, hM, rfl⟩, ?_⟩
  rw [complexParameter_id_eq]
  refine par_ind (discreteSeries_list_complex R.2.2.1) R.2.1 U (fun x => ∃ c : Cusp K (Fin x.1), c.Unitary ∧ Comp (jC w) c.1 x.2)
    (fun _ ⟨_, h⟩ => h.2.1) (fun n β d o hn h => ?_) hn Q.β M Q.o _ fun i =>
      ⟨⟨Q.c i, Q.un i, hM i⟩, by rw [← complexParameter_id_eq]; exact complexParameter_of_component (langlands R) I (hM i)⟩
  choose c u h using h
  exact (A K n ⟨β, _, o, c, u⟩ hn).2.2 w _ ⟨_, h, rfl⟩
omit R F I A hn
theorem good_loc_and_rec_eq_sum_parameters (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (B : T.LocalComponentsAdmissible) (y : Pt) (Q : IC y.k n) :
    (Q.loc y.v).Good ∧ rec' y _ (Q.loc y.v) = ∑ i, (Q.c i).par y ∧ Small (∑ i, (Q.c i).par y) := by
  have l := fun i => (B _ _ (Q.c i) y.v).1.1
  have g := fun i => good_reidx (Q.o i).symm.toEquiv (l i)
  have e2 := fun i => rec_reidx (x := y) P (Q.o i).symm.toEquiv (l i)
  have s : Small (∑ i, (Q.c i).par y) := fun b hb => by
    obtain ⟨i, -, hb⟩ := Multiset.mem_sum.1 hb
    exact LocalHarmonicAnalysis.cuspidal_exponents_small W P B y _ _ (ne_o Q.o i).some.pos (Q.un i) b hb
  have z := zelevinsky_irreducible_induced_and_rec_eq_sum (x := y) W P g (unlinked_small (by simp only [e2]; exact s))
  have gi : (Q.loc y.v).Good := AutomorphicComparison.good_sub _ (fun f hf => (mem_I.1 hf).1) z.1.1 z.1.2
  exact ⟨gi, (z.2 _ gi (AutomorphicComparison.quo_self _)).trans (by simp only [e2]; rfl), s⟩
abbrev ng : Multiset (ℤ × ℂ) →+ Multiset (ℤ × ℂ) := Multiset.mapAddMonoidHom fun a => (-a.1, a.2)
theorem conjParameter_conjParameter (φ) : ng (ng φ) = φ := by simp [Multiset.map_map]
theorem conjParameter_restrictRealToComplex (φ) : ng (restrictRealParameterToComplex φ) = restrictRealParameterToComplex φ := by
  simp only [restrictRealParameterToComplex, Multiset.coe_mapAddMonoidHom, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  obtain ⟨c | c, x⟩ := a
  · simp
  · simpa using Multiset.pair_comm _ _
theorem res_sum {I : Type} (s : Finset I) (f : I → _) : restrictRealParameterToComplex (∑ i ∈ s, f i) = ∑ i ∈ s, restrictRealParameterToComplex (f i) :=
  map_sum (⟨⟨restrictRealParameterToComplex, rfl⟩, fun _ _ => Multiset.add_bind _ _ _⟩ : _ →+ _) f s
theorem arch (R : ArchimedeanGLClassification) (F : FlathTheorem) (I : T.LocInf) (A : InducedCuspidalComponentsUnitary) (A7 : ArthurClozelArchimedeanLifting) (UR : U4 ℝ) (UC : U4 ℂ)
    {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {σ} {π : Cusp k (Fin n)} {Q : IC k' n} (hn : 0 < n)
    (S : Strong h σ π Q) : (∀ φ, π.parameterAtEmbedding (φ.comp (incl h)) = ∑ j, (Q.c j).parameterAtEmbedding φ) ∧
      ∀ (w' : RP k') (w : RP k), w'.1.comap (incl h) = w.1 → π.parR w = ∑ j, (Q.c j).parR w' := by
  have L := langlands R
  have a (w' : RP k') (w : RP k) (e : w'.1.comap (incl h) = w.1) : π.parR w = ∑ j, (Q.c j).parR w' := by
    obtain ⟨M, hM⟩ := ex_comp (F k _ π).ne ((F k _ π).re w)
    obtain ⟨X, x1, x2, x3⟩ := exists_realPlaceComponent_parameter_sum R F I A Q hn UR w'
    obtain ⟨β, a, ε, p, q, e', m⟩ := parR_comp L I hM
    exact ((L n).1.1 X x2).unique ⟨β, a, ε, p, q, e', maps_comp hM.1 m ((S.2.1 w w' M X e hM x1).maps hM.1)⟩ x3
  refine ⟨fun φ => ?_, a⟩
  have cm : (InfinitePlace.mk φ).comap (incl h) = .mk (φ.comp (incl h)) := InfinitePlace.comap_mk _ _
  by_cases r : (InfinitePlace.mk φ).IsReal
  · have r' : (InfinitePlace.mk (φ.comp (incl h))).IsReal := cm ▸ r.comap _
    simp only [Cusp.parameterAtEmbedding, dif_pos r, dif_pos r']
    rw [a ⟨_, r⟩ ⟨_, r'⟩ cm, res_sum]
  let w : CP k' := ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 r⟩
  obtain ⟨X, x1, x2, x3⟩ := exists_complexPlaceComponent_parameter_sum R F I A Q hn UC w
  have rhs : ∑ j, (Q.c j).parameterAtEmbedding φ = if φ = coE w then ∑ j, (Q.c j).parC w else ng (∑ j, (Q.c j).parC w) := by
    simp only [Cusp.parameterAtEmbedding, dif_neg r, map_sum, coE, w]
    split_ifs <;> rfl
  rw [rhs]
  by_cases r' : (InfinitePlace.mk (φ.comp (incl h))).IsReal
  · obtain ⟨M, hM⟩ := ex_comp (F k _ π).ne ((F k _ π).re ⟨_, r'⟩)
    rw [A7 n M X _ _ hM.1 x2 (S.2.2.1 _ w M X cm hM x1) (parR_comp L I hM) x3, conjParameter_restrictRealToComplex, ite_self, Cusp.parameterAtEmbedding, dif_pos r']
  let v : CP k := ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 r'⟩
  obtain ⟨M, hM⟩ := ex_comp (F k _ π).ne ((F k _ π).co v)
  have lhs : π.parameterAtEmbedding (φ.comp (incl h)) = if φ.comp (incl h) = coE v then π.parC v else ng (π.parC v) := by
    simp only [Cusp.parameterAtEmbedding, dif_neg r']; rfl
  have pm (t ht ha) : HasComplexParameter (MonoidHom.id _) (X.map (LinearMap.funLeft ℂ ℂ (GeneralLinearGroup.map t))) (π.parC v) :=
    let ⟨a, q, e, m⟩ := complexParameter_of_component L I hM
    ⟨a, q, e, maps_comp hM.1 m ((S.2.2.2 v w t M X ht ha hM x1).maps hM.1)⟩
  have nv : ComplexEmbedding.conjugate (coE v) ≠ coE v := fun e => r' (InfinitePlace.isReal_iff.2 e)
  have hw : φ = coE w ∨ φ = ComplexEmbedding.conjugate (coE w) :=
    (InfinitePlace.embedding_mk_eq φ).imp Eq.symm fun e => by
      rw [show coE w = _ from e]; exact (star_star φ).symm
  have nw : ComplexEmbedding.conjugate (coE w) ≠ coE w := fun e => r (InfinitePlace.isReal_iff.2 e)
  have cc (ψ : k' →+* ℂ) : (ComplexEmbedding.conjugate ψ).comp (incl h) = ComplexEmbedding.conjugate (ψ.comp (incl h)) := rfl
  have hv : (coE w).comp (incl h) = coE v ∨ (coE w).comp (incl h) = ComplexEmbedding.conjugate (coE v) := by
    refine (InfinitePlace.mk_eq_iff.1 (?_ : InfinitePlace.mk (coE v) = .mk _)).imp Eq.symm Eq.symm
    rw [← InfinitePlace.comap_mk, coE, coE, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding, cm]
  rw [lhs]
  rcases hv with e | e
  · have := pm _ (.inl rfl) fun a => (RingHom.congr_fun e a).symm
    rw [show LinearMap.funLeft ℂ ℂ (GeneralLinearGroup.map (RingHom.id ℂ)) = LinearMap.id from by
      ext f g; simp [LinearMap.funLeft_apply], Submodule.map_id] at this
    rw [((L n).2.1 X x2).unique this x3]
    refine if_congr ?_ rfl rfl
    rcases hw with c | c
    · exact iff_of_true (c ▸ e) c
    · exact iff_of_false (by rw [c, cc, e]; exact nv) (c ▸ nw)
  · have := complexParameter_conj (V' := X) (j' := MonoidHom.id _) Loc.cjG (fun g => ⟨_, Loc.conjGL_conjGL₃ g⟩) (fun _ => rfl) (by
      rintro _ ⟨f, hf, rfl⟩
      change (fun g => f (Loc.cjG (Loc.cjG g))) ∈ X
      simp only [Loc.conjGL_conjGL₃]; exact hf) (pm _ (.inr rfl) fun a => (RingHom.congr_fun e a).symm)
    rw [← ((L n).2.1 X x2).unique this x3]
    rcases hw with c | c
    · rw [if_pos c, if_neg (by rw [c, e]; exact nv)]; rfl
    · rw [if_pos (by rw [c, cc, e]; exact star_star _), if_neg (c ▸ nw)]; exact (conjParameter_conjParameter _).symm
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
namespace AutomorphicRepresentationsGL
open ShintaniLocalBaseChange WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement BadulescuRenardClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
theorem ShintaniLocalBaseChange.baseChange_localParameters_of_strongLifting (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (I : T.LocInf) (R : ArchimedeanGLClassification) (A : WeakLiftIsStrongLift) (A4 : InducedCuspidalComponentsUnitary)
    (H : HenniartLocalShintaniBaseChange) (A7 : ArthurClozelArchimedeanLifting) (UR : U4 ℝ) (UC : U4 ℂ) : CyclicBaseChangeLocalParameters := by
  intro k k' _ _ d s σ η C hd n m β e π Pi hm u u' ⟨B0, w⟩
  let Q : IC k' n := ⟨β, fun _ => m, fun j => monoEquivOfFin _ (by simpa using Fintype.card_congr (e j)), Pi, u'⟩
  have p := fun X hX => good_loc_and_rec_eq_sum_parameters W P B (ptk k' X hX) Q
  have key : (∀ X hX, resP (ptk k X hX) (ptk k' X hX) 1 (π.par (ptk k X hX)) = ∑ j, (Pi j).par (ptk k' X hX)) ∧
      (∀ φ, π.parameterAtEmbedding (φ.comp (incl C.le)) = ∑ j, (Pi j).parameterAtEmbedding φ) ∧
      ∀ (w' : RP k') (w : RP k), w'.1.comap (incl C.le) = w.1 → π.parR w = ∑ j, (Pi j).parR w' := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have : IsEmpty (Fin β.r) := ⟨fun i => (β.surj i).choose.elim0⟩
      have em {r : ℕ} {b : Fin 0 → Fin r} (s : Function.Surjective b) {α : Type} (a : Fin r → α) :
          Finset.univ.val.map a = 0 := by
        have : IsEmpty (Fin r) := ⟨fun i => (s i).choose.elim0⟩
        simp
      have r (w) : π.parR w = 0 := let ⟨β, a, _, _, _, e, _⟩ := (((I _ _ π).1 w).1 _).2 rfl; e.trans (em β.surj a)
      have c (w) : π.parC w = 0 := let ⟨a, _, e, _⟩ := (((I _ _ π).2 w).1 _).2 rfl; e.trans (by simp)
      have z (x : Pt) (π : Cusp x.k (Fin 0)) : π.par x = 0 := Multiset.eq_zero_of_forall_notMem fun a h =>
        ((W.laws x).dim_pos a.1).not_ge ((Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _
          (Multiset.mem_map_of_mem _ h)).trans ((isRec P.ht x).dim _ _ (B _ _ π x.v).1.1).le)
      refine ⟨fun X hX => ?_, fun φ => ?_, fun _ _ _ => ?_⟩
      · rw [z (ptk k X hX) π]; simp [resP]
      · simp [Cusp.parameterAtEmbedding, r, c, restrictRealParameterToComplex]
      · simp [r]
    have S := A k k' d s σ η C hd n π Q hn u ⟨B0, fun X hX o => by
      obtain ⟨t, t', h1, h2, h3⟩ := w X hX o
      have q := fun j => Lt.hecke_sat W P (x := ptk k' X hX) (B _ _ (Pi j) _).1.1 (h2 j)
      obtain ⟨z, z1, -, z3⟩ := Lt.hecke_ex W P (p X hX).1 ((P.cas _ _ _ (p X hX).1).2
        ((p X hX).2.1 ▸ AutomorphicComparison.unr_sum.2 fun j => (q j).1))
      refine ⟨_, _, h1, z1, ?_⟩
      rw [h3, ← z3, (p X hX).2.1]
      simp only [← fun j => (q j).2]
      exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm⟩
    refine ⟨fun X hX => ?_, arch R F I A4 A7 UR UC hn S⟩
    obtain ⟨f, τ, c, t⟩ := ex_cyc C hd X hX
    have l := (B _ _ π (ptk k X hX).v).1
    have gp := fun x : Pt => (⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne _⟩ : GoodPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v))
    obtain ⟨R, r1, -, r2, r3⟩ := H _ _ f τ c n _ hn ⟨l.1, LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc u l, _, gp _, LocalHarmonicAnalysis.Ms.loc_gen hn l⟩
    have i := r2 _ ⟨(p X hX).1, (A4 _ n Q hn).1 _, _, gp _, (P.z97 _ _ _ _ (p X hX).1 (gp _)).2
      ((p X hX).2.1 ▸ unlinked_small (p X hX).2.2)⟩ (S.1 X hX f τ c t)
    exact r3.symm.trans ((rec_iso (x := ptk k' X hX) P (p X hX).1 i).symm.trans (p X hX).2.1)
  refine ⟨fun X hX ρ g q => ?_, key.2⟩
  have l := fun i => (B _ _ (Pi i) (ptk k' X hX).v).1.1
  have e2 := fun i => rec_reidx (x := ptk k' X hX) P (e i) (l i)
  rw [(zelevinsky_irreducible_induced_and_rec_eq_sum (x := ptk k' X hX) W P (fun i => good_reidx (e i) (l i))
    (unlinked_small (by simp only [e2]; exact (p X hX).2.2))).2 ρ g q, key.1]
  simp only [e2]; rfl
end AutomorphicRepresentationsGL
end
end
