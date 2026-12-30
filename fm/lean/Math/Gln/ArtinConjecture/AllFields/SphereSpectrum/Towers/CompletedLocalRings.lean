import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszPowers
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.CompletedTowers
open CategoryTheory IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields.OperatorCalculus
variable {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} {Y Y' : OperatorCalculus.Cx A} {z : End Y} {z' : End Y'} {j : ℤ}

variable (x z z') in
def Retr : Prop := ∃ (c : A) (f : Y ⟶ Y') (g : Y' ⟶ Y), IsUnit (x c) ∧ Htpy (f ≫ g) (c • 𝟙 _) ∧ Htpy (z ≫ f) (f ≫ z')

lemma Retr.cuts {S : Type} [CommRing S] (h : Retr x z z') (q : R →+* S) (k : Cuts (q.comp x) z' j) : Cuts (q.comp x) z j := by
  obtain ⟨c, f, g, u, e, n⟩ := h
  have d (i) : RieszCalculus.Dom (q.comp x) i 0 z z' := fun P r h => by
    have := ((RieszCalculus.near (RieszCalculus.comm_aeval (n.null _) P i)).2 (h.precomp f)).postcomp g
    rw [Category.assoc, RieszCalculus.near (Htpy.null _ ⟨e.some.compLeft _⟩ i), Linear.comp_smul, Category.comp_id] at this
    rw [pow_zero, one_mul]
    exact this.of_smul (u.map q)
  exact ⟨fun i => ⟨_, RieszCalculus.transfer (k.1 i).choose_spec (d i)⟩, fun i l => RieszCalculus.transfer_nil (k.2 i l) (d i), RieszCalculus.transfer_nil k.3 (d j)⟩

variable [IsCNL R]

lemma Retr.summand (h : Retr x z z') (m : Summand x z) (m' : Summand x z') : ∃ (F : m.P ⟶ m'.P) (G : _), Htpy (F ≫ G) (𝟙 _) := by
  obtain ⟨c, f, g, u, ⟨e⟩, ⟨n⟩⟩ := h
  obtain ⟨v, hv⟩ := u.exists_left_inv
  have e' : Homotopy ((hat x).cx.map (f ≫ g)) ((hat x).cx.map (c • 𝟙 _)) := (hat x).F.mapHomotopy e
  have n' : Homotopy ((hat x).cx.map (z ≫ f)) ((hat x).cx.map (f ≫ z')) := (hat x).F.mapHomotopy n
  rw [Functor.map_comp, Coeff.coeffComplex_map_smul, CategoryTheory.Functor.map_id] at e'
  rw [Functor.map_comp, Functor.map_comp] at n'
  obtain ⟨k⟩ := m.ι_natural m' ⟨n'⟩
  refine ⟨m.ι ≫ (hat x).cx.map f ≫ m'.π, m'.ι ≫ (hat x).cx.map g ≫ (v • m.π),
    ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans <| (k.symm.compRight _).trans ((Homotopy.ofEq ?_).trans
    (((e'.compRight (v • m.π)).compLeft m.ι).trans (.ofEq ?_)))⟩⟩
  · simp only [Category.assoc]
  · rw [Linear.comp_smul, Linear.smul_comp, smul_smul, hv, one_smul, Category.id_comp, m.ι_π]

lemma Retr.le (h : Retr x z z') {m : Summand x z} {m' : Summand x z'} {I I' v v' ε ε'} (t : m.Top j I v ε) (t' : m'.Top j I' v' ε') :
    I' ≤ I := fun r hr => by
  obtain ⟨F, G, ⟨k⟩⟩ := h.summand m m'
  have := t.above (j + 1) (by omega)
  have e (y) : ε ((G.f j).hom ((F.f j).hom y)) = ε y := by
    have := k.comm j
    rw [dNext_eq _ (i' := j + 1) rfl, prevD_eq _ (j' := j - 1) (by simp)] at this
    simpa [t.exact.apply_apply_eq_zero, Subsingleton.elim ((m.P.d j (j + 1)).hom y) 0] using congrArg (fun f => ε (f.hom y)) this
  obtain ⟨y, hy⟩ := t.surj 1
  obtain ⟨w, hw⟩ := (t'.exact ((F.f j).hom (r • y))).1 (by
    rw [map_smul, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul])
  have := e (r • y)
  rw [← hw, show (G.f j).hom ((m'.P.d (j - 1) j).hom w) = (m.P.d (j - 1) j).hom ((G.f _).hom w) from congr($(G.comm _ j).hom w).symm,
    t.exact.apply_apply_eq_zero, map_smul, hy, Algebra.smul_def, mul_one] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm

theorem Retr.oneModule (h : Retr x z z') (h' : Retr x z' z) {I v} (o : OneModule x z' j) (d : Defines x (maximalIdeal R) z' j I v) :
    OneModule x z j ∧ ∃ v, Defines x (maximalIdeal R) z j I v := by
  have c := h.cuts _ o.cuts
  obtain ⟨m, mm⟩ := exists_summand c.riesz
  obtain ⟨m', mm'⟩ := exists_summand o.cuts.riesz
  obtain ⟨J, w, e⟩ := exists_defines (J := maximalIdeal R) c
  obtain ⟨ε, t⟩ := e.top m mm
  obtain ⟨ε', t'⟩ := d.top m' mm'
  refine ⟨m.oneModule c fun i l => ?_, w, (h.le t t').antisymm (h'.le t' t) ▸ e⟩
  obtain ⟨F, G, ⟨k⟩⟩ := h.summand m m'
  rw [HomologicalComplex.exactAt_iff_isZero_homology, Limits.IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← k.homologyMap_eq,
    HomologicalComplex.homologyMap_comp, (o.exact m' i l.ne).isZero_homology.eq_zero_of_tgt (HomologicalComplex.homologyMap F i), Limits.zero_comp]

variable {p : ℕ} [Fact p.Prime]

theorem exists_hull [IsNoetherianRing A] [FFinite p A] (x : A →+* R) (hp : (p : R) ∈ maximalIdeal R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : FFinite p B) (f : A →+* B) (τ : B →+* R),
      PEtale p f ∧ f.Flat ∧ IsLocalHom τ ∧ τ.comp f = x := by
  obtain ⟨C, _, _, _, _, f, g, et, _, rfl⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (_ : FFinite p C)
      (f : A →+* C) (g : C →+* R), PEtale p f ∧ IsLocalHom g ∧ g.comp f = x := by
    let P := (maximalIdeal R).comap x
    have u (a : P.primeCompl) : IsUnit (x a) := not_not.1 a.2
    refine ⟨Localization.AtPrime P, _, inferInstance, inferInstance, inferInstance, _, IsLocalization.lift u, Stalk.etale_loc _,
      ((local_hom_TFAE _).out 1 3).2 ?_, IsLocalization.lift_comp u⟩
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, IsLocalization.lift_comp]
    exact Ideal.map_comap_le
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 hp)
  have : IsCNL (AdicCompletion (maximalIdeal C) C) := {}
  let r : AdicCompletion (maximalIdeal C) C →+* ResidueField C := (AdicCompletion.evalOneₐ _).toRingHom
  have : IsLocalHom r := .of_surjective r (AdicCompletion.evalOneₐ_surjective _)
  have e := PEtale.adicCompletion p C (maximalIdeal C)
  obtain ⟨τ, ⟨a, b⟩, -⟩ := Stalk.lift e (residue_surjective (R := R)) g ((ResidueField.map g).comp r) rfl
  have : IsLocalHom ((residue R).comp τ) := by rw [b]; infer_instance
  refine ⟨_, _, ‹_›, inferInstance, _, τ, e.comp et, (e.comp et).flat (maximalIdeal_le_jacobson _ fun u => hp ?_),
    isLocalHom_of_comp τ (residue R), by rw [← a]; rfl⟩
  simpa using u.map τ

theorem exists_ultraPt {κ : Type} [Field κ] (y : R →+* κ) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (ι : κ →+* K) (η : UltraRing R →+* K), ∀ r, η (algebraMap R _ r) = ι (y r) := by
  let := y.toAlgebra
  have k (T : Type) [CommRing T] [Nontrivial T] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (T →+* K) :=
    let ⟨P, _⟩ := Ideal.exists_maximal T
    ⟨AlgebraicClosure P.ResidueField, _, inferInstance, ⟨algebraMap _ _⟩⟩
  obtain ⟨K, _, _, ⟨q⟩⟩ := k (TensorProduct R (UltraRing R) κ)
  exact ⟨K, _, ‹_›, q.comp Algebra.TensorProduct.includeRight.toRingHom, q.comp Algebra.TensorProduct.includeLeftRingHom,
    fun r => congrArg q (RingHom.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap r)⟩

end ArtinAllFields.SphereSpectrum.CompletedTowers
