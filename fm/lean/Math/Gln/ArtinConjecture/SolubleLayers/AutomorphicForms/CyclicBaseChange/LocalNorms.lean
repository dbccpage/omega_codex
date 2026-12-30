import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.NormsPrimeDegree
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
noncomputable section
open scoped TensorProduct Classical
namespace ArtinSoluble.X.CyclicBaseChange₂.PrimeDegreeNorms

def Symbol {M : Type} [Field M] (g : M) (ρ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M) : Prop :=
  ∀ L : IntermediateField M (AlgebraicClosure M), FiniteDimensional M L → IsAbelianGalois M L →
    ((∀ z ∈ L, ρ z = z) ↔ ∃ b : L, g = Algebra.norm M b)

def HasSymbols (F : Type) [Field F] : Prop := ∀ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L →
  ∃ (M : Type) (_ : Field M) (f : F →+* M) (b : AlgebraicClosure F ≃+* AlgebraicClosure M),
    (∀ a, b (algebraMap _ _ a) = algebraMap _ _ (f a)) ∧ (∀ z, z ∈ L ↔ ∃ a : M, b z = algebraMap _ _ a) ∧
    ∀ g : Mˣ, ∃ ρ ρ', Symbol (letI := f.toAlgebra; Algebra.norm F g.1) ρ ∧ Symbol g.1 ρ' ∧ ∀ z, b (ρ z) = ρ' (b z)

theorem hasSymbols (x : LocalCorrespondence.LF) : HasSymbols x.K := fun L hL => by
  obtain ⟨all, san, ⟨a, ε, r, h⟩, -, -, -, nat⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨y, e, he⟩ := all.2 x L hL
  have sy (x : LocalCorrespondence.LF) (w : x.W) : Symbol (a x w).1 w.1.1 := fun L _ _ => (h.1 x).2.2 L w
  refine ⟨y.K, inferInstance, e.f, e.b, e.comm, he, fun g => ?_⟩
  obtain ⟨w', rfl⟩ := (h.1 y).1 g
  obtain ⟨w, hw, -⟩ := san.2.1 x y e w'
  have := sy x w
  rw [((nat a ε r h).2 x y e).1 w' w hw] at this
  exact ⟨w.1.1, w'.1.1, this, sy y w', hw⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

theorem HasSymbols.norm (H : HasSymbols F) (hp : (Nat.card (E ≃ₐ[F] E)).Prime) {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] {g : N} (g0 : g ≠ 0) {y : E} (hy : Algebra.norm F y = Algebra.norm F g) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra F M) (e : N ≃ₐ[F] M) (z : M ⊗[F] E),
      ∏ τ : E ≃ₐ[F] E, act M τ z = algebraMap M _ (e g) := by
  have i : N →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have ei : N ≃ₐ[F] i.fieldRange := AlgEquiv.ofInjectiveField i
  have ej : E ≃ₐ[F] j.fieldRange := AlgEquiv.ofInjectiveField j
  obtain ⟨M, _, f, b, h1, h2, h3⟩ := H i.fieldRange ei.toLinearEquiv.finiteDimensional
  let _ := f.toAlgebra
  have : CharZero M := charZero_of_injective_ringHom f.injective
  let β : AlgebraicClosure F →ₐ[F] AlgebraicClosure M := ⟨b.toRingHom, h1⟩
  have rg : (β.comp i).range = (IsScalarTower.toAlgHom F M (AlgebraicClosure M)).range := by
    ext z
    obtain ⟨z, rfl⟩ := b.surjective z
    exact Iff.trans (exists_congr fun _ => b.injective.eq_iff) ((h2 z).trans (exists_congr fun _ => eq_comm))
  have e : N ≃ₐ[F] M := ((AlgEquiv.ofInjectiveField _).trans (Subalgebra.equivOfEq _ _ rg)).trans (AlgEquiv.ofInjectiveField _).symm
  obtain ⟨ρ, ρ', r1, r2, r3⟩ := h3 (Units.mk0 (e g) (by simpa using g0))
  have := Fact.mk hp
  have : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card rfl
  have : IsAbelianGalois F E := .of_isCyclic F E
  have fx := (r1 j.fieldRange ej.toLinearEquiv.finiteDimensional (.of_algHom ej.symm.toAlgHom)).2
    ⟨ej y, (Algebra.norm_eq_of_algEquiv e g).trans ((Algebra.norm_eq_of_algEquiv ej y).trans hy).symm⟩
  exact ⟨M, _, _, e, of_symbol hp (β.comp j) ρ' (fun x => (r3 (j x)).symm.trans (congrArg b (fx _ ⟨x, rfl⟩))) (e g)
    fun L a b => (r2 L a b).1⟩

open Matrix in
theorem HasSymbols.ell (H : HasSymbols F) {s : E ≃ₐ[F] E} (hs : ∀ τ, τ ∈ Subgroup.zpowers s) (hp : (orderOf s).Prime) {n : ℕ}
    {γ : GL (Fin n) F} (ell : Irreducible γ.val.charpoly) {y : E} (hy : Algebra.norm F y = γ.val.det) :
    ∃ δ, Commute δ (GeneralLinearGroup.map (algebraMap F E) γ) ∧
      SimpleTraceFormula.nrm (GeneralLinearGroup.map s.toRingEquiv.toRingHom) (orderOf s) δ = GeneralLinearGroup.map (algebraMap F E) γ := by
  obtain ⟨N, _, _, _, ρ, g, g1, g2⟩ := exists_field γ.val ell
  have g0 : g ≠ 0 := (Algebra.norm_ne_zero_iff (R := F)).1 (g2.trans_ne γ.det_ne_zero)
  obtain ⟨M, _, _, e, z, hz⟩ := H.norm (by rwa [← orderOf_eq_card_of_forall_mem_zpowers hs]) g0 (hy.trans g2.symm)
  obtain ⟨Φ, p1, p2⟩ := exists_mat (E := E) (ρ.comp e.symm.toAlgHom)
  have hγ : (GeneralLinearGroup.map (algebraMap F E) γ).val = Φ (algebraMap M _ (e g)) := by
    rw [p1, show (ρ.comp e.symm.toAlgHom) (e g) = γ.val by simpa using g1]; rfl
  have u := (g0.isUnit.map e).map (algebraMap M (M ⊗[F] E))
  rw [← hz, IsUnit.prod_univ_iff] at u
  obtain ⟨δ, hδ⟩ := (u 1).map Φ
  have it (k : ℕ) : ((GeneralLinearGroup.map s.toRingEquiv.toRingHom)^[k] δ).val = Φ (act M (s ^ k) z) := by
    induction k with
    | zero => rw [pow_zero]; exact hδ
    | succ k ih => rw [Function.iterate_succ_apply', pow_succ', map_mul, AlgEquiv.mul_apply, p2, ← ih]; rfl
  refine ⟨δ, .units_of_val (by rw [hδ, hγ]; exact (Commute.all _ _).map Φ), Units.ext ?_⟩
  rw [hγ, ← hz, prod_gen hs, Finset.prod_range, ← List.prod_ofFn, ← List.prod_reverse, SimpleTraceFormula.nrm, ← Units.coeHom_apply,
    map_list_prod, map_list_prod, List.map_reverse, List.map_reverse, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, Units.coeHom_apply, it]
end PrimeDegreeNorms

open Matrix in
theorem PrimeDegreeNorms.main {F E : Type} [Field F] [CharZero F] [Field E] (ι : F →+* E) (s : E ≃+* E) {d : ℕ} (hd : d.Prime)
    (ord : orderOf s = d) (fix : ∀ x, s x = x ↔ x ∈ ι.range) :
    (∀ y, ∏ i ∈ Finset.range d, (s ^ i) y = ι (letI := ι.toAlgebra; Algebra.norm F y)) ∧
    (HasSymbols F → ∀ (n : ℕ) (γ : GL (Fin n) F), Irreducible γ.val.charpoly →
      (∃ y, ∏ i ∈ Finset.range d, (s ^ i) y = ι γ.val.det) → ∃ δ, Commute δ (GeneralLinearGroup.map ι γ) ∧
        SimpleTraceFormula.nrm (GeneralLinearGroup.map s.toRingHom) d δ = GeneralLinearGroup.map ι γ) := by
  let _ := ι.toAlgebra
  let f : (E ≃ₐ[F] E) →* (E ≃+* E) := .mk' AlgEquiv.toRingEquiv fun _ _ => rfl
  obtain ⟨t, rfl⟩ : ∃ t, f t = s := ⟨.ofRingEquiv (f := s) fun a => (fix _).2 ⟨a, rfl⟩, rfl⟩
  rw [orderOf_injective f fun a b h => AlgEquiv.ext (RingEquiv.congr_fun h)] at ord
  subst ord
  obtain ⟨_, _, h⟩ := cyclic t (orderOf_pos_iff.1 hd.pos) fun x => (fix x).1
  have e (y) : ∏ i ∈ Finset.range (orderOf t), (f t ^ i) y = ι (Algebra.norm F y) := by
    simp only [← map_pow]
    exact ((Algebra.norm_eq_prod_automorphisms F y).trans (prod_gen h _)).symm
  exact ⟨e, fun H n γ ell ⟨y, hy⟩ => H.ell h hd ell (ι.injective ((e y).symm.trans hy))⟩
end ArtinSoluble.X.CyclicBaseChange₂
