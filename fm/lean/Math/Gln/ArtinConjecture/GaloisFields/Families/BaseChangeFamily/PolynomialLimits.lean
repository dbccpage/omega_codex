import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFamily
open NumberField Polynomial Filter ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open DworkFamily.St (Fld Gal AbsGaloisRat cyc)
open ArtinGalois.ZW (RootsPow)

theorem ofRoots_coeff_zero {R : Type} [CommRing R] (r : Multiset R) : (ofRoots r).coeff 0 = 1 := by
  simp [ofRoots, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]

theorem exists_ofRoots {k : Type} [Field k] [IsAlgClosed k] {P : k[X]} (h : P.coeff 0 = 1) :
    ∃ r, P = ofRoots r := by
  have h0 : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr e
    have := (Polynomial.mem_roots'.1 hr).2
    rw [e, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, h] at this
    exact one_ne_zero this
  refine ⟨P.roots.map (·⁻¹), ?_⟩
  have key : ∀ m : Multiset k, (∀ r ∈ m, r ≠ 0) →
      (m.map fun r => X - C r).prod = C (m.map fun r => -r).prod * ofRoots (m.map (·⁻¹)) := by
    intro m
    induction m using Multiset.induction with
    | empty => simp [ofRoots]
    | cons a m ih =>
      intro hm
      have ha : a ≠ 0 := hm a (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.prod_cons, ofRoots_cons,
        ih fun r hr => hm r (Multiset.mem_cons_of_mem hr), map_mul, map_neg]
      have e : C a * C a⁻¹ = (1 : k[X]) := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      linear_combination (-(X * C (m.map fun r => -r).prod * ofRoots (m.map (·⁻¹)))) * e
  have e := (IsAlgClosed.splits P).eq_prod_roots
  rw [key _ h0] at e
  have ec := congrArg (fun Q => Q.coeff 0) e
  simp only [mul_coeff_zero, coeff_C_zero, ofRoots_coeff_zero, mul_one, h] at ec
  rw [← mul_assoc, ← map_mul, ← ec, map_one, one_mul] at e
  exact e

theorem rootsPow_unique {k : Type} [Field k] [IsAlgClosed k] {f : ℕ} {P Q Q' : k[X]} (h : P.coeff 0 = 1)
    (hQ : RootsPow f P Q) (hQ' : RootsPow f P Q') : Q = Q' := by
  obtain ⟨r, hr⟩ := exists_ofRoots h
  simpa using (hQ k (RingHom.id k) r (by simpa using hr)).trans (hQ' k (RingHom.id k) r (by simpa using hr)).symm

theorem coeff_powSum {R : Type} [CommRing R] (d : ℕ) (c : ℕ → R) (i : ℕ) :
    (∑ j ∈ Finset.range d, C (c j) * X ^ j).coeff i = if i ∈ Finset.range d then c i else 0 := by
  simp [Finset.sum_ite_eq]

theorem hasLim_eval₂ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {σ : Type}
    (Φ : MvPolynomial σ ℤ) {a : σ → ℕ → F} {z : σ → Ultra F} (h : ∀ k, HasLim (a k) (z k)) :
    HasLim (fun m => MvPolynomial.eval₂ (Int.castRingHom F) (fun k => a k m) Φ)
      (MvPolynomial.eval₂ (Int.castRingHom (Ultra F)) z Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C]
    simpa using HasLim.const (F := F) (c : F)
  | add P Q hP hQ => simpa [MvPolynomial.eval₂_add] using hP.add hQ
  | mul_X P k hP => simpa [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hP.mul (h k)

theorem eval₂_map {R S σ : Type} [CommRing R] [CommRing S] (g : R →+* S) (c : σ → R) (Φ : MvPolynomial σ ℤ) :
    g (MvPolynomial.eval₂ (Int.castRingHom R) c Φ) = MvPolynomial.eval₂ (Int.castRingHom S) (fun k => g (c k)) Φ := by
  rw [MvPolynomial.eval₂_comp_left g, show g.comp (Int.castRingHom R) = Int.castRingHom S from RingHom.ext_int _ _]
  rfl

theorem field_eq {K K' : IntermediateField ℚ Qb} (h : K.fixingSubgroup = K'.fixingSubgroup) : K = K' := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, h, InfiniteGalois.fixedField_fixingSubgroup]

theorem chain_reach {F : ℕ → Fld} {e : ℕ → ℕ} :
    ∀ m, (∀ i < m, ArtinGalois.Data.CycExt (e i) (F i) (F (i + 1))) → ArtinGalois.Fam.Reach (F 0) (F m)
  | 0, _ => Relation.ReflTransGen.refl
  | m + 1, h => (chain_reach m fun i hi => h i (Nat.lt_succ_of_lt hi)).tail ⟨_, h m (Nat.lt_succ_self m)⟩

theorem chain_le {F : ℕ → Fld} {e : ℕ → ℕ} :
    ∀ m, (∀ i < m, ArtinGalois.Data.CycExt (e i) (F i) (F (i + 1))) → F 0 ≤ F m
  | 0, _ => le_rfl
  | m + 1, h => (chain_le m fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h m (Nat.lt_succ_self m)).1

theorem ofField_seq (p : ℕ) (K : IntermediateField ℚ Qb) [FiniteDimensional ℚ K] :
    IsFieldSeq (LimitField.ofField p K).toSubgroup (fun _ => Gal K) :=
  fun s => toGQ_ofSeq_mem_iff_eventually ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen⟩ s

theorem ev_not_mem {p : ℕ} [Fact p.Prime] {v : ℕ → QPlace} (h : Place.ofSeq p v ∉ pPlaces p) :
    ∀ᶠ m in NatHyperfilter, ¬ ((p : AlgebraicIntegers₃) ∈ (v m).ideal) := by
  have h1 : ¬ ∀ᶠ m in NatHyperfilter, (v m).char = p := fun e => h <| by
    show (Place.ofSeq p v).char = Germ.const p
    rw [Place.char_ofSeq]
    exact Germ.coe_eq.2 e
  exact (Ultrafilter.eventually_not.2 h1).mono fun m hm e => hm (QPlace.char_eq_of_mem (Fact.out) e)

theorem conj_complexConjugation_not_mem_of_le {p : ℕ} [Fact p.Prime] (B : ArtinSoluble.Z.Base p) {π : Form} (h : π.G ≤ B.E.toSubgroup) :
    ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ π.G := by
  intro g hg
  haveI := Subgroup.normal_of_index_eq_two B.index
  refine B.imaginary ?_
  have := (inferInstance : B.E.toSubgroup.Normal).conj_mem _ (h hg) g⁻¹
  simpa [mul_assoc] using this

end ArtinGaloisProofs.BaseChangeFamily
