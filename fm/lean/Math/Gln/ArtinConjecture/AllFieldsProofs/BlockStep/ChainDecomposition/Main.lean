import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.ChainDecomposition.ParabolicRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.ChainDecomposition.Orbits
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.ChainDecomposition.Coefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.CoefficientDirectSum
open CategoryTheory Function ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂
variable {p n M N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R]
  {X : Side p K} {S : Set (Pl K)}

section
variable {𝔅 : Set (GA K N × H × R)} {Hs : Subgroup (GA K N)} {P : Rep.{0} R H → Prop}

theorem IsRel.exists_terms (r : IsRel S 𝔅 Hs P) (A : Set (Pos K)) (Z₀ : List (SubspaceFlagVertex K N) → Set (GA K N))
    (act : ∀ (V : Rep.{0} R H) γ s, ∀ a ∈ vanish R V (Z₀ s), (sysOf X S 𝔅 V A).ρ γ a ∈ vanish R V (Z₀ (s.map ((sysOf X S 𝔅 V A).act γ)))) (k : ℤ) :
    ∃ (ι : Type) (Ω : ∀ V, P V → (ι →₀ V) →ₗ[R] (functionChainComplex X S (indSub 𝔅 V) A).X k),
      (∀ V h, Injective (Ω V h) ∧ ∀ x, x ∈ LinearMap.range (Ω V h) ↔
        IsDifferentialGraded.val _ k x ∈ Cls (sysOf X S 𝔅 V A) fun s => vanish R V (Z₀ s)) ∧
      ∀ (V V' : Rep.{0} R H) (h : P V) (h' : P V') (f : V ⟶ V') i v, ((chMap X S 𝔅 f (le_refl A)).f k).hom (Ω V h (.single i v)) = Ω V' h' (.single i (f.hom v)) := by
  have v0 : (sysOf X S 𝔅 (Rep.trivial R H PUnit) A).Valid := X.valid_sys
  obtain ⟨T, ne, hT⟩ := v0.exists_reps
  choose J θ mem inj surj nat using fun s : OrbitRepresentativeSimplex T (-k) => r.exists_copies (p := p) (Z₀ s.1) (X.alive A s.1)
  choose Ω single inj' range using fun V (h : P V) =>
    exists_omega (Φ := sysOf X S 𝔅 V A) X.valid_sys ne hT (-k) (fun s => vanish R V (Z₀ s)) (act V) J (fun s => θ s V h)
      (fun s => mem s V h) (fun s => inj s V h) (fun s => surj s V h)
  have dg (V : Rep.{0} R H) : IsDifferentialGraded R (sysOf X S 𝔅 V A).Ch := X.valid_sys.isDifferentialGraded₂
  have m (V : Rep.{0} R H) (h : P V) w : Ω V h w ∈ DifferentialGrading.X (-k) := ((range V h _).1 ⟨w, rfl⟩).1
  let Ω' (V : Rep.{0} R H) (h : P V) : ((Σ s, J s) →₀ V) →ₗ[R] (functionChainComplex X S (indSub 𝔅 V) A).X k := (Ω V h).codRestrict ((dg V).term k) (m V h)
  have val (V : Rep.{0} R H) (h : P V) w : (dg V).val k (Ω' V h w) = Ω V h w := rfl
  refine ⟨_, Ω', fun V h => ⟨fun a b e => inj' V h ((val V h a).symm.trans ((congrArg _ e).trans (val V h b))), fun x => ⟨?_, fun hx => ?_⟩⟩,
    fun V V' h h' f i v => ?_⟩
  · rintro ⟨w, rfl⟩; exact ((range V h _).1 ⟨w, rfl⟩).2
  · obtain ⟨w, e⟩ := (range V h _).2 ⟨(dg V).val_mem x, hx⟩
    exact ⟨w, (dg V).val_injective ((val V h w).trans e)⟩
  · refine (dg V').val_injective ((ExactFreeChains.val_chMap X f k _).trans ?_)
    obtain ⟨s, i⟩ := i
    rw [val, val, single, single, (isMap_sysOf X S 𝔅 f le_rfl).map_of (mem s V h _).1, List.map_id]
    exact congrArg _ (funext (nat s V V' h h' f i v))

end

variable {Φ : Rep.{0} R (GroupTimesTorus n M K) ⥤ ArtinAllFields.CyclicPatchedModules.Cx R} {B : Blk n M K}

theorem isSum_of (h : ∀ k, ∃ (ι : Type) (Ω : ∀ V, IsSmoothOfLevel S B V → (ι →₀ V) →ₗ[R] (Φ.obj V).X k),
    (∀ V h, Bijective (Ω V h)) ∧ ∀ V V' h h' (f : V ⟶ V') i v, ((Φ.map f).f k).hom (Ω V h (.single i v)) = Ω V' h' (.single i (f.hom v))) :
    IsSum S B Φ := fun k => by
  obtain ⟨ι, Ω, bij, nat⟩ := h k
  refine ⟨ι, fun V l => (LinearEquiv.ofBijective _ (bij V l)).symm, fun V V' l l' f v a => ?_⟩
  obtain ⟨w, rfl⟩ := (bij V l).2 v
  have e : ((Φ.map f).f k).hom (Ω V l w) = Ω V' l' (w.mapRange f.hom (map_zero _)) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapRange_add (fun x y => map_add f.hom x y), map_add]
    | single i v => rw [nat V V' l l', Finsupp.mapRange_single]
  rw [e]
  simp

variable [Algebra ℤ_[p] R] {C : Blk N M K} {δ : Fin N → (Af K)ˣ →* Rˣ} {ι : Fin n → Fin N}

theorem isRel_tor (fin : S.Finite) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) (le : C.V ⊆ S) :
    IsRel S (torRel X S δ C ι) ((Par.blockParabolicSubgroup₃ C).comap (part S)) (IsSmoothOfLevel S B) where
  cl := Par.isClosed_parabolic.preimage (continuous_part S)
  off := off_tor X C δ ι
  ex b m := by
    have h : IsSmoothRep (Rep.trivial R (GroupTimesTorus n M K) R) := fun _ => .of_forall fun _ => rfl
    obtain ⟨_, -, -, e⟩ := exists_rep_tor X C δ ι fin nil sm le h
    exact e b m
  rep V h := by
    obtain ⟨A, a, b, -⟩ := exists_rep_tor X C δ ι fin nil sm le h.smooth
    exact ⟨A, a, b⟩
  trans := exists_trans S C

variable (r : IsRel S (torRel X S δ C ι) ((Par.blockParabolicSubgroup₃ C).comap (part S)) (IsSmoothOfLevel S B))
include r

theorem isSum_chains (A : Set (Pos K)) : IsSum S B (chains X S (torRel X S δ C ι) A) := isSum_of fun k => by
  obtain ⟨J, Ω, h, nat⟩ := r.exists_terms (X := X) A (fun _ => ∅) (fun _ _ _ _ _ => by simp) k
  refine ⟨J, Ω, fun V l => ⟨(h V l).1, fun x => ((h V l).2 x).2 ?_⟩, nat⟩
  show IsDifferentialGraded.val _ k x ∈ _
  induction IsDifferentialGraded.val _ k x using Sys.Ch.ind with
  | of s a m => exact Submodule.subset_span ⟨s, a, m, by simp, rfl⟩
  | add x y a b => exact add_mem a b

theorem isSum_ker {A A' : Set (Pos K)} (le : A' ⊆ A) : IsSum S B (kernelComplexFunctor (chainsRestrict X S (torRel X S δ C ι) le)) := isSum_of fun k => by
  obtain ⟨J, Ω, h, nat⟩ := r.exists_terms (X := X) A (fun s => X.alive A' s)
    (fun V γ s a m => (X.valid_sys (S := S) (U := cong p K N) (π := indSub (torRel X S δ C ι) V) (A := A')).null_act γ s a m) k
  let res (V) := ((chainsRestrict X S (torRel X S δ C ι) le).app V).f k
  have ker (V : Rep.{0} R (GroupTimesTorus n M K)) (x : (functionChainComplex X S (indSub (torRel X S δ C ι) V) A).X k) : (res V).hom x = 0 ↔
      IsDifferentialGraded.val _ k x ∈ Cls (sysOf X S (torRel X S δ C ι) V A) fun s => vanish R V (X.alive A' s) := by
    have hm := isMap_sysOf X S (torRel X S δ C ι) (𝟙 V) le
    have dg : IsDifferentialGraded R (sysOf X S (torRel X S δ C ι) V A').Ch := X.valid_sys.isDifferentialGraded₂
    refine (map_eq_zero_iff (dg.val k) dg.val_injective).symm.trans ?_
    rw [show dg.val k ((res V).hom x) = _ from IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S (torRel X S δ C ι) (𝟙 V) le) x]
    rw [← LinearMap.mem_ker, hm.ker X.valid_sys X.valid_sys]
    exact Iff.rfl
  refine ⟨J, fun V l => (Ω V l).codRestrict (LinearMap.ker (res V).hom) fun w => (ker V _).2 (((h V l).2 _).1 ⟨w, rfl⟩),
    fun V l => ⟨fun a b e => (h V l).1 (congrArg Subtype.val e), fun x => ?_⟩, fun V V' l l' f i v => Subtype.ext (nat V V' l l' f i v)⟩
  obtain ⟨w, e⟩ := ((h V l).2 x.1).2 ((ker V x.1).1 x.2)
  exact ⟨w, Subtype.ext e⟩

end ArtinAllFieldsProofs.CoefficientDirectSum
