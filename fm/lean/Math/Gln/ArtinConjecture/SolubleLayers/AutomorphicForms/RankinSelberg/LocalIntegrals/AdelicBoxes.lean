import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Defs
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
open NumberField Filter Matrix
noncomputable section
namespace ArtinSoluble.X.A12.Loc.AdelicBoxes
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem mem_range {f : R →+* S} (hf : Function.Injective f) (x : GL (Fin N) S) :
    x ∈ (GeneralLinearGroup.map f).range ↔ (∀ i j, ∃ a, f a = x.1 i j) ∧ ∀ i j, ∃ a, f a = x⁻¹.1 i j := by
  refine ⟨by rintro ⟨y, rfl⟩; exact ⟨fun i j => ⟨y.1 i j, rfl⟩, fun i j => ⟨y⁻¹.1 i j, rfl⟩⟩, fun ⟨h, h'⟩ => ?_⟩
  choose a ha using h
  choose b hb using h'
  replace ha : (of a).map f = x.1 := Matrix.ext ha
  replace hb : (of b).map f = x⁻¹.1 := Matrix.ext hb
  have : of a * of b = 1 := Matrix.map_injective hf (by beta_reduce; rw [Matrix.map_mul, ha, hb, Units.mul_inv]; simp)
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, Units.ext ha⟩

theorem exists_pair (a : GL (Fin N) R) : ∃ z, GeneralLinearGroup.map (.fst R S) z = a ∧ GeneralLinearGroup.map (.snd R S) z = 1 := by
  let p (a : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) (R × S) := of fun i j => (a i j, (1 : Matrix (Fin N) (Fin N) S) i j)
  have h1 : (RingHom.fst R S).mapMatrix (p a.1 * p a⁻¹.1) = (RingHom.fst R S).mapMatrix 1 := by rw [RingHom.map_mul, RingHom.map_one]; exact a.mul_inv
  have h2 : (RingHom.snd R S).mapMatrix (p a.1 * p a⁻¹.1) = (RingHom.snd R S).mapMatrix 1 := by rw [RingHom.map_mul, RingHom.map_one]; exact mul_one 1
  have : p a.1 * p a⁻¹.1 = 1 := Matrix.ext fun i j => Prod.ext (congrFun₂ h1 i j) (congrFun₂ h2 i j)
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, Units.ext rfl, Units.ext rfl⟩

open RestrictedProduct in
theorem box {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] {O K : ∀ i, Set (X i)} (c : ∀ i, IsCompact (K i)) (h : ∀ᶠ i in cofinite, K i ⊆ O i) :
    ∃ C, IsCompact C ∧ ∀ a : Πʳ i, [X i, O i], (∀ i, a i ∈ K i) → a ∈ C :=
  ⟨_, ((isEmbedding_coe_of_principal (A := O) (S := {i | K i ⊆ O i})).isInducing.isCompact_preimage' (isCompact_univ_pi c)
    fun a ha => ⟨⟨a, fun i hi => hi (ha i trivial)⟩, rfl⟩).image (RestrictedProduct.continuous_inclusion (le_principal_iff.2 h)),
    fun a ha => ⟨⟨a, fun i hi => hi (ha i)⟩, fun i _ => ha i, rfl⟩⟩

def inf : RamanujanSelberg.G k N →* GL (Fin N) (InfiniteAdeleRing k) := GeneralLinearGroup.map (RingHom.fst _ _)
def fin : RamanujanSelberg.G k N →* GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := GeneralLinearGroup.map (RingHom.snd _ _)

theorem exists_inf (a) : ∃ z : RamanujanSelberg.G k N, inf z = a ∧ fin z = 1 := exists_pair a

theorem continuous_inf : Continuous (inf : RamanujanSelberg.G k N → _) := Continuous.units_map _ (continuous_id.matrix_map continuous_fst)

variable (k N) in
theorem inst : T2Space (InfiniteAdeleRing k) ∧ T2Space (RamanujanSelberg.Ad k) ∧ LocallyCompactSpace (GL (Fin N) (InfiniteAdeleRing k)) ∧
    SigmaCompactSpace (GL (Fin N) (InfiniteAdeleRing k)) := by
  have a : T2Space (InfiniteAdeleRing k) := inferInstanceAs (T2Space ((v : InfinitePlace k) → v.Completion))
  have : LocallyCompactSpace (Matrix (Fin N) (Fin N) (InfiniteAdeleRing k)) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → _))
  have := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := N)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  exact ⟨a, inferInstanceAs (T2Space (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k)), inferInstance,
    ⟨(isSigmaCompact_range (continuous_inf (k := k) (N := N))).of_isClosed_subset isClosed_univ fun a _ => (exists_inf a).imp fun _ => And.left⟩⟩

def mats (a : GL (Fin N) (InfiniteAdeleRing k)) (w : InfinitePlace k) : Matrix (Fin N) (Fin N) ℂ :=
  a.val.map fun x => InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (x w)

theorem mats_injective : Function.Injective (mats (k := k) (N := N)) := fun _ _ h =>
  Units.ext (Matrix.ext fun i j => funext fun w =>
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).injective (congrFun₃ h w i j))

theorem inf_eq_one {t : RamanujanSelberg.G k N} (h : ∀ w, cI w t = 1) : inf t = 1 :=
  mats_injective (funext fun w => (h w).trans (Matrix.map_one _ (by exact map_zero _) (by exact map_one _)).symm)

def int (P : RamanujanSelberg.Pl k → Prop) : Subgroup (RamanujanSelberg.G k N) where
  carrier := {y | ∀ w, P w → cpt w y ∈ RamanujanSelberg.KO w N}
  one_mem' w _ := ((RamanujanSelberg.KO w N).comap (cpt w)).one_mem
  mul_mem' a b w h := ((RamanujanSelberg.KO w N).comap (cpt w)).mul_mem (a w h) (b w h)
  inv_mem' a w h := ((RamanujanSelberg.KO w N).comap (cpt w)).inv_mem (a w h)

theorem entry_mem {w : RamanujanSelberg.Pl k} {x} (h : x ∈ RamanujanSelberg.KO w N) (i j) : x.1 i j ∈ w.adicCompletionIntegers k := by
  obtain ⟨y, rfl⟩ := h; exact (y.1 i j).2

theorem isOpen_int (P : RamanujanSelberg.Pl k → Prop) : IsOpen (int (N := N) P : Set (RamanujanSelberg.G k N)) := by
  have o : IsOpen {a : AutomorphicRepresentationsGL.FiniteAdeles₄ k | ∀ w, P w → a w ∈ w.adicCompletionIntegers k} :=
    RestrictedProduct.isOpen_forall_imp_mem fun w : RamanujanSelberg.Pl k => Valued.isOpen_valuationSubring (w.adicCompletion k)
  have e : ∀ᶠ y : RamanujanSelberg.G k N in nhds 1, ∀ i j w, P w → (y.1 i j).2 w ∈ w.adicCompletionIntegers k :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (o.preimage (f := fun y : RamanujanSelberg.G k N => (y.1 i j).2) (continuous_snd.comp ((Units.continuous_val (M := Matrix _ _ (RamanujanSelberg.Ad k))).matrix_elem i j))).mem_nhds
        fun w h => entry_mem ((int (N := N) P).one_mem w h) i j
  exact Subgroup.isOpen_of_mem_nhds _ ((e.and ((continuous_inv.tendsto' 1 1 inv_one).eventually e)).mono fun y h w p =>
    (mem_range Subtype.val_injective _).2 ⟨fun i j => ⟨⟨_, h.1 i j w p⟩, rfl⟩, fun i j => ⟨⟨_, h.2 i j w p⟩, rfl⟩⟩)

section
variable {C : Set (GL (Fin N) (InfiniteAdeleRing k))} {K : ∀ w : RamanujanSelberg.Pl k, Set (GL (Fin N) (w.adicCompletion k))} (hC : IsCompact C)
  (c : ∀ w, IsCompact (K w)) (h : ∀ᶠ w in cofinite, K w ⊆ (RamanujanSelberg.KO w N : Set _))
include hC c h

theorem exists_compact_val : ∃ C', IsCompact C' ∧ ∀ y : RamanujanSelberg.G k N, inf y ∈ C → (∀ w, cpt w y ∈ K w) → y.1 ∈ C' := by
  have e (i j) : ∃ C', IsCompact C' ∧ ∀ y : RamanujanSelberg.G k N, inf y ∈ C → (∀ w, cpt w y ∈ K w) → y.1 i j ∈ C' := by
    obtain ⟨B, b, m⟩ := box (O := fun w : RamanujanSelberg.Pl k => (w.adicCompletionIntegers k : Set (w.adicCompletion k)))
      (fun w => (c w).image (Units.continuous_val.matrix_elem i j)) (h.mono fun w h => Set.image_subset_iff.2 fun x hx => entry_mem (h hx) i j)
    exact ⟨_, (hC.image (Units.continuous_val.matrix_elem i j)).prod b, fun y a b => ⟨⟨_, a, rfl⟩, m _ fun w => ⟨_, b w, rfl⟩⟩⟩
  choose B b m using e
  exact ⟨_, isCompact_univ_pi fun i => isCompact_univ_pi (b i), fun y a b i _ j _ => m i j y a b⟩

theorem exists_compact : ∃ C', IsCompact C' ∧ ∀ y : RamanujanSelberg.G k N, inf y ∈ C → (∀ w, cpt w y ∈ K w) → y ∈ C' := by
  have := (inst k N).2.1
  obtain ⟨A, a, ha⟩ := exists_compact_val hC c h
  obtain ⟨B, b, hb⟩ := exists_compact_val hC.inv (fun w => (c w).inv) (h.mono fun w h x hx => (RamanujanSelberg.KO w N).inv_mem_iff.1 (h hx))
  exact ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (a.prod (b.image MulOpposite.continuous_op)), fun y p q =>
    ⟨ha y p q, _, hb y⁻¹ (by rwa [map_inv, Set.inv_mem_inv]) fun w => by rw [map_inv, Set.inv_mem_inv]; exact q w, rfl⟩⟩
end

theorem fixed_pair (c : R × S ≃+* R × S) (cc : ∀ x, c (c x) = x) (h : (c (1, 0)).2 = 0) {x y z : R × S} (hx : c x = x) (hy : c y = y)
    (h1 : z.1 = x.1) (h2 : z.2 = y.2) : c z = z := by
  have a : c (1, 0) * (1, 0) = c (1, 0) := by ext <;> simp [h]
  have b := congrArg c a
  rw [map_mul, cc, mul_comm, a] at b
  rw [show z = y + (1, 0) * (x - y) by ext <;> simp [h1, h2], map_add, map_mul, map_sub, b, hx, hy]

theorem lift (g : GlobalChoices k) (hc : ConjStd) (P) : (FixedTimesCentreSubgroup g N).map inf ≤ (FixedTimesCentreSubgroup g N ⊓ int P).map inf := by
  have key (H : Subgroup (RamanujanSelberg.G k N)) (le : H ≤ FixedTimesCentreSubgroup g N) (h : ∀ x ∈ H, ∀ z, inf z = inf x → fin z = fin 1 → z ∈ H) :
      H ≤ ((FixedTimesCentreSubgroup g N ⊓ int P).map inf).comap inf := fun x hx => by
    obtain ⟨z, a, b⟩ := exists_inf (inf x)
    rw [← fin.map_one] at b
    refine ⟨z, ⟨le (h x hx z a b), fun w p => ?_⟩, a⟩
    rw [show cpt w z = cpt w 1 from Units.ext (Matrix.ext fun i j => congr(($b).1 i j w)), map_one]; exact one_mem _
  refine Subgroup.map_le_iff_le_comap.2 (sup_le (key _ le_sup_left fun x hx z a b => ?_) (key _ le_sup_right fun x hx z a b => ?_))
  · obtain ⟨cc, n⟩ := hc k g.c g.hc
    have e {x : RamanujanSelberg.G k N} (h : g.bar x = x) (i j) : g.c (x.1 i j) = x.1 i j := congr(($h).1 i j)
    exact Units.ext (Matrix.ext fun i j => fixed_pair (R := InfiniteAdeleRing k) (S := AutomorphicRepresentationsGL.FiniteAdeles₄ k) g.c cc
      (RestrictedProduct.ext _ _ fun w => norm_eq_zero.1 ((n _ w).trans (norm_eq_zero.2 rfl))) (z := z.1 i j) (e hx i j) (e (map_one _) i j)
      congr(($a).1 i j) congr(($b).1 i j))
  refine Subgroup.mem_center_iff.2 fun y => ?_
  have p : inf (y * z) = inf (z * y) := by simpa only [map_mul, a] using congrArg inf (Subgroup.mem_center_iff.1 hx y)
  have q : fin (y * z) = fin (z * y) := by simp only [map_mul, b, map_one, mul_one, one_mul]
  exact Units.ext (Matrix.ext fun i j => Prod.ext congr(($p).1 i j) congr(($q).1 i j))

end ArtinSoluble.X.A12.Loc.AdelicBoxes
