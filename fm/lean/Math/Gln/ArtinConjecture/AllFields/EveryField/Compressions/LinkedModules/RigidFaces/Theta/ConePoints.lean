import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Theta.KatzMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Theta.IntegralSpecialization
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndProducts
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Numbering
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.StandardKernels
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
open RankInduction₂ RankInduction₂.Purity₃ IsLocalRing ArtinSoluble.Iwasawa Function
open ArtinSoluble (Iwasawa PComplete MatRep)
open ArtinSoluble.CA (IsCNL)
open Pat (OO ultraLimitHom)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {C : Cut n} {B R : Type} [CommRing B] [CommRing R]

theorem pComplete [IsCNL B] (g : 𝒰 W D.K n →+* B) [IsLocalHom g] : PComplete p B :=
  .of_mem (maximalIdeal B) (map_natCast g p ▸ map_nonunit g _ (Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)))

theorem xi_spec [IsCNL B] [PComplete p B] [IsCNL R] [PComplete p R] {f : 𝒰 W D.K n →+* B} [IsLocalHom f] (le : sols W n T ≤ RingHom.ker f) (σ : B →+* R) [IsLocalHom σ]
    {ρ : MatRep D.K.G (Fin (n + 1)) B} {ρ' : MatRep D.K.G (Fin (n + 1)) R} (e : ∀ a, ρ a = ((uS W D.K n).mat a).map f) (e' : ∀ a i l, ρ' a i l = σ.comp f ((uS W D.K n).mat a i l)) (s : Bool) :
    Associated (mapCoeff _ σ (BlockStep₂.xi T (bif !s then MC.dualRep ρ else ρ))) (BlockStep₂.xi T (bif s then ρ' else MC.dualRep ρ')) := by
  obtain ⟨ρ₀, e₀, un, c⟩ := DirectSums.exists_mat f le
  obtain rfl : ρ = ρ₀ := MonoidHom.ext fun a => (e a).trans (Matrix.ext (e₀ a)).symm
  obtain rfl : ρ' = ρ.map σ := MonoidHom.ext fun a => Matrix.ext fun i l => (e' a i l).trans (congrArg σ (e₀ a i l).symm)
  have r : ρ.IsRep B T.set := by constructor <;> first | exact c inferInstance ‹_› | exact un | exact ArtinSoluble.PComplete.mem_maximalIdeal p B
  cases s <;> simp only [Bool.not_true, Bool.not_false, cond_true, cond_false]
  · rw [show MC.dualRep (ρ.map σ) = (MC.dualRep ρ).map σ from rfl]; exact (BlockStep₂.xi_map (ρ := MC.dualRep ρ) r.dual σ).symm
  · exact (BlockStep₂.xi_map r σ).symm

variable [Algebra ℤ_[p] W] {𝔱 : ComplexChoices W D} {𝔶 x : Ideal (𝒰 (OO W) D.K n)}

theorem val_fin (r : Ready 𝔱 A 𝔶 S) (𝔞 : LevelAlphabet 𝔱 S) : ∃ (Λ : Type) (_ : CommRing Λ) (f : 𝒰 (OO W) D.K n →+* Λ) (j : Λ →+* _), f.Finite ∧ j.comp f = gen (Cond.locus {} 𝔶 S) ∧
    ∀ l, ∃ x, 𝔞.val 𝔶 (gen (Cond.locus {} 𝔶 S)) l = j x := by
  have N := TowerConstituents.nice r
  have := N.prime
  have sp (l a c) := (TowerConstituents.fine { N with ge := le_rfl } (TowerConstituents.ker_gen _).ge (TowerConstituents.ker_gen _).le).spec (𝔞 := 𝔞) r (l := l) (a := a) (c := c)
  have line := r.line
  generalize Cond.locus {} 𝔶 S = Y at *
  obtain ⟨ι, e⟩ := ParallelLoci.RegularCompressions.exists_gen (g := (gen Y).comp (data (OO W) D.K n).toRingHom) (J := hecke Y) (Ideal.ext fun _ => ThetaCoefficients.gen_eq_zero (J := Y))
  obtain ⟨Λ, fin, m⟩ := exists_fin (σ := ι) (i := (data (OO W) D.K n).toRingHom) (line.fg_span (TowerConstituents.deep r) (𝔞.set n))
    (Set.forall_mem_image.2 fun _ m => line.integral (TowerConstituents.deep r) (ParallelLoci.RegularCompressions.letter (𝔞 := 𝔞)) (Subring.subset_closure (.inl m))) e
  refine ⟨Λ, inferInstance, algebraMap _ _, Λ.val.toRingHom, RingHom.finite_algebraMap.2 fin, rfl, fun l => ⟨⟨_, m _ ⟨_, ⟨l, rfl⟩, rfl⟩⟩, ?_⟩⟩
  obtain ⟨a, c, ne, h⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (hecke Y) (𝔞.op n l))
  have k := congrArg ι h
  simp only [ι.map_mul, ← RingHom.comp_apply, e] at k
  exact mul_left_cancel₀ ((ThetaCoefficients.gen_eq_zero (J := Y)).not.2 ne) ((sp l _ _ (TowerConstituents.thU h)).trans k.symm)

theorem val_spec (r : Ready 𝔱 A 𝔶 S) (𝔞 : LevelAlphabet 𝔱 S) {s : _ →+* R} (F : TowerConstituents.Fine S 𝔶 s) {f : 𝒰 (OO W) D.K n →+* B} {j : B →+* _} (h : f.Finite) (e : j.comp f = gen (Cond.locus {} 𝔶 S)) :
    ∃ σ : B →+* R, σ.comp f = s ∧ ∀ l x, 𝔞.val 𝔶 (gen (Cond.locus {} 𝔶 S)) l = j x → 𝔞.val 𝔶 s l = σ x := by
  have := (TowerConstituents.nice r).prime
  obtain ⟨𝔭, N, u⟩ := F.2
  obtain ⟨σ, c, sp, -⟩ := exists_spec (r.unob.regAt (r.unob.at_of_std TowerConstituents.std) N) h e F.1 u
  refine ⟨σ, c, fun l x k => ?_⟩
  obtain ⟨a, c, m, t⟩ := (TowerConstituents.rat r N l).2
  exact (u c m).mul_left_cancel ((F.spec r t).trans (sp x a c (by rw [← k]; exact (TowerConstituents.fine N (TowerConstituents.ker_gen _).ge ((TowerConstituents.ker_gen _).le.trans N.ge)).spec r t)).symm)

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)

theorem exists_ringHom_limit_compat (g : 𝒰 (OO W) D.K n →+* B) : ∃ o : OO 𝔷.W₀ →+* B, ∀ w, o (ultraLimitHom _ w) = g (algebraMap (OO W) _ (ultraLimitHom W fun i => algebraMap _ W (w i))) := by
  have : IsCNL 𝔷.W₀ := {}
  have := local_of_finite (RingHom.finite_algebraMap.2 𝔷.fin)
  obtain ⟨o, h⟩ := NumberedRoots.exists_ringHom_limO (algebraMap 𝔷.W₀ W)
  exact ⟨g.comp ((algebraMap (OO W) _).comp o), fun w => by rw [← h]; rfl⟩

theorem katz_ne [IsLocalRing B] [PComplete p B] (hS : S.Large) (o : OO 𝔷.W₀ →+* B) : mapCoeff _ (residue B) (push _ (BlockStep₂.ClassGroupModTorsion.mk S) (mapCoeff _ o ((Pat.real 𝔷.𝒪.κ).katz S))) ≠ 0 := fun z => by
  have ch : (p : ResidueField B) = 0 := (residue_eq_zero_iff _).2 (ArtinSoluble.PComplete.mem_maximalIdeal p B)
  have : PComplete p (ResidueField B) := .of_isNilpotent (ch ▸ .zero)
  obtain ⟨u, e⟩ := Zeta.ZetaKatzMeasure.katz_zeta S Zeta.ZetaKatzMeasure.inputs 𝔷.𝒪.std
  refine zeta_order hS ((residue B).comp (o.comp (padicIntHom p (OO 𝔷.W₀)))) ?_
  rw [← mapCoeff_mapCoeff, ← push_mapCoeff, ← mapCoeff_mapCoeff, ← e, RingHom.map_mul, map_mul, RingHom.map_mul, z, zero_mul]
  exact zero_mem _

theorem fine_sub (y : IsBase A 𝔶) (C : Cut n) {c k} (l : c + k ≤ n) (e : ∀ j < n, j ∈ ends c k → j = C.edge) : ∀ᶠ S in high A, ∀ {𝔱 : ComplexChoices W D} {x}, Ready 𝔱 A (summand 𝔶 c k) S →
    Nice (Cond.locus { zero := {C.edge} } 𝔶 S) x 𝔶 → TowerConstituents.Fine S (summand 𝔶 c k) ((gen x).comp (subMap (OO W) D.K n c k).toRingHom) := by
  filter_upwards [high_le (y.summand_locus l), high_le y.eventually_isUnobstructed] with S s U 𝔱 x r N
  have := N.prime
  have M := TowerConstituents.nice_summand l N ((TowerConstituents.sheet_le r (r.unob.at_of_std (TowerConstituents.std_zero _))).trans (s { zero := {C.edge} } (U.at_of_std (TowerConstituents.std_zero _)) rfl e).ge)
  exact TowerConstituents.fine M (fun _ m => (TowerConstituents.ker_gen x).ge (M.ge m)) fun _ m => (TowerConstituents.ker_gen x).le m

variable {𝔷} in
theorem times_val {u : 𝔷.Units n S} (hu : ZetaOperatorFamily.IsUnits u C 𝔶 b) (e : C.k' = 0) (r : Ready 𝔱 A (summand 𝔶 C.c' C.k') S) (N : Nice (Cond.locus { zero := {C.edge} } 𝔶 S) x 𝔶)
    {𝔠 : Cond D.K} (le : 𝔠.all _ n S ≤ x) (F : TowerConstituents.Fine S (summand 𝔶 C.c' C.k') ((gen x).comp (subMap (OO W) D.K n C.c' C.k').toRingHom)) : ∃ val,
    (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (((gen x).comp (C.other (OO W) D.K).toRingHom).comp (data (OO W) D.K _).toRingHom) val ∧
      ZetaOperatorFamily.Times u ((gen x).comp (C.data₃ (OO W) D.K).toRingHom) ((𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) ((gen x).comp (C.constituentSubMap (OO W) D.K).toRingHom))
        (val ∘ (𝔷.zetaAlphabet true S).op C.k') ((𝔷.zetaAlphabet true S).val 𝔶 (gen x)) := by
  have := N.prime
  rw [← other_eq (le.trans (TowerConstituents.ker_gen x).ge)] at F
  obtain ⟨val, h, k⟩ := TowerConstituents.val_one e r (𝔷.zetaAlphabet true S) F
  exact ⟨val, h, by rw [k]; exact hu.prod true x N⟩

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
