import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeEigenline
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {u : D.B.PrimesAboveP D.K.K}
namespace ParallelLocusPoints
open RankInduction₂ (𝕋 𝒰 gen hecke data)
open RankInduction₂.Purity₃.TowerConstituents (ker_gen)
variable [Algebra ℤ_[p] W] {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Sh.Num D.K} {U K K' : Type} [CommRing U] [Field K] [Field K'] {J J' : Ideal (𝕋 (OO W) D.K n)} {T : 𝔣.Ops 𝔫}
  {θ : 𝔣.Ops 𝔫 → R} {g : 𝕋 (OO W) D.K n →+* R}

theorem carry {f : _ →+* K} {f' : _ →+* K'} {val val'} (a : MC.Simple 𝔣 𝔫 J) (a' : MC.Simple 𝔣 𝔫 J') (le : J ≤ J') (v : 𝔣.Has (𝔣.ord 𝔫) f val)
    (v' : 𝔣.Has (𝔣.ord 𝔫) f' val') (k : RingHom.ker f = J) (k' : RingHom.ker f' = J') (c : Central 𝔫 T) {x y} (e : f x * val T = f y) : f' x * val' T = f' y := by
  subst k k'
  exact MC.Simple.carry (h := .id _) (g := f) (g' := f') a (a'.tight rfl) le v v' c e

theorem has (a : MC.Simple 𝔣 𝔫 J) : 𝔣.Has (𝔣.ord 𝔫) (gen J) (𝔣.theta J) := a.isLine.line.choose_spec.2.has

variable (J g θ) in
def Fracs : Prop := ∀ T, Central 𝔫 T → ∃ a c, g c ≠ 0 ∧ 𝔣.Th J T a c ∧ g c * θ T = g a

variable [IsDomain R] {h : 𝕋 (OO W) D.K n →+* U} {I : Ideal U} {s : U →+* R}

theorem fracs [IsIntegrallyClosed R] (v : IsVal 𝔣 𝔫 h I s θ) (a : MC.Simple 𝔣 𝔫 J) (a' : MC.Simple 𝔣 𝔫 (I.comap h)) (le : J ≤ I.comap h)
    (reg : RegAt J (RingHom.ker (s.comp h))) : Fracs J θ (s.comp h) := fun T c => by
  obtain ⟨_, -, K, _, f, val, k, H, fr⟩ := MC.Simple.exists_val (h := .id _) (I := J) (s := s.comp h) a a.prime reg
  obtain ⟨x, y, ne, e, -⟩ := fr T c
  obtain ⟨l, K', _, f', val', rfl, H', fr⟩ := v
  have := a.prime
  refine ⟨x, y, ne, carry a a le_rfl H (has a) k (ker_gen J) c e, ?_⟩
  exact GeneralisedEigenspace₂.graph_eq l (mul_mem (GeneralisedEigenspace₂.mem_graph f' s (h y)) (show (val' T, θ T) ∈ GeneralisedEigenspace₂.graph f' s from fr T c)) (GeneralisedEigenspace₂.mem_graph f' s (h x)) (carry a a' le H H' k rfl c e)

theorem Fracs.isVal (fr : Fracs (I.comap h) θ (s.comp h)) (a : MC.Simple 𝔣 𝔫 (I.comap h)) (pr : I.IsPrime) (le : I ≤ RingHom.ker s) : IsVal 𝔣 𝔫 h I s θ := by
  obtain ⟨K, _, f, rfl, -⟩ := LValueAlgebra.point I pr
  obtain ⟨_, val, H, -⟩ := a.on (g := f.comp h) rfl
  refine ⟨le, K, _, f, val, rfl, H.has, fun T c => ?_⟩
  obtain ⟨x, y, ne, th, e⟩ := fr T c
  exact ⟨h x, h y, ne, carry a a le_rfl (has a) H.has (ker_gen _) rfl c th, e⟩

theorem val_rel {R' : Type} [CommRing R'] [IsDomain R'] {s' : U →+* R'} {θ'} (a : MC.Simple 𝔣 𝔫 (I.comap h)) (v : IsVal 𝔣 𝔫 h I s θ) (v' : IsVal 𝔣 𝔫 h I s' θ')
    (φ : R →+* R') (hφ : ∀ x, φ (s x) = s' x) (c : Central 𝔫 T) : φ (θ T) = θ' T := by
  obtain ⟨-, K', _, f', val', rfl, H', fr⟩ := v'
  obtain ⟨x, y, ne, e, e'⟩ := fr T c
  obtain ⟨l, K, _, f, val, k, H, fr⟩ := v
  have : s y * θ T = s x := GeneralisedEigenspace₂.graph_eq (k.trans_le l) (mul_mem (GeneralisedEigenspace₂.mem_graph f s y) (show (val T, θ T) ∈ GeneralisedEigenspace₂.graph f s from fr T c)) (GeneralisedEigenspace₂.mem_graph f s x)
    (a.carry (a.tight (f := f.comp h) (congrArg (Ideal.comap h) k)) k.ge H' H c e)
  exact mul_left_cancel₀ ne (by rw [e', ← hφ, ← map_mul, this, hφ])

theorem polys_ind {Z} {Q : 𝔣.Ops 𝔫 → Prop} (lt : ∀ T ∈ Z, Central 𝔫 T ∧ Q T) (hk : ∀ (v : RankInduction₂.TamePrime D.K) k, v.1 ∉ S.primes → Q (𝔫.hecke _ S _ v.1 k))
    (sc : ∀ a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ), Q fun i => algebraMap _ _ (a i)) (op : ∀ T T', Central 𝔫 T → Central 𝔫 T' → Q T → Q T' → Q (T + T') ∧ Q (T * T')) :
    ∀ T ∈ 𝔣.polys Z, Central 𝔫 T ∧ Q T := by
  have cen {T : 𝔣.Ops 𝔫} (h : ∀ i v k, Commute (T i) (Sh.Oper.hecke _ _ v k)) : Central 𝔫 T := fun v k => .of_forall fun i => LValueAlgebra.null_comm (h i v k)
  have sc (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) {T : 𝔣.Ops 𝔫} (e : ∀ i, algebraMap _ _ (a i) = T i) : Central 𝔫 T ∧ Q T := by
    obtain rfl : _ = T := funext e
    exact ⟨cen fun _ _ _ => Algebra.commutes .., sc a⟩
  have mul {T T' : 𝔣.Ops 𝔫} (c : Central 𝔫 T ∧ Q T) (c' : Central 𝔫 T' ∧ Q T') : Central 𝔫 (T * T') ∧ Q (T * T') :=
    ⟨fun v j => (c.1 v j).mp ((c'.1 v j).mono fun _ b a => (LValueAlgebra.null_both a b).2), (op _ _ c.1 c'.1 c.2 c'.2).2⟩
  intro T m
  induction m using Subring.closure_induction with
  | mem T m =>
    obtain m | ⟨v, k, rfl⟩ | ⟨a, rfl⟩ := m
    · exact lt T m
    · by_cases h : v ∈ S.primes
      · exact sc 0 fun i => by rw [Sh.Num.hecke, Sh.Oper.hecke, if_pos ⟨v, h, rfl⟩]; exact RingHom.map_zero _
      · exact ⟨cen fun _ _ _ => Sh.Oper.hecke_comm (lev := 𝔫.isLev S _) .., hk ⟨v, fun w => h (w.mem S)⟩ k h⟩
    · exact sc a fun _ => Algebra.algebraMap_eq_smul_one _
  | zero => exact sc 0 fun _ => RingHom.map_zero _
  | one => exact sc 1 fun _ => RingHom.map_one _
  | add T T' _ _ c c' => exact ⟨fun v j => (c.1 v j).mp ((c'.1 v j).mono fun _ b a => (LValueAlgebra.null_both a b).1), (op _ _ c.1 c'.1 c.2 c'.2).1⟩
  | neg T _ c => exact neg_one_mul T ▸ mul (sc (-1) (T := -1) fun _ => (RingHom.map_neg _ _).trans (congrArg _ (RingHom.map_one _))) c
  | mul _ _ _ _ c c' => exact mul c c'

variable {𝔱 : RankInduction₂.ComplexChoices W D} {𝔞 : RankInduction₂.Purity₃.LevelAlphabet 𝔱 S} {𝔶 𝔮 𝔭 : Ideal (𝒰 (OO W) D.K n)} {b : ℕ}

open HomologicalComplex in
theorem matrixCoeff_eq_theta_of_bad [IsLocalRing R] [CharZero R] {θ} (r : RankInduction₂.Purity₃.Ready 𝔱 A 𝔶 S) (N : RankInduction₂.Nice (RankInduction₂.Cond.locus {} 𝔶 S) 𝔮 𝔶) (ch : IsOpChar (𝔱.fr n S) 𝔱.𝔫 g θ)
    (fr : Fracs (hecke (RankInduction₂.Cond.locus {} 𝔶 S)) θ g) (ker : hecke 𝔮 ≤ RingHom.ker g) (cen : ∀ l, Central 𝔱.𝔫 (𝔞.op n l)) (bad : 𝔞.Bad 𝔶 b 𝔮) :
    ∃ (k : Type) (_ : Field k) (r : R →+* k), Function.Injective r ∧ ∃ (d : ℤ) (y : ((𝔱.fr n S).cx (𝔱.comp n b S) (r.comp g)).homology d) (ℓ : _ →ₗ[k] k),
      ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), ℓ ((homologyMap ((𝔱.fr n S).op (𝔱.comp n b S) (r.comp g) T) d).hom y) = r (θ T) := by
  obtain ⟨k, _, _, q, inj⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (q : R →+* k), Function.Injective q :=
    ⟨AlgebraicClosure (FractionRing R), _, inferInstance, (algebraMap (FractionRing R) _).comp (algebraMap R _), (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp (IsFractionRing.injective R (FractionRing R))⟩
  have := (RingHom.charZero_iff inj).1 ‹_›
  let M : RankInduction₂.Purity₃.GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L := ⟨k, k, q.comp g, fun l => algebraMap k _ (q (θ (𝔞.op n l)))⟩
  have le : 𝔞.P 𝔶 𝔮 ≤ RankInduction₂.Purity₃.kerOf g fun l => θ (𝔞.op n l) := by
    refine RankInduction₂.Purity₃.TowerConstituents.IsFractionSpecialization.kerOf_le (f := (gen 𝔮).comp (data (OO W) D.K n).toRingHom) (f' := g) (fun a => .of a) (fun l => ?_) fun a m => ker ((ker_gen 𝔮).le m)
    obtain ⟨a, c, ne, th, e⟩ := fr _ (cen l)
    have := N.prime
    exact ⟨a, c, ne, fun _ => .all .., (RankInduction₂.Purity₃.TowerConstituents.fine N (N.ge.trans (ker_gen 𝔮).ge) (ker_gen 𝔮).le).spec r (RankInduction₂.Purity₃.TowerConstituents.thU th), e⟩
  have sim : M.Simple := eq_top_iff.2 fun (f : k →ₗ[k] k) _ => by
    rw [show f = algebraMap k _ (f 1) from LinearMap.ext_ring (by simp)]; exact Subalgebra.algebraMap_mem ..
  obtain ⟨d, V, ℓ, top, H⟩ : RankInduction₂.Purity₃.Sub (k := k) (V := k) ((𝔱.fr n S).cx (𝔱.comp n b S) (q.comp g)) (fun l => (𝔱.fr n S).op (𝔱.comp n b S) (q.comp g) (𝔞.ops n l)) (M.full S) :=
    (RankInduction₂.Purity₃.LevelAlphabet.Con.occurs (RankInduction₂.Purity₃.TowerConstituents.deep r) bad sim fun a m => (RingHom.congr_fun (RankInduction₂.Purity₃.TowerConstituents.ev_char q) a).trans ((congrArg _ (le m)).trans (RingHom.map_zero ((algebraMap k (Module.End k k)).comp q)))).sub
  obtain ⟨y, my, one⟩ := top.ge (Submodule.mem_top (x := 1))
  refine ⟨k, _, q, inj, d, y, ℓ, fun T m => ?_⟩
  obtain ⟨ρ, e⟩ := (𝔱.fr n S).exists_opHom (𝔱.comp n b S) (q.comp g)
  have add (T T') : (𝔱.fr n S).op (𝔱.comp n b S) (q.comp g) (T + T') = (𝔱.fr n S).op _ _ T + (𝔱.fr n S).op _ _ T' := by rw [← e]; exact ρ.map_add ..
  obtain ⟨F, hF⟩ : ∃ F : (𝔱.fr n S).Ops 𝔱.𝔫 → Module.End k _, ∀ T, F T = (homologyMap ((𝔱.fr n S).op (𝔱.comp n b S) (q.comp g) T) d).hom := ⟨_, fun _ => rfl⟩
  have := polys_ind (Q := fun T => ∀ x ∈ V, F T x ∈ V ∧ ℓ (F T x) = q (θ T) * ℓ x) ?_ (fun v i m => ?_) (fun a x m => ?_) (fun T T' c c' a b => ⟨fun x m => ?_, fun x m => ?_⟩) T m
  · rw [← hF, (this.2 y my).2, one, mul_one]
  · rintro _ ⟨l, rfl⟩; rw [hF]; exact ⟨cen l, H (.inl l)⟩
  · rw [hF, ch.hecke v i m]; exact H (.inr (⟨v, m⟩, i))
  · have (T : (𝔱.fr n S).Ops 𝔱.𝔫) : (𝔱.fr n S).op (𝔱.comp n b S) (q.comp g) (fun i => a i • T i) = q.comp g ((𝔱.fr n S).x a) • (𝔱.fr n S).op _ (q.comp g) T := by
      rw [RankInduction₂.Frame.op, Sh.Num.op, Sh.patchOp_smul]; rfl
    have sm (Y : ArtinAllFields.OperatorCalculus.Cx k) (c : k) (x) : (homologyMap (c • CategoryTheory.CategoryStruct.id Y) d).hom x = c • x := by
      rw [show homologyMap (c • CategoryTheory.CategoryStruct.id Y) d = c • homologyMap (CategoryTheory.CategoryStruct.id Y) d from CategoryTheory.ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ d).map (CategoryTheory.CategoryStruct.id Y)) c, homologyMap_id]; rfl
    have o : (𝔱.fr n S).op (𝔱.comp n b S) (q.comp g) 1 = CategoryTheory.CategoryStruct.id _ := (congrFun e 1).symm.trans ρ.map_one
    rw [ch.scalar, hF, show (fun i => algebraMap _ _ (a i)) = fun i => a i • (1 : (𝔱.fr n S).Ops 𝔱.𝔫) i from funext fun _ => Algebra.algebraMap_eq_smul_one _, this, o, sm]
    exact ⟨V.smul_mem _ m, ℓ.map_smul ..⟩
  · have : F (T + T') x = F T x + F T' x := by
      rw [hF, hF, hF, add, homologyMap_add]; rfl
    rw [this, ch.add _ _ c c', ℓ.map_add, (a x m).2, (b x m).2, q.map_add, add_mul]; exact ⟨add_mem (a x m).1 (b x m).1, rfl⟩
  · have : F (T * T') x = F T (F T' x) := by rw [hF, hF, hF, RankInduction₂.ThetaCoefficients.op_mul, homologyMap_comp]; rfl
    rw [this, ch.mul _ _ c c', (a _ (b x m).1).2, (b x m).2, q.map_mul, mul_assoc]; exact ⟨(a _ (b x m).1).1, rfl⟩

theorem misses_congr {Y Z} {τ : 𝔣.Tower 𝔫} (a : MC.Simple 𝔣 𝔫 (hecke Y)) (pr : Y.IsPrime) (ge : RankInduction₂.Cond.all (OO W) n {} S ≤ Y) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (N : RankInduction₂.Nice Y 𝔮 𝔶)
    (reg : RegAt (hecke Y) (hecke 𝔮)) (e : hecke 𝔭 = hecke 𝔮) (m : 𝔣.Misses Z τ Y 𝔮) : 𝔣.Misses Z τ Y 𝔭 := by
  obtain ⟨T, m, ⟨x, hx, y, -, th⟩, z⟩ := m
  obtain ⟨x', y', ne, th'⟩ := a.isLine.defAt a.deep pr ge hZ reg m
  refine ⟨T, m, ⟨data _ _ n x', fun m => ?_, data _ _ n y', fun m => ne (e.le m), fun c d k => ?_⟩, 
    (congrArg (fun J => ∀ j, HomologicalComplex.homologyMap (𝔣.op τ (gen J) T) j = 0) e).mpr z⟩
  · exact N.prime.mul_notMem hx ne ((𝔮.sub_mem_iff_left (𝔮.mul_mem_right y (e.le m))).1 (N.ge (th _ _ th')))
  · rw [← map_mul, ← map_mul, ← map_sub]
    refine (ker_gen (hecke Y)).le ?_
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, ← k, ← th']; ring
end ParallelLocusPoints

end ArtinAllFields.EF.Companions₂
