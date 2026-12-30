import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Normalisation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {𝔜 : Chain O A} {B R U σ : Type} [CommRing B] [Algebra O B] [CommRing R] [Algebra O R] [CommRing U] [Algebra O U]

variable (𝔜 S k) in
abbrev pl (Z : Set ℕ) : Ideal (PlainUniversalRingEmpty O D k) := (Cond.locus { zero := Z } (𝔜.pt 0 k) S).comap (plainToLadder O D k)
variable (𝔜 S) in
abbrev IsRegularSheetPoint (𝔭 : Ideal (PlainUniversalRingEmpty O D k)) : Prop := Comp (fl O S 0 ∅ 1) (pl k S 𝔜 ∅) 𝔭
def Val (θ : NormalisedHeckeRing 𝔜 S k) (a b : PlainUniversalRingEmpty O D k) : Prop := ∀ s t : 𝕋 O D.K k, t • θ = algebraMap _ _ s → plainDataHom O D k t * a - plainDataHom O D k s * b ∈ pl k S 𝔜 ∅

theorem plainSolutionIdeal_le_fl : plainSolutionIdeal O d D.K.G S ≤ fl O S d Z π := le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
theorem prm_mem_fl_of_mem {q} (m : q ∈ Z) : parameters₂ (uP O D J n) q ∈ fl O S d Z π :=
  Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨q, m, rfl⟩))))
theorem fl_le_iff_fl_empty_le {I} : fl O S d Z π ≤ I ↔ fl O S d ∅ π ≤ I ∧ ∀ q ∈ Z, parameters₂ (uP O D J n) q ∈ I := by
  simp only [fl, sup_le_iff, Ideal.span_le, Set.image_subset_iff]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, t⟩, h⟩ => ⟨⟨⟨⟨⟨a, Set.empty_subset _⟩, c⟩, t⟩, h⟩, b⟩, fun ⟨⟨⟨⟨⟨a, _⟩, c⟩, t⟩, h⟩, b⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, t⟩, h⟩⟩
theorem fl_empty_le_fl : fl O S d ∅ π ≤ fl O S d Z π := (fl_le_iff_fl_empty_le.1 le_rfl).1
theorem isCNL_quotient_of_fl_le (ok : d.Ok) {I} (l : fl O S d Z π ≤ I) (ne : I ≠ ⊤) : IsCNL (_ ⧸ I) :=
  have := Ideal.Quotient.nontrivial_iff.2 ne; have := Std.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S) ⟨ok, .inl rfl⟩
  isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective (plainSolutionIdeal_le_fl.trans l))
theorem Comp.norm (ok : d.Ok) {Y 𝔭} (h : Comp (fl O S d Z π) Y 𝔭) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsIntegrallyClosed B) (_ : Algebra O B) (ι : PlainUniversalRing O D J n →ₐ[O] B), IsNorm Y ι ∧ ι.Finite :=
  exists_isNorm (p := p) h.prime (isCNL_quotient_of_fl_le ok h.ge h.prime.ne_top)

theorem hecke_eq : hecke (sheet 𝔜 S k) = (pl k S 𝔜 ∅).comap (plainDataHom O D k) := by
  have : (plainToLadder O D k).comp (plainDataHom O D k) = data O D.K k := by
    refine (Dat.hom_map _).symm.trans (congrArg (Dat.hom O) ?_)
    refine ((congrArg (Dat.map (plainToLadder O D k).toRingHom) (Dat.map_hom (O := O) (Rep.dat_mem (P := (uP O D Empty k).toSol) fun a => Pl.uP_mem' (.inl a)))).trans
      (Sol.dat_map _ _).symm).trans ?_
    exact congrArg (·.dat) (Pl.map_hom (O := O) (Pl.plain_mem (D := D) (P := uS O D.K k) (l := Empty.elim) Rep.universalSolution_coord_mem_maximalIdeal nofun))
  rw [hecke, ← this]; rfl

section
variable {𝔭 : Ideal (PlainUniversalRingEmpty O D k)} {h h' : NormalisedHeckeRing 𝔜 S k →ₐ[O] R} {x : PlainUniversalRingEmpty O D k →ₐ[O] R} {θ : NormalisedHeckeRing 𝔜 S k} {a b : PlainUniversalRingEmpty O D k}

theorem above_alg (a : Above h x) (s) : h (algebraMap _ _ s) = x (plainDataHom O D k s) := by
  obtain ⟨u, v, r, e, m⟩ := a.2 (algebraMap _ _ s)
  have := RingHom.mem_ker.1 (a.1 (Ideal.mem_comap.2 (m s 1 (one_smul _ _))))
  rw [map_one, one_mul, map_sub, sub_eq_zero, map_mul, mul_comm] at this
  exact r.left (e.trans this)

theorem rel_zero {T H : Type} [CommRing T] [CommRing H] [Algebra O H] [Algebra T H] {h : H →ₐ[O] R} {x : U →ₐ[O] R} {ψ : T → U} (c : ∀ s, h (algebraMap _ _ s) = x (ψ s))
    {θ a b s} {t : T} (e : x b * h θ = x a) (f : t • θ = algebraMap T H s) : ψ t * a - ψ s * b ∈ RingHom.ker x := by
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul, ← c, ← c, ← f, ← e, Algebra.smul_def, map_mul]; ring

theorem cross_mem {Y : Ideal U} (q : Y.IsPrime) {s t a b a' b' : U} (n : t ∉ Y) (h : t * a - s * b ∈ Y) (h' : t * a' - s * b' ∈ Y) : a * b' - b * a' ∈ Y :=
  (q.mem_or_mem (LocalRingUniversalProperty.of_eq (w := t * (a * b' - b * a')) (sub_mem (Y.mul_mem_left b' h) (Y.mul_mem_left b h')))).resolve_left n
theorem cross_val {x : U →ₐ[O] R} {a b a' b' : U} {r : R} (m : a * b' - b * a' ∈ RingHom.ker x) (u : IsRegular (x b')) (e : x b' * r = x a') : x b * r = x a := by
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul, ← e] at m
  exact u.1 (by dsimp only; linear_combination -m)

variable (o : IsRegularSheetPoint S 𝔜 𝔭)
include o
theorem IsRegularSheetPoint.frac (θ : NormalisedHeckeRing 𝔜 S k) : ∃ s t : 𝕋 O D.K k, plainDataHom O D k t ∉ pl k S 𝔜 ∅ ∧ t • θ = algebraMap _ _ s := by
  have : (hecke (sheet 𝔜 S k)).IsPrime := by rw [hecke_eq]; exact o.prime.comap _
  obtain ⟨s, t, n, e⟩ := JetLifting.norm_frac θ
  exact ⟨s, t, fun m => n (hecke_eq.ge m), e⟩

theorem IsRegularSheetPoint.val (ab : Above h x) (v : Val θ a b) : x b * h θ = x a :=
  let ⟨s, t, n, f⟩ := o.frac θ; let ⟨_, _, r, e, v'⟩ := ab.2 θ
  cross_val (ab.1 (cross_mem o.prime n (v s t f) (v' s t f))) r e

theorem IsRegularSheetPoint.unique (ab : Above h x) (ab' : Above h' x) : h = h' := AlgHom.ext fun θ =>
  let ⟨_, _, r, e, v⟩ := ab.2 θ; r.1 (e.trans (o.val ab' v).symm)

theorem IsRegularSheetPoint.univ [IsDomain B] [IsIntegrallyClosed B] {ι : PlainUniversalRingEmpty O D k →ₐ[O] B} (nm : IsNorm (pl k S 𝔜 ∅) ι) :
    ∃ j : NormalisedHeckeRing 𝔜 S k →ₐ[O] B, Above j ι ∧ ∀ θ : NormalisedHeckeRing 𝔜 S k, ∃ a, ∃ b ∉ 𝔭, Val θ a b := by
  have ke : hecke (sheet 𝔜 S k) = RingHom.ker (ι.comp (plainDataHom O D k)) := by rw [hecke_eq, ← nm.ker]; rfl
  have N := isNorm_closure (O := O) (Y := hecke (sheet 𝔜 S k)) (by rw [ke]; exact RingHom.ker_isPrime _)
  obtain ⟨j, c⟩ := N.ext _ ke.le fun β => let ⟨a, b, n, e⟩ := N.frac β
    have n : ι.comp (plainDataHom O D k) b ≠ 0 := fun z => n (ke.ge z)
    ⟨a, b, e, .of_ne_zero n, N.dvd (ι.comp (plainDataHom O D k)).toRingHom ke.le e n⟩
  choose a b n e using fun θ => nm.den o.reg (j θ)
  have v (θ) : Val θ (a θ) (b θ) := fun s t f => nm.ker.le (rel_zero (h := j) (ψ := plainDataHom O D k) (DFunLike.congr_fun c) (e θ) f)
  exact ⟨j, ⟨nm.ker.ge, fun θ => ⟨_, _, .of_ne_zero fun z => n θ (o.reg.le (nm.ker.le z)), e θ, v θ⟩⟩, fun θ => ⟨_, _, n θ, v θ⟩⟩

theorem IsRegularSheetPoint.above (l : pl k S 𝔜 ∅ ≤ RingHom.ker x) (r : ∀ b ∉ 𝔭, IsRegular (x b)) (H : ∀ θ a b, Val θ a b → x b * h θ = x a) : Above h x := by
  obtain ⟨B, _, _, _, _, ι, nm, -⟩ := o.norm isAssociativeExponents_zero
  obtain ⟨-, -, v⟩ := o.univ nm
  exact ⟨l, fun θ => let ⟨a, b, n, v⟩ := v θ; ⟨a, b, r b n, H θ a b v, v⟩⟩

theorem IsRegularSheetPoint.comp (ab : Above h x) (y : R →ₐ[O] B) (r : ∀ b ∉ 𝔭, IsRegular (y (x b))) : Above (y.comp h) (y.comp x) :=
  o.above (fun _ m => (congrArg y (ab.1 m)).trans (map_zero y)) r fun _ _ _ v => (map_mul y _ _).symm.trans (congrArg y (o.val ab v))

omit o
theorem IsRegularSheetPoint.exists [IsDomain R] [IsIntegrallyClosed R] (o : IsRegularSheetPoint S 𝔜 (RingHom.ker x)) : ∃ h : NormalisedHeckeRing 𝔜 S k →ₐ[O] R, Above h x := by
  obtain ⟨B, _, _, _, _, ι, nm, -⟩ := o.norm isAssociativeExponents_zero
  obtain ⟨j, ab, -⟩ := o.univ nm
  obtain ⟨y, rfl⟩ := nm.lift x o.reg
  exact ⟨_, o.comp ab y fun _ => .of_ne_zero⟩

theorem IsRegularSheetPoint.comp_jet {R' : ArtinLocalAlgebra E.κ} (y : Tay E R R') (o : IsRegularSheetPoint S 𝔜 (y.comp x).prime) (ab : Above h x) : Above (y.comp h).f (y.comp x).f :=
  o.comp ab y.f fun _ n => ((jet_unit (y.comp x)).2 n).isRegular

variable {R : ArtinLocalAlgebra E.κ} {x : Tay E (PlainUniversalRingEmpty O D k) R} {h : Tay E (NormalisedHeckeRing 𝔜 S k) R}
theorem IsRegularSheetPoint.exists_jet [IsIntegrallyClosed E.Λ] (o : IsRegularSheetPoint S 𝔜 x.prime) (l : fl O S 0 ∅ 1 ≤ x.ker) : ∃ h : Tay E (NormalisedHeckeRing 𝔜 S k) R, Above h.f x.f := by
  obtain ⟨B, _, _, _, _, ι, nm, fin⟩ := o.norm isAssociativeExponents_zero
  obtain ⟨j, ab, -⟩ := o.univ nm
  obtain ⟨y, rfl⟩ := nm.jet fin x o.reg (o.jet l)
  exact ⟨_, o.comp_jet y ab⟩

theorem IsRegularSheetPoint.pt (o : IsRegularSheetPoint S 𝔜 x.prime) (ab : Above h.f x.f) : Above h.pt x.pt :=
  o.above o.reg.le (fun _ => .of_ne_zero) fun θ a b v => FaithfulSMul.algebraMap_injective E.Λ E.κ <| by
    rw [RingHom.map_mul, ← x.res, ← x.res, ← h.res, ← map_mul R.r, o.val ab v]
theorem tay_ext {x y : Tay E U R} (e : x.f = y.f) : x = y :=
  Tay.ext e (AlgHom.ext fun a => FaithfulSMul.algebraMap_injective E.Λ E.κ (by rw [← x.res, e, y.res]))
end

section
variable (Y : Ideal U) (φ : PlainUniversalRingEmpty O D k →ₐ[O] U)
def Frac (θ : NormalisedHeckeRing 𝔜 S k) (a b : U) : Prop := ∀ a' b', Val θ a' b' → a * φ b' - b * φ a' ∈ Y
def Over (h : NormalisedHeckeRing 𝔜 S k →ₐ[O] R) (x : U →ₐ[O] R) : Prop := ∀ θ a b, Frac Y φ θ a b → x b * h θ = x a
variable {Y φ} {h : NormalisedHeckeRing 𝔜 S k →ₐ[O] R} {x : U →ₐ[O] R}
theorem Over.mono (o : Over Y φ h x) {Y'} (l : Y' ≤ Y) : Over Y' φ h x := fun θ a b q => o θ a b fun _ _ v => l (q _ _ v)
theorem Over.map (o : Over Y φ h x) (y : R →ₐ[O] B) : Over Y φ (y.comp h) (y.comp x) := fun θ a b q => (map_mul y _ _).symm.trans (congrArg y (o θ a b q))
theorem Over.of_above (ab : Above h (x.comp φ)) (l : Y ≤ RingHom.ker x) : Over Y φ h x := fun θ _ _ q =>
  let ⟨a, b, r, e, v⟩ := ab.2 θ; cross_val (l (q a b v)) r e
theorem IsNorm.ker_comp {ι : U →ₐ[O] B} (h : IsNorm Y ι) (φ : R →ₐ[O] U) : RingHom.ker (ι.comp φ) = Y.comap φ := h.ker ▸ rfl
end

variable {Y 𝔭 : Ideal (PlainUniversalRing O D J n)} {φ : PlainUniversalRingEmpty O D k →ₐ[O] PlainUniversalRing O D J n} (o : IsRegularSheetPoint S 𝔜 (Y.comap φ)) (ok : d.Ok) {R : ArtinLocalAlgebra E.κ} {x : Tay E (PlainUniversalRing O D J n) R}
include o ok
theorem IsRegularSheetPoint.quot (c : Comp (fl O S d Z π) Y 𝔭) (θ : NormalisedHeckeRing 𝔜 S k) : ∃ a, ∃ b ∉ 𝔭, Frac Y φ θ a b ∧
    (∀ s t : 𝕋 O D.K k, t • θ = algebraMap _ _ s → φ.comp (plainDataHom O D k) t * a - φ.comp (plainDataHom O D k) s * b ∈ Y) ∧
    ∀ P : Polynomial (𝕋 O D.K k), P.eval₂ (algebraMap _ _) θ = 0 → ((P.map (φ.comp (plainDataHom O D k)).toRingHom).scaleRoots b).eval a ∈ Y := by
  obtain ⟨B, _, _, _, _, ι, nm, -⟩ := c.norm ok
  rw [← nm.ker_comp] at o
  obtain ⟨j, ab⟩ := o.exists
  obtain ⟨a, b, n, e⟩ := nm.den c.reg (j θ)
  refine ⟨a, b, n, fun a' b' v => nm.ker.le ?_, fun s t f => nm.ker.le (rel_zero (ψ := φ.comp (plainDataHom O D k)) (above_alg ab) e f),
    fun P r => nm.ker.le ((scale_root ι.toRingHom _ e).trans (mul_eq_zero_of_right _ ?_))⟩
  · have : ι (φ b') * j θ = ι (φ a') := o.val ab v
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, ← e, ← this]; ring
  · rw [Polynomial.eval₂_map, ← j.toRingHom.map_zero, ← r, Polynomial.hom_eval₂]
    exact congrArg (P.eval₂ · (j θ)) (RingHom.ext fun s => (above_alg ab s).symm)

theorem IsRegularSheetPoint.exists_over [IsIntegrallyClosed E.Λ] (c : Comp (fl O S d Z π) Y x.prime) (l : fl O S d Z π ≤ x.ker) : ∃! h : Tay E (NormalisedHeckeRing 𝔜 S k) R, Over Y φ h.f x.f := by
  refine existsUnique_of_exists_of_unique ?_ fun h h' u v => tay_ext (AlgHom.ext fun θ => ?_)
  · obtain ⟨B, _, _, _, _, ι, nm, fin⟩ := c.norm ok
    rw [← nm.ker_comp] at o
    obtain ⟨j, ab⟩ := o.exists
    obtain ⟨y, rfl⟩ := nm.jet fin x c.reg (c.jet l)
    exact ⟨y.comp j, (Over.of_above ab nm.ker.ge).map y.f⟩
  · obtain ⟨a, b, n, q, -⟩ := o.quot ok c θ
    exact ((jet_unit x).2 n).mul_left_cancel ((u θ a b q).trans (v θ a b q).symm)

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
