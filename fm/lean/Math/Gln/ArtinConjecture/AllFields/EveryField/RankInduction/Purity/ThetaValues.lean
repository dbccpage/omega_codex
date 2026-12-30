import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.PolynomialKernels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S} {R R' : Type} [CommRing R] [CommRing R']
namespace TowerConstituents
theorem std : ({} : Cond D.K).Std n (n + 1) := ⟨fun _ _ _ => (if_neg fun h => by omega).symm, fun _ h => h.elim⟩
theorem ker_gen (J : Ideal R) : RingHom.ker (gen J) = J := (RingHom.ker_comp_of_injective _ (IsFractionRing.injective (R ⧸ J) (FractionRing (R ⧸ J)))).trans Ideal.mk_ker

omit [Algebra ℤ_[p] W] in
theorem charZero {K : Type} [CommRing K] [IsDomain K] (f : ℤ_[p] →+* K) (h : (p : K) ≠ 0) : CharZero K := charZero_of_inj_zero fun m z => by_contra fun ne => by
  rw [← map_natCast f, PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 ne), map_mul, ((Units.isUnit _).map _).mul_right_eq_zero] at z
  simp [h] at z

theorem charZero_gen {σ : Type} {J : Ideal (Ser (OO W) σ)} [J.IsPrime] (h : (p : Ser (OO W) σ) ∉ J) : CharZero (FractionRing (_ ⧸ J)) :=
  charZero (p := p) ((gen J).comp ((algebraMap (OO W) _).comp ((ultraLimitHom W).comp (algebraMap ℤ_[p] _)))) fun z => h ((ker_gen J).le ((map_natCast _ _).trans z))

variable (𝔶 S) in
def Fine (s : 𝒰 (OO W) D.K n →+* R) : Prop := Cond.locus {} 𝔶 S ≤ RingHom.ker s ∧ ∃ 𝔭, Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶 ∧ ∀ a ∉ 𝔭, IsUnit (s a)

theorem Fine.comp {s : _ →+* R} (h : Fine S 𝔶 s) (φ : R →+* R') : Fine S 𝔶 (φ.comp s) :=
  ⟨fun _ m => (congrArg φ (h.1 m)).trans φ.map_zero, h.2.imp fun _ h => h.imp_right fun u a m => (u a m).map φ⟩

theorem fine {K : Type} [Field K] {s : _ →+* K} (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) (k : Cond.locus {} 𝔶 S ≤ RingHom.ker s) (l : RingHom.ker s ≤ 𝔭) : Fine S 𝔶 s :=
  ⟨k, 𝔭, N, fun _ m => .mk0 _ fun z => m (l z)⟩

theorem thU {Y : Ideal (𝒰 (OO W) D.K n)} {X : (𝔱.fr n S).Ops 𝔱.𝔫} {a c} (h : (𝔱.fr n S).Th (hecke Y) X a c) : (𝔱.fr n S).ThU Y X (data _ _ n a) (data _ _ n c) := fun a' c' h' => by
  rw [← map_mul, ← map_mul, ← map_sub]
  refine (ker_gen (hecke Y)).le ?_
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul, ← h, ← h']; ring

variable (r : Ready 𝔱 A 𝔶 S)
include r

theorem deep : S.IsDeep := by let L : A.Level := ⟨S, r.level⟩; exact L.isDeep
theorem nice : Nice (Cond.all _ n {} S) (Cond.locus {} 𝔶 S) 𝔶 := r.unob.nice (r.unob.at_of_std std)

theorem rat (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) (l : 𝔞.L) :
    IsRat (Cond.locus {} 𝔶 S) ((𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l)) ∧ DefAt ((𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l)) 𝔭 :=
  r.line.defAtU (Z := 𝔞.set n) (deep r) (nice r).prime (nice r).ge (Set.forall_mem_range.2 (𝔞.letter n)) (r.unob.regAt (r.unob.at_of_std std) N)
    (Subring.subset_closure (.inl ⟨l, rfl⟩))

theorem Fine.spec {s : _ →+* R} (F : Fine S 𝔶 s) {l a c} (h : (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l) a c) : s c * 𝔞.val 𝔶 s l = s a := by
  obtain ⟨k, 𝔭, N, u⟩ := F
  obtain ⟨⟨a₀, c₀, n₀, e⟩, a₁, c₁, n₁, h₁⟩ := rat r N l
  obtain ⟨x, hx⟩ := (u _ n₁).dvd (a := s a₁)
  obtain ⟨a', c', u', h', (e' : _ * 𝔞.val 𝔶 s l = _)⟩ := Classical.epsilon_spec
    (p := fun x => ∃ a b, IsUnit (s b) ∧ (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l) a b ∧ s b * x = s a) ⟨x, a₁, c₁, u _ n₁, h₁, hx.symm⟩
  have : s (a * c' - a' * c) = 0 := k (((nice r).prime.mem_or_mem (x := c₀) (by
    convert sub_mem (Ideal.mul_mem_left _ c' ((e _ _).1 h)) (Ideal.mul_mem_left _ c ((e _ _).1 h')) using 1; ring)).resolve_left n₀)
  simp only [map_sub, map_mul] at this
  exact u'.mul_left_cancel (by linear_combination s c * e' - this)

theorem Fine.map {s : _ →+* R} (F : Fine S 𝔶 s) (φ : R →+* R') : 𝔞.val 𝔶 (φ.comp s) = fun l => φ (𝔞.val 𝔶 s l) := funext fun l => by
  obtain ⟨𝔭, N, u⟩ := F.2
  obtain ⟨a, c, m, h⟩ := (rat r N l).2
  exact ((u c m).map φ).mul_left_cancel (((F.comp φ).spec r h).trans (by rw [← map_mul, F.spec r h]; rfl))

variable {K K' : Type} [Field K] [Field K']

theorem val_specialization_of_ker_le (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) (i : _ →+* R) {s : R →+* K} {s' : R →+* K'} (k : Cond.locus {} 𝔶 S ≤ (RingHom.ker s).comap i)
    (le : RingHom.ker s ≤ RingHom.ker s') (k' : (RingHom.ker s').comap i ≤ 𝔭) (l) : IsFractionSpecialization s s' (𝔞.val 𝔶 (s.comp i) l) (𝔞.val 𝔶 (s'.comp i) l) :=
  have ⟨a, c, m, h⟩ := (rat r N l).2
  ⟨i a, i c, fun z => m (k' z), .all _, (fine (s := s.comp i) N k fun _ z => k' (le z)).spec r h, (fine (s := s'.comp i) N (fun _ z => le (k z)) k').spec r h⟩

theorem kerOf_le (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) {s : _ →+* K} {s' : _ →+* K'} (k : Cond.locus {} 𝔶 S ≤ RingHom.ker s) (le : RingHom.ker s ≤ RingHom.ker s')
    (k' : RingHom.ker s' ≤ 𝔭) : kerOf (s.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 s) ≤ kerOf (s'.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 s') :=
  IsFractionSpecialization.kerOf_le (f := s) (f' := s') (fun _ => .of _) (val_specialization_of_ker_le r N (.id _) k le k') le

theorem kerOf_eq (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) {s : _ →+* K} (k : RingHom.ker s = 𝔭) : kerOf (s.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 s) = 𝔞.P 𝔶 𝔭 :=
  have := N.prime
  have e := ker_gen 𝔭
  (kerOf_le r N (N.ge.trans k.ge) (k.le.trans e.ge) e.le).antisymm (kerOf_le r N (N.ge.trans e.ge) (e.le.trans k.ge) k.le)

theorem noeth : IsNoetherianRing (_ ⧸ hecke (Cond.locus {} 𝔶 S)) := r.line.noeth (deep r) (nice r).prime (nice r).ge

theorem exists_frac (inn : Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶) {M : GeometricPointModule _ 𝔞.L} (h : 𝔞.P 𝔶 (Cond.locus {} 𝔶 S) ≤ M.ker) (l) : ∃ a, ∃ c ∉ hecke 𝔭,
    (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l) (data _ _ n a) (data _ _ n c) ∧ algebraMap M.k _ (M.g c) * M.ρ l = algebraMap M.k _ (M.g a) := by
  have := noeth r
  have := (nice r).prime
  obtain ⟨a, c, m, e⟩ := r.line.defAt (Z := 𝔞.set n) (deep r) this (nice r).ge (Set.forall_mem_range.2 (𝔞.letter n))
    (inn.smooth r.base r.level r.unob (r.unob.at_of_std std) rfl).1 (Subring.subset_closure (.inl ⟨l, rfl⟩))
  have k := @h (algebraMap _ _ c * X _ l - algebraMap _ _ a)
  simp only [LevelAlphabet.P, RingHom.sub_mem_ker_iff, RingHom.map_mul, ev_C, ev_X] at k
  exact ⟨a, c, m, thU e, k ((fine inn.toNice (ker_gen _).ge ((ker_gen _).le.trans inn.ge)).spec r (thU e))⟩

end TowerConstituents
end ArtinAllFields.EF.RankInduction₂.Purity₃
