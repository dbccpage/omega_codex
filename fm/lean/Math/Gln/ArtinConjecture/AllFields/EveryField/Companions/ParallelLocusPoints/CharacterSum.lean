import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.DataExistence
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Dual
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.GenericLift
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GenericSummands
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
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
variable [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} (𝔬 : FieldChoices 𝔨 𝔫) (dual : Bool) [IsCNL R] [PComplete p R] [Algebra (OO W) R]
  (f : L.Op.Witt p →+* R) [IsLocalHom f]

variable (W S) in
inductive IsSum : ∀ n, RankInduction₂.Par D.K n R → Sys D.K R → Prop
  | one {P : RankInduction₂.Par D.K 0 R} {Θ : Sys D.K R} (χ : D.K.G →* Rˣ) (small : ∀ T ≥ S, (tames T).Nonempty → MC.Small T (.ofChar χ)) (δ : ∀ (v : RankInduction₂.WildPrime D.K) (g : Gal.Dec v.1), (χ g.1).1 = P.δ v (cond dual g⁻¹ g) 0)
    (eq : ∀ (c : ThetaCoefficientIndex D.K) c', 𝔬.X ⊔ S ≤ c.S → c.Terms c' → c.of (fun T => tw (T.desc χ)⁻¹ (Θ T)) = algebraMap _ R (Pat.ultraLimitHom W fun i => (c' i.2).of (𝔬.one W))) : IsSum 0 P Θ
  | add {n : ℕ} {P : RankInduction₂.Par D.K (n + 1) R} {Θ Θ₁ Θ₂ : Sys D.K R} (c : (L.Op.Witt p)ˣ) (h₁ : IsSum n (P.sub 0 n) Θ₁) (h₂ : IsSum 0 (P.sub (n + 1) 0) Θ₂)
    (eq : ∀ T ≥ 𝔬.X ⊔ S, Θ T = f c • (MC.glob (Gal.wildLev D.K) T (LocalAtP.TrivialZeros₂.TrivialZeroProductFormula.faceUnit 𝔬 f n 0 P dual) * Θ₁ T * Θ₂ T)) : IsSum (n + 1) P Θ

namespace ParallelLocusPoints
open RankInduction₂ (𝒰 uS summand subMap hecke data)
open RingHom (ker)
open LocalAtP.TrivialZeros₂
variable [IsDomain R] {𝔶 𝔮 : Ideal (𝒰 (OO W) D.K n)}

set_option maxHeartbeats 600000 in
theorem sum_one {𝔶 : Ideal (𝒰 (OO W) D.K 0)} (sim : ∀ 𝔣 : RankInduction₂.Frame W 0 S, MC.Simple 𝔣 𝔫 (hecke (RankInduction₂.Cond.locus {} 𝔶 S))) (s : 𝒰 (OO W) D.K 0 →ₐ[OO W] R) [IsLocalHom s]
    (le : RankInduction₂.Cond.all (OO W) 0 {} S ≤ RingHom.ker s) {Θ} (h : (zetaOfOperator 𝔬 dual).IsSheetEigenvalueAt 𝔶 S s Θ) : IsSum S W 𝔬 dual f 0 ((uS (OO W) D.K 0).map s).toPar Θ := by
  obtain ⟨𝔣, θ, v, sys⟩ := h
  have l : IsLocalHom (s.comp (data (OO W) D.K 0)) := ⟨fun a u => .of_map (data (OO W) D.K 0) a (.of_map s _ u)⟩
  have ch := v.isOpChar (sim 𝔣) ⟨l.1⟩
  obtain ⟨x, hx, hQ⟩ := TrivialZeroProductFormula.exists_rep s (le_sup_left.trans le)
  have sol := (RankInduction₂.sols_le_ker s).1 (le_sup_left.trans le)
  have aux {U : Type} [CommRing U] {I : Ideal U} {P : RankInduction₂.Sol D.K 0 U} (h : ∀ a, P.co a ∈ I) : (∀ g, (P.x g).y 0 0 - 1 ∈ I) ∧ ∀ v, (P.j v).y 0 0 - 1 ∈ I :=
    ⟨fun g => h (.x g (.y 0 0)), fun v => h (.j v (.y 0 0))⟩
  replace aux := aux (P := uS (OO W) D.K 0) RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal
  have one (g) : (((uS (OO W) D.K 0).map s).x g).y 0 0 - 1 ∈ maximalIdeal R := fun u =>
    aux.1 g (.of_map s (((uS (OO W) D.K 0).x g).y 0 0 - 1) (by rw [map_sub, map_one]; exact u))
  have chr (v g) : (((uS (OO W) D.K 0).map s).c v g).y 0 0 = ((uS (OO W) D.K 0).map s).δ v g 0 :=
    ((RingHom.sub_mem_ker_iff s).1 (le (Ideal.mem_sup_right (Ideal.subset_span (.chr v g 0)))) :)
  have un (v) : IsUnit ((((uS (OO W) D.K 0).map s).j v).y 0 0) := by
    have : ((uS (OO W) D.K 0).j v).y 0 0 - 1 ∈ maximalIdeal _ := aux.2 v
    exact (isUnit_of_mem_nonunits_one_sub_self _ (sub_mem_comm_iff.1 this : _ ∈ maximalIdeal _)).map s
  generalize (uS (OO W) D.K 0).map s = P at *
  have ex (g) : x g 0 0 = (P.x g).y 0 0 := by rw [hx, RankInduction₂.Sol.mat, Gal.toMat_apply, Gal.wt_self, one_mul]
  obtain ⟨χ, e⟩ : ∃ χ : D.K.G →* Rˣ, ∀ g, χ g = (P.x g).y 0 0 := ⟨(Matrix.detMonoidHom.comp x).toHomUnits, fun g => (Matrix.det_fin_one _).trans (ex g)⟩
  have δ (v : RankInduction₂.WildPrime D.K) (g : Gal.Dec v.1) : χ g = P.δ v g 0 := (un v).mul_right_cancel <| by
    have := congrArg (·.y 0 0) (sol.frame v g)
    simpa [Gal.groupLaw₂, Gal.orderMul_apply, Gal.cst, e, chr, mul_comm] using this
  simp only [← e] at one
  have cont : IsCont R fun g => (χ g).1 := ((sol.rep.cont (.y 0 0)).add (.const (1 : R))).congr fun g => (sub_add_cancel ((P.x g).y 0 0) 1).trans (e g).symm
  have unr (g) (m : g ∈ inertiaOff D.K.G S.set) : χ g = 1 := Units.ext (by rw [e, sol.unr g m]; rfl)
  have has : S.Has χ := S.has_of_adic (maximalIdeal R) (PComplete.mem_maximalIdeal p R) one (isCont_char_iff.1 cont) fun w n g m => unr g ⟨w, n, m⟩
  have sm (χ : D.K.G →* Rˣ) (c : IsCont R fun g => (χ g).1) (u : ∀ g ∈ inertiaOff D.K.G S.set, χ g = 1) (o : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) (T) (l : S ≤ T) (ne : (tames T).Nonempty) :
      MC.Small T (.ofChar χ) :=
    have e (g i k) : MatRep.ofChar χ g i k = χ g := by simp [MatRep.ofChar]
    ⟨MatRep.IsRep.mono (S := S.set) ⟨PComplete.mem_maximalIdeal p R, fun i k => c.congr fun g => (e g i k).symm, fun g m => Matrix.ext fun i k => by rw [e, u g m]; rfl⟩ l,
      fun g i k => by rw [Matrix.sub_apply, e]; exact o g, ne⟩
  have hk (v) (m : v ∉ S.primes) : ((eig 𝔣 (s.toRingHom.comp (data (OO W) D.K 0).toRingHom)).hecke v).coeff 1 = -χ (Gal.frob v) := by
    rw [TrivialZeroProductFormula.hecke_eq hQ v m, Matrix.coeff_charpolyRev_eq_neg_trace, Matrix.trace_fin_one, ex, e]
  cases dual
  · exact .one χ (sm χ cont unr one) δ fun c c' a b => 𝔬.rank_one (g := s.comp (data (OO W) D.K 0)) (sim 𝔣).deep ch sys has hk a b
  · refine .one χ⁻¹ (sm _ ((cont.comp continuous_inv).congr (by simp)) (by simpa using unr) fun g => by simpa using one g⁻¹) (fun v g => by simpa using δ v g⁻¹) fun c c' a b => ?_
    have h := has.mono (le_sup_right.trans a)
    have : (c.S.desc χ⁻¹)⁻¹ = c.S.desc χ := MonoidHom.ext fun g => by
      rw [← c.S.toCl_out g, MonoidHom.inv_apply, c.S.desc_toCl h, c.S.desc_toCl (χ := χ⁻¹) fun g m => inv_eq_one.2 (h g m)]; exact inv_inv _
    rw [← 𝔬.rank_one_dual (g := s.comp (data (OO W) D.K 0)) (sim 𝔣).deep ch sys has hk a b, ThetaCoefficientIndex.of, ThetaCoefficientIndex.of, this]

theorem zero_mono (U : RankInduction₂.IsUnobstructed₃ 𝔶 S) (Z) : RankInduction₂.Cond.locus { zero := Z } 𝔶 S ≤ RankInduction₂.Cond.locus { zero := .univ } 𝔶 S :=
  RankInduction₂.locus_mono (zero_le Z.subset_univ fun _ _ _ => id) le_rfl U U (TrivialZeroProductFormula.std Z).valid (U.at_of_std (TrivialZeroProductFormula.std _))

theorem exists_val [IsIntegrallyClosed R] (U : RankInduction₂.IsUnobstructed₃ 𝔶 S) {𝔣 : RankInduction₂.Frame W n S} (sim : MC.Simple 𝔣 𝔫 (hecke (RankInduction₂.Cond.locus {} 𝔶 S))) {s : _ →ₐ[OO W] R}
    (N : RankInduction₂.Nice (RankInduction₂.Cond.locus { zero := .univ } 𝔶 S) (ker s) 𝔶) : ∃ θ, IsVal 𝔣 𝔫 (data (OO W) D.K n).toRingHom (RankInduction₂.Cond.locus {} 𝔶 S) s.toRingHom θ :=
  have a := U.at_of_std (TrivialZeroProductFormula.std ∅)
  MC.Simple.exists_val (h := (data (OO W) D.K n).toRingHom) sim (U.nice a).prime (U.regAt a { N with ge := (zero_mono U ∅).trans N.ge })

def InFr (𝔣 : RankInduction₂.Frame W n S) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) (Θ : Sys D.K R) : Prop :=
  ∃ θ, IsVal 𝔣 𝔫 (data (OO W) D.K n).toRingHom (RankInduction₂.Cond.locus {} 𝔶 S) s.toRingHom θ ∧ (zetaOfOperator 𝔬 dual).IsSys 𝔣 θ Θ

theorem edge_all [OverWitt p W] [Ints p W] [Big D W] (inp : Inputs) {a b : ℕ} (e : a + b + 1 = n) (y : ∀ c k, c + k ≤ n → SimpleBase A (summand 𝔶 c k))
    (y' : SimpleBase A 𝔶) : ∀ᶠ S in RankInduction₂.high A, ∀ fr : ∀ n, RankInduction₂.Frame W n S, ∃ u : (L.Op.Witt p)ˣ,
    ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] (f : L.Op.Witt p →+* R) [IsLocalHom f] (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) Θ Θ₁ Θ₂,
    f = (MC.const W R).comp (algebraMap _ _) → IsLocalHom s → RankInduction₂.Cond.locus { zero := {a} } 𝔶 S ≤ ker s → InFr 𝔬 dual (fr n) 𝔶 s Θ →
    InFr 𝔬 dual (fr a) (summand 𝔶 0 a) (s.comp (subMap _ _ _ 0 a)) Θ₁ → InFr 𝔬 dual (fr b) (summand 𝔶 (a + 1) b) (s.comp (subMap _ _ _ (a + 1) b)) Θ₂ →
    ∀ T ≥ 𝔬.X ⊔ S, Θ T = f u • (MC.glob (Gal.wildLev D.K) T (𝔬.edgeUnit f a b ((uS (OO W) D.K n).map s).toPar dual) * Θ₁ T * Θ₂ T) := by
  obtain ⟨𝔱, rfl⟩ := exists_tie_numerics_eq W 𝔫
  exact all_choices fun fr => FieldChoices.edge { 𝔱 with fr := fun n S => fr S n } 𝔬 inp dual e y y'

theorem sub_at (y : RankInduction₂.IsBase A 𝔶) {c k} (l : c + k ≤ n) (sim : SimpleBase A (summand 𝔶 c k)) : ∀ᶠ S in RankInduction₂.high A, ∀ {R : Type} [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R]
    [IsIntegrallyClosed R] [Algebra (OO W) R] (s : _ →ₐ[OO W] R) [IsLocalHom s], RankInduction₂.Nice (RankInduction₂.Cond.locus { zero := .univ } 𝔶 S) (ker s) 𝔶 →
    letI s' := s.comp (subMap (OO W) D.K n c k)
    IsLocalHom s' ∧ RankInduction₂.Nice (RankInduction₂.Cond.locus { zero := .univ } (summand 𝔶 c k) S) (ker s') (summand 𝔶 c k) ∧ ∀ 𝔣 : RankInduction₂.Frame W k S, ∃ Θ, InFr 𝔬 dual 𝔣 (summand 𝔶 c k) s' Θ := by
  filter_upwards [RankInduction₂.high_le y.eventually_isUnobstructed, RankInduction₂.high_le sim.1.eventually_isUnobstructed, RankInduction₂.high_le (y.summand_locus l), sim.2] with S U U' e sim R _ _ _ _ _ _ s _ N
  have loc : IsLocalHom (s.comp (subMap (OO W) D.K n c k)) := ⟨fun a u => .of_map (subMap (OO W) D.K n c k) a (.of_map s _ u)⟩
  have N' : RankInduction₂.Nice (RankInduction₂.Cond.locus { zero := .univ } (summand 𝔶 c k) S) (ker (s.comp (subMap (OO W) D.K n c k))) (summand 𝔶 c k) := by
    rw [← AlgHom.comap_ker]
    refine ⟨N.prime.comap _, (e _ (U.at_of_std (TrivialZeroProductFormula.std .univ)) rfl fun _ _ _ => trivial).ge.trans (Ideal.comap_mono N.ge), Ideal.comap_mono N.le,
      fun v i j ne => (N.4 v ((RankInduction₂.Summands₂.sh_inj l).ne ne)).imp fun g h => ?_⟩
    have e (i) : subMap (OO W) D.K n c k ((uS (OO W) D.K k).δ v g i) = (uS (OO W) D.K n).δ v g (RankInduction₂.sh c i) := congrArg (·.δ v g i) (RankInduction₂.map_subMap (O := OO W) (D := D) l)
    rwa [Ideal.mem_comap, map_sub, map_mul, e, e, RankInduction₂.epow, AlgHom.commutes]
  refine ⟨loc, N', fun 𝔣 => ?_⟩
  obtain ⟨θ, v⟩ := exists_val U' (sim 𝔣 𝔫) N'
  exact (TrivialZeroProductFormula.exists_sys 𝔬 dual (sim 𝔣 𝔫).deep (v.isOpChar (sim 𝔣 𝔫) ⟨fun a u => .of_map (data (OO W) D.K k) a (loc.1 _ u)⟩)).imp fun _ h => ⟨θ, v, h⟩

theorem isSum [OverWitt p W] [Ints p W] [Big D W] (inp : Inputs) {𝔅 : LocalAtP.Bases (OO W) A} {𝔜} (un : 𝔅.Under 𝔜) (y : RankInduction₂.IsBase A 𝔶) {a} (ak : 𝔶 = 𝔜.pt a n ∨ RankInduction₂.Akin A 𝔶 (𝔜.pt a n)) : ∀ᶠ S in RankInduction₂.high A,
    ∀ {R : Type} [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [IsIntegrallyClosed R] [Algebra (OO W) R] (f : L.Op.Witt p →+* R) [IsLocalHom f] (s : _ →ₐ[OO W] R) [IsLocalHom s] Θ,
    f = (MC.const W R).comp (algebraMap _ _) → RankInduction₂.Nice (RankInduction₂.Cond.locus { zero := .univ } 𝔶 S) (ker s) 𝔶 → (zetaOfOperator 𝔬 dual).IsSheetEigenvalueAt 𝔶 S s Θ →
    IsSum S W 𝔬 dual f n ((uS (OO W) D.K n).map s).toPar Θ := by
  have sim {n a 𝔶} (y : RankInduction₂.IsBase A 𝔶) (ak : 𝔶 = 𝔜.pt a n ∨ RankInduction₂.Akin A 𝔶 (𝔜.pt a n)) : SimpleBase A 𝔶 := by
    have : SimpleBase A (𝔜.pt a n) := ⟨𝔜.base a n, by
      filter_upwards [simple_sheet inp (𝔜.base a n) (𝔅.isBase a n) (fun _ => .inl) (un a n) 0, RankInduction₂.high_le (𝔜.base a n).eventually_isUnobstructed] with S h U 𝔣 𝔫
      exact h.2 𝔣 𝔫 _ ⟨le_rfl, h.1.1.trans h.1.2⟩ ((U.nice (U.at_of_std (TrivialZeroProductFormula.std ∅))).prime.comap _)⟩
    obtain rfl | ak := ak
    exacts [this, ⟨y, by filter_upwards [this.2, RankInduction₂.high_le (ak.locus_eq y this.1)] with S h e; rwa [e {} _ (TrivialZeroProductFormula.std ∅)]⟩]
  induction n generalizing a with
  | zero =>
    filter_upwards [(sim y ak).2, RankInduction₂.high_le y.eventually_isUnobstructed] with S h U R _ _ _ _ _ _ f _ s _ Θ _ N v
    exact sum_one 𝔬 dual f (h · 𝔫) s ((U.nice (U.at_of_std (TrivialZeroProductFormula.std ∅))).ge.trans ((zero_mono U ∅).trans N.ge)) v
  | succ n ih =>
    have ak' {c k} (l : c + k ≤ n + 1) : RankInduction₂.Akin A (summand 𝔶 c k) (𝔜.pt (a + c) k) :=
      ak.elim (· ▸ 𝔜.akin a _ c k l) fun h => RankInduction₂.Akin.trans ((𝔜.base a _).summand l) (h.summand l) (𝔜.akin a _ c k l)
    have l₁ : 0 + n ≤ n + 1 := by omega
    have l₂ : n + 1 + 0 ≤ n + 1 := le_rfl
    have s₁ := sim (y.summand l₁) (.inr (ak' l₁))
    have s₂ := sim (y.summand l₂) (.inr (ak' l₂))
    filter_upwards [edge_all 𝔬 dual inp (a := n) (b := 0) (n := n + 1) rfl (fun _ _ l => sim (y.summand l) (.inr (ak' l))) (sim y ak), ih s₁.1 (.inr (ak' l₁)), sub_at 𝔬 dual y l₁ s₁, sub_at 𝔬 dual y l₂ s₂, s₂.2, RankInduction₂.high_le s₂.1.eventually_isUnobstructed, RankInduction₂.high_le y.eventually_isUnobstructed]
      with S P ih a₁ a₂ h U V R _ _ _ _ _ _ f _ s loc Θ hf N ⟨𝔣, v⟩
    obtain ⟨fr, rfl⟩ := Function.surjective_eval (β := fun n => RankInduction₂.Frame W n S) (n + 1) 𝔣
    obtain ⟨c, P⟩ := P fr
    obtain ⟨_, N₁, x₁⟩ := a₁ s N
    obtain ⟨_, N₂, x₂⟩ := a₂ s N
    obtain ⟨Θ₁, v₁⟩ := x₁ (fr _)
    obtain ⟨Θ₂, v₂⟩ := x₂ (fr _)
    have h₁ := ih f _ Θ₁ hf N₁ ⟨_, v₁⟩
    have h₂ := sum_one 𝔬 dual f (h · 𝔫) _ ((U.nice (U.at_of_std (TrivialZeroProductFormula.std ∅))).ge.trans ((zero_mono U ∅).trans N₂.ge)) ⟨_, v₂⟩
    have e {c k} (l : c + k ≤ n + 1) : ((uS (OO W) D.K k).map (s.comp (subMap (OO W) D.K _ c k))).toPar = ((uS (OO W) D.K _).map s).toPar.sub c k :=
      congrArg (fun P => P.toPar.map s) (RankInduction₂.map_subMap (O := OO W) (D := D) l)
    rw [e l₁] at h₁; rw [e l₂] at h₂
    cases dual <;> exact .add c h₁ h₂ (P R f s Θ Θ₁ Θ₂ hf loc ((zero_mono V _).trans N.ge) v v₁ v₂)

end ParallelLocusPoints
end ArtinAllFields.EF.Companions₂
