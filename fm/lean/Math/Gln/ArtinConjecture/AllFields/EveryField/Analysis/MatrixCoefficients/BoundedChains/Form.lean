import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.TestVector
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVector
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Core
open ArtinSoluble.L (HasQuad)
open Filter Topology Function _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Witt)
open ArtinSoluble.C.Rec (Pole)
open scoped MC ArtinSoluble.L.Vec.CoefficientExtension₂ Diag
open MC (LaurentRing₃)
variable {p N M h : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb}
  [NumberField K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] {𝒦 : ι → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  {𝔰 : EF.Op.Stage Q K F} {u : ι} [HasQuad (𝒦 u)] {A₀ B : Type} [CommRing A₀] [Algebra (Witt p) A₀] [Ring B] [Algebra (NormalClosureIntegers (𝒦 u))[X] B]
  {τ : 𝔰.Twist (PowerSeries (Witt p)) (LaurentRing₃ A₀)} {𝒯 : Torus (𝒦 u)} {P : Par N} {ρ H : GL (Fin N) (𝒦 u) → B}
  {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {B' : Pat.StageIndex₂ → Type} [∀ i, Ring (B' i)] [∀ i : Pat.StageIndex₂, Algebra (R i.1) (B' i)] {x : Sh.StageRingProduct R →+* A}
open Pat (StageIndex₂ StageUltrafilter₃)
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At IndOp)

section
variable {K G : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] {X : Side p K} {𝔲 : Set (Pl K)} {L : At N G 𝔲} {J : Subgroup G} {S : ℕ → Set (Pl K)}
  {σ : ∀ i, G → B' i} {Z Z' : ∀ i : StageIndex₂, IndOp (R i.1) X (S i.2) L J (σ i) ∅} {a : A} {θ : (∀ i : StageIndex₂, Sh.Oper N (R i.1) X (S i.2)) → A} {eig : (∀ i, G → B' i) → ℕ → A → Prop}
  {Val : (∀ i : StageIndex₂, IndOp (R i.1) X (S i.2) L J (σ i) ∅) → A → Prop} (v : IsVal M x θ eig Val)

theorem isNullHomotopicOnBounded_of_eq_zero {B : Type} [Ring B] [Algebra A B] {S} {σ : G → B} {Z : IndOp A X S L J σ ∅} (e : ∀ I, Z I = 0) : IsNullHomotopicOnBounded M Z :=
  ⟨fun _ => 0, fun _ _ _ _ _ => (map_zero _).symm, fun I => ⟨fun _ _ _ => zero_mem _, fun _ _ => by simp [e]⟩⟩

theorem isNullHomotopicOnBounded_ofOp {B : Type} [Ring B] [Algebra A B] {S} {σ : G → B} {T : Sh.Oper N A X S} (z : T.Null) : IsNullHomotopicOnBounded M (ofOp T : IndOp _ X _ L J σ ∅) := by
  obtain ⟨H, nat, k⟩ := T.null_iff.1 z
  refine ⟨fun I => H (coefOf X _ I.V), fun I I' φ _ => ?_, fun I => (k _).imp_right fun e x _ => e x⟩
  have := nat (coefOf X _ I.V) (coefOf X _ I'.V) fun f => φ.hom (f 1)
  rw [show locOp (N := N) S (fun f => φ.hom (f 1)) = (φ.hom ∘ ·) by ext; simp [locOp]] at this
  exact LinearMap.congr_fun (this (Sh.isMap_sysOf X _ _ φ le_rfl) (Sh.isMap_sysOf X _ _ φ le_rfl))

include v

theorem IsVal.htpy (h : Val Z a) (e : ∀ᶠ i in StageUltrafilter₃, IsNullHomotopicOnBounded M fun I => Z' i I - Z i I) : Val Z' a := by simpa using v.lin 1 (v.null e) h

theorem IsVal.congr (h : Val Z a) (e : ∀ᶠ i in StageUltrafilter₃, ∀ I, Z' i I = Z i I) : Val Z' a := v.htpy h (e.mono fun _ e => isNullHomotopicOnBounded_of_eq_zero fun I => sub_eq_zero.2 (e I))
end

section
variable {R B : Type} [CommRing R] [Ring B] [Algebra R B] {S : Set (Pl K)} {C : Submodule (PowerSeries (Witt p)) (LaurentRing₃ A₀)} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))}
  {σ : GL (Fin N) (𝒦 u) → B} {t t' : (Af K)ˣ → LaurentRing₃ A₀ → Pole p ((F u).Idx N) → B}

theorem isVec_zero : EF.Op.TestVectors₂.IsVec τ S M C j J σ 0 :=
  ⟨⟨.const _, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, by simp, by simp, by simp, by simp, by simp [EF.Op.TestVectors₂.shift]⟩

theorem isVec_add (int : ∀ x, ∃ z : PowerSeries (Witt p), τ.ψ x = algebraMap _ (LaurentRing₃ A₀) z)
    (a : EF.Op.TestVectors₂.IsVec τ S M C j J σ t) (b : EF.Op.TestVectors₂.IsVec τ S M C j J σ t') : EF.Op.TestVectors₂.IsVec τ S M C j J σ (t + t') where
  cls := ⟨a.cls.1.add b.cls.1, fun x z => congrArg₂ (· + ·) (a.cls.2 x z) (b.cls.2 x z), fun x z m => congrArg₂ (· + ·) (a.cls.3 x z m) (b.cls.3 x z m)⟩
  cond g m x := congrArg₂ (· + ·) (a.cond g m x) (b.cond g m x)
  add x c m d k := (congrArg₂ (· + ·) (a.add x c m d k) (b.add x c m d k)).trans (add_add_add_comm ..)
  smul x z c m := (congrArg₂ (· + ·) (a.smul x z c m) (b.smul x z c m)).trans (smul_add ..).symm
  cts x := let ⟨n, a⟩ := a.cts x; let ⟨k, b⟩ := b.cts x; ⟨n + k, fun c m => (congrArg₂ (· + ·) (a c (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) m))
    (b c (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) m))).trans (add_zero _)⟩
  null x := ((a.null x).and (b.null x)).mono fun _ h c m => (congrArg₂ (· + ·) (h.1 c m) (h.2 c m)).trans (add_zero _)
  act g hg k hk x c m α := by
    have f {t} (a : EF.Op.TestVectors₂.IsVec τ S M C j J σ t) (x y) (s : _ → R) : (support fun α => s α • t x (τ.ψ y * c) α).Finite := by
      obtain ⟨z, e⟩ := int y
      exact eventually_cofinite.1 ((a.null x).mono fun α h => smul_eq_zero_of_right _ (h _ (by rw [e]; exact C.smul_mem z m)))
    simp only [EF.Op.TestVectors₂.shift, Pi.add_apply, smul_add]
    rw [finsum_add_distrib (f a _ _ _) (f b _ _ _), mul_add, add_mul]
    exact congrArg₂ (· + ·) (a.act g hg k hk x c m α) (b.act g hg k hk x c m α)
end

set_option maxHeartbeats 700000 in
theorem exists_Z [Algebra ℤ_[p] A₀] (sub : P.IsSub ρ) (inf : IsInf h τ 𝒯 P) (int : ∀ x, ∃ z : PowerSeries (Witt p), τ.ψ x = algebraMap _ (LaurentRing₃ A₀) z) (ne : M ≠ 0)
    (sj : Surjective (algebraMap (Witt p) A₀))
    {r : ∀ j, A₀ →+* R j} {β : ∀ i, B →+* B' i} (hj : ∀ (i : StageIndex₂) z, β i (integersToAlgebraHom (𝒦 u) B z) = algebraMap _ _ (jr p (r i.1) z)) {S₀ S : ℕ → Set (Pl K)}
    (wd : ∀ m, wild p K ⊆ S₀ m) (le : ∀ m, S₀ m ⊆ S m) (gl : ∀ m, τ.IsGlobal (S m)) {ϖ : StageIndex₂ → (Af K)ˣ → 𝒯.G} (ap : ∀ U, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Approx N M 𝔰 (S i.2) U (ϖ i))
    {X : Side p K} {L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}} (hL : L.loc = Matrix.GeneralLinearGroup.map (𝔰.X.π u)) {θ eig Val}
    (v : IsVal (X := X) (S := S₀) (L := L.nat X) (J := P.J (𝒦 u)) (σ := fun i g => β i (P.hk ρ 1 g)) M x θ eig Val) :
    ∃ Z : ℤ → (𝒯.G → Pole p ((F u).Idx N) → B) → A,
      (∀ l (q : (NormalClosureIntegers (𝒦 u))[X]) (c : Sh.StageRingProduct R), (∀ i, β i (algebraMap _ B q) = algebraMap _ _ (c i)) → ∀ t t', IsTest (F u) P ρ 𝒯.S t → IsTest (F u) P ρ 𝒯.S t' →
        Z l (q • t + t') = x c * Z l t + Z l t') ∧ (∀ᶠ l in atBot, ∀ t, Z l t = 0) ∧
      (∀ H n b, IsHecke (P.J (𝒦 u)) (P.hk ρ 1) H → eig (fun i g => β i (H g)) n b → ∀ l t, IsTest (F u) P ρ 𝒯.S t →
        n * Z l (conv (F u) (integersToAlgebraHom (𝒦 u) B) 𝒯.S.π (P.J (𝒦 u)) H t) = b * Z l t) ∧
      ∀ U g k, Val (fun i _ => EF.Op.coeff X (S i.2) (τ.ker X N) ((fun y => if ϖ i y / g ∈ U then 1 else 0) * τ.tame) ((r i.1).toAddMonoidHom.comp (LaurentRing₃.coeff k)) _)
        (∑ᶠ l, Z l (Diag.diagVec 𝒯 (F u) P ρ U g (k - l))) := by
  have := NeZero.mk ne
  obtain ⟨C, fg, ex⟩ := EF.Op.TestVectors₂.exists_vecOp τ X int L hL M
  obtain ⟨n, l⟩ := le_low fg
  choose T op using fun i : StageIndex₂ => ex _ l (low_fg sj) exists_retraction_low _ _ (wd i.2) (le _) (gl _) (R i.1) (B' i) (jr p (r i.1)) _ _ (isType (β := β i) sub inf (r i.1))
  clear ex l
  obtain ⟨Z, e⟩ : ∃ Z : ℤ → (𝒯.G → Pole p ((F u).Idx N) → B) → A, ∀ {l t a}, Val (fun i => T i (stageTestVector (r i.1) (β i) (ϖ i) l t)) a → Z l t = a :=
    ⟨fun l t => Classical.epsilon (Val fun i => T i (stageTestVector (r i.1) (β i) (ϖ i) l t)), fun h => v.unique (Classical.epsilon_spec ⟨_, h⟩) h⟩
  have vec (l) {t} (ht : IsTest (F u) P ρ 𝒯.S t) := (ap (exists_fine inf.nil ht n l).choose).mono fun i a => isVec_low_stg sub inf (hj i) a ht (exists_fine inf.nil ht n l).choose_spec
  have adm (l) {t} (ht : IsTest (F u) P ρ 𝒯.S t) : ∀ᶠ i in StageUltrafilter₃, Adm M (T i (stageTestVector (r i.1) (β i) (ϖ i) l t)) :=
    (vec l ht).mono fun i a => ⟨(op i).nat _ a, fun I => ⟨(op i).deg _ a I, (op i).comm _ a I⟩⟩
  have val (l) {t} (ht : IsTest (F u) P ρ 𝒯.S t) : Val (fun i => T i (stageTestVector (r i.1) (β i) (ϖ i) l t)) (Z l t) := let ⟨a, h⟩ := v.ex (adm l ht); e h ▸ h
  have v0 : Val (fun i => T i 0) 0 := v.null <| .of_forall fun i => isNullHomotopicOnBounded_of_eq_zero (Z := T i 0) fun I => by
    have := (op i).linear 0 0 isVec_zero isVec_zero 1 I
    rwa [one_smul, one_smul, add_zero, left_eq_add] at this
  have zero {l t} (z : l < n ∨ ∀ c α, (p : B) ^ h ∣ (t : 𝒯.G → Pole p ((F u).Idx N) → B) c α) : Z l t = 0 := by
    refine e (v.congr v0 (.of_forall fun i => congrFun ((op i).congr _ _ fun x a m => funext fun α => ?_)))
    obtain z | z := z
    · exact smul_eq_zero_of_left ((congrArg _ (Submodule.smul_mem _ _ m l z)).trans (map_zero _)) _
    · exact smul_eq_zero_of_right _ (map_dvd inf.nil (r i.1) (z _ _))
  refine ⟨Z, fun l q c hq t t' a b => e (v.congr (v.lin c (val l a) (val l b)) ?_), (eventually_lt_atBot n).mono fun _ l _ => zero (.inl l), fun H m b hH eg l t ht => ?_, fun U g k => ?_⟩
  · filter_upwards [vec l a, vec l b] with i a b I
    refine .trans (congrArg (T i · I) ?_) ((op i).linear _ _ a b (c i) I)
    ext x a α
    simp only [stageTestVector, Pi.add_apply, Pi.smul_apply]
    rw [Algebra.smul_def q, map_add, map_mul, hq, ← Algebra.smul_def, smul_add, smul_comm]
  · obtain ⟨U, f⟩ := exists_fine inf.nil ht n l
    obtain ⟨a, va, k⟩ := v.hecke (Z' := fun i => T i (stageTestVector (r i.1) (β i) (ϖ i) l (conv (F u) (integersToAlgebraHom (𝒦 u) B) 𝒯.S.π (P.J (𝒦 u)) H t))) eg (val l ht) <| by
      filter_upwards [adm l ht, vec l ht, ap U] with i ad ve a
      rw [← (op i).congr _ _ fun x _ => conv_stg_eq_stg_conv sub inf (hj i) a ht f hH.1 x]
      exact ⟨ad, (op i).hecke _ ve (fun g => β i (H g)) ⟨hH.1.comp_left (β i).map_zero, fun g a k b x => by rw [hH.2 g a k b, map_mul, map_mul]⟩⟩
    rwa [e va]
  obtain ⟨b, z⟩ := eventually_atBot.1 (Diag.pole_diagVec 𝒯 (F u) sub U g h)
  have ht (l) := Diag.isTest_diagVec 𝒯 (F u) sub U g (k - l)
  have out (l) (m : l ∉ Finset.Icc n (k - b)) := (show l < n ∨ k - l ≤ b by rw [Finset.mem_Icc] at m; omega).imp_right (z (k - l))
  have sum (s : Finset ℤ) : Val (fun i => T i (∑ l ∈ s, stageTestVector (r i.1) (β i) (ϖ i) l (Diag.diagVec 𝒯 (F u) P ρ U g (k - l)))) (∑ l ∈ s, Z l (Diag.diagVec 𝒯 (F u) P ρ U g (k - l))) := by
    induction s using Finset.cons_induction with
    | empty => exact v0
    | cons l s _ ih =>
      have := v.lin 1 (val l (ht l)) ih
      rw [map_one, one_mul] at this
      simp only [Finset.sum_cons]
      refine v.congr this ?_
      filter_upwards [vec l (ht l), s.eventually_all.2 fun l _ => vec l (ht l)] with i a b I
      exact .trans (by rw [one_smul]) ((op i).linear _ _ a (Finset.sum_induction _ _ (fun _ _ => isVec_add int) isVec_zero b) 1 I)
  rw [EF.Op.TestVectors₂.finsum_eq_sum_of_eq_zero _ fun l m => zero (out l m)]
  refine v.htpy (sum _) ((ap U).mono fun i a => ?_)
  let f (c : 𝒯.G) : LaurentRing₃ A₀ := if c / g ∈ U then 1 else 0
  have := (op i).coeff (fun y => f (ϖ i y)) ⟨a.cls.1.comp f, fun x z => congrArg f (a.cls.2 x z), fun x z m => congrArg f (a.cls.3 x z m)⟩
    (fun g m x => congrArg f (a.cond g m x)) _ (fcts ⟨h, inf.nil⟩ (r i.1) k)
  rwa [(op i).congr _ (∑ l ∈ .Icc n (k - b), stageTestVector (r i.1) (β i) (ϖ i) l (Diag.diagVec 𝒯 (F u) P ρ U g (k - l))) fun x c m => funext fun α => ?_] at this
  obtain ⟨s, e, le⟩ := ((muTest_eq sub inf (hj i) a g k x c α).and (eventually_ge_atTop (.Icc n (k - b)))).exists
  simp only [Finset.sum_apply]
  refine e.trans (Finset.sum_subset le fun l _ o => ?_).symm
  obtain z | z := out l o
  · exact smul_eq_zero_of_left ((congrArg _ (Submodule.smul_mem _ _ m l z)).trans (map_zero _)) _
  · exact smul_eq_zero_of_right _ (map_dvd inf.nil (r i.1) (z _ _))

end ArtinAllFields.EF.An.Core
