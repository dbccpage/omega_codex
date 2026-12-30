import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.Duality
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
open scoped Classical ArtinAllFields.EF.MC
namespace ArtinAllFields.EF.Op.BoundedChains
open Ch _root_.ArtinAllFields.Cx Lc
open Sh (Oper)
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)} {Z Z' : Oper N R X S}

theorem IsFarOnAllSupports.plus (h : IsFarOnAllSupports M Z) (h' : IsFarOnAllSupports M Z') : IsFarOnAllSupports M (Z + Z') := fun 𝒜 hA => by
  obtain ⟨T, H, nT, nH, h⟩ := h 𝒜 hA
  obtain ⟨T', H', nT', nH', h'⟩ := h' 𝒜 hA
  have nat {A B : Ops X N R S 𝒜} (a : A.Natural) (b : B.Natural) : Ops.Natural (X := X) (S := S) (𝒜 := 𝒜) fun W _ _ π => A W π + B W π := fun W W' _ _ _ _ π π' w m x =>
    (congrArg₂ (· + ·) (a W W' π π' w m x) (b W W' π π' w m x)).trans (LinearMap.map_add ..).symm
  refine ⟨_, _, nat nT nT', nat nH nH', fun W _ _ π => ?_⟩
  obtain ⟨a, b, c, e⟩ := h W π
  obtain ⟨a', b', c', e'⟩ := h' W π
  refine ⟨⟨fun _ _ m => add_mem (a.1 m) (a'.1 m), fun x => by simp only [LinearMap.add_apply, map_add, a.2, a'.2]⟩,
    fun x m => LinearMap.mem_ker.2 (by rw [LinearMap.add_apply, LinearMap.mem_ker.1 (b m), LinearMap.mem_ker.1 (b' m), add_zero]), fun _ _ m => add_mem (c m) (c' m), fun x => ?_⟩
  simp only [LinearMap.add_apply, map_add, Pi.add_apply]
  rw [add_add_add_comm, ← e, ← e', add_sub_add_comm]

theorem IsFarOnAllSupports.left (h : IsFarOnAllSupports M Z) (Z' : Oper N R X S) : IsFarOnAllSupports M (Z' * Z) := fun 𝒜 hA => by
  obtain ⟨T, H, nT, nH, h⟩ := h 𝒜 hA
  have nat {A : Ops X N R S 𝒜} (a : A.Natural) : Ops.Natural (X := X) (S := S) (𝒜 := 𝒜) fun W _ _ π => Z'.ch ⟨W, π, 𝒜, isSupp hA⟩ ∘ₗ A W π := fun W W' _ _ _ _ π π' w m x => by
    have := Z'.isNat_operator_ch ⟨W, π, 𝒜, isSupp hA⟩ ⟨W', π', 𝒜, isSupp hA⟩ fun f => w (f 1)
    rw [show locOp (N := N) S (fun f => w (f 1)) = (w ∘ ·) by ext; simp [locOp]] at this
    exact (congrArg (Z'.ch ⟨W', π', 𝒜, isSupp hA⟩) (a W W' π π' w m x)).trans (LinearMap.congr_fun (this (TestVectors₂.isMap_pt w m) (TestVectors₂.isMap_pt w m)) (A W π x))
  refine ⟨_, _, nat nT, nat nH, fun W _ _ π => ?_⟩
  obtain ⟨a, b, c, e⟩ := h W π
  have z := Z'.isHom_zero_operator_ch ⟨W, π, 𝒜, isSupp hA⟩
  simp only [map_mul, Pi.mul_apply]
  generalize Z'.ch ⟨W, π, 𝒜, isSupp hA⟩ = F at z
  exact ⟨⟨fun _ _ m => by have := z.1 (a.1 m); rw [add_zero] at this; exact this, fun x => (z.2 _).trans (congrArg F (a.2 x))⟩, b.trans (LinearMap.ker_le_ker_comp _ _),
    fun _ _ m => by have := z.1 (c m); rw [add_zero] at this; exact this,
    fun x => (F.map_sub _ _).symm.trans ((congrArg F (e x)).trans ((F.map_add _ _).trans (congrArg (· + _) (z.2 _).symm)))⟩

end ArtinAllFields.EF.Op.BoundedChains

namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
open Filter MC.Th
open Gal (frob)
open Pat (StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing Oper)
open ArtinSoluble (NatHyperfilter)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn unif)
open EF.Op.BoundedChains (IsFarOnAllSupports)
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing A'] [Algebra ℤ_[p] A'] [Algebra (Witt p) A']

section
variable {N : ℕ} {K : Type} [Field K] [NumberField K] {X : ArtinAllFields.Cx.Side p K} {L L' : Set (Pl K)} {Z Z' : Oper N A X L}
omit [Algebra (Witt p) A] [Algebra (Witt p) A']

def nulls : Ideal (Oper N A X L) := ⟨⟨⟨{Z | Z.Null}, Sh.Oper.Null.add⟩, Sh.Oper.null_zero⟩, fun a Z (h : Z.Null) => by simpa using h.sandwich a 1⟩

theorem sim_iff : Z ≡ Z' [SMOD (nulls : Ideal (Oper N A X L))] ↔ (Z - Z').Null := SModEq.sub_mem

theorem sim_push (h : (Z - Z').Null) (φ : A →+* A') (le : L' ⊆ L) : (Z.push φ L' - Z'.push φ L').Null := by
  rw [show Z.push φ L' - Z'.push φ L' = (Z - Z').push φ L' from ((Sh.Oper.pushHom φ le).map_sub Z Z').symm]
  apply Sh.Oper.push_null <;> assumption

theorem sim_rel {s : Finset ℕ} {a b c : ℕ → Oper N A X L} (h : (Z - Z').Null) (k : ∀ t ∈ s, (a t - b t).Null) : ((Z - ∑ t ∈ s, a t * c t) - (Z' - ∑ t ∈ s, b t * c t)).Null :=
  sim_iff.1 ((sim_iff.2 h).sub (SModEq.sum fun t m => sim_iff.2 (by simpa [sub_mul] using (k t m).sandwich 1 (c t))))
end

section
variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : MC.GlobalChoices₂ B} (𝔬 : MC.FieldChoices 𝔨 𝔫) (nil : IsNilpotent (p : A)) (n : ℕ)
include nil

theorem far_polar (q : ℕ) {M : ℕ} (ne : M ≠ 0) : ∃ k, ∀ L, ∀ Z ∈ polar 𝔬 A n L q k, IsFarOnAllSupports M Z := by
  suffices ∀ᶠ k in atBot, ∀ s L L' U, Adm 𝔬 L L' U → (∀ a b, U (a * b ^ p ^ q) ↔ U a) → IsFarOnAllSupports M (idelicThetaOperator 𝔬 A n L L' U (rd (p := p) A s k)) by
    refine (eventually_atBot.1 this).imp fun k h L Z m => ?_
    induction m using Submodule.span_induction with
    | zero => exact .zero
    | add _ _ _ _ a b => exact a.plus b
    | smul r _ _ a => exact a.left r
    | mem Z m =>
      obtain m | ⟨L', U, s, k', rfl, a, b, c⟩ := m
      exacts [.null .zero (by rwa [sub_zero]), h k' c.le s L L' U a b]
  obtain ⟨m, pw⟩ := (cong_small (Sh.FixedFieldPlaces.pows_nhds (ArtinAllFields.Cx.Lc.finite_wild p 𝔫.K) (p ^ q))).exists
  let := 𝔬.alg; have := Fact.mk B.seven_le
  simp only [gop_eq_zop_ker nil]
  generalize (𝔬.nonempty_cyc A nil).some = τ
  obtain ⟨V, fg, h⟩ := τ.1.exists_kill (fun x => ⟨_, (τ.2 x).symm⟩) 𝔫.X (n + 1) m ne
  filter_upwards [eventually_coeff_eq_zero_of_fg A V fg] with k z s L L' U adm ex 𝒜 hA
  have e : fn A U = fun a => algebraMap (PowerSeries (Witt p)) (MC.LaurentRing₃ A) (if U a then 1 else 0) * τ.1.tame a := funext fun a => by
    rw [apply_ite (algebraMap _ _), map_one, map_zero, boole_mul]; exact if_congr .rfl (τ.2 _).symm rfl
  rw [ch_zop_eq_coeff (adm.isZeta nil τ n) adm.le, e]
  refine h L' (𝔬.isGlobal nil τ adm.fin adm.X) _ (cls_comp adm.cls fun P => if P then 1 else 0) (fun x g mg => ?_) A (rd A s k) (fun b m => z _ (V.smul_mem s m)) L adm.le 𝒜 hA
  obtain ⟨y, e⟩ := pw g mg
  rw [ArtinAllFields.Cx.part_part, Set.inter_self] at e
  exact if_congr (e ▸ ex x y) rfl rfl

theorem euler_polar {T : F.Lev} {w} (nw : w ∉ T.primes) (one : F.ε (frob w) = 1) (e k k₀) : ∀ᶠ m in NatHyperfilter, ∀ L M U, Adm 𝔬 L M U → 𝔫.pl w m ∉ M → (∀ a b, U (a * b ^ p ^ e) ↔ U a) →
    idelicThetaOperator 𝔬 A n L (insert (𝔫.pl w m) M) U (MC.LaurentRing₃.coeff k) -
      ∑ i ∈ .range (n + 2), idelicThetaOperator 𝔬 A n L M (fun a => U (a * unif (𝔫.pl w m) ^ i)) (MC.LaurentRing₃.coeff k) * Sh.Oper.hecke _ _ (𝔫.pl w m) i ∈ polar 𝔬 A n L e k₀ := by
  obtain ⟨N, lt⟩ : ∃ N : ℕ, k - (N + 1 : ℕ) < k₀ := ⟨(k - k₀).toNat, by omega⟩
  filter_upwards [(Finset.range (n + 2)).eventually_all.2 fun i _ => (Finset.range (N + 1)).eventually_all.2 fun t _ => bin_lim 𝔫 nil nw i t] with m bn L M U adm hv ex
  have b (t) : bin (1 : ℤ_[p]ˣ) t = if t = 0 then 1 else 0 := by rw [bin, map_one, toAdd_one, PowerSeries.binomialSeries_zero, PowerSeries.coeff_one]
  simp only [one, one_pow, b] at bn
  simp only [bin] at bn
  refine SModEq.sub_mem.1 ((SModEq.sub_mem.2 (adm.euler (n := n) nil hv ex lt)).trans (SModEq.sum fun i hi => ?_))
  have z : 0 ∈ Finset.range (N + 1) := by simp
  rw [Finset.sum_eq_single_of_mem 0 z fun t ht ne => by rw [bn i hi t ht, if_neg ne, map_zero, zero_smul], bn i hi 0 z, if_pos rfl, map_one, one_smul, Nat.cast_zero, sub_zero]
  exact (SModEq.sub_mem.2 (Ideal.subset_span (.inl ((adm.shift _).hecke nil _ _ i)))).symm
end

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {D : Setting p} {𝔱 : ComplexChoices W D} {𝔷 : ZetaOperatorFamily 𝔱} {n : ℕ} {S T T' : D.K.Lev} {κ : 𝔷.Kind}

section
variable [Algebra 𝔷.W₀ A]

variable (𝔷 A n) in
def idelicStageLetter (m : ℕ) (L M : Set (Pl 𝔱.𝔫.K)) (U : (Af 𝔱.𝔫.K)ˣ → Prop) (k : ℤ) : Option 𝔷.J → Oper (n + 1) A 𝔱.𝔫.X L
  | some j => idelicThetaOperator (𝔷.𝔬 j) A n L M U (MC.LaurentRing₃.coeff k)
  | none => .zeta _ _ M (fun s U => algebraMap 𝔷.W₀ _ (ArtinAllFields.Zeta.kernel (𝔱.𝔫.kr 𝔷.𝒪 m) (n + 1) (n + 1) s U)) fun a => if k = 0 ∧ U a then 1 else 0

variable (nil : IsNilpotent (p : A)) (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup) (k : ℤ)
include nil

variable (𝔷 n) in
theorem stdZ (m) : 𝔱.𝔫.X.IsStdZ (𝔱.𝔫.lev T m) (fun s U => algebraMap 𝔷.W₀ A (ArtinAllFields.Zeta.kernel (𝔱.𝔫.kr 𝔷.𝒪 m) (n + 1) (n + 1) s U))
    ((fun P : Prop => if k = 0 ∧ P then 1 else 0) ∘ (cls 𝔱.𝔫 U m · = q)) :=
  ArtinAllFields.Cx.Side.isStdZ (𝔱.𝔫.isLev T _) nil (ArtinAllFields.EF.Sh.StageRingComparison.isKernel (𝔱.𝔫.kr 𝔷.𝒪 m) nil) (cls_comp (cls_comp (cls_fn 𝔱.𝔫 U m) (· = q)) fun P : Prop => if k = 0 ∧ P then (1 : A) else 0)

variable (l : 𝔷.X κ ⊔ S ≤ T)
include l

theorem stg_push_sub_null [Algebra 𝔷.W₀ A'] (le : T' ≤ S) (φ : A →+* A') (w : φ.comp (algebraMap (Witt p) A) = algebraMap _ _) (w' : ∀ a, φ (algebraMap 𝔷.W₀ A a) = algebraMap _ _ a) (m) :
    ((idelicStageLetter A 𝔷 n m (𝔱.𝔫.lev S m) (𝔱.𝔫.lev T m) (cls 𝔱.𝔫 U m · = q) k κ.1).push φ _ - idelicStageLetter A' 𝔷 n m (𝔱.𝔫.lev T' m) (𝔱.𝔫.lev T m) (cls 𝔱.𝔫 U m · = q) k κ.1).Null := by
  obtain ⟨_ | j, s⟩ := κ
  · refine Eq.subst (motive := Sh.Oper.Null) (sub_eq_zero.2 ((Sh.Oper.zeta_push (stdZ 𝔷 n nil U q k m) (𝔱.𝔫.lev_mono _ (le_sup_right.trans l) m) φ (𝔱.𝔫.lev_mono _ le m)).trans
      (congrArg₂ (Sh.Oper.zeta _ _ _) (funext₂ fun _ _ => w' _) (funext fun a => ?_)))).symm Sh.Oper.null_zero
    simp only [Function.comp_apply]; split_ifs; exacts [φ.map_one, φ.map_zero]
  · have a := adm_cls (𝔷.𝔬 j) l U q m
    have b := adm_cls (𝔷.𝔬 j) ((sup_le_sup_left le _).trans l) U q m
    have := b.push (n := n) nil φ w 1 k
    rw [coeffReading_one, coeffReading_one, gop_eq_zop_ker nil, push_zop_eq_zop_comp (a.isZeta nil _ n) b.le _ _ le_rfl] at this
    dsimp only [idelicStageLetter]
    rwa [gop_eq_zop_ker nil, push_zop_eq_zop_comp (a.isZeta nil _ n) a.le _ _ (𝔱.𝔫.lev_mono _ le m)]

theorem stg_euler_norm_relation (nil' : IsNilpotent (p : A')) {w} (nw : w ∉ T.primes) (one : D.K.ε (frob w) = 1) {M : ℕ} (ne : M ≠ 0) : ∀ᶠ m in NatHyperfilter, ∀ φ : A →+* A', φ.comp (algebraMap (Witt p) A) = algebraMap _ _ →
    IsFarOnAllSupports M ((idelicStageLetter A 𝔷 n m (𝔱.𝔫.lev S m) (insert (𝔱.𝔫.pl w m) (𝔱.𝔫.lev T m)) (cls 𝔱.𝔫 U m · = q) k κ.1 - ∑ i ∈ .range (n + 2),
      idelicStageLetter A 𝔷 n m (𝔱.𝔫.lev S m) (𝔱.𝔫.lev T m) (fun a => cls 𝔱.𝔫 U m (a * unif (𝔱.𝔫.pl w m) ^ i) = q) k κ.1 * Sh.Oper.hecke _ _ (𝔱.𝔫.pl w m) i).push φ (𝔱.𝔫.lev S m)) := by
  obtain ⟨_ | j, s⟩ := κ
  · filter_upwards [𝔱.𝔫.mem_lev T w] with m d φ _
    refine .null .zero ?_
    rw [sub_zero]
    apply Sh.Oper.push_null
    exacts [subset_rfl, Sh.Oper.euler_le (stdZ 𝔷 n nil U q k m) (𝔱.𝔫.isLev S m) (𝔱.𝔫.lev_mono _ (le_sup_right.trans l) m) (mt d.1 nw)]
  · obtain ⟨e, o⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem U
    replace o : ∀ x : T.LevelClassGroup ⧸ U.toSubgroup, x ^ p ^ e = 1 := QuotientGroup.forall_mk.2 fun x => (QuotientGroup.eq_one_iff _).2 (o x)
    obtain ⟨k₀, far⟩ := far_polar (𝔷.𝔬 j) nil' n e ne
    filter_upwards [𝔱.𝔫.mem_lev T w, euler_polar (𝔷.𝔬 j) nil n nw one e k k₀] with m d h φ hφ
    exact far _ _ (push_polar (𝔷.𝔬 j) A nil φ hφ _ _ _ (h _ _ _ (adm_cls (𝔷.𝔬 j) l U q m) (mt d.1 nw) fun a b => by rw [map_mul, map_pow, o, mul_one]))
end

theorem terms_spec (𝔫 : Sh.Num D.K) (c : MC.ThetaCoefficientIndex D.K) : c.Terms (ZetaOperatorFamily.terms c) :=
  have t := Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms (fixedField 𝔫) { c with k := 0 })
  ⟨t.1, fun _ => rfl, t.3⟩

variable (n) in
theorem op₀_eq (c : MC.ThetaCoefficientIndex D.K) (l : 𝔷.X κ ⊔ S ≤ c.S) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (𝔷.op₀ n S c κ.1 i - idelicStageLetter (TruncatedStageRing (𝔱.fr n S).Λ i.1) 𝔷 n i.2 (𝔱.𝔫.lev S i.2) (𝔱.𝔫.lev c.S i.2) (cls 𝔱.𝔫 c.U i.2 · = c.g) c.k κ.1).Null := ae fun i => by
  have t := terms_spec 𝔱.𝔫 c
  filter_upwards [cls_terms 𝔱.𝔫 t, lev_stages 𝔱.𝔫 t.stages] with m e lv
  obtain ⟨_ | j, s⟩ := κ
  · refine Eq.subst (motive := Sh.Oper.Null) (sub_eq_zero.2 ?_).symm Sh.Oper.null_zero
    dsimp only
    rw [ZetaOperatorFamily.op₀, Sh.Num.katz, idelicStageLetter]
    exact congrArg _ (funext fun a => @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr_right' (e a)) rfl rfl)
  · have := (adm_cls (𝔷.𝔬 j) l c.U c.g m).push (n := n) (Im.nil (nil_st _ (p_mem (𝔱.fr n S)) i)) (Im.ι p _) (Im.ι_comp p _) 1 c.k
    rw [coeffReading_one, coeffReading_one] at this
    simp only [ZetaOperatorFamily.op₀, MC.OperatorMeasure.seq, zet_op_eq_push_raw_op, op_eq, idelicStageLetter, e, lv]
    exact this

def Gone {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {𝔫 : Sh.Num D.K} (Z : 𝔫.Ops n S (TruncatedStageRing Λ)) : Prop :=
  ∀ e, ∀ M ≠ 0, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e, IsFarOnAllSupports M ((Z i).push φ.toRingHom (𝔫.lev S i.2))

def flips {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {𝔫 : Sh.Num D.K} : 𝔫.Ops n S R →+* 𝔫.Ops n S R :=
  RingHom.pi fun i => Sh.Oper.flip.toRingHom.comp (Pi.evalRingHom _ i)

theorem Gone.flip {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {𝔫 : Sh.Num D.K} {Z : 𝔫.Ops n S (TruncatedStageRing Λ)} (nil : ∀ j, IsNilpotent (p : TruncatedStageRing Λ j)) (h : Gone Z) : Gone (flips Z) := fun e M ne => by
  obtain ⟨M', ne, fl⟩ := EF.Op.BoundedChains.exists_flip n 𝔫.X (nil e) ne
  filter_upwards [h e M' ne] with i f φ
  rw [show flips Z i = (Z i).flip from rfl, Sh.Oper.push_flip _ (𝔫.isLev S _) (nil _) _ (𝔫.isLev S _) le_rfl]
  exact fl _ (𝔫.isLev S _) _ (f φ)

theorem gone_euler (l : 𝔷.X κ ⊔ S ≤ T) (l' : T ≤ T') {w} (nw : w ∉ T.primes) (ins : T'.primes = insert w T.primes) (one : D.K.ε (frob w) = 1) (U : OpenSubgroup T.LevelClassGroup) (c k) :
    Gone (𝔷.op₀ n S ⟨T', U.comap (low l').toMonoidHom (low l').continuous, c, k⟩ κ.1 -
      ∑ t ∈ .range (n + 2), 𝔷.op₀ n S ⟨T, U, low l' c / T.toCl (frob w) ^ t, k⟩ κ.1 * 𝔱.𝔫.hecke (n + 1) S (TruncatedStageRing (𝔱.fr n S).Λ) w t) := fun e M ne => by
  have nil := nil_st _ (p_mem (𝔱.fr n S))
  have : ∀ᶠ m in NatHyperfilter, ∀ a, cls 𝔱.𝔫 (U.comap (low l').toMonoidHom (low l').continuous) m a = c ↔ cls 𝔱.𝔫 U m a = low l' c := Fld.eventually_forall fun a => by
    filter_upwards [cls_lim 𝔱.𝔫 U a, cls_lim 𝔱.𝔫 (U.comap (low l').toMonoidHom (low l').continuous) a] with m x y
    rw [x, y, QuotientGroup.eq_iff_div_mem, QuotientGroup.eq_iff_div_mem, ← low_limCl l', ← map_div]; rfl
  refine ((op₀_eq n ⟨T', U.comap (low l').toMonoidHom (low l').continuous, c, k⟩ (l.trans l')).and
    ((Finset.range (n + 2)).eventually_all.2 fun t _ => op₀_eq n ⟨T, U, low l' c / T.toCl (frob w) ^ t, k⟩ l)).mp (ae fun j => ?_)
  filter_upwards [this, cls_lim 𝔱.𝔫 U fun m => unif (𝔱.𝔫.pl w m), stg_euler_norm_relation (n := n) (nil j) U (low l' c) k l (nil e) nw one ne] with m a b h ⟨x, y⟩ φ
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Sh.Num.hecke]
  refine (h φ.toRingHom (RingHom.ext fun a => φ.commutes (algebraMap _ (𝔱.fr n S).Λ a))).null (sim_push (sim_rel ?_ ?_) _ subset_rfl)
  · simpa only [a, show 𝔱.𝔫.lev T' m = insert (𝔱.𝔫.pl w m) (𝔱.𝔫.lev T m) by simp only [Sh.Num.lev, ins, Finset.coe_insert, Set.image_insert_eq]] using x
  · simpa only [map_mul, map_pow, b, limCl_unif 𝔱.𝔫 nw, QuotientGroup.mk_div, QuotientGroup.mk_pow, eq_div_iff_mul_eq'] using y

theorem push_op (le : S ≤ T) {l : 𝔷.Kind × MC.ThetaCoefficientIndex D.K} (h : 𝔷.X l.1 ⊔ T ≤ l.2.S) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ φ : TruncatedStageRing (𝔱.fr n T).Λ i.1 →ₐ[W] TruncatedStageRing (𝔱.fr n S).Λ i.1, ((𝔷.op n T l i).push φ.toRingHom _ - 𝔷.op n S l i).Null := by
  filter_upwards [op₀_eq n l.2 ((sup_le_sup_left le _).trans h), op₀_eq n l.2 h] with i a b φ
  have nil := nil_st _ (p_mem (𝔱.fr n T)) i.1
  have com (O : Type) [CommRing O] [Algebra O W] (a : O) : φ (algebraMap O _ a) = algebraMap O _ a := by
    have e {r j} : algebraMap O (TruncatedStageRing (MvPowerSeries (Fin r) W) j) a = algebraMap W _ (algebraMap _ W a) :=
      congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply _ W (MvPowerSeries (Fin r) W) a)
    rw [e, e, φ.commutes]
  have := stg_push_sub_null (n := n) nil l.2.U l.2.g l.2.k h le φ.toRingHom (RingHom.ext (com _)) (com _) i.2
  replace := sim_iff.1 (((sim_iff.2 (sim_push b φ.toRingHom (𝔱.𝔫.lev_mono _ le _))).trans (sim_iff.2 this)).trans (sim_iff.2 a).symm)
  obtain ⟨⟨o, _ | _⟩, c⟩ := l; · exact this
  replace := this.flip
  rwa [map_sub, ← Sh.Oper.push_flip _ (𝔱.𝔫.isLev T _) nil _ (𝔱.𝔫.isLev S _) (𝔱.𝔫.lev_mono _ le _)] at this

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
