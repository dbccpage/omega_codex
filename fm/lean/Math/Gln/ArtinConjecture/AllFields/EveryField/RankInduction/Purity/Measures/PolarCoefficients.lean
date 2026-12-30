import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.Duality
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Pole
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.FarCoefficients
noncomputable section
open scoped Classical ArtinSoluble ArtinSoluble.CA ArtinAllFields.EF.MC
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.AdicMatrixCoefficients
open Filter MC.Th
open Pat (StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing Oper)
open ArtinSoluble (NatHyperfilter)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af IsClassFn)
open EF.Op.BoundedChains (IsFarOnAllSupports)
variable {p : ℕ} [Fact p.Prime]

theorem ae_snd {P : ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 := eventually_bind.2 (.of_forall fun _ => h)

theorem isFar_of {K R : Type} [Field K] [NumberField K] [CommRing R] {X : ArtinAllFields.Cx.Side p K} {S} {N n : ℕ} {Z : Oper N R X S} (h : IsFarOnAllSupports (p ^ n) Z) : EF.Op.BlockPoles.IsFar n Z :=
  EF.Op.BoundedChains.isFar_of Z (fun 𝒜 W _ _ π => if s : X.IsSupp S 𝒜 then Z.ch ⟨W, π, 𝒜, s⟩ else 0) (fun C => by rw [dif_pos C.supp])
    fun 𝒜 hA => by simpa only [dif_pos (EF.Op.BoundedChains.isSupp (X := X) (S := S) hA)] using h 𝒜 hA

theorem far_zero {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {X : ArtinAllFields.Cx.Side p K} {S} {N M : ℕ} (φ : R →+* R') :
    IsFarOnAllSupports M ((0 : Oper N R X S).push φ S) := by rw [show (0 : Oper N R X S).push φ S = 0 from (Sh.Oper.pushHom φ le_rfl).map_zero]; exact EF.Op.BoundedChains.IsFarOnAllSupports.zero

section
variable {N : ℕ} {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {S T : F.Lev} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ]
  {B : ArtinSoluble.L.Base p} {𝔨 : MC.GlobalChoices₂ B} (𝔬 : MC.FieldChoices 𝔨 𝔫)

set_option maxHeartbeats 600000 in
theorem eventually_oFar_gop {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (nil : IsNilpotent (p : A)) (n q : ℕ) [NeZero q] {M : ℕ} (ne : M ≠ 0) :
    ∀ᶠ k in atBot, ∀ L L' U, Adm 𝔬 L L' U → (∀ a b, U (a * b ^ q) ↔ U a) → IsFarOnAllSupports M (idelicThetaOperator 𝔬 A n L L' U (MC.LaurentRing₃.coeff k)) := by
  obtain ⟨m, pw⟩ := (cong_small (Sh.FixedFieldPlaces.pows_nhds (ArtinAllFields.Cx.Lc.finite_wild p 𝔫.K) q)).exists
  let := 𝔬.alg; have := Fact.mk B.seven_le
  simp only [gop_eq_zop_ker nil]
  generalize (𝔬.nonempty_cyc A nil).some = τ
  obtain ⟨V, fg, h⟩ := τ.1.exists_kill (fun x => ⟨_, (τ.2 x).symm⟩) 𝔫.X (n + 1) m ne
  filter_upwards [eventually_coeff_eq_zero_of_fg A V fg] with k z L L' U adm ex 𝒜 hA
  have e : fn A U = fun a => algebraMap (PowerSeries (Witt p)) (MC.LaurentRing₃ A) (if U a then 1 else 0) * τ.1.tame a := funext fun a => by
    rw [apply_ite (algebraMap _ _), map_one, map_zero, boole_mul]; exact if_congr .rfl (τ.2 _).symm rfl
  rw [ch_zop_eq_coeff (adm.isZeta nil τ n) adm.le, e]
  refine h L' (𝔬.isGlobal nil τ adm.fin adm.X) _ (cls_comp adm.cls fun P => if P then 1 else 0) (fun x g mg => ?_) A _ z L adm.le 𝒜 hA
  obtain ⟨y, e⟩ := pw g mg
  rw [ArtinAllFields.Cx.part_part, Set.inter_self] at e
  exact if_congr (e ▸ ex x y) rfl rfl

variable (𝔫 S T) in
structure Good (G : ∀ i : StageIndex₂, ((Af 𝔫.K)ˣ → Prop) → ℤ → Oper N (TruncatedStageRing Λ i.1) 𝔫.X (𝔫.lev S i.2)) : Prop where
  sum : ∀ (i : StageIndex₂) (U : OpenSubgroup T.LevelClassGroup) (s : Finset _) k, G i (cls 𝔫 U i.2 · ∈ s) k = ∑ y ∈ s, G i (cls 𝔫 U i.2 · = y) k
  far : ∀ (U : OpenSubgroup T.LevelClassGroup) e, ∀ M ≠ 0, ∀ᶠ k in atBot, ∀ (i : StageIndex₂) y (φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e), IsFarOnAllSupports M ((G i (cls 𝔫 U i.2 · = y) k).push φ.toRingHom (𝔫.lev S i.2))

variable (nil : ∀ j, IsNilpotent (p : TruncatedStageRing Λ j))
include nil

theorem Good.flip {G} (h : Good (N := N) (Λ := Λ) 𝔫 S T G) : Good 𝔫 S T fun i U k => (G i U k).flip := by
  refine ⟨fun i U s k => by rw [h.sum, map_sum], fun U e M ne => ?_⟩
  obtain ⟨M', ne, fl⟩ := EF.Op.BoundedChains.exists_flip N 𝔫.X (nil e) ne
  filter_upwards [h.far U e M' ne] with k f i y φ
  rw [Sh.Oper.push_flip _ (𝔫.isLev S _) (nil _) _ (𝔫.isLev S _) le_rfl]
  exact fl _ (𝔫.isLev S _) _ (f i y φ)

theorem good_gop_coeff [Algebra (Witt p) Λ] (l : 𝔬.X ⊔ S ≤ T) (n) : Good 𝔫 S T fun i U k => idelicThetaOperator 𝔬 (TruncatedStageRing Λ i.1) n _ (𝔫.lev T i.2) U (MC.LaurentRing₃.coeff k) := by
  refine ⟨fun i U s k => (adm_cls 𝔬 l U 1 i.2).sum (nil _) _ (cls_fn 𝔫 U _) s, fun U e M ne => ?_⟩
  have : NeZero (Nat.card (T.LevelClassGroup ⧸ U.toSubgroup)) := ⟨Nat.card_pos.ne'⟩
  filter_upwards [eventually_oFar_gop 𝔬 (nil e) n (Nat.card (T.LevelClassGroup ⧸ U.toSubgroup)) ne] with k f i y φ
  have adm := adm_cls 𝔬 l U y i.2
  refine (f _ _ _ adm fun a b => by rw [map_mul, map_pow, pow_card_eq_one', mul_one]).null ?_
  simpa only [coeffReading_one] using adm.push (n := n) (nil _) φ.toRingHom (RingHom.ext fun a => φ.commutes (algebraMap _ Λ a)) 1 k

theorem good_im [Algebra (Witt p) Λ] (l : 𝔬.X ⊔ S ≤ T) (n) :
    Good 𝔫 S T fun i U k => (idelicThetaOperator 𝔬 (Im p (TruncatedStageRing Λ i.1)) n (𝔫.lev S i.2) (𝔫.lev T i.2) U (MC.LaurentRing₃.coeff k)).push (Im.ι p (TruncatedStageRing Λ i.1)) _ := by
  have hom {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (L) : ∃ f : Oper (n + 1) A 𝔫.X L →+* _, ∀ Z, f Z = Z.push φ L := ⟨Sh.Oper.pushHom φ le_rfl, fun _ => rfl⟩
  refine ⟨fun i U s k => ?_, fun U e M ne => ((good_gop_coeff 𝔬 nil l n).far U e M ne).mono fun k f i y φ => (f i y φ).null ?_⟩
  · obtain ⟨f, e⟩ := hom (Im.ι p (TruncatedStageRing Λ i.1)) (𝔫.lev S i.2)
    simp only [← e, (adm_cls 𝔬 l U 1 i.2).sum (Im.nil (nil i.1)) _ (cls_fn 𝔫 U _) s, map_sum]
  · obtain ⟨f, e⟩ := hom (φ.toRingHom) (𝔫.lev S i.2)
    simpa only [coeffReading_one, ← e, map_sub] using Sh.Oper.push_null φ.toRingHom le_rfl _ ((adm_cls 𝔬 l U y i.2).push (n := n) (Im.nil (nil i.1)) _ (Im.ι_comp p _) 1 k)

set_option maxHeartbeats 600000 in
theorem good_katz [NeZero N] {c : ∀ i : StageIndex₂, ArtinAllFields.Cx.Ker N N 𝔫.K (TruncatedStageRing Λ i.1)} (h : ∀ (i : StageIndex₂) la, IsClassFn (𝔫.lev T i.2) la → 𝔫.X.IsStdZ (𝔫.lev T i.2) (c i) la) (l : S ≤ T) :
    Good 𝔫 S T fun i U k => Sh.Oper.zeta _ _ (𝔫.lev T i.2) (c i) fun a => if k = 0 ∧ U a then 1 else 0 := by
  have ex (i : StageIndex₂) (U : OpenSubgroup T.LevelClassGroup) : ∃ Z : (_ → _) →+ _, ∀ f, (Sh.Oper.zeta 𝔫.X (𝔫.lev S i.2) (𝔫.lev T i.2) (c i) fun a => f (cls 𝔫 U i.2 a)) = Z f :=
    ⟨.mk' (fun f : T.LevelClassGroup ⧸ U.toSubgroup → TruncatedStageRing Λ i.1 => Sh.Oper.zeta 𝔫.X (𝔫.lev S i.2) (𝔫.lev T i.2) (c i) fun a => f (cls 𝔫 U i.2 a)) fun f g => by
      have := Sh.Oper.zeta_linear (h i _ (cls_comp (cls_fn 𝔫 U _) f)) (h i _ (cls_comp (cls_fn 𝔫 U _) g)) (𝔫.lev_mono _ l _) 1
      rwa [one_smul, one_smul] at this, fun _ => rfl⟩
  choose Z e using ex
  refine ⟨fun i U s k => ?_, fun U _ M _ => (eventually_ne_atBot 0).mono fun k ne i y φ => ?_⟩
  · have e' (P : _ → Prop) := e i U fun x => if k = 0 ∧ P x then 1 else 0
    refine (e' (· ∈ s)).trans (.trans (congrArg _ (funext fun x => ?_)) ((map_sum (Z i U) _ s).trans (Finset.sum_congr rfl fun y _ => (e' (· = y)).symm)))
    rw [Finset.sum_apply]; by_cases z : k = 0 <;> simp [z]
  · simp only [ne, false_and, if_false]
    rw [(e i U fun _ => 0).trans (map_zero _)]
    exact far_zero _
end

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {D : Setting p} {𝔱 : ComplexChoices W D} {𝔷 : ZetaOperatorFamily 𝔱} {n : ℕ} {S T : D.K.Lev} {κ : 𝔷.Kind}
  (ok : (𝔱.fr n S).y.st.Ok) (l : 𝔷.X κ ⊔ S ≤ T)
include ok l

theorem exists_good : ∃ G, Good 𝔱.𝔫 S T G ∧ ∀ U (g : T.LevelClassGroup), ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, 𝔷.op n S (κ, ⟨T, U, g, k⟩) i = G i (cls 𝔱.𝔫 U i.2 · = g) k := by
  have nil (j) := (ok.ring j).nil
  obtain ⟨o, s⟩ := κ
  suffices ∃ G, Good 𝔱.𝔫 S T G ∧ ∀ U (g : T.LevelClassGroup), ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, 𝔷.op₀ n S ⟨T, U, g, k⟩ o i = G i (cls 𝔱.𝔫 U i.2 · = g) k by
    cases s; · exact this
    obtain ⟨G, h, e⟩ := this
    exact ⟨_, h.flip nil, fun U g => (e U g).mono fun i e k => congrArg Sh.Oper.flip (e k)⟩
  have ex (U g) : ∃ c, MC.ThetaCoefficientIndex.Terms ⟨T, U, g, 0⟩ c ∧ ∀ k, ZetaOperatorFamily.terms ⟨T, U, g, k⟩ = fun m => { c m with k } :=
    ⟨_, Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms (fixedField 𝔱.𝔫) ⟨T, U, g, 0⟩), fun _ => rfl⟩
  choose c tm eq using ex
  obtain _ | j := o
  · refine ⟨_, good_katz nil (fun i _ => ArtinAllFields.Cx.Side.isStdZ (𝔱.𝔫.isLev T _) (nil _) (ArtinAllFields.EF.Sh.StageRingComparison.isKernel (𝔱.𝔫.kr 𝔷.𝒪 i.2) (nil _))) (le_sup_right.trans l), fun U g => ?_⟩
    filter_upwards [ae_snd (cls_terms 𝔱.𝔫 (tm U g))] with i e k
    rw [ZetaOperatorFamily.op₀, eq, Sh.Num.katz]
    exact congrArg _ (funext fun a => @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr_right' (e a)) rfl rfl)
  · refine ⟨_, good_im (𝔷.𝔬 j) nil l n, fun U g => ?_⟩
    filter_upwards [ae_snd (cls_terms 𝔱.𝔫 (tm U g)), ae_snd (lev_stages 𝔱.𝔫 (tm U g).stages)] with i e lv k
    rw [ZetaOperatorFamily.op₀, eq, MC.OperatorMeasure.seq]
    refine congrArg (Sh.Oper.push (S := 𝔱.𝔫.lev S i.2) · _ _) ((op_eq ..).trans ?_)
    exact congrArg₂ (idelicThetaOperator _ _ _ _ · · _) lv (funext fun a => propext (e a))

theorem op_sum (U V : OpenSubgroup T.LevelClassGroup) (s : Finset (T.LevelClassGroup ⧸ U.toSubgroup)) (g : T.LevelClassGroup) (k) (h : ∀ x : T.LevelClassGroup, ↑x ∈ s ↔ (x : T.LevelClassGroup ⧸ V.toSubgroup) = g) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, 𝔷.op n S (κ, ⟨T, V, g, k⟩) i = ∑ x ∈ s, 𝔷.op n S (κ, ⟨T, U, x.out, k⟩) i := by
  obtain ⟨G, good, e⟩ := exists_good ok l
  have : ∀ᶠ m in NatHyperfilter, ∀ a, cls 𝔱.𝔫 U m a ∈ s ↔ cls 𝔱.𝔫 V m a = g := Fld.eventually_forall fun a => by
    filter_upwards [cls_lim 𝔱.𝔫 U a, cls_lim 𝔱.𝔫 V a] with m x y; rw [x, y, h]
  filter_upwards [e V g, s.eventually_all.2 fun x _ => e U x.out, ae_snd this] with i a b c
  rw [a, Finset.sum_congr rfl fun x m => b x m k]
  simp only [← c, QuotientGroup.out_eq', good.sum]

theorem farMod (U : OpenSubgroup T.LevelClassGroup) (m e : ℕ) : ∃ N : ℕ, ∀ g (k : StageIndex₂ → ℤ), (∀ i, k i + N < 0) → EF.Op.BlockPoles.FarMod m e fun i => 𝔷.op n S (κ, ⟨T, U, g, k i⟩) i := by
  obtain ⟨G, good, eq⟩ := exists_good ok l
  obtain ⟨N, h⟩ := eventually_atBot.1 (good.far U e _ (NeZero.ne (p ^ m)))
  refine ⟨N.natAbs, fun g k lt => (eq U g).mono fun i eq φ => ?_⟩
  beta_reduce
  rw [eq]
  exact isFar_of (h _ (by have := lt i; omega) i _ φ)

end ArtinAllFields.EF.RankInduction₂.Purity₃.AdicMatrixCoefficients
