import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Form
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.WildIdeles
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EmbeddingLemmas
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.BoxDistributions
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Core
open ArtinSoluble.L (HasQuad)
open Filter Function _root_.ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Op (Witt)
open ArtinSoluble.C.Rec (Pole)
open scoped MC
open MC (LaurentRing₃)
open Pat (StageIndex₂ StageUltrafilter₃)
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At IndOp)
variable {p N M n h : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {B' : StageIndex₂ → Type} [∀ i, Ring (B' i)]
  [∀ i : StageIndex₂, Algebra (R i.1) (B' i)] {x : Sh.StageRingProduct R →+* A}

theorem IsVal.op_eq {K G : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] {X : Side p K} {𝔲 : Set (Pl K)} {L : At N G 𝔲} {J S} {σ : ∀ i, G → B' i} {θ eig Val}
    (v : IsVal (X := X) (S := S) (L := L) (J := J) (σ := σ) M x θ eig Val) : θ 0 = 0 ∧
    ∀ T T' : ∀ i : StageIndex₂, Sh.Oper N (R i.1) X (S i.2), (∀ᶠ i in StageUltrafilter₃, Sh.Oper.Null (T i - T' i)) → θ T' = θ T := by
  refine ⟨v.unique (v.op 0) (v.null (.of_forall fun i => isNullHomotopicOnBounded_ofOp (σ := σ i) Sh.Oper.null_zero)), fun T T' z => v.unique (v.htpy (v.op T') (z.mono fun i z => ?_)) (v.op T)⟩
  convert isNullHomotopicOnBounded_ofOp (M := M) (L := L) (J := J) (σ := σ i) z using 1
  exact funext fun I => (congrFun (map_sub Sh.Oper.ch (T i) (T' i)) (coefOf X _ I.V)).symm

theorem exists_quot (W : Type) [CommRing W] [∀ j, Algebra W (R j)] (nil : ∀ j, (p : R j) ^ h = 0) : ∃ (A₀ : Type) (_ : CommRing A₀) (_ : Algebra W A₀) (r : ∀ j, A₀ →+* R j),
    Surjective (algebraMap W A₀) ∧ (p : A₀) ^ h = 0 ∧ ∀ j, (r j).comp (algebraMap W A₀) = algebraMap _ _ :=
  ⟨W ⧸ Ideal.span {(p : W) ^ h}, inferInstance, inferInstance, fun j => Ideal.Quotient.lift _ (algebraMap W _) (show _ ≤ RingHom.ker (algebraMap W (R j)) by simp [Ideal.span_le, nil]),
    Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_singleton_self ((p : W) ^ h), fun _ => rfl⟩

open ArtinSoluble ArtinSoluble.Iwasawa in
theorem co_push {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [CA.IsCNL A] (π : G →ₜ* H) (θ : MC.𝔸 A G) (U : OpenSubgroup H) (g k) :
    (∀ c, π c / g ∈ U → MC.co (push _ π θ) U g k = MC.co θ (U.comap π.toMonoidHom π.continuous) c k) ∧ ((∀ c, π c / g ∉ U) → MC.co (push _ π θ) U g k = 0) := by
  refine ⟨fun c m => by rw [← MC.Th.co_push, MC.co, MC.co, QuotientGroup.eq_iff_div_mem.2 m], fun n => .trans ?_ (MC.Th.co_sum ∅ 0 U g k)⟩
  rw [MC.co, proj_push π _ U (mem_of_mem_comap π U), MC.co]
  congr 1
  refine Finsupp.mapDomain_notin_range _ _ ?_
  rintro ⟨⟨c⟩, e⟩
  exact n c (QuotientGroup.eq_iff_div_mem.1 e)

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {𝔅 : ArtinSoluble.L.Base p} {𝔨 : MC.GlobalChoices₂ 𝔅} (𝔬 : MC.FieldChoices 𝔨 𝔫) {v : 𝔅.PrimesAboveP F.K} [HasQuad v.K] {S T : F.Lev} {𝒯 : Torus v.K}
  {π : T.LevelClassGroup →ₜ* 𝒯.G} {B : Type} [Ring B] [Algebra (NormalClosureIntegers v.K)[X] B] {P : Par (n + 1)} {ρ : GL (Fin (n + 1)) v.K → B} [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra (Witt p) (R j)]

set_option maxHeartbeats 600000 in
theorem exists_diag {ϱ : Af 𝔫.K →+* v.K} {w} (cpl : BlockExistence.IsCompletionAt ϱ w) (ϱ_eq : ∀ x : 𝔫.fld, (ϱ (algebraMap 𝔫.K _ x) : PadicAlgCl p) = 𝔅.j (ArtinSoluble.toAbsoluteGalois p v.emb x.1))
    (pl : 𝔫.pl (F.prime (𝔅.place v.emb)) 0 = w) (at_ : 𝒯.IsGlobalTwistAt T π) (le : 𝔬.X ⊔ S ≤ T) (sub : P.IsSub ρ) (hs : P.s = 𝔨.s) (nil : ∀ j, (p : R j) ^ h = 0) {β : ∀ i, B →+* B' i}
    (hj : ∀ (i : StageIndex₂) z, β i (integersToAlgebraHom v.K B z) = algebraMap (R i.1) _ (algebraMap (Witt p) _ (algebraMap _ _ z))) {θ} {Eg : GL (Fin (n + 1)) v.K → ℕ → A → Prop}
    (val : ∀ {𝔲 : Set (Pl 𝔫.K)}, 𝔲 = {w} → ∀ L : At (n + 1) (GL (Fin (n + 1)) v.K) 𝔲, L.loc = Matrix.GeneralLinearGroup.map ϱ → ∃ c ≠ 0, ∃ eig Val,
      IsVal (X := 𝔫.X) (S := 𝔫.lev S) (L := L.nat 𝔫.X) (J := P.J v.K) (σ := fun i g => β i (P.hk ρ 1 g)) c x θ eig Val ∧ ∀ y m b, Eg y m b → eig (fun i g => β i (P.hk ρ y g)) m b) :
    ∃ Z : ℤ → (𝒯.G → Pole p ((𝔬.M v).Idx (n + 1)) → B) → A,
      (∀ l (q : (NormalClosureIntegers v.K)[X]) (c : Sh.StageRingProduct R), (∀ i, β i (algebraMap _ B q) = algebraMap _ _ (c i)) → ∀ t t', IsTest (𝔬.M v) P ρ 𝒯.S t → IsTest (𝔬.M v) P ρ 𝒯.S t' →
        Z l (q • t + t') = x c * Z l t + Z l t') ∧ (∀ᶠ l in atBot, ∀ t, Z l t = 0) ∧
      (∀ y ∈ mon v.K (n + 1), ∀ m b, Eg y m b → ∀ l t, IsTest (𝔬.M v) P ρ 𝒯.S t → m * Z l (conv (𝔬.M v) (integersToAlgebraHom v.K B) 𝒯.S.π (P.J v.K) (P.hk ρ y) t) = b * Z l t) ∧
      ∀ (U : OpenSubgroup 𝒯.G) g k, (∀ c c', π c / g ∈ U → MC.ThetaCoefficientIndex.Terms ⟨T, U.comap π.toMonoidHom π.continuous, c, k⟩ c' →
        (θ fun i => 𝔬.patchedTheta.op _ n _ (c' i.2)) = ∑ᶠ l, Z l (Diag.diagVec 𝒯 (𝔬.M v) P ρ U g (k - l))) ∧
        ((∀ c, π c / g ∉ U) → 0 = ∑ᶠ l, Z l (Diag.diagVec 𝒯 (𝔬.M v) P ρ U g (k - l))) := by
  let := 𝔬.alg
  obtain ⟨A₀, _, _, r, sj, z, hr⟩ : ∃ (A₀ : Type) (_ : CommRing A₀) (_ : Algebra (Witt p) A₀) (r : ∀ j, A₀ →+* R j), Surjective (algebraMap (Witt p) A₀) ∧ (p : A₀) ^ h = 0 ∧
      ∀ j, (r j).comp (algebraMap (Witt p) A₀) = algebraMap _ _ := exists_quot (Witt p) nil
  let : Algebra ℤ_[p] A₀ := ((algebraMap (Witt p) A₀).comp (ArtinAllFields.padicIntHom p _)).toAlgebra
  obtain ⟨τ, hτ⟩ : ∃ τ, (𝔬.nonempty_cyc A₀ ⟨h, z⟩).some = τ := ⟨_, rfl⟩
  obtain ⟨eπ, ew, inc⟩ := frame_spec (B := 𝔅) 𝔬.𝔰.X (v := v) (π := ϱ) (w := w) cpl (𝔬.π_eq v) ϱ_eq
  obtain ⟨L, hL⟩ := EF.Op.TestVectors₂.PartialKernel.exists_at (n + 1) 𝔬.𝔰 v
  obtain ⟨M, ne, eig, Val, val, eg⟩ := val (congrArg ({·}) ew) L (hL.trans (congrArg _ eπ))
  obtain ⟨ϖ, cls, triv, near⟩ := exists_class 𝔫 π
  have adm (i : StageIndex₂) (f : 𝒯.G → Prop) : MC.Th.Adm 𝔬 (𝔫.lev S i.2) (𝔫.lev T i.2) fun a => f (ϖ i a) := ⟨𝔫.isLev S _, 𝔫.lev_mono _ (le_sup_right.trans le) _, (𝔫.isLev T _).finite,
    MC.Th.lev_fixed 𝔫 (fun w m => ((𝔬.mem_X w).1 m).imp fun _ => And.right) i.2 ▸ 𝔫.lev_mono _ (le_sup_left.trans le) i.2, MC.Th.cls_comp (cls i) f⟩
  have inf : IsInf (u := v) h τ.1 𝒯 P := ⟨z, fun a => (τ.2 _).trans (congrArg (fun d => algebraMap _ _ (MC.onePow (Witt p) d).1) (d_eps cpl 𝔫.X (inc a).2.1 𝒯 (inc a).1).symm), hs.trans 𝔬.s_eq.symm⟩
  have ap (U) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Approx (u := v) (𝒯 := 𝒯) (n + 1) M 𝔬.𝔰 (𝔫.lev T i.2) U (ϖ i) := by
    filter_upwards [triv, near U] with i t k
    have a (w' : Pl 𝔫.K) (e : w' = w) (g) (m : g ∈ cong M 𝔫.K (n + 1)) (x) : ϖ i (x * part (wild p 𝔫.K \ {w'}) g.det) = ϖ i x :=
      t _ _ (by rw [part_part, Set.inter_eq_right.2 Set.diff_subset]) (e ▸ pl ▸ art_toH_part_wild_sdiff_eq_one 𝔫 at_ (FieldEmbedding.mem_cong.1 m).1)
    have b (x) {a : (Af 𝔫.K)ˣ} {z P} (e : ϱ a.val = Units.val z) (pt : part {w} a = a) (h : Sh.IsWeil P (𝔅.toZ.loc (ArtinSoluble.toAbsoluteGalois p v.emb) (ArtinSoluble.L.art v.K z)) a) :
        ϖ i (x * a) / (ϖ i x * 𝒯.S.π z) ∈ U := art_toH_eq_of_isWeil 𝔫 at_ cpl e pt h ▸ k.1 x a (by rw [← pt, part_part, Set.inter_singleton_of_mem (cpl.wild p)])
    exact ⟨cls i, a _ ew, fun x z => (inc z).2.2.elim fun _ => b x (inc z).1 (inc z).2.1⟩
  obtain ⟨Z, lin, pole, hecke, co⟩ := exists_Z (u := v) sub inf (fun a => ⟨_, τ.2 a⟩) ne sj (r := r) (β := β) (fun i z => (hj i z).trans (by rw [← hr]; rfl))
    (S₀ := 𝔫.lev S) (S := 𝔫.lev T) (fun m => (𝔫.isLev S m).wild) (fun m => (adm (0, m) ⊤).le) (fun m => 𝔬.isGlobal ⟨h, z⟩ τ (adm (0, m) ⊤).fin (adm (0, m) ⊤).X) ap (X := 𝔫.X) hL val
  refine ⟨Z, lin, pole, fun y m _ _ e => hecke _ _ _ (sub.isHecke_heckeFunction₂ m) (eg _ _ _ e), fun U g k => ?_⟩
  replace adm := (adm · (· / g ∈ U))
  have key (T' : 𝔫.Ops (n + 1) S R) (e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, T' i = MC.Th.idelicThetaOperator 𝔬 (R i.1) n (𝔫.lev S i.2) (𝔫.lev T i.2) (ϖ i · / g ∈ U) (LaurentRing₃.coeff k)) :
      θ T' = ∑ᶠ l, Z l (Diag.diagVec 𝒯 (𝔬.M v) P ρ U g (k - l)) := by
    refine (val.op_eq.2 (fun i => MC.Th.stageThetaOperator 𝔫.X _ (𝔫.lev T i.2) (MC.Th.ker τ n) (MC.Th.fn A₀ (ϖ i · / g ∈ U)) ((r i.1).toAddMonoidHom.comp (LaurentRing₃.coeff k))) T'
      (e.mono fun i e => ?_)).trans (val.unique (val.op _) (val.congr (co U g k) (.of_forall fun i I => ?_)))
    · have := (adm i).push (n := n) ⟨h, z⟩ (r i.1) (hr _) 1 k
      rwa [MC.Th.coeffReading_one, MC.Th.coeffReading_one, ← e, MC.Th.gop_eq_zop_ker ⟨h, z⟩, hτ, MC.Th.push_zop_eq_zop_comp ((adm i).isZeta ⟨h, z⟩ τ n) (adm i).le _ _ le_rfl] at this
    · rw [ofOp, MC.Th.ch_zop_eq_coeff ((adm i).isZeta ⟨h, z⟩ τ n) (adm i).le]
      refine congrArg (EF.Op.coeff 𝔫.X _ (MC.Th.ker τ n) · _ _) (funext fun a => .trans ?_ (boole_mul _ _).symm)
      exact if_congr .rfl (τ.2 _).symm rfl
  have mem {a c : 𝒯.G} (m : a / c ∈ U) : a / g ∈ U ↔ c / g ∈ U := by rw [← mul_mem_cancel_left m (y := c / g), div_mul_div_cancel]
  refine ⟨fun c c' m t => (val.op_eq.2 _ (fun i => MC.Th.idelicThetaOperator 𝔬 (R i.1) n (𝔫.lev S i.2) (𝔫.lev T i.2) (ϖ i · / g ∈ U) (LaurentRing₃.coeff k)) ?_).symm.trans
    (key _ (.of_forall fun _ => rfl)), fun no => val.op_eq.1.symm.trans (key _ ((near U).mono fun i e => ?_))⟩
  · have uu {P : ℕ → Prop} (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 := (Eventually.of_forall fun _ => h : ∀ᶠ _ : ℕ in ArtinSoluble.NatHyperfilter, ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m)
    filter_upwards [near U, uu (MC.Th.lev_stages 𝔫 t.stages), uu (MC.Th.cls_terms 𝔫 t)] with i e l t'
    suffices q : 𝔬.raw.op (MC.Th.Im p (R i.1)) n (𝔫.lev S i.2) (c' i.2) = MC.Th.idelicThetaOperator 𝔬 _ n _ (𝔫.lev T i.2) (ϖ i · / g ∈ U) (LaurentRing₃.coeff k) by
      have := (adm i).push (n := n) (MC.Th.Im.nil ⟨h, nil i.1⟩) (MC.Th.Im.ι p (R i.1)) (MC.Th.Im.ι_comp p _) 1 k
      rwa [MC.Th.coeffReading_one, MC.Th.coeffReading_one, ← q] at this
    rw [MC.Th.op_eq, l, t.k]
    refine congrArg (MC.Th.idelicThetaOperator 𝔬 _ n _ _ · _) (funext fun a => propext ((t' a).trans ?_))
    obtain ⟨d, e, k⟩ := e.2 a
    rw [mem k, ← div_mul_div_cancel _ (π c), mul_mem_cancel_right m, ← map_div]
    exact e.congr_left.trans QuotientGroup.eq_iff_div_mem
  · refine ((adm i).sum (n := n) ⟨h, nil i.1⟩ (LaurentRing₃.coeff k) (cls i) ∅).symm.trans (congrArg (MC.Th.idelicThetaOperator 𝔬 _ n _ _ · _) (funext fun a => propext ?_))
    obtain ⟨d, -, k⟩ := e.2 a
    simp only [mem k, no, Finset.notMem_empty]

end ArtinAllFields.EF.An.Core
