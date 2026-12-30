import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransfer
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Chains.PullbackConvolution
noncomputable section
open scoped Classical Pointwise
open Matrix Function Topology
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Cx.Cv
open Ch Lc Ch.Cv
variable {p N : ℕ} [Fact p.Prime] {K R W Q : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [Fintype Q] (X : Side p K) {S S' T : Set (Pl K)}
  {U U₁ : Subgroup (GA K N)} {π 𝒮 : Submodule R (GA K N → W)} {o : Option (Set (Pos K))} {A : Set (Pos K)} {f : GA K N → W} {w : Q → R} {g : Q → GA K N}

variable (𝒮 o A) in
def absoluteOrRelativeSystem : OrdinaryCoefficientSystem N K R W := { X.sys 𝒮 A with sub := fun s => o.elim 𝒮 fun A₀ => 𝒮 ⊓ vanish R W (X.alive A₀ s) }

theorem mem_absoluteOrRelativeSystem {s} : f ∈ (absoluteOrRelativeSystem X 𝒮 o A).sub s ↔ f ∈ 𝒮 ∧ ∀ A₀ ∈ o, f ∈ vanish R W (X.alive A₀ s) := by cases o <;> simp [absoluteOrRelativeSystem]

theorem valid_absoluteOrRelativeSystem : (absoluteOrRelativeSystem X (coef S U π) o A).Valid := by cases o; exacts [X.valid_sys, X.valid_rel]

theorem mul_mem_support_of_part_eq_one (hA : X.IsSupp T A) (le : T ⊆ S) {s a} (m : a ∈ X.alive A s) {g : GA K N} (h : part S g = 1) : a * g ∈ X.alive A s := by
  refine fun F sh => (m F sh).imp_right (.imp_right fun m => hA _ m _ fun v hv => ?_)
  rw [X.pos_tri F a fun i j l => ?_]; simp
  have := congrFun₂ (map_part S v g) i j
  simpa [h, le hv, l.ne'] using this.symm

theorem cut_coef (hU : IsLevelSubgroup p U) (hf : f ∈ coef S U π) (b : GA K N) : (fun a => if b⁻¹ * a ∈ Tr.off S U then f a else 0) ∈ coef S U π := by
  obtain ⟨m, inv, sm, C, c, z⟩ := hf
  refine ⟨fun x => ?_, fun u hu a => ?_, ?_, C, c, by simp +contextual [z]⟩
  · simp only [← mul_assoc, mul_mem_cancel_right (Tr.part_mem_off subset_rfl)]
    split_ifs; exacts [m x, π.zero_mem]
  · simp only [← mul_assoc, mul_mem_cancel_right (Tr.mem_off.2 (hU.part Sᶜ _ (hU.part Sᶜ u hu))), inv u hu]
  · filter_upwards [sm, ((Tr.isOpen_off (S := S) hU).preimage (f := fun x => b⁻¹ * x * b) (by fun_prop)).mem_nhds (x := 1) (by simp)] with x h k a
    exact if_congr (by simpa [mul_assoc] using (Tr.off S U).mul_mem_cancel_left (y := b⁻¹ * a) k) (h a) rfl

theorem exists_rel (fin : S'.Finite) (le : S ⊆ S') {y} (h : y ∈ invOn N S') : ∃ g, Tr.Rel S' y g ∧ Tr.Rel S y g := by
  obtain ⟨L, -, k⟩ := Tr.exists_lift (N := N) fin
  refine ⟨_, k ⟨y, h⟩, ?_⟩
  rw [Tr.Rel, ← Set.inter_eq_left.2 le, ← idem_mul, mul_smul, mul_smul]; exact congrArg _ (k ⟨y, h⟩)

theorem indicator_zlat_mem_testsOn (fin : S'.Finite) (le : S ⊆ S') (hU : IsLevelSubgroup p U) {x} (hx : x ∈ schwartzTensorOn (invOn N S') (coef S U π)) (j l) :
    {z | X.zetaLattice S U j z = l}.indicator x ∈ schwartzTensorOn (invOn N S') (coef S U π) := by
  obtain ⟨s, m⟩ := Tr.mem_testsOn_iff_isSch.1 hx
  have zero y (n : y ∉ invOn N S') a : x (a, y) = 0 := congrFun (notMem_support.1 fun m => n (s.sub m)) a
  by_cases e : {z | X.zetaLattice S U j z = l}.indicator x = 0
  · rw [e]; exact zero_mem _
  obtain ⟨⟨b, y₀⟩, n₀⟩ := ne_iff.1 e
  obtain ⟨rfl, n⟩ := Set.indicator_apply_ne_zero.1 n₀
  obtain ⟨g₀, -, r₀⟩ := exists_rel fin le (by_contra fun m => n (zero y₀ m b))
  obtain ⟨P, c, k⟩ : ∃ P : GA K N → Prop, IsLocallyConstant P ∧ ∀ y g, Tr.Rel S y g → ∀ a,
      {z | X.zetaLattice S U j z = X.zetaLattice S U j (b, y₀)}.indicator x (a, y) = if P g then if b⁻¹ * a ∈ Tr.off S U then x (a, y) else 0 else 0 := by
    have := QuotientGroup.discreteTopology hU.isOpen
    refine ⟨fun g => ((1 : GA K N) : GA K N ⧸ U) = part S ((X.emb j.g)⁻¹ * (g₀ * g⁻¹) * X.emb j.g),
      (IsLocallyConstant.of_discrete (((1 : GA K N) : GA K N ⧸ U) = ·)).comp_continuous (QuotientGroup.continuous_mk.comp ((continuous_part S).comp
        (((continuous_inv.const_mul g₀).const_mul (X.emb j.g)⁻¹).mul_const (X.emb j.g)))), fun y g r a => ?_⟩
    rw [Set.indicator_apply, ← @ite_and _ _ _ (Classical.propDecidable _)]; congr 1
    simp only [QuotientGroup.eq, inv_one, one_mul]; exact propext (eq_comm.trans (r₀.zetaLattice_eq_iff X r hU j b a))
  have van y (e : (fun a => x (a, y)) = 0) : (fun a => {z | X.zetaLattice S U j z = X.zetaLattice S U j (b, y₀)}.indicator x (a, y)) = 0 :=
    funext fun a => Set.indicator_apply_eq_zero.2 fun _ => congrFun e a
  generalize Set.indicator _ x = x' at k van ⊢
  refine Tr.mem_testsOn_iff_isSch.2 ⟨s.of_le ?_ van, fun y => ?_⟩
  · obtain ⟨L, cL, hL⟩ := Tr.exists_lift (N := N) (fin.subset le)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    have ev := s.smooth.eventually_eq y
    by_cases i : y ∈ invOn N S'; swap
    · exact ev.mono fun y' e => (van y' (e.trans (funext (zero y i)))).trans (van y (funext (zero y i))).symm
    lift y to invOn N S using fun v m => i v (le m)
    rw [← (Tr.isOpen_invOn (fin.subset le)).isOpenEmbedding_subtypeVal.map_nhds_eq, Filter.eventually_map] at ev ⊢
    filter_upwards [ev, (c.comp_continuous cL).eventually_eq y] with y' e (e' : P (L y') = P (L y))
    ext a; rw [k _ _ (hL y), k _ _ (hL y'), e', congrFun e a]
  by_cases i : y ∈ invOn N S'; swap
  · rw [van y (funext (zero y i))]; exact zero_mem _
  obtain ⟨g, -, r⟩ := exists_rel fin le i
  simp only [k y g r]; split_ifs; exacts [cut_coef hU (m y) b, Submodule.zero_mem _]

theorem exists_finite_lattices_of_test_function (fin : S'.Finite) (le : S ⊆ S') (hU : IsLevelSubgroup p U₁) {x} (hx : x ∈ schwartzTensorOn (invOn N S') (coef S U π)) (j) (g : GA K N) :
    ∃ F : Set (GA K N ⧸ U₁), F.Finite ∧ ∀ a y, x (a * g, y) ≠ 0 → ∃ b ∈ F, b.out • (U₁ : Set (GA K N)) = X.zetaLattice S U₁ j (a, y) := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨∅, by simp⟩
  | smul r x _ h => exact h.imp fun F h => ⟨h.1, fun a y n => h.2 a y (right_ne_zero_of_smul (a := r) n)⟩
  | add x x' _ _ h h' =>
    obtain ⟨F, c, h⟩ := h; obtain ⟨F', c', h'⟩ := h'
    refine ⟨_, c.union c', fun a y n => ?_⟩
    by_cases e : x (a * g, y) = 0
    exacts [(h' a y (by simpa [e] using n)).imp fun _ => .imp_left .inr, (h a y e).imp fun _ => .imp_left .inl]
  | mem x m =>
    obtain ⟨f, ⟨-, -, -, C, c, z⟩, V, t, rfl⟩ := m
    obtain ⟨L, cL, hL⟩ := Tr.exists_lift (N := N) (fin.subset le)
    have := QuotientGroup.discreteTopology hU.isOpen
    have sub : V ⊆ invOn N S := fun y m v k => t.sub m v (le k)
    have c' : IsCompact (Subtype.val ⁻¹' V : Set (invOn N S)) := IsInducing.subtypeVal.isCompact_preimage' t.compact (by simpa)
    refine ⟨_, ((c.prod c').image (f := fun z => (mix S ((L z.2)⁻¹ * X.emb j.g, z.1 * g⁻¹) : GA K N ⧸ U₁))
      (QuotientGroup.continuous_mk.comp ((continuous_mix S).comp ((cL.snd'.inv.mul_const (X.emb j.g)).prodMk (continuous_fst.mul_const g⁻¹))))).finite_of_discrete, fun a y n => ?_⟩
    obtain ⟨m, n⟩ := ite_ne_right_iff.1 n
    refine ⟨_, ⟨(part Sᶜ (a * g), ⟨y, sub m⟩), ⟨by_contra fun m => n (z _ m), m⟩, rfl⟩, ?_⟩
    rw [(hL ⟨y, sub m⟩).zetaLattice_eq_smul X, leftCoset_eq_iff, ← QuotientGroup.eq, QuotientGroup.out_eq']
    exact congrArg _ (by simp [mix_eq, part_part])

variable (w g) in
def opG : Module.End R (GA K N → W) := tot w ∘ₗ LinearMap.funLeft R W fun z => z.2 * g z.1

theorem convolution_apply₂ (a) : opG w g f a = ∑ i, w i • f (a * g i) := tot_apply w _ a

variable (g) in
def mvP (i : Q) (z : Pt N N K) : Pt N N K := (z.1 * g i, z.2)

theorem op_eq (x : Pt N N K → W) (a y) : op w (mvP g) x (a, y) = opG w g (fun a => x (a, y)) a := by simp [op, convolution_apply₂, mvP]

variable (S T U U₁ π o A w g) in
structure IsOp : Prop where
  lv : IsLevelSubgroup p U₁
  le : T ⊆ S
  off : ∀ i, part S (g i) = 1
  mem : ∀ f ∈ coef S U π, opG w g f ∈ coef S U₁ π
  supp₀ : ∀ A₀ ∈ o, X.IsSupp T A₀
  supp : X.IsSupp T A

namespace IsOp
variable {X} (h : IsOp X S T U U₁ π o A w g)
include h

theorem van {A} (hA : X.IsSupp T A) {s} (m : f ∈ vanish R W (X.alive A s)) : opG w g f ∈ vanish R W (X.alive A s) := fun a k => by
  have this i : f (a * g i) = 0 := m _ (mul_mem_support_of_part_eq_one X hA h.le k (h.off i))
  simp [convolution_apply₂, this]

theorem sub {s} (m : f ∈ (absoluteOrRelativeSystem X (coef S U π) o A).sub s) : opG w g f ∈ (absoluteOrRelativeSystem X (coef S U₁ π) o A).sub s :=
  (mem_absoluteOrRelativeSystem X).2 (((mem_absoluteOrRelativeSystem X).1 m).imp (h.mem f) fun k A m => h.van (h.supp₀ A m) (k A m))

theorem isMap : (absoluteOrRelativeSystem X (coef S U π) o A).IsMap (absoluteOrRelativeSystem X (coef S U₁ π) o A) id id (opG w g) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => by ext; simp [absoluteOrRelativeSystem, convolution_apply₂, mul_assoc],
    fun s _ _ m => s.map_id.symm ▸ h.sub m, fun s _ _ _ m => by rw [s.map_id]; exact h.van h.supp m⟩

variable [Algebra ℤ_[p] R] {χ : Kˣ →* R} {Ψ : OrdinaryCoefficientSystem N K R W} {U₂ : Subgroup (GA K N)} {Φ : Mat K N N → R} {la : (Af K)ˣ → R}

omit h in
theorem isOver (v : Ψ.Valid) (a : ∀ γ j, Ψ.act γ j = γ • j) : X.IsOver (X.zetaShape N S' T χ) (coef S U₁ π) Ψ (.id _) id (absoluteOrRelativeSystem X (coef S U₁ π) o A) :=
  ⟨Tr.isShape_z X _ _ _, v, valid_absoluteOrRelativeSystem X, a, rfl, rfl, fun γ => (X.valid_sys (A := A)).sub_act γ []⟩

theorem data (fin : S'.Finite) (le : S ⊆ S')
    (t : X.IsTr (X.zetaShape N S' T χ) (coef S U π) Ψ (.id _) id (X.zetaKernel S' U₂ Φ la) (X.zetaLattice S' U) (absoluteOrRelativeSystem X (coef S U π) o A)) :
    let C U := X.correspondenceSystemOf (X.zetaShape N S' T χ) (coef S U π) Ψ (.id _) id (absoluteOrRelativeSystem X (coef S U π) o A)
    Data (fib K N N) X.latAct X.good Ψ (C U) (C U₁) X.mv (X.zetaKernel S' U₂ Φ la) (X.zetaLattice S' U) (X.zetaLattice S U₁) w (mvP g) {z | z.2 ∈ invOn N S'} := by
  refine ⟨t.pull, (isOver t.base t.act).valid, rfl, rfl, fun _ _ _ _ => ?_, fun _ _ _ => by simp only [mvP, Side.mv, mul_assoc], fun f i z n => ?_,
    fun j z m => ?_, fun j f hf l i => ?_, fun r x m => ⟨?_, fun y k => ?_⟩, fun r x m Z y k a ha => ?_, fun r x m _ j l => ?_⟩
  · simp only [Side.correspondenceSystemOf, mvP, Side.mv, mul_assoc]
  · refine by_contra fun m => n (finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => m ?_)
    have := (Tr.Rel.mul e.symm (mvP g i z).1⁻¹).invOn
    rwa [Units.mul_inv_cancel_right] at this
  · obtain ⟨a, y⟩ := z
    obtain ⟨g, -, r⟩ := exists_rel (y := y) fin le m
    exact ⟨by rw [r.zetaLattice_eq_smul X]; exact X.coset_good h.lv.isOpen h.lv.le _, fun γ => by rw [show Ψ.act γ.2 j = γ.2 • j from t.act _ _]; exact r.zlat_mv_eq_latAct X γ j a⟩
  · have v : ∃ v : FibreVertex₂ K N, (fib K N N).ok [v] := by
      refine ⟨⟨1, Set.range fun k => (⊥, k), Monotone.isChain_range fun _ _ l => ⟨le_rfl, l⟩⟩, ?_⟩
      simp [fib, Shares]
    obtain ⟨v, ok⟩ := v
    obtain ⟨F, c, k⟩ := exists_finite_lattices_of_test_function X fin le h.lv (t.pull.sub [j] f hf [l] [(v, j)] (by simp) ok (by simp)).1 j (g i)
    exact (c.image fun b : GA K N ⧸ U₁ => b.out • (U₁ : Set (GA K N))).subset (Set.image_subset_iff.2 fun z m =>
      k z.1 z.2 (Set.indicator_apply_ne_zero.2 ⟨congrArg ([·]) m.2, m.1⟩))
  · obtain ⟨s, m⟩ := Tr.mem_testsOn_iff_isSch.1 m.1
    refine Tr.mem_testsOn_iff_isSch.2 ?_
    simp only [op_eq]; exact ⟨s.comp (opG w g) (map_zero _), fun y => h.mem _ (m y)⟩
  · simp only [op_eq]; exact h.sub (m.2 y k)
  · exact Set.indicator_apply_eq_zero.2 fun _ => (op_eq x a y).trans (h.van h.supp (m y k) a ha)
  · have c := indicator_zlat_mem_testsOn X fin le h.lv m.1 j l
    exact ⟨c, fun y k => (mem_absoluteOrRelativeSystem X).2 ⟨(Tr.mem_testsOn_iff_isSch.1 c).2 y, fun A hA a ha =>
      Set.indicator_apply_eq_zero.2 fun _ => ((mem_absoluteOrRelativeSystem X).1 (m.2 y k)).2 A hA a ha⟩⟩

end ArtinAllFields.Cx.Cv.IsOp
