import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.TorsorCap
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.CellCocycle
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx Lc _root_.ArtinAllFields.Cx.Blk _root_.ArtinAllFields.Cx.End EndMap AffineBundleTrace Topology Matrix
variable {p n q g : ℕ} [Fact p.Prime] [NeZero q] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q}

variable (k) in
def gauge (v : SubspaceFlagVertex K (n + 1)) : GA K (n + 1) → ZMod q := k v.g⁻¹
variable (k) in
def leviGauge (v : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (m : LeviBlockGroup n (Af K)) : ZMod q := k (levi (v.1.g, v.2.g))⁻¹ (levi m)

variable {G : Type} [Group G] {𝔅 : Set (GA K n × G × R)} {V : Rep.{0} R G} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types}

theorem isHom_symm {A : Type} [AddCommGroup A] [Module R A] [DifferentialGrading A] [DifferentialGrading W] (e : A ≃ₗ[R] W) (a : IsDifferentialGraded R A) (b : IsDifferentialGraded R W) (h : IsHom 0 e.toLinearMap) : IsHom 0 e.symm.toLinearMap := by
  have s (x) : e.toLinearMap (e.symm.toLinearMap x) = x := e.apply_symm_apply x
  have i : Function.Injective e.toLinearMap := e.injective
  refine ⟨fun n x m => ?_, fun x => i (by rw [← h.comm, s, s])⟩
  rw [add_zero, ← show a.part n (e.symm.toLinearMap x) = e.symm.toLinearMap x from i (by rw [h.deg.map_part a b, s, add_zero, b.part_self m])]
  exact a.part_mem _ _

theorem exists_toCell {π : Submodule R (GA K n → W)} (st : X.IsStep S π χ 𝓘) :
    letI Φ := X.ends S π χ 𝓘 {false}
    letI Θ := cellSys X S false π χ 𝓘
    ∃ U : Φ.Ch →ₗ[R] Θ.Ch, IsHom 0 U ∧
      (∀ x, X.toLevi S false π χ 𝓘 {false} x = Θ.cap _ (leviVertex₂ false ∘ endVertex false) (deg K * n) (fibInt fun s => X.cellTr n R S false (s.map Vx.g)) (U x)) ∧
      ∀ {q g} (c : List (ZMod q) → R) σ, Φ.IsCap Φ id id g (mulBy c σ) → Θ.IsCap Θ id id g (mulBy c fun v z => σ v (X.cell false z.2.1 z.1)) →
        ∀ x, U (Φ.cap Φ id g (mulBy c σ) x) = Θ.cap Θ id g (mulBy c fun v z => σ v (X.cell false z.2.1 z.1)) (U x) := by
  obtain ⟨v, i, bij⟩ := st.shapiro false
  have t := (X.isCellTrace (n := n) (R := R) (b := false) st.lev).cocycle
  have su := isSub (b := false) st
  have nil {s f} (m : f ∈ (X.parSys S false π χ 𝓘).sub s) : f ∈ (X.parSys S false π χ 𝓘).sub [] :=
    (parSub_cases m).elim (fun h => by rwa [parSub_eq h] at m) (· ▸ zero_mem _)
  have T : (X.parSys S false π χ 𝓘).IsMap (cellSys X S false π χ 𝓘) id id (toCell R X S false) :=
    ⟨fun _ _ => rfl, fun _ _ => .of_comb (by simp), fun γ _ _ f m => su.eqv γ f (nil m), fun _ _ f m => su.mem _ f (nil m), fun s ne f m z => by
      rw [List.map_id]
      obtain e | e := su.out s
      · exact (su.null s ne f (nil m)).1 (e.symm ▸ z)
      · rw [show f = 0 from e.le m, map_zero]; exact zero_mem _⟩
  obtain ⟨U, hom, of⟩ : ∃ U : (X.ends S π χ 𝓘 {false}).Ch →ₗ[R] (cellSys X S false π χ 𝓘).Ch, IsHom 0 U ∧
      ∀ {s f}, f ∈ (X.parSys S false π χ 𝓘).sub s → U (Sys.of _ s f) = Sys.of _ s (toCell R X S false f) := by
    let e := LinearEquiv.ofBijective _ bij
    refine ⟨Sys.map _ _ id (toCell R X S false) ∘ₗ e.symm.toLinearMap, (T.isHom v su.right).comp (isHom_symm e v.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ (i.isHom v X.valid_rel)), fun {s f} m => ?_⟩
    have a := i.map_of m
    have b := T.map_of m
    rw [List.map_id] at a b
    exact (congrArg _ (e.symm_apply_eq.2 a.symm)).trans b
  refine ⟨U, hom, bij.2.forall.2 fun x => ?_, fun {q g} c σ a b => bij.2.forall.2 fun x => ?_⟩
  · induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f m =>
      obtain e | e := su.out s
      · rw [← LinearMap.comp_apply, toLevi_comp st, (EndMap.isCocycle st t).cap_of v valid_levi m, i.map_of m, List.map_id, id, of m,
          (isBundle.isCocycle (site_cocycle t)).cap_of su.right valid_levi (su.mem s f (nil m)), endCap_eq st t _ _ (nil m), ← List.map_map, List.map_take (f := endVertex false), e]
      · simp [show f = 0 from e.le m]
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s f m =>
    by_cases ne : s = []
    · simp [ne]
    obtain sh | rfl := parSub_cases m
    swap; simp
    have m' := i.sub s ne f m
    rw [List.map_id, id] at m'
    rw [i.map_of m, List.map_id, id, of m, a.cap_of X.valid_rel X.valid_rel m', b.cap_of su.right su.right (su.mem s f (nil m)), List.map_id]
    by_cases z : s.length - g = 0
    · simp [z]
    rw [of ((mem_parSub fun v l => sh v (List.mem_of_mem_take l)).2 ⟨(a.sub s _ (List.drop_subset ..) (by simp; omega) f m').1,
      fun y l => smul_eq_zero_of_right _ (((mem_parSub sh).1 m).2 y l)⟩)]
    exact congrArg _ (funext fun z => smul_comm (X.cellWt R S false z.1) (c _) (f _))

variable (p S 𝔅) in
structure Absorbs (J : Subgroup (LeviBlockGroup n (Af K))) : Prop where
  fst : ∀ b ∈ 𝔅, pm S (b.1, 1) ∈ J
  snd : ∀ t, pm S (1, t) ∈ J
  off : ∀ u ∈ (cong p K n).prod (cong p K 1), pm Sᶜ u ∈ J

namespace Absorbs
variable {J : Subgroup (LeviBlockGroup n (Af K))} (ab : Absorbs p S 𝔅 J) (ch : IsChar p S fun _ : Fin 1 => χ)
include ab ch

theorem bounded {f} (m : f ∈ leviSpan X S (Sh.indSub 𝔅 V) χ) : ∃ C, IsCompact C ∧ ∀ m, f m ≠ 0 → ∃ j ∈ J, m * j ∈ C := by
  have l := (mem_leviSpan ch).1 m
  obtain ⟨D, cp, z⟩ := l.supp
  refine (cp.induction_on (p := fun D => ∃ C, IsCompact C ∧ ∀ m, f m ≠ 0 → pm Sᶜ m ∈ D → ∃ j ∈ J, m * j ∈ C) ⟨∅, isCompact_empty, nofun⟩
    (fun _ _ le ⟨C, c, h⟩ => ⟨C, c, fun m n k => h m n (le k)⟩) (fun _ _ ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.union c', fun m n k =>
      k.elim (fun k => (h m n k).imp fun _ => .imp_right .inl) fun k => (h' m n k).imp fun _ => .imp_right .inr⟩) fun x _ => ?_).imp
    fun C h => ⟨h.1, fun m n => h.2 m n (not_imp_comm.1 (z m) n)⟩
  obtain ⟨C, cp, h⟩ := (l.mem (pm Sᶜ x)).2.2
  have op : IsOpen ((cong p K n).prod (cong p K 1) : Set (LeviBlockGroup n (Af K))) := isOpen_cong.prod isOpen_cong
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((op.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)), _,
    cp.image (f := fun a => pm Sᶜ x * pm S (a, 1)) (by have := continuous_partPair (n := n) S; fun_prop), fun m ne u => ?_⟩
  have e : m = pm Sᶜ x * pm S (m.1, 1) * pm S (1, m.2) * pm Sᶜ (x⁻¹ * pm Sᶜ m) := by
    refine Prod.ext ?_ ?_ <;> exact ga_ext fun v => by by_cases h : v ∈ S <;> simp [pm, h]
  obtain ⟨b, i, c⟩ : ∃ b ∈ 𝔅, m.1 * b.1 ∈ C := by
    by_contra! c
    exact ne (by rw [e, l.inv _ u, l.eqv, (one_smul R _).symm.trans (h _ c), smul_zero])
  refine ⟨_, mul_mem (mul_mem (inv_mem (ab.off _ u)) (inv_mem (ab.snd m.2))) (ab.fst b i), _, c, ?_⟩
  rw [← mul_assoc m, ← mul_assoc m, mul_inv_eq_of_eq_mul e, mul_inv_cancel_right, mul_assoc, ← map_mul, Prod.mk_mul_mk m.1, one_mul]

theorem near {f} (m : f ∈ leviSpan X S (Sh.indSub 𝔅 V) χ) {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] [DiscreteTopology Z] (φ : A → LeviBlockGroup n (Af K) → Z) (c : Continuous fun z : _ × _ => φ z.1 z.2)
    (inv : ∀ j ∈ J, ∀ a m, φ a (m * j) = φ a m) (u : _ → R) (a) : ∀ᶠ x in 𝓝 a, ∀ m, u (φ x m) • f m = u (φ a m) • f m := by
  obtain ⟨C, cp, h⟩ := ab.bounded ch m
  filter_upwards [unif ((IsLocallyConstant.iff_continuous _).2 c) cp a] with x e m
  by_cases z : f m = 0
  · simp [z]
  obtain ⟨j, i, l⟩ := h m z
  rw [← inv j i, e _ l, inv j i]

set_option maxHeartbeats 600000 in
theorem mult {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z] {φ : LeviBlockGroup n (Af K) → Z} (c : Continuous φ) (inv : ∀ j ∈ J, ∀ m, φ (m * j) = φ m) : Mult (leviSpan X S (Sh.indSub 𝔅 V) χ) φ := fun u f m => by
  have l := (mem_leviSpan ch).1 m
  have sm : ∀ᶠ x in 𝓝 1, ∀ m, u (φ (x * m)) • f (x * m) = u (φ m) • f m := by
    filter_upwards [l.smooth, ab.near ch m (fun x m => φ (x * m)) (c.comp' (continuous_mul (M := LeviBlockGroup n (Af K)))) (fun j i a m => by rw [← mul_assoc, inv j i]) u 1] with x a b m
    rw [a, b, one_mul]
  refine (mem_leviSpan ch).2 ⟨fun m => ?_, fun m t => by rw [inv _ (ab.snd t), l.eqv, smul_comm], fun j i m => by rw [inv _ (ab.off j i), l.inv j i], sm,
    l.supp.imp fun _ h => ⟨h.1, fun m n => by rw [h.2 m n, smul_zero]⟩⟩
  have e (a b : GA K n) : pm S (a * b, 1) = pm S (a, 1) * pm S (b, 1) := by rw [← map_mul, Prod.mk_mul_mk, one_mul]
  have h := l.mem m
  simp only [Pi.one_apply, one_smul] at h ⊢
  have t : Continuous fun a : GA K n => m * pm S (a, 1) * m⁻¹ := (((continuous_partPair (n := n) S).comp' (.prodMk_left (1 : GA K 1))).const_mul m).mul_const m⁻¹
  refine ⟨fun b i a => ?_, ((t.tendsto' 1 1 (by rw [Prod.mk_one_one, map_one, mul_one, mul_inv_cancel])).eventually sm).mono fun x h a => ?_,
    h.2.2.imp fun _ h => ⟨h.1, fun a n => smul_eq_zero_of_right _ (h.2 a n)⟩⟩
  · have := h.1 b i a
    beta_reduce at this ⊢
    rw [map_smul, smul_comm, this, e, ← mul_assoc, inv _ (ab.fst b i)]
  · simpa only [e, mul_assoc, inv_mul_cancel_left] using h (m * pm S (a, 1))

theorem mult_tests_leviSpan {Q : Type} [TopologicalSpace Q] [T2Space Q] {φ : LeviBlockGroup n (Af K) × Q → ZMod q} (c : Continuous φ) (inv : ∀ j ∈ J, ∀ w m, φ (m * j, w) = φ (m, w)) :
    Mult (schwartzTensor Q (leviSpan X S (Sh.indSub 𝔅 V) χ)) φ := fun u f m => by
  obtain ⟨s, m⟩ := mem_schwartzTensor.1 m
  refine mem_schwartzTensor.2 ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_, s.2.mono fun w n z => n (funext fun y => smul_eq_zero_of_right _ (congrFun z y)), Set.subset_univ _⟩,
    fun w => ab.mult ch (c.comp (.prodMk_left w)) (inv · · w) u _ (m w)⟩
  filter_upwards [s.1.eventually_eq w, ab.near ch (m w) (fun w m => φ (m, w)) (c.comp continuous_swap) inv u w] with x a b
  exact funext fun y => (congrArg _ (congrFun a y)).trans (b y)
end Absorbs

variable {M : ℕ} {B : Sh.Blk (n + 1) M K} {ζ : K} (co : Sh.Meta.IsCocycle X S B ζ k) (ab : Absorbs p S 𝔅 (stab k)) (ch : IsChar p S fun _ : Fin 1 => χ) {c : List (ZMod q) → R}
include co

theorem leviGauge_act (γ : LeviBlockGroup n K) (v m) : leviGauge k (Prod.map (γ.1 • ·) (γ.2 • ·) v) m = leviGauge k v ((em X γ)⁻¹ * m) + k (levi γ⁻¹) (levi m) := by
  show k (levi (γ * (v.1.g, v.2.g)))⁻¹ _ = _
  rw [map_mul, _root_.mul_inv_rev, co.mul, ← map_inv _ γ, ← map_inv _ γ, emb_levi, ← map_mul]; rfl

include ab ch

theorem isGauge_levi : IsGauge (X.leviSys S (Sh.indSub 𝔅 V) χ 𝓘) (X.leviSys S (Sh.indSub 𝔅 V) χ 𝓘).act (leviGauge k) where
  eqv γ m := ⟨1, _, _, fun _ => (one_smul ..).symm, fun v => leviGauge_act co γ v m⟩
  null _ _ _ _ m a l := smul_eq_zero_of_right _ (m a l)
  sub s i u f m := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
    exact Submodule.mem_sup.2 ⟨_, ab.mult ch (φ := leviGauge k i) ((co.smooth _).continuous.comp continuous_levi) (fun j l m => by simp only [leviGauge, map_mul, l _]) u a ha,
      fun y => u (leviGauge k i y) • b y, fun a l => smul_eq_zero_of_right _ (hb a l), funext fun _ => (smul_add ..).symm⟩

variable (hB : ∀ v, ¬ B.Has v n) (st : X.IsStep S (Sh.indSub 𝔅 V) χ 𝓘) (cl : IsClass g c) (pos : g ≠ 0)
include hB cl pos

set_option maxHeartbeats 600000 in
theorem trace_cap {tr} (t : (X.cellSite n R S false).IsCocycle (deg K * n) tr) :
    letI Ψ := X.leviSys S (Sh.indSub 𝔅 V) χ 𝓘
    letI Φ := cellSys X S false (Sh.indSub 𝔅 V) χ 𝓘
    letI T := Φ.cap Ψ (leviVertex₂ false ∘ endVertex false) (deg K * n) (fibInt fun s => tr (s.map Vx.g))
    Φ.IsCap Φ id id g (mulBy c fun v z => gauge k v (X.cell false z.2.1 z.1)) ∧
    Htpy R (-(g + deg K * n : ℕ)) (T ∘ Φ.cap Φ id g (mulBy c fun v z => gauge k v (X.cell false z.2.1 z.1))) (Ψ.cap Ψ id g (mulBy c (leviGauge k)) ∘ T) := by
  obtain ⟨h, hc, hj, hi, e⟩ := exists_split co ch.lev hB
  have bu := isBundle (X := X) (S := S) (b := false) (π := Sh.indSub 𝔅 V) (χ := χ) (𝓘 := 𝓘)
  have v := bu.valid (wt := parWt n R X S false)
  have T := bu.isCocycle (site_cocycle t)
  have kc (γ) := (co.smooth γ).continuous
  have sw : Continuous fun z : LeviBlockGroup n (Af K) × supportedOnPlaces (Fin n) (X.cellPlaces S false) => (z.2.1, z.1) := by fun_prop
  obtain ⟨a, b⟩ := IsGauge.htpy (Φ := cellSys X S false (Sh.indSub 𝔅 V) χ 𝓘)
    (σ := fun i z => bif i.2 then leviGauge k ((leviVertex₂ false ∘ endVertex false) i.1) z.1 + -h z.2.1 z.1 else gauge k i.1 (X.cell false z.2.1 z.1)) (by
    refine ⟨fun γ z => ⟨_, _, k γ⁻¹.1 (X.cell false z.2.1 z.1), fun f => cellSys_ρ γ f z, ?_⟩, ?_, fun _ _ _ _ m w a l => smul_eq_zero_of_right _ (m w a l)⟩
    · have af : (aff _ false γ⁻¹ z.2).1 = idem X.Pᶜ • (split false (rat γ⁻¹.1 * rad false z.2.1)).1 := rfl
      rintro ⟨v, _ | _⟩ <;> dsimp only [cond] <;> rw [af, ← map_inv, ← map_inv]
      · rw [gauge, gauge, cell_idem co ch.lev hB, ← emb_cell, ← co.mul]; exact congrArg (k · _) (_root_.mul_inv_rev γ.1 v.g)
      have := (congrArg (leviGauge k · z.1) (bu.eqv γ v)).trans (leviGauge_act co _ _ _)
      simp only [← map_inv] at this
      rw [hi]; erw [this]; linear_combination -e γ⁻¹ z.2.1 z.1
    have c₀ (γ) := (kc γ).comp' ((continuous_cell (n := n) (X := X)).comp' sw)
    have c₁ (γ) := ((kc γ).comp' (continuous_levi.comp' sw.snd)).fun_add (hc.comp' sw).fun_neg
    dsimp only at c₀ c₁
    rintro s ⟨v, _ | _⟩ <;> dsimp only [cond, gauge, leviGauge]
    · exact ab.mult_tests_leviSpan ch (c₀ _) fun j l w m => by simp only [cond, gauge, Side.cell, map_mul, ← mul_assoc, l _]
    · exact ab.mult_tests_leviSpan ch (c₁ _) fun j l w m => by simp only [cond, leviGauge, map_mul, l _, hj j l]) cl v
  have := Swap.cap_comm T ((isGauge_levi co ab ch).isCocycle cl) (a true).1 T.1 v valid_levi v valid_levi ((X.even_deg.mul_right _).mul_left _) (by omega) rfl rfl
    fun s t' _ r _ l _ f m => funext fun y => by
      refine .trans ?_ (congrFun ((T.lin r ‹_›).smul _ f m) y)
      rw [List.map_id]
      refine congrArg (integ _) (funext fun w => congrArg (· • f (y, w)) (.trans ?_ (cl.inv _ (-h w.1 y) (by simpa))))
      simp only [List.map_map]; rfl
  exact ⟨(a false).1, .trans ((b.left (T.isHom v valid_levi)).cast (by push_cast; ring)) this.symm⟩

include st in
theorem toLevi_cap :
    letI Ψ := X.leviSys S (Sh.indSub 𝔅 V) χ 𝓘
    letI Φ := X.ends S (Sh.indSub 𝔅 V) χ 𝓘 {false}
    letI T := X.toLevi S false (Sh.indSub 𝔅 V) χ 𝓘 {false}
    Φ.IsCap Φ id id g (mulBy c (gauge k)) → Htpy R (-(g + deg K * n : ℕ)) (T ∘ Φ.cap Φ id g (mulBy c (gauge k))) (Ψ.cap Ψ id g (mulBy c (leviGauge k)) ∘ T) := by
  have t := (X.isCellTrace (n := n) (R := R) (b := false) ch.lev).cocycle
  obtain ⟨a, b⟩ := trace_cap (V := V) (𝓘 := 𝓘) co ab ch hB cl pos t
  obtain ⟨U, hom, e, o⟩ := exists_toCell st
  intro i
  exact ((b.right hom).cast (zero_add _)).congr fun x => by simp only [Function.comp_apply, e, o c (gauge k) i a]

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
