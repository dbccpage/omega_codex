import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.Core
open CategoryTheory MonoidalCategory Sh Sh.Par _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function Filter Topology
open _root_.ArtinAllFields.EF.Op.BoundedChains (Cell IsWildOfLevelInFrame stab)
variable {p N M n : ℕ} [Fact p.Prime] {K R W₀ : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W₀] [Module R W₀] {P : Subgroup (GA K N)}
  {V W : Rep.{0} R (GA K N)} {e : V →ₗ[R] W₀} {S : Set (Pl K)}

variable (p n P V e) in
structure CutMod : Prop where
  inj : ∀ v, (∀ g, e (V.ρ g⁻¹ v) = 0) → v = 0
  cut : ∀ φ : GA K N → ℤ, Cell P φ → ∀ v, ∃ v', ∀ g, e (V.ρ g⁻¹ v') = φ g • e (V.ρ g⁻¹ v)
  supp : ∀ v, EF.Op.BoundedChains.Cpt P fun g => e (V.ρ g⁻¹ v)
  lev : ∀ b ∈ P, ∀ h ∈ P, IsWildOfLevelInFrame p n b h → ∀ v, e (V.ρ h⁻¹ v) = e v

theorem fin_image {Y : Type} {f : GA K N → Y} (h : ∀ᶠ g in 𝓝 1, ∀ a, f (g * a) = f a) {C} (c : IsCompact C) : (f '' C).Finite := by
  have l : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (((continuous_mul_const x⁻¹).tendsto' x 1 (by simp)).eventually h).mono fun y h => by simpa using h x
  have := isCompact_iff_compactSpace.1 c
  rw [Set.image_eq_range]; exact (l.comp_continuous continuous_subtype_val).range_finite

theorem cell_near {φ : GA K N → ℤ} (h : Cell P φ) {C} (c : IsCompact C) : ∀ᶠ u in 𝓝 1, ∀ a, (∃ x ∈ C, ∃ b ∈ P, a = x * b) → φ (u * a) = φ a := by
  refine (c.eventually_forall_of_forall_eventually (P := fun u x => φ (u * x) = φ x) (x₀ := 1) fun x _ => ?_).mono ?_
  · filter_upwards [(h.1.comp_continuous continuous_mul).eventually_eq (1, x), (h.1.comp_continuous continuous_snd).eventually_eq ((1 : GA K N), x)] with z a b
    exact a.trans ((congrArg φ (one_mul x)).trans b.symm)
  · rintro u k _ ⟨x, m, b, hb, rfl⟩
    rw [← mul_assoc, h.2 b hb, h.2 b hb, k x m]

theorem zsmul_congr {a b : ℤ} {w : W₀} (h : w ≠ 0 → a = b) : a • w = b • w := by
  by_cases z : w = 0
  · simp [z]
  · rw [h z]

theorem CutMod.tensor (h : CutMod p n P V e) (m : IsMod (wild p K)ᶜ W) : CutMod p n P (V ⊗ W) (e.rTensor W) := by
  let f (g : GA K N) : V ⊗[R] W →ₗ[R] W₀ ⊗[R] W := e.rTensor W ∘ₗ TensorProduct.map (V.ρ g⁻¹) (W.ρ g⁻¹)
  have ft (g v w) : f g (v ⊗ₜ w) = e (V.ρ g⁻¹ v) ⊗ₜ W.ρ g⁻¹ w := rfl
  refine ⟨fun (z : V ⊗[R] W) (k : ∀ g, f g z = 0) => ?_, fun φ c (z : V ⊗[R] W) => show ∃ v, ∀ g, f g v = φ g • f g z from ?_,
    fun z : V ⊗[R] W => show EF.Op.BoundedChains.Cpt P (f · z) from ?_, fun b a u c k => LinearMap.congr_fun (TensorProduct.ext' fun v w => ?_ : f u = e.rTensor W)⟩
  · have := m.free
    let b := Module.Free.chooseBasis R W
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b z
    suffices c = 0 by subst this; rfl
    refine Finsupp.ext fun i => by_contra fun ne => ne (h.inj _ fun g => ?_)
    have := congrArg (fun x => TensorProduct.rid R W₀ ((b.coord i ∘ₗ W.ρ g).lTensor W₀ x)) (k g)
    simpa [Finsupp.sum, ft, Finsupp.single_apply, show c i ≠ 0 from ne] using this
  · induction z with
    | zero => exact ⟨0, by simp⟩
    | add x y a b => exact a.elim fun a h => b.elim fun b k => ⟨a + b, by simp [h, k]⟩
    | tmul v w => exact (h.cut φ c v).elim fun v h => ⟨v ⊗ₜ w, fun g => by rw [ft, ft, h]; rfl⟩
  · induction z with
    | zero => exact ⟨∅, by simp⟩
    | tmul v w => exact (h.supp v).imp fun _ => And.imp_right fun h a n => h a fun z : e _ = 0 => n (by simp only [ft, z, TensorProduct.zero_tmul])
    | add x y a b =>
      obtain ⟨⟨_, c, a⟩, _, d, b⟩ := a, b
      refine ⟨_, c.union d, fun g n => ?_⟩
      by_cases z : f g x = 0
      exacts [(b g (by simpa [z] using n)).imp fun _ => And.imp_left .inr, (a g z).imp fun _ => And.imp_left .inl]
  · rw [ft, h.lev b a u c k, ← m.at_, map_inv, ← k.1, part_part]; simp

theorem CutMod.isCut (h : CutMod p n P V e) (le : wild p K ⊆ S) (tame : ∀ g, part (wild p K) g = 1 → g ∈ P)
    (ker : ∀ g, part (wild p K) g = 1 → ∀ v, e v = 0 → e (V.ρ g v) = 0) :
    EF.Op.BoundedChains.IsCut p P n (coef S (cong p K N) (indSub (idRel N R S) V)) e := by
  have eqv {f} (m : f ∈ coef S (cong p K N) (indSub (idRel N R S) V)) (a b) : f (a * part S b) = V.ρ (part S b)⁻¹ (f a) := by
    have : V.ρ (part S b) (f (a * part S b)) = f a := by simpa using (m.1 a).1 (b, part S b, 1) ⟨rfl, rfl⟩ 1
    simp [← this]
  have off (g a : GA K N) : g⁻¹ * part Sᶜ a * g ∈ P := tame _ (by simp [part_part, (disjoint_compl_right.mono_left le).inter_eq])
  have sp (a : GA K N) : part S a * part Sᶜ a = a := ga_ext fun v => by by_cases m : v ∈ S <;> simp [m]
  have supp {f} (m : f ∈ coef S (cong p K N) (indSub (idRel N R S) V)) : ∃ C, IsCompact C ∧ ∀ a g, e (V.ρ g⁻¹ (f a)) ≠ 0 → ∃ x ∈ C, ∃ b ∈ P, a * g = x * b := by
    obtain ⟨C, c, z⟩ := m.2.2.2
    choose D d k using h.supp
    refine ⟨_, (fin_image m.2.2.1 c).isCompact_biUnion fun v _ => d v, fun a g n => ?_⟩
    rw [show a = part Sᶜ a * part S a from ga_ext fun v => by by_cases m : v ∈ S <;> simp [m], eqv m, ← Module.End.mul_apply, ← map_mul, ← mul_inv_rev] at n
    obtain ⟨x, mx, b, mb, q⟩ := k _ _ n
    refine ⟨x, Set.mem_biUnion ⟨part Sᶜ a, by_contra fun k => n (by rw [z (part Sᶜ a) (by rwa [part_part, Set.inter_self]), map_zero, map_zero]), rfl⟩ mx, _, mul_mem mb (off g a), ?_⟩
    rw [← mul_assoc x, ← q]; simp only [← mul_assoc, mul_inv_cancel_right, sp]
  have ex {v w} (k : ∀ g, e (V.ρ g⁻¹ v) = e (V.ρ g⁻¹ w)) : v = w := sub_eq_zero.1 (h.inj _ (by simp only [map_sub, k, sub_self, implies_true]))
  refine ⟨fun g _ m => BorelIwasawa.coef_left m g, fun _ m => m.2.2.1, fun f m z => funext fun a => h.inj _ fun g => ?_, fun φ c f m => ?_,
    fun f m => (supp m).imp fun _ => And.imp_right fun h a => by simpa using h a 1, fun b mb u mu k f m a => ?_⟩
  · rw [← sp g, mul_inv_rev, map_mul, Module.End.mul_apply, ← eqv m]
    exact ker _ (by simp [part_part, (disjoint_compl_right.mono_left le).inter_eq]) _ (z _)
  · choose F k using fun a => h.cut (fun g => φ (a * g)) ⟨c.1.comp_continuous (continuous_const_mul a), fun b m g => by simp only [← mul_assoc, c.2 b m]⟩ (f a)
    obtain ⟨C, cp, z⟩ := supp m
    have sm : ∀ᶠ x in 𝓝 1, ∀ a, F (x * a) = F a := by
      filter_upwards [m.2.2.1, cell_near c cp] with x s t a
      exact ex fun g => by rw [k, k, s, mul_assoc]; exact zsmul_congr fun n => t _ (z a g n)
    refine ⟨F, ⟨fun x => ⟨?_, ?_, {1}, isCompact_singleton, fun g n => (n (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ (by simp)).elim⟩, fun u mu a => ex fun g => ?_, sm,
      m.2.2.2.imp fun _ => And.imp_right fun z a n => ex fun g => by simp only [k, z a n, map_zero, smul_zero]⟩, fun a => by simpa using k a 1⟩
    · rintro ⟨b, b', r⟩ ⟨rfl : part S b = b', rfl : r = 1⟩ a
      have this (a) : F (a * part S b) = V.ρ (part S b)⁻¹ (F a) := ex fun g => by
        rw [k, eqv m]; simp only [← Module.End.mul_apply, ← map_mul, ← mul_inv_rev, k, mul_assoc]
      simp [← mul_assoc, this]
    · have t : Tendsto (fun u => x * part S u * x⁻¹) (𝓝 1) (𝓝 1) := ((continuous_const.mul (continuous_part S)).mul continuous_const).tendsto' _ _ (by simp)
      exact (t.eventually sm).mono fun u h g => by simpa [mul_assoc] using h (x * part S g)
    · rw [k, k, m.2.1 u mu, ← c.2 _ (off g u) (a * g)]; simp only [← mul_assoc, mul_inv_cancel_right]
  · have : part S u = u := by rw [← k.1, part_part, Set.inter_eq_right.2 le]
    rw [← this, eqv m, this, h.lev b mb u mu k]

variable {X : Side p K} {B : Sh.Blk N M K} {b b' : GA K N} {m m' : GA K M} {t t' : Fin N → (Af K)ˣ}

theorem tri_stab (h : B.IsTri X (part (wild p K) b) m t) : b ∈ stab p B ↔ m ∈ cong 1 K M :=
  ⟨fun ⟨_, g, k, e⟩ => (ga_ext fun v => Units.ext ((e v).trans (isTri_iff.1 h v).2.1.symm) : g = m) ▸ k, fun k => ⟨tri_mem h, m, k, fun v => (isTri_iff.1 h v).2.1⟩⟩

theorem tri_div (fin : B.V.Finite) (h : B.IsTri X (part (wild p K) b) m t) (h' : B.IsTri X (part (wild p K) b') m' t') (k : m⁻¹ * m' ∈ cong 1 K M) :
    ∃ u ∈ stab p B, b' = b * u := by
  obtain ⟨g, u, e⟩ := exists_tri X fin (mul_mem (inv_mem (tri_mem h)) (tri_mem h'))
  have := tri_mul h e
  rw [mul_inv_cancel_left] at this
  rw [← map_inv, ← map_mul] at e
  rw [← (tri_unique this h').1, inv_mul_cancel_left] at k
  exact ⟨_, (tri_stab e).2 k, by simp⟩

def ev1 {G H : Type} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G] (𝔅 : Set (G × H × R)) (V : Rep.{0} R H) : (ind 𝔅).obj V →ₗ[R] V :=
  .proj 1 ∘ₗ (indSub 𝔅 V).subtype

set_option maxHeartbeats 700000 in
theorem cutMod_par [Algebra ℤ_[p] R] (fin : B.V.Finite) (le : B.V ⊆ wild p K) {J} (lJ : J ≤ cong 1 K M) (σ : Rep.{0} R J) {δ}
    (lev : ∀ b ∈ stab p B, ∀ h ∈ stab p B, IsWildOfLevelInFrame p n b h → ∃ j : J, σ.ρ j = 1 ∧ (h, j.1, (1 : R)) ∈ parRel X (wild p K) δ B) :
    CutMod p n (stab p B) ((par X (wild p K) δ B).obj ((compactInductionFunctor R B.V J).obj σ)) (ev1 _ σ ∘ₗ ev1 _ _) := by
  obtain ⟨ι, ci, hι⟩ := exists_levi X fin
  replace hι (g) := tri_on (hι g).2 le
  have fn (g f) : (ev1 _ σ ∘ₗ ev1 _ _) (((par X (wild p K) δ B).obj ((compactInductionFunctor R B.V J).obj σ)).ρ g⁻¹ f) = (f.1 g).1 1 := congrArg (fun g => (f.1 g).1 1) (mul_one g)
  have supp (f : (par X (wild p K) δ B).obj ((compactInductionFunctor R B.V J).obj σ)) : ∃ C, IsCompact C ∧ ∀ g h, (f.1 g).1 h ≠ 0 → ∃ x ∈ C, ∃ b ∈ stab p B, g * ι h = x * b := by
    obtain ⟨f, eqv, sm, C, c, z⟩ := f
    choose D d k using fun v : (compactInductionFunctor R B.V J).obj σ => v.2.2.2
    refine ⟨_, c.mul (((fin_image sm c).isCompact_biUnion fun v _ => d v).image ci), fun g h (n : (f g).1 h ≠ 0) => ?_⟩
    obtain ⟨⟨b, m, r⟩, mb, mc⟩ : ∃ b ∈ parRel X (wild p K) δ B, g * b.1 ∈ C := by by_contra! k; exact n (by rw [z g k]; rfl)
    rw [← eqv _ mb g] at n
    have := mt (k (f (g * b)) (m⁻¹ * h)) (right_ne_zero_of_smul (a := r) n)
    push Not at this
    obtain ⟨j, mj, md⟩ := this
    obtain ⟨t, tri, -⟩ := mb
    obtain ⟨u, mu, e⟩ := tri_div (b := b * ι (m⁻¹ * h * j.1)) fin ((map_mul (part (wild p K)) b _).symm ▸ tri_mul tri (hι _)) (hι h) (by
      have : part B.V m = m := tri.at_
      simpa [this, mj.1, mul_assoc] using lJ j.2.1.2)
    exact ⟨_, Set.mul_mem_mul mc ⟨_, Set.mem_biUnion ⟨_, mc, rfl⟩ md, rfl⟩, u, mu, by rw [e]; simp only [mul_assoc]⟩
  constructor <;> simp only [fn]
  · refine fun f z => Subtype.ext (funext fun g => Subtype.ext (funext fun h => ?_))
    obtain ⟨r, m⟩ : ∃ r : R, (ι h, part B.V h, r) ∈ parRel X (wild p K) δ B := by simp only [parRel, Set.mem_setOf]; exact ⟨_, _, hι h, rfl⟩
    rw [← f.2.1 _ m g]
    refine smul_eq_zero_of_right r (?_ : (f.1 (g * ι h)).1 ((part B.V h)⁻¹ * h) = 0)
    simpa [z] using (f.1 (g * ι h)).2.1 ((part B.V h)⁻¹ * h, 1, 1) ⟨by simp [part_part], rfl⟩ 1
  · intro φ c f
    obtain ⟨C, cp, z⟩ := supp f
    have sm := cell_near c cp
    have this (g) : ∃ F : (compactInductionFunctor R B.V J).obj σ, ∀ h, F.1 h = φ (g * ι h) • (f.1 g).1 h := by
      refine ⟨⟨_, fun b m h => ?_, ?_, (f.1 g).2.2.2.imp fun _ => And.imp_right fun z h n => smul_eq_zero_of_right (φ (g * ι h)) (z h n)⟩, fun _ => rfl⟩
      · rw [map_zsmul, smul_comm, (f.1 g).2.1 b m, map_mul, ← mul_assoc, c.2 _ ((tri_stab (hι _)).2 (m.1 ▸ lJ b.2.1.2))]
      · have t : Tendsto (fun u => g * ι u * g⁻¹) (𝓝 1) (𝓝 1) := ((continuous_const.mul ci).mul continuous_const).tendsto' _ _ (by simp)
        filter_upwards [t.eventually sm, (f.1 g).2.2.1] with u s t h
        rw [t]; exact zsmul_congr fun n => by simpa [mul_assoc] using s _ (z g h n)
    choose F k using this
    refine ⟨⟨F, fun b m g => Subtype.ext (funext fun h => ?_), ?_, f.2.2.2.imp fun _ => And.imp_right fun z g n => Subtype.ext (funext fun h => ?_)⟩, fun g => by simpa using k g 1⟩
    · rw [k, ← f.2.1 b m g]
      obtain ⟨t, tri, -⟩ := m
      obtain ⟨u, mu, e⟩ := tri_div (b := b.1 * ι (b.2.1⁻¹ * h)) fin ((map_mul (part (wild p K)) b.1 _).symm ▸ tri_mul tri (hι _)) (hι h) (by simp [tri.at_])
      rw [e, ← mul_assoc, c.2 u mu, ← mul_assoc]
      exact (congrArg (b.2.2 • ·) (k _ _)).trans (smul_comm _ _ _)
    · filter_upwards [sm, f.2.2.1] with u s t g
      exact Subtype.ext (funext fun h => by rw [k, k, t, mul_assoc]; exact zsmul_congr fun n => s _ (z g h n))
    · rw [k, z g n]; exact smul_zero _
  · exact fun f => (supp f).imp fun _ => And.imp_right fun h a => by simpa using h a 1
  · intro b mb h mh k f
    obtain ⟨j, tr, m⟩ := lev b mb h mh k
    change _ = (f.1 1).1 1
    rw [← f.2.1 _ m 1, one_smul, one_mul]
    simpa [tr] using (f.1 h).2.1 (j.1, j, 1) ⟨m.choose_spec.1.at_, rfl⟩ j.1⁻¹

theorem swap_eq {W' : Rep.{0} R (GA K N)} (f : W →ₗ[R] W') (v : V ⊗[R] W) : e.rTensor W' (f.lTensor V v) = f.lTensor W₀ (e.rTensor W v) :=
  LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ e f).trans (LinearMap.lTensor_comp_rTensor _ _ _).symm) v

theorem tame_ker {g} (one : V.ρ g = 1) {v} (z : e.rTensor W v = 0) : e.rTensor W (TensorProduct.map (V.ρ g) (W.ρ g) v) = 0 := by
  rw [one]; exact (swap_eq _ v).trans (by rw [z, map_zero])

theorem bdd_mono {c c' : ℕ} (dv : c ∣ c') {Ψ : OrdinaryCoefficientSystem N K R W₀} : EF.Op.BoundedChains.Bdd X c Ψ ≤ EF.Op.BoundedChains.Bdd X c' Ψ :=
  Submodule.span_mono fun _ ⟨s, f, m, e, h⟩ => ⟨s, f, m, e, fun u k => h u (cong_anti dv k)⟩

theorem ret_whisker (le : B.V ⊆ wild p K) {W'} (a : EF.Op.BoundedChains.IsCut p (stab p B) n (coef S (cong p K N) (indSub (idRel N R S) (V ⊗ W))) (e.rTensor W))
    (b : EF.Op.BoundedChains.IsCut p (stab p B) n (coef S (cong p K N) (indSub (idRel N R S) (V ⊗ W'))) (e.rTensor W')) (φ : W ⟶ W') : ∀ m x,
    EF.Op.BoundedChains.ret X (stab p B) _ (e.rTensor W') ∅ m (cm X S (V ◁ φ) x) = cm X S (V ◁ φ) (EF.Op.BoundedChains.ret X (stab p B) _ (e.rTensor W) ∅ m x) :=
  have k := isMap_sysOf X S (idRel N R S) (V ◁ φ) (le_refl ∅)
  EF.Op.BoundedChains.ret_nat X le a b (.inl rfl) (.inl rfl) _ (φ.hom.toLinearMap.lTensor W₀).toAddMonoidHom (k.sub [⟨1, ∅, by simp⟩] (by simp))
    (fun f _ a => swap_eq φ.hom.toLinearMap (f a)) (cm X S (V ◁ φ)).toAddMonoidHom fun s f m => (k.map_of m).trans (by rw [List.map_id])

theorem eps_pow [Algebra ℤ_[p] R] {h : ℕ} (nil : (p : R) ^ h = 0) (x) : eps p S R x ^ (p ^ h).totient = 1 := by
  have (u : ℤ_[p]ˣ) : algebraMap ℤ_[p] R u ^ (p ^ h).totient = 1 := by
    have := congrArg Units.val (ZMod.pow_totient (u.map (PadicInt.toZModPow h).toMonoidHom))
    obtain ⟨c, e⟩ : (p : ℤ_[p]) ^ h ∣ u.val ^ (p ^ h).totient - 1 := by
      rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
    simpa [nil, sub_eq_zero] using congrArg (algebraMap _ R) e
  exact Units.ext (this _)

variable (X) in
theorem exists_hasRet (fin : (wild p K).Finite) (le : B.V ⊆ wild p K) {J} (lJ : J ≤ cong 1 K M) {U : Set (GA K M)} (o : ∀ᶠ g in 𝓝 1, part B.V g ∈ J ∧ g ∈ U) (h : ℕ) :
    ∃ c ≠ 0, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (σ : Rep.{0} R J) (δ : Fin N → (Af K)ˣ →* Rˣ) (S c'), (p : R) ^ h = 0 →
      (∀ i a, δ i (part (wild p K) a) ^ p ^ h = 1) → (∀ j : J, j.1 ∈ U → σ.ρ j = 1) → wild p K ⊆ S → c ∣ c' →
      HasRet X S c' ((par X (wild p K) δ B).obj ((compactInductionFunctor R B.V J).obj σ)) := by
  obtain ⟨π, τ, cπ, cτ, tri⟩ := exists_proj X (fin.subset le)
  have pw := FixedFieldPlaces.pows_nhds fin (p ^ h * (p ^ h).totient)
  have cc : Continuous (X.cls (N := M)) := Matrix.GeneralLinearGroup.continuous_det.comp (continuous_nat X)
  have := ((cπ.tendsto' 1 1 π.map_one).eventually ((EF.Op.BoundedChains.ev_conj (isCompact_cong (p := 1)) o).and ((cc.tendsto' 1 1 (map_one _)).eventually pw))).and
    (eventually_all.2 fun i => (((continuous_apply i).comp cτ).tendsto' 1 1 (by simp)).eventually pw)
  rw [nhds_subtype] at this
  obtain ⟨n, ne, near⟩ := (hasBasis_cong.comap Subtype.val).eventually_iff.1 this
  obtain ⟨c, ne, ret⟩ := EF.Op.BoundedChains.exists_ret X le ne
  refine ⟨c, ne, fun R _ _ σ δ S c' nil ord tr wd dv => ?_⟩
  have cm' := cutMod_par (X := X) (n := n) (δ := δ) (fin.subset le) le lJ σ fun b mb u mu k => by
    let b' : blockParabolicSubgroup₃ B := ⟨_, mb.1⟩
    let u' : blockParabolicSubgroup₃ B := ⟨_, mu.1⟩
    obtain ⟨⟨a, y, e⟩, t⟩ := @near (b'⁻¹ * u' * b') (by have := part_mem_cong (wild p K) k.2; rwa [map_mul, map_mul, map_inv] at this)
    replace a := a _ (inv_mem ((tri_stab (b := b) (tri b')).1 mb))
    rw [show (π b')⁻¹⁻¹ * π (b'⁻¹ * u' * b') * (π b')⁻¹ = π u' by simp [mul_assoc]] at a
    simp only [comp_apply, map_mul, map_inv, inv_mul_cancel_comm] at e t
    have ε (T y) : eps p T R (y ^ (p ^ h * (p ^ h).totient) : (Af K)ˣ) = 1 := by rw [pow_mul, map_pow, eps_pow nil]
    refine ⟨⟨π u', (tri u').at_ ▸ a.1⟩, tr _ a.2, _, tri u', ?_⟩
    rw [finprod_mem_of_eqOn_one fun v m => ?_, Side.wt, MonoidHom.finsetProd_apply, Finset.prod_eq_one fun i _ => ?_]
    · simp
    · obtain ⟨y, e⟩ := t i
      replace e := congrArg (part (wild p K)) e
      rw [part_part, Set.inter_self, map_pow] at e
      simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, ← e, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, ε]
      simp [pow_mul, ord]
    · have this (x) : eps p {v} R x = eps p {v} R (part (wild p K) x) := by simp only [eps, MonoidHom.comp_apply, part_part, Set.singleton_inter_of_mem (le m)]
      dsimp only
      rw [this, ← e, ε, one_pow]; rfl
  have cut {W} (m : IsMod (wild p K)ᶜ W) := (cm'.tensor m).isCut wd (fun g e => (tri_stab (X := X) (m := 1) (t := 1) (by rw [e]; exact tri_one)).2 (one_mem _)) fun g e v z => by
    have one : ((par X (wild p K) δ B).obj ((compactInductionFunctor R B.V J).obj σ)).ρ g = 1 := LinearMap.ext fun f => Subtype.ext <| funext fun a => by
      have := f.2.1 (a⁻¹ * (g⁻¹ * a), 1, 1) ⟨1, by simpa [e] using tri_one, by simp⟩ a
      simpa using this
    exact tame_ker one z
  suffices ∀ (V : Rep.{0} R (GA K N)) (e : V →ₗ[R] σ), (∀ {W : Rep.{0} R (GA K N)}, IsMod (wild p K)ᶜ W →
    EF.Op.BoundedChains.IsCut p (stab p B) n (coef S (cong p K N) (indSub (idRel N R S) (V ⊗ W))) (e.rTensor W)) → HasRet X S c' V from this _ _ @cut
  refine fun V e cut => ⟨fun W => EF.Op.BoundedChains.ret X (stab p B) (coef S (cong p K N) (indSub (idRel N R S) (V ⊗ W))) (e.rTensor W) ∅, fun W m => ⟨?_, fun W' m' φ => ?_⟩⟩
  · have r := ret (cut m) (.inl rfl)
    exact ⟨r.1, fun x => (r.2 x).mono fun _ m => bdd_mono dv m, fun x => (r.3 x).mono fun _ m => bdd_mono dv m⟩
  · exact ret_whisker le (cut m) (cut m') φ

end ArtinAllFields.EF.An.Core
