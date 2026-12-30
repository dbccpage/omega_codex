import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.SimplexFlow
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.BoundedChains
open _root_.ArtinAllFields.Cx Lc Filter Topology Function CategoryTheory MonoidalCategory
open Sh.Par (noBlk)
open BorelIwasawa (borel₂)
variable {p N n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (X : Side p K)
  {S : Set (Pl K)} (δ : Fin N → (Af K)ˣ →* Rˣ)
local notation "𝔴" => part (wild p K)
local notation "𝔅" => stab p (noBlk N K)

theorem mem_borel_iff {b : GA K N} : b ∈ 𝔅 ↔ 𝔴 b ∈ borel₂ N K :=
  ⟨fun h _ _ l => ArtinSoluble.Z.K.Ad.ev_ext fun v => (h.1 v (Sh.Par.lab_lt_lab_iff.2 ⟨l, fun k => k.1.1⟩)).trans (map_zero _).symm,
    fun h => ⟨Sh.Par.borel_le_parabolic h, 1, one_mem _, fun _ => Subsingleton.elim ..⟩⟩

variable (p) in
theorem exists_iwasawa_decomposition₈ (z : GA K N) : ∃ x ∈ cong 1 K N, ∃ b ∈ 𝔅, z = x * b :=
  let ⟨b, m, h⟩ := BorelIwasawa.iwasawa z; ⟨_, h, b⁻¹, mem_borel_iff.2 (BorelIwasawa.part_mem_borel (inv_mem m) _), by simp⟩

theorem Cell.sm {φ : GA K N → ℤ} (c : Cell 𝔅 φ) : IsUniformlyLeftSmooth φ := (ev_conj (isCompact_cong (p := 1)) (lc_unif c.1 (isCompact_cong (p := 1)))).mono fun g h a => by
  obtain ⟨x, m, b, mb, rfl⟩ := exists_iwasawa_decomposition₈ p a
  rw [← mul_assoc, c.2 b mb, c.2 b mb]; simpa only [mul_assoc, mul_inv_cancel_left] using h x m x m

theorem Cell.congr {φ : GA K N → ℤ} (c : Cell 𝔅 φ) {a b : GA K N} (e : 𝔴 a = 𝔴 b) : φ a = φ b := by simpa using c.2 (b⁻¹ * a) (mem_borel_iff.2 (by simp [e])) b

theorem ev_det (ne : n ≠ 0) : ∀ᶠ x : (Af K)ˣ in 𝓝 1, ∃ g ∈ cong n K 1, g.det = x :=
  mem_of_superset ((continuous_diag_adelicGL.comp (continuous_pi fun _ : Fin 1 => continuous_id (X := (Af K)ˣ))).tendsto' 1 1 (map_one diag) (cong_nhds ne))
    fun x m => ⟨_, m, by simp [det_diag]⟩

variable (n) in
def Cond : Prop := ∀ b ∈ 𝔅, ∀ h ∈ 𝔅, IsWildOfLevelInFrame p n b h → ∃ t, X.IsTri h t ∧ X.wt (wild p K) δ t = 1

variable (N n) in
theorem exists_cond : ∃ M ≠ 0, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], (p : R) ^ n = 0 → ∀ δ : Fin N → (Af K)ˣ →* Rˣ,
    (∀ i, ∀ g ∈ cong (p ^ n) K 1, δ i (𝔴 g.det) = 1) → Cond M X δ := by
  have ep (T : Set (Pl K)) : ∀ᶠ x : (Af K)ˣ in 𝓝 1, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], (p : R) ^ n = 0 → eps p T R (𝔴 x) = 1 := by
    have lc : IsLocallyConstant (eps p T (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})) := eps_smooth _ ⟨n, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
    filter_upwards [(lc.comp_continuous (continuous_part (wild p K))).eventually_eq 1] with x e R _ _ z
    simp only [Function.comp_apply, map_one] at e
    obtain ⟨y, k⟩ : (p : ℤ_[p]) ^ n ∣ eps p T ℤ_[p] (𝔴 x) - 1 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg Units.val e))
    exact Units.ext (by rw [EpsilonCharacter.val_eps, sub_eq_iff_eq_add.1 k]; simp [z])
  have := eventually_all.2 fun i : Fin N => (((continuous_apply i).comp (BorelIwasawa.continuous_tor X)).tendsto' 1 1 (by simp)).eventually
    ((ev_det (NeZero.ne (p ^ n))).and ((ep X.P).and (ep X.Pᶜ)))
  rw [nhds_subtype] at this
  obtain ⟨M, ne, k⟩ := (hasBasis_cong.comap _).eventually_iff.1 this
  refine ⟨M, ne, fun R _ _ z δ hδ b mb h mh nr => ?_⟩
  rw [mem_borel_iff] at mb mh
  replace k := @k (⟨_, mb⟩⁻¹ * ⟨_, mh⟩ * ⟨_, mb⟩) (by simpa using part_mem_cong (wild p K) nr.2)
  simp only [Function.comp_apply, (BorelIwasawa.tor X).map_mul, (BorelIwasawa.tor X).map_inv, inv_mul_cancel_comm] at k
  have tr := BorelIwasawa.isTri_tor X ⟨_, mh⟩
  generalize BorelIwasawa.tor X ⟨_, mh⟩ = t at k tr
  refine ⟨t, nr.1 ▸ tr, ?_⟩
  rw [Side.wt, MonoidHom.finset_prod_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  obtain ⟨⟨g, m, e⟩, a, b⟩ := k i
  simp [a R z, b R z, e ▸ hδ i g m]

variable (V : Rep.{0} R (GA K N))

def valAt (g : GA K N) : (Sh.ps X (wild p K) δ ⊗ V : Rep.{0} R _) →ₗ[R] V :=
  TensorProduct.lift (LinearMap.lsmul R V ∘ₗ LinearMap.proj g ∘ₗ (Sh.indSub (Sh.psRel X (wild p K) δ) (.trivial R Unit R)).subtype)

variable {X δ} (lev : IsLev p S) (cd : Cond n X δ)
include lev

theorem part_wild {h : GA K N} (e : 𝔴 h = h) : part S h = h := by rw [← e, part_part, Set.inter_eq_right.2 lev.wild]
theorem wild_off (u : GA K N) : 𝔴 (part Sᶜ u) = 1 := by rw [part_part, ← Set.diff_eq, Set.diff_eq_empty.2 lev.wild, part_empty]

include cd

theorem isCut_coef_flagged : IsCut p 𝔅 n (coef S (cong p K N) (X.principalSeriesAt W S δ)) .id where
  left g _ m := BorelIwasawa.coef_left m g
  smooth _ m := m.2.2.1
  inj _ _ := funext
  cut φ c f := fun ⟨a, b, s, C, k, z⟩ => ⟨fun a => φ a • f a, ⟨fun x b t h y => (congrArg₂ (· • ·)
      (by rw [map_mul, ← mul_assoc]; exact c.2 _ (mem_borel_iff.2 (BorelIwasawa.part_mem_borel (BorelIwasawa.part_mem_borel (BorelIwasawa.part_mem_borel ((BorelIwasawa.isTri_iff X).1 h).1 _) _) _)) _) (a x b t h y)).trans
        (smul_comm (φ (x * part S y)) _ _),
    fun u m y => congrArg₂ (· • ·) (c.congr (by simp [wild_off lev])) (b u m y), (c.sm.and s).mono fun _ h y => congrArg₂ (· • ·) (h.1 y) (h.2 y),
    C, k, fun y h => by simp [z y h]⟩, fun _ => rfl⟩
  supp _ _ := ⟨_, isCompact_cong, fun a _ => exists_iwasawa_decomposition₈ p a⟩
  lev b mb h mh nr f m a := by
    obtain ⟨t, tr, e⟩ := cd b mb h mh nr
    simpa [nr.1, part_wild lev nr.1, Sh.Par.wt_part, Set.inter_eq_right.2 lev.wild, e] using m.1 a _ _ (BorelIwasawa.isTri_part X tr (wild p K)) 1

theorem isCut_ps (hV : Sh.IsMod (wild p K)ᶜ V) : IsCut p 𝔅 n (coef S (cong p K N) (Sh.indSub (Sh.idRel N R S) (Sh.ps X (wild p K) δ ⊗ V))) (valAt X δ V 1) := by
  have ps (f : Sh.ps X (wild p K) δ) := (Sh.Par.mem_ps (finite_wild p K)).1 f.2
  have off (g) : valAt X δ V (𝔴 g) = valAt X δ V g := TensorProduct.ext' fun f v => congrArg (fun r : R => r • v) ((ps f).off g)
  have one {h t} (tr : X.IsTri h t) (e : X.wt (wild p K) δ t = 1) : valAt X δ V h = valAt X δ V 1 :=
    TensorProduct.ext' fun f v => congrArg (fun r : R => r • v) (show f.1 h = f.1 1 by simpa [e] using (ps f).eqv tr 1)
  have act (b g x) : valAt X δ V g ((Sh.ps X (wild p K) δ ⊗ V).ρ b x) = V.ρ b (valAt X δ V (b⁻¹ * g) x) :=
    LinearMap.congr_fun (f := valAt X δ V g ∘ₗ (Sh.ps X (wild p K) δ ⊗ V).ρ b) (g := V.ρ b ∘ₗ valAt X δ V (b⁻¹ * g)) (TensorProduct.ext' fun f v => ((V.ρ b).map_smul _ v).symm) x
  have inj (x) (h : ∀ g, valAt X δ V g x = 0) : x = 0 := by
    obtain ⟨ι, b⟩ := hV.free
    refine (TensorProduct.equivFinsuppOfBasisRight (M := Sh.ps X (wild p K) δ) b).map_eq_zero_iff.1 (Finsupp.ext fun i => Subtype.ext (funext fun g =>
      .trans ?_ ((congrArg (b.coord i) (h g)).trans (map_zero _))))
    refine LinearMap.congr_fun (g := b.coord i ∘ₗ valAt X δ V g) (f := LinearMap.proj g ∘ₗ (Sh.indSub (Sh.psRel X (wild p K) δ) (.trivial R Unit R)).subtype ∘ₗ Finsupp.lapply i ∘ₗ
      (TensorProduct.equivFinsuppOfBasisRight (M := Sh.ps X (wild p K) δ) b).toLinearMap) (TensorProduct.ext' fun f v => ?_) x
    exact (congrArg (·.1 g) (TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b f v i)).trans ((mul_comm (G := R) ..).trans ((b.coord i).map_smul (f.1 g) v).symm)
  have cut (φ : GA K N → ℤ) (c : Cell 𝔅 φ) (x) : ∃ y, ∀ g, valAt X δ V g y = φ g • valAt X δ V g x := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, fun g => (smul_zero _).symm⟩
    | add x y a b =>
      obtain ⟨⟨x', a⟩, y', b⟩ := And.intro a b
      exact ⟨x' + y', fun g => by rw [map_add, a, b, ← smul_add]; exact congrArg _ (map_add _ _ _).symm⟩
    | tmul f v =>
      refine ⟨(⟨fun g => φ g • f.1 g, (Sh.Par.mem_ps (finite_wild p K)).2 ⟨fun a => congrArg₂ (· • ·) (c.congr (by simp [part_part])) ((ps f).off a), fun h a => ?_,
        (c.sm.and (ps f).sm).mono fun _ h y => congrArg₂ (· • ·) (h.1 y) (h.2 y)⟩⟩ : Sh.ps X (wild p K) δ) ⊗ₜ v, fun g => smul_assoc (N := R) (φ g) (f.1 g) v⟩
      exact (congrArg₂ (· • ·) (c.2 _ (mem_borel_iff.2 (BorelIwasawa.part_mem_borel ((BorelIwasawa.isTri_iff X).1 h).1 _)) a) ((ps f).eqv h a)).trans (mul_smul_comm ..).symm
  clear ps
  generalize valAt X δ V = E at *
  generalize Sh.ps X (wild p K) δ ⊗ V = U at *
  have ext {x y} (h : ∀ g, E g x = E g y) : x = y := sub_eq_zero.1 (inj _ (by simp [h]))
  have eqv {f} (m : f ∈ coef S (cong p K N) (Sh.indSub (Sh.idRel N R S) U)) (a b) : U.ρ (part S b) (f (a * part S b)) = f a := by
    simpa using (m.1 a).1 (b, part S b, 1) ⟨rfl, rfl⟩ 1
  have val {f} (m : f ∈ coef S (cong p K N) (Sh.indSub (Sh.idRel N R S) U)) (a g) : E g (f a) = E 1 (f (a * 𝔴 g)) := by
    rw [← off, ← eqv m a (𝔴 g), part_wild lev (by simp [part_part]), act, ← hV.at_]; simp [part_part]
  refine ⟨fun g _ m => BorelIwasawa.coef_left m g, fun _ m => m.2.2.1, fun f m z => funext fun a => inj _ fun g => (val m a g).trans (z _), fun φ c f m => ?_,
    fun _ _ => ⟨_, isCompact_cong, fun a _ => exists_iwasawa_decomposition₈ p a⟩, fun b mb h mh nr f m a => ?_⟩
  · choose F hF using fun a => cut (fun g => φ (a * g)) ⟨c.1.comp_continuous (continuous_const_mul a), fun b m g => by simp only [← mul_assoc, c.2 b m]⟩ (f a)
    have sm : IsUniformlyLeftSmooth F := (c.sm.and m.2.2.1).mono fun _ h a => ext fun g => by rw [hF, hF, mul_assoc, h.1, h.2]
    obtain ⟨C, k, z⟩ := m.2.2.2
    refine ⟨F, ⟨fun x => ⟨?_, ?_, {1}, isCompact_singleton, fun g h => (h (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ (mul_inv_cancel g)).elim⟩,
      fun u mu a => ext fun g => by rw [hF, hF, m.2.1 u mu, c.congr (b := a * g) (by simp [wild_off lev])], sm, C, k, fun a h => inj _ (by simp [hF, z a h])⟩, by simp [hF]⟩
    · rintro ⟨b, _, _⟩ ⟨rfl : part S b = _, rfl⟩ a
      refine ext fun g => ?_
      simp only [one_smul, (part S).map_mul, ← mul_assoc]
      rw [act, hF, map_zsmul, ← act, eqv m, hF, mul_assoc _ (part S b), mul_inv_cancel_left]
    · exact (((((continuous_part S).const_mul x).mul_const x⁻¹).tendsto' 1 1 (by simp)).eventually sm).mono fun g h a => by simpa [mul_assoc] using h (x * part S a)
  · obtain ⟨t, tr, e⟩ := cd b mb h mh nr
    rw [← nr.1, ← val m, one tr e]

end ArtinAllFields.EF.Op.BoundedChains
