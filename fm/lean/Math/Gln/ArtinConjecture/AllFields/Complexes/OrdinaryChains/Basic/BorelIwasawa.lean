import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Membership
import Gln.ArtinConjecture.AllFields.IwahoriLevel.BruhatIwasawa
noncomputable section
open scoped Classical Pointwise
open Matrix Function Topology
namespace ArtinAllFields.Cx.BorelIwasawa
open Ch Ind Lc
variable {p N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K) {S : Set (Pl K)}
  {b : GA K N} {t : Fin N → (Af K)ˣ} {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem tower : Tower fun n => cong n.factorial K N where
  anti _ _ h := cong_anti (Nat.factorial_dvd_factorial h)
  isOpen n := have := NeZero.mk n.factorial_ne_zero; isOpen_cong
  isCompact n := have := NeZero.mk n.factorial_ne_zero; isCompact_cong
  small _ h := (hasBasis_cong.mem_iff.1 h).imp fun _ k _ m => k.2 (cong_anti (Nat.dvd_factorial (Nat.pos_of_ne_zero k.1) le_rfl) m)

variable (N K) in
def borel₂ : Subgroup (GA K N) where
  carrier := {b | b.1.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' {b} h := by have := b.invertible; rw [Set.mem_setOf, coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h

def dg (i : Fin N) : borel₂ N K →* (Af K)ˣ := MonoidHom.toHomUnits
  { toFun b := b.1.1 i i
    map_one' := one_apply_eq i
    map_mul' a b := Fintype.sum_eq_single (f := fun j => a.1.1 i j * b.1.1 j i) i fun _ n =>
      n.lt_or_gt.elim (fun h => mul_eq_zero_of_left (a.2 h) _) fun h => mul_eq_zero_of_right _ (b.2 h) }

def tor : borel₂ N K →* Fin N → (Af K)ˣ := .pi fun i => (mix X.P).comp ((dg i)⁻¹.prod (dg i))

theorem isTri_iff : X.IsTri b t ↔ b ∈ borel₂ N K ∧ ∀ i, b.val i i = (mix X.P ((t i)⁻¹, t i)).val := by
  simp only [Side.IsTri, nat_diag, val_diag]
  refine ⟨fun h => ⟨fun i j (l : j < i) => by simp [h i j l.le, l.ne'], fun i => by simp [h]⟩, fun h i j l => ?_⟩
  rcases l.eq_or_lt with rfl | l
  · simp [h.2]
  · simp [h.1 l, l.ne']

theorem isTri_iff_tor : X.IsTri b t ↔ ∃ h, tor X ⟨b, h⟩ = t := by
  have i : Involutive fun x : (Af K)ˣ => mix X.P (x⁻¹, x) := fun x => idele_ext fun v => by by_cases v ∈ X.P <;> simp [*]
  rw [isTri_iff, ← exists_prop]
  exact exists_congr fun h => (funext_iff.trans (forall_congr' fun k => (i.eq_iff (x := dg k ⟨b, h⟩)).trans Units.ext_iff)).symm

theorem isTri_tor (b : borel₂ N K) : X.IsTri b (tor X b) := (isTri_iff_tor X).2 ⟨b.2, rfl⟩

theorem isTri_part (h : X.IsTri b t) (S : Set (Pl K)) : X.IsTri (part S b) fun i => part S (t i) := fun i j l => by
  simp only [← part_diag, X.nat_part, val_part, Matrix.add_apply, Matrix.smul_apply, h i j l]

theorem part_mem_borel (h : b ∈ borel₂ N K) (S : Set (Pl K)) : part S b ∈ borel₂ N K := fun i j (l : j < i) => by simp [val_part, h l, l.ne']

theorem cls_tri (h : X.IsTri b t) : X.cls b = ∏ i, t i := by
  obtain ⟨m, d⟩ := (isTri_iff X).1 h
  have : b.det = (X.nat (Cx.diag t)).det := Units.ext ((det_of_upperTriangular m).trans (by simp [nat_diag, val_diag, d]))
  rw [← det_diag, ← cls_nat X]
  exact idele_ext fun v => by simp only [evalUnits_cls, ← evalUnits_det, this]

open Loc Loc.IwahoriGroup₂ in
theorem iwasawa_loc {F : Type} [NormedField F] [IsUltrametricDist F] (g : GL (Fin N) F) :
    ∃ k ∈ maxCompact (Fin N) F, (k⁻¹ * g).val.BlockTriangular id := by
  obtain ⟨a, ha, _, ⟨t, w, rfl⟩, n, hn, rfl⟩ := iwasawa' (U := ⊥) g
  have pm (w i j) : ‖(Loc.perm w : GL (Fin N) F).val i j‖ ≤ 1 := by rw [perm_apply]; split_ifs <;> simp
  refine ⟨a * Loc.perm w, mul_mem ((Subgroup.closure_le _).2 (fun g h => (mem_maxCompact_iff_diag ⟨h.1, h.2.1⟩).2 fun i => ?_) ha)
    (mem_maxCompact'.2 (by simp only [← map_inv, pm, and_self, implies_true])), ?_⟩
  · obtain ⟨_, rfl, e⟩ := h.2.2 i
    simp [e]
  rw [show (a * Loc.perm w)⁻¹ * (a * (Loc.diag t * Loc.perm w) * n) = Loc.perm w⁻¹ * (Loc.diag t * Loc.perm w) * n by simp [mul_assoc]]
  refine BlockTriangular.mul (fun i j (l : j < i) => ?_) fun i j => hn.1 i j
  rw [mul_mono_apply, perm_apply]
  simp [l.ne']

theorem iwasawa (a : GA K N) : ∃ b ∈ borel₂ N K, a * b ∈ cong 1 K N := by
  choose k m tri using fun v : Pl K => iwasawa_loc (F := v.adicCompletion K) (evG v a)
  have glue (k : ∀ v : Pl K, GL (Fin N) (v.adicCompletion K)) (m : ∀ v, k v ∈ Loc.maxCompact _ _) :
      ∃ M : Mat K N N, (∀ i j, M i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) ∧ ∀ v, M.map (ev v) = k v :=
    have h (i j v) : Valued.v ((k v).val i j) ≤ 1 := Valued.toNormedField.norm_le_one_iff.1 (Loc.IwahoriGroup₂.mem_maxCompact'.1 (m v) i j).1
    ⟨fun i j => ArtinSoluble.Z.K.Ad.str fun v => ⟨_, h i j v⟩, h, fun _ => rfl⟩
  obtain ⟨M, i, e⟩ := glue k m
  obtain ⟨M', i', e'⟩ := glue _ fun v => inv_mem (m v)
  let g : GA K N := ⟨M, M', mat_ext (by simp [e, e']), mat_ext (by simp [e, e'])⟩
  refine ⟨(g⁻¹ * a)⁻¹, inv_mem fun i j l => ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_, by simpa using (mem_cong_one (a := g)).2 ⟨i, i'⟩⟩
  have := tri v l
  rwa [← show evG v g = k v from Units.ext (e v), ← map_inv, ← map_mul] at this

variable (p N S) in
def standardFlagStabilizer : Subgroup (GA K N) := (borel₂ N K).comap (part S) ⊓ (cong p K N).comap (part Sᶜ)

theorem mem_stb_iff_part_mem : b ∈ standardFlagStabilizer p N S ↔ part S b ∈ borel₂ N K ∧ part Sᶜ b ∈ cong p K N := .rfl

theorem part_mem_stb_of_mem_borel (h : b ∈ borel₂ N K) : part S b ∈ standardFlagStabilizer p N S := by simp [mem_stb_iff_part_mem, part_part, part_mem_borel h]

theorem part_compl_mem_stb_of_mem_cong (h : b ∈ cong p K N) : part Sᶜ b ∈ standardFlagStabilizer p N S := by simp [mem_stb_iff_part_mem, part_part, part_mem_cong _ h]

variable [Fact p.Prime] [Algebra ℤ_[p] R]

theorem isClosed_stb_coe : IsClosed (standardFlagStabilizer p N S : Set (GA K N)) := by
  have : IsClosed {b : GA K N | ∀ i j, j < i → b.val i j = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_biInter fun j _ => isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
  exact (this.preimage (continuous_part S)).inter ((Subgroup.isClosed_of_isOpen _ isOpen_cong).preimage (continuous_part Sᶜ))

variable (S δ) in
def chi : standardFlagStabilizer p N S →* Rˣ := (X.wt S δ).comp ((tor X).comp (((part S).comp (standardFlagStabilizer p N S).subtype).codRestrict _ fun h => h.2.1))

theorem chi_eq {h : standardFlagStabilizer p N S} (k : X.IsTri (part S h.1) t) : chi X S δ h = X.wt S δ t := congrArg (X.wt S δ) ((isTri_iff_tor X).1 k).2

theorem wt_part : X.wt S δ (fun i => part S (t i)) = X.wt S δ t := by simp [Side.wt, part_part]

theorem wt_smooth (h : IsChar p S δ) : IsLocallyConstant (X.wt S δ) := by
  have e (T : Set (Pl K)) (n : ℕ) := ((eps_smooth T h.nil).comp_continuous (continuous_part S)).comp (· ^ n)
  refine Finset.prod_induction _ (fun f : _ →* Rˣ => IsLocallyConstant f) (fun _ _ a b => a.mul b) .one fun i _ => ?_
  exact (((h.smooth i).mul (e X.P i)).mul (e X.Pᶜ i.rev)).inv.comp_continuous (continuous_apply i)

theorem continuous_tor : Continuous (tor (N := N) X) := continuous_pi fun i =>
  have : Continuous (dg (K := K) i) := continuous_of_val ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i i)
  (continuous_mix X.P).comp (this.inv.prodMk this)

theorem chi_smooth (h : IsChar p S δ) : IsLocallyConstant (chi X S δ) :=
  (wt_smooth X h).comp_continuous ((continuous_tor X).comp (((continuous_part S).comp continuous_subtype_val).subtype_mk _))

theorem mem_ps {f : GA K N → W} : f ∈ X.ps W S δ ↔ IsInd (chi X S δ) f := by
  constructor
  · rintro ⟨fl, un, sm, C, c, z⟩
    refine ⟨fun a h => ?_, lc_of_smooth sm, _, ((isCompact_cong (p := 1)).image (continuous_part S)).mul c, fun a n => ?_⟩
    · have x := fl a _ _ (isTri_tor X ⟨part S h.1, h.2.1⟩) 1
      have y := un (part Sᶜ h.1) h.2.2 (a * part S h.1)
      simp only [one_mul, part_part, Set.inter_self, map_one, mul_one, mul_assoc, part_mul_compl] at x y
      exact y.trans x
    obtain ⟨b, m, k⟩ := iwasawa a
    exact ⟨⟨_, part_mem_stb_of_mem_borel m⟩, _, ⟨_, k, rfl⟩, _, not_imp_comm.1 (z a) n, ga_ext fun v => by by_cases h : v ∈ S <;> simp [h]⟩
  intro i
  obtain ⟨C, c, s⟩ := i.cpt
  refine ⟨fun x b t h a => ?_, fun u m a => ?_, i.smooth, _, (c.image (continuous_part Sᶜ)).mul (isCompact_cong (p := p)),
    fun a => not_imp_comm.1 fun n => ?_⟩
  · have := i.eqv (x * part S a) ⟨_, part_mem_stb_of_mem_borel ((isTri_iff X).1 h).1⟩
    rw [chi_eq X (h := ⟨part S b, part_mem_stb_of_mem_borel ((isTri_iff X).1 h).1⟩) (isTri_part X (isTri_part X h S) S), wt_part, wt_part] at this
    simpa [part_part, mul_assoc, Units.smul_def] using this
  · rw [i.eqv a ⟨_, part_compl_mem_stb_of_mem_cong m⟩, chi_eq X (t := 1) (by simp [part_part, Side.IsTri]), map_one, one_smul]
  · obtain ⟨h, m⟩ := s a n
    exact ⟨_, ⟨_, m, rfl⟩, _, (cong p K N).inv_mem h.2.2, by simp⟩

variable (p N S) in
theorem exists_coords : ∃ (C L : Set (GA K N)) (c : GA K N → C) (l : GA K N → L), IsCompact C ∧ (∀ c ∈ C, part S c = c) ∧ (∀ l ∈ L, part S l = 1) ∧
    Continuous c ∧ IsLocallyConstant l ∧ (∀ a, ((l a).1 * c a)⁻¹ * a ∈ standardFlagStabilizer p N S) ∧ (∀ a, ∀ h ∈ standardFlagStabilizer p N S, c (a * h) = c a ∧ l (a * h) = l a) ∧
    ∀ (x : L) (y : C), c (x * y) = y ∧ l (x * y) = x := by
  obtain ⟨σ, s⟩ := tower.exists_sec (isClosed_stb_coe (p := p) (N := N) (S := S))
  let c (a) := part S (σ (part S a))
  let l (a) := part Sᶜ (σ (part Sᶜ a))
  have cc : Continuous c := (continuous_part S).comp (s.cont.comp (continuous_part S))
  have hc (a b) (m : part S b ∈ borel₂ N K) : c (a * b) = c a := by simp only [c, map_mul, s.inv _ (part S b) (by simpa [part_part] using part_mem_stb_of_mem_borel (p := p) (S := S) m)]
  have hl (a b) (m : part Sᶜ b ∈ cong p K N) : l (a * b) = l a := by simp only [l, map_mul, s.inv _ (part Sᶜ b) (by simpa [part_part] using part_compl_mem_stb_of_mem_cong (S := S) m)]
  have mc (x a) : part S ((l x * c a)⁻¹ * a) ∈ borel₂ N K := by simpa [l, c, part_part] using (mem_stb_iff_part_mem.1 (s.mem (part S a))).1
  have ml (a y) : part Sᶜ ((l a * c y)⁻¹ * a) ∈ cong p K N := by simpa [l, c, part_part] using (mem_stb_iff_part_mem.1 (s.mem (part Sᶜ a))).2
  refine ⟨_, _, Set.rangeFactorization c, Set.rangeFactorization l, ?_, by simp [c, part_part], by simp [l, part_part], cc.subtype_mk _,
    (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, fun a => ⟨mc a a, ml a a⟩, fun a h m => ⟨Subtype.ext (hc a h m.1), Subtype.ext (hl a h m.2)⟩, ?_⟩
  · rw [← (Set.image_subset_range c (cong 1 K N)).antisymm (Set.range_subset_iff.2 fun a => (iwasawa a).elim fun b h => ⟨_, h.2, hc a b (part_mem_borel h.1 S)⟩)]
    exact isCompact_cong.image cc
  · rw [← map_mul_left_nhds_one]
    exact Filter.mem_map.2 (Filter.mem_of_superset (isOpen_cong.mem_nhds (cong p K N).one_mem) fun u m => Subtype.ext (hl a u (part_mem_cong _ m)))
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact ⟨Subtype.ext ((hc _ _ (mc x y)).symm.trans (congrArg c (mul_inv_cancel_left ..))),
      Subtype.ext ((hl _ _ (ml x y)).symm.trans (congrArg l (mul_inv_cancel_left ..)))⟩

theorem exists_chart : ∃ C L : Set (GA K N), IsCompact C ∧ (∀ c ∈ C, part S c = c) ∧ (∀ l ∈ L, part S l = 1) ∧
    (∀ a, ∃! x : L × C, ∃ b t, X.IsTri b t ∧ ∃ u ∈ cong p K N, a = x.1.1 * x.2.1 * part S b * part Sᶜ u) ∧
    ∀ (R W : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (δ : Fin N → _ →* Rˣ), IsChar p S δ →
      ∃ E : X.ps W S δ ≃ₗ[R] L →₀ LocallyConstant C W, ∀ f l c, E f l c = f.1 (l * c) := by
  obtain ⟨C, L, c, l, cpt, hC, hL, cc, lc, mem, inv, fix⟩ := exists_coords p N S
  refine ⟨C, L, cpt, hC, hL, fun a => ⟨(l a, c a), ⟨_, _, isTri_tor X ⟨_, (mem a).1⟩, _, (mem a).2, ?_⟩, ?_⟩, fun R W _ _ _ _ δ h => ?_⟩
  · simp only [part_part, Set.inter_self]
    rw [mul_assoc, part_mul_compl, mul_inv_cancel_left]
  · rintro x ⟨b, t, h, u, m, rfl⟩
    simp only [inv _ _ (part_compl_mem_stb_of_mem_cong m), inv _ _ (part_mem_stb_of_mem_borel ((isTri_iff X).1 h).1), fix]
  have ex (f : X.ps W S δ) : ∃ φ : L →₀ LocallyConstant C W, ∀ x y, φ x y = f.1 (x * y) := by
    obtain ⟨-, sm, D, d, s⟩ := (mem_ps X).1 f.2
    have := isCompact_iff_compactSpace.1 d
    refine ⟨.ofSupportFinite (fun x => ⟨fun y => f.1 (x * y), sm.comp_continuous (continuous_const.mul continuous_subtype_val)⟩) ?_, fun _ _ => rfl⟩
    refine (lc.comp_continuous (continuous_subtype_val (p := (· ∈ D)))).range_finite.subset fun x n => ?_
    obtain ⟨y, n⟩ := DFunLike.ne_iff.1 n
    obtain ⟨h, m⟩ := s (x * y) n
    exact ⟨⟨_, m⟩, (inv _ h h.2).2.trans (fix x y).2⟩
  choose E e using ex
  refine ⟨.ofBijective ⟨⟨E, fun _ _ => by ext; simp [e]⟩, fun _ _ => by ext; simp [e]⟩ (?_ : Bijective E), e⟩
  refine ⟨fun f g k => Subtype.ext (funext fun a => ?_), fun φ => ?_⟩
  · have q (f : X.ps W S δ) := ((mem_ps X).1 f.2).eqv (l a * c a) ⟨_, mem a⟩
    simp only [mul_inv_cancel_left, ← e] at q
    rw [q, q, k]
  obtain ⟨u, lu, eu, one⟩ := IsSec.exists_unit (σ := fun a => (l a).1 * c a) ⟨lc.continuous.subtype_val.mul cc.subtype_val, mem,
    fun a h m => by simp only [inv a h m]⟩ (chi_smooth X h)
  refine ⟨⟨fun a => u a • φ (l a) (c a), (mem_ps X).2 ⟨fun a h => by simp only [eu, inv a h h.2, mul_smul],
    (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, _, (φ.support.finite_toSet.image Subtype.val).isCompact.mul cpt, fun a n => ?_⟩⟩, ?_⟩
  · filter_upwards [lu.eventually_eq a, lc.eventually_eq a, ((φ (l a)).2.comp_continuous cc).eventually_eq a] with x h₁ h₂ h₃
    rw [h₁, h₂]
    exact congrArg _ h₃
  · exact ⟨⟨_, mem a⟩⁻¹, _, ⟨l a, Finsupp.mem_support_iff.2 fun z => n (by simp [z]), rfl⟩, _, (c a).2, by simp⟩
  · ext x y
    simp only [e, fix, one (x * y) (by simp only [fix]), one_smul]

end ArtinAllFields.Cx.BorelIwasawa
