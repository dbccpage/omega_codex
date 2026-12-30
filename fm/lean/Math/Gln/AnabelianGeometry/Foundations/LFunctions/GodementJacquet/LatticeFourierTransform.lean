import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.HeckeEigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
def Lat (D : Fin k → Fin k → B.HDiv ka K) : AddSubgroup (AdelicMatrixFamily ka K k) where
  carrier := {y | ∀ a b, (fun V => y V a b) ∈ PadicSections.K.RrA (D a b)}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun h h' a b => add_mem (h a b) (h' a b)
  neg_mem' := fun h a b => neg_mem (h a b)
abbrev ConstantDivisorMatrixLattice (k : ℕ) (D : B.HDiv ka K) : AddSubgroup (AdelicMatrixFamily ka K k) := Lat fun _ _ => D
variable (om ψ) in
def bi (y x : AdelicMatrixFamily ka K k) : Om := ψ (om fun V => (y V * x V).trace)
variable (om ψ) in
def LatticeCosetCharacter (y₀ : AdelicMatrixFamily ka K k) (D : Fin k → Fin k → B.HDiv ka K) (U y : AdelicMatrixFamily ka K k) : Om := if y - y₀ ∈ Lat D then bi om ψ y U else 0
theorem bi_comm (y x : AdelicMatrixFamily ka K k) : bi om ψ y x = bi om ψ x y := by simp only [bi, trace_mul_comm (y _)]
theorem bi_add (y y' x : AdelicMatrixFamily ka K k) : bi om ψ (y + y') x = bi om ψ y x * bi om ψ y' x := by
  rw [bi, bi, bi, ← ψ.map_add_eq_mul, ← map_add]; congr 2; funext V; simp [add_mul]
theorem bi_ne (y x : AdelicMatrixFamily ka K k) : bi om ψ y x ≠ 0 := (ψ.val_isUnit _).ne_zero
section
variable {O : ValuationSubring K} {π : Kˣ}
theorem dv_iff_valuation_le_zpow₃ {x : K} {n : ℤ} : Lo.IsDivisibleByUniformizerPow O π x n ↔ O.valuation x ≤ O.valuation π ^ n := by
  rw [Lo.IsDivisibleByUniformizerPow, ← O.valuation_le_one_iff, map_div₀, map_zpow₀, div_le_one₀ (zpow_pos (by simp [zero_lt_iff]) _)]
theorem dv_mul_add {x y : K} {n m : ℤ} (h : Lo.IsDivisibleByUniformizerPow O π x n) (h' : Lo.IsDivisibleByUniformizerPow O π y m) : Lo.IsDivisibleByUniformizerPow O π (x * y) (n + m) := by
  rw [Lo.IsDivisibleByUniformizerPow, zpow_add₀ π.ne_zero, ← div_mul_div_comm]; exact mul_mem h h'
theorem uniformizerPowDvd_mono (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring O π) {x : K} {n m : ℤ} (h : Lo.IsDivisibleByUniformizerPow O π x n) (e : m ≤ n) : Lo.IsDivisibleByUniformizerPow O π x m := by
  have := mul_mem h ((hu.zpow (n - m)).2 (by omega))
  rwa [zpow_sub₀ π.ne_zero, div_mul_div_cancel₀ (zpow_ne_zero _ π.ne_zero)] at this
theorem uniformizerPowDvd_add {x y : K} {n : ℤ} (h : Lo.IsDivisibleByUniformizerPow O π x n) (h' : Lo.IsDivisibleByUniformizerPow O π y n) : Lo.IsDivisibleByUniformizerPow O π (x + y) n := by
  rw [Lo.IsDivisibleByUniformizerPow, add_div]; exact add_mem h h'
theorem uniformizerPowDvd_neg {x : K} {n : ℤ} : Lo.IsDivisibleByUniformizerPow O π (-x) n ↔ Lo.IsDivisibleByUniformizerPow O π x n := by rw [Lo.IsDivisibleByUniformizerPow, neg_div]; exact neg_mem_iff
theorem uniformizerPowDvd_zero (n : ℤ) : Lo.IsDivisibleByUniformizerPow O π 0 n := by simp [Lo.IsDivisibleByUniformizerPow, O.zero_mem]
theorem uniformizerPowDvd_sum {I : Type} (s : Finset I) {x : I → K} {n : ℤ} (h : ∀ i ∈ s, Lo.IsDivisibleByUniformizerPow O π (x i) n) : Lo.IsDivisibleByUniformizerPow O π (∑ i ∈ s, x i) n := by
  rw [Lo.IsDivisibleByUniformizerPow, Finset.sum_div]; exact sum_mem h
theorem dv0 {x : K} : Lo.IsDivisibleByUniformizerPow O π x 0 ↔ x ∈ O := by simp [Lo.IsDivisibleByUniformizerPow]
end
theorem Sm_indicator_eq_relIndex [CharZero Om] (lv : DoubleCosetMass.MassLevelChange) {G : Type} [Group G] {J' J : Subgroup G} (hJ : J' ≤ J) (h : J'.relIndex J ≠ 0) :
    CosetSum₅ J' (fun g => if g ∈ J then (1 : Om) else 0) = J'.relIndex J := by
  have r : IsRightInvariantUnder₆ J (fun g => if g ∈ J then (1 : Om) else 0) := fun g h hh => by simp only [mul_mem_cancel_right hh]
  have f : IsRightInvariantFiniteSupport J (fun g => if g ∈ J then (1 : Om) else 0) := ⟨r, (Set.finite_singleton ((1 : G) : G ⧸ J)).subset fun c hc => out_one.1 (by simpa using hc)⟩
  rw [← (ms_bot_eq_sm_and_fs_bot_iff J' fun g h hh => r g h (hJ hh)).1, ((lv G Om ⊥ J J' hJ h _).1 ((ms_bot_eq_sm_and_fs_bot_iff J r).2.2 f)).2, (ms_bot_eq_sm_and_fs_bot_iff J r).1, CosetSum₅,
    finsum_eq_single _ ((1 : G) : G ⧸ J) fun c hc => if_neg (mt out_one.1 hc), if_pos (out_one.2 rfl), mul_one]
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem mem_RrA_iff_forall_dv {D : B.HDiv ka K} {a : P ka K → K} : a ∈ PadicSections.K.RrA D ↔ ∀ V, Lo.IsDivisibleByUniformizerPow V.1 (pi V) (a V) (-D V) :=
  forall_congr' fun V => ⟨fun h => dv_iff_valuation_le_zpow₃.2 (h _ (E.hp V)), fun h t ht => by rw [unif_eq ht (E.hp V)]; exact dv_iff_valuation_le_zpow₃.1 h⟩
theorem mem_lat {D : Fin k → Fin k → B.HDiv ka K} {y : AdelicMatrixFamily ka K k} : y ∈ Lat D ↔ ∀ V a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) (y V a b) (-D a b V) :=
  ⟨fun h V a b => E.mem_RrA_iff_forall_dv.1 (h a b) V, fun h a b => E.mem_RrA_iff_forall_dv.2 fun V => h V a b⟩
theorem lat_mono {D D' : Fin k → Fin k → B.HDiv ka K} (h : ∀ a b, D a b ≤ D' a b) : Lat D ≤ Lat D' := fun _ hy =>
  E.mem_lat.2 fun V a b => uniformizerPowDvd_mono (E.un V) (E.mem_lat.1 hy V a b) (neg_le_neg (h a b V))
theorem om_eq_zero_of_forall_dv {a : P ka K → K} (h : ∀ V, Lo.IsDivisibleByUniformizerPow V.1 (pi V) (a V) (-K0 V)) : om a = 0 :=
  (E.fr.2.2.2.2.1.2.2.2.2.2.1 K0).2 le_rfl a (E.mem_RrA_iff_forall_dv.2 h)
theorem om_trace_mul_eq_zero_of_mem_dual_lattice {D : Fin k → Fin k → B.HDiv ka K} {u x : AdelicMatrixFamily ka K k} (hu : u ∈ Lat D) (hx : x ∈ Lat fun a b => K0 - D b a) : om (fun V => (u V * x V).trace) = 0 :=
  E.om_eq_zero_of_forall_dv fun V => uniformizerPowDvd_sum _ fun a _ => uniformizerPowDvd_sum Finset.univ fun b _ => by
    have := dv_mul_add (E.mem_lat.1 hu V a b) (E.mem_lat.1 hx V b a)
    rwa [Finsupp.sub_apply, show -D a b V + -(K0 V - D a b V) = -K0 V by ring] at this
theorem mem_dual_lattice_of_forall_bi_eq_one {D : Fin k → Fin k → B.HDiv ka K} {x : AdelicMatrixFamily ka K k} (h : ∀ u ∈ Lat D, bi om ψ u x = 1) : x ∈ Lat fun a b => K0 - D b a := by
  refine E.mem_lat.2 fun V a b => by_contra fun n => ?_
  obtain ⟨-, ψ', ⟨-, -, -, -, -, o, ho, h1⟩, h2⟩ := E.loc V
  have x0 : x V a b ≠ 0 := fun e => n (e ▸ uniformizerPowDvd_zero _)
  have i : (x V a b / (pi V : K) ^ (-(K0 - D b a) V))⁻¹ / pi V ∈ V.1 := (E.un V _).2 (by
    rw [Lo.IsDivisibleByUniformizerPow, ← V.1.valuation_le_one_iff, not_le] at n
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ n)
  refine h1 ((h2 _).trans (Eq.trans ?_ (h (Pi.single V (single b a (o / pi V / (pi V : K) ^ K0 V / x V a b))) (E.mem_lat.2 fun W c d => ?_))))
  · rw [bi]; congr 2; funext W
    by_cases e : W = V
    · subst e; simp [trace_single_mul, x0]
    · simp [e]
  · by_cases e : W = V
    · subst e
      rw [Pi.single_eq_same, single_apply]
      split_ifs with c
      · obtain ⟨rfl, rfl⟩ := c
        have := mul_mem ho i
        rw [Lo.IsDivisibleByUniformizerPow]; convert this using 1
        rw [Finsupp.sub_apply, neg_sub, zpow_sub₀ (pi W).ne_zero, _root_.zpow_neg]; field_simp
      · exact uniformizerPowDvd_zero _
    · simpa [e] using uniformizerPowDvd_zero _
theorem relIndex_constantDivisorMatrixLattice_add_single (D : B.HDiv ka K) (V : P ka K) : (ConstantDivisorMatrixLattice k D).relIndex (ConstantDivisorMatrixLattice k (D + Finsupp.single V 1)) = Nat.card ka ^ (k ^ 2 * V.deg) := by
  let r : ConstantDivisorMatrixLattice k (D + Finsupp.single V 1) →+ (Fin k → Fin k → Lo.κ V.1) := AddMonoidHom.mk'
    (fun y a b => IsLocalRing.residue V.1 ⟨_, E.mem_lat.1 y.2 V a b⟩) fun y y' => funext₂ fun a b => by
      rw [Pi.add_apply, Pi.add_apply, ← map_add]; congr 1; exact Subtype.ext (add_div _ _ _)
  have e1 : (ConstantDivisorMatrixLattice k D).addSubgroupOf _ = r.ker := by
    ext y
    have : ∀ a b, r y a b = 0 ↔ Lo.IsDivisibleByUniformizerPow V.1 (pi V) (y.1 V a b) (-D V) := fun a b => by
      refine (IsLocalRing.residue_eq_zero_iff _).trans ((ValuationSubring.valuation_lt_one_iff _ _).trans ((E.un V _).symm.trans ?_))
      rw [Lo.IsDivisibleByUniformizerPow]; dsimp only
      rw [div_div, ← zpow_add_one₀ (pi V).ne_zero]; simp
    rw [AddSubgroup.mem_addSubgroupOf, E.mem_lat, AddMonoidHom.mem_ker]
    refine ⟨fun h => funext₂ fun a b => (this a b).2 (h V a b), fun h W a b => ?_⟩
    by_cases e : W = V
    · subst e; exact (this a b).1 (by rw [h]; rfl)
    · simpa [e] using E.mem_lat.1 y.2 W a b
  have e2 : r.range = ⊤ := by
    refine eq_top_iff.2 fun m _ => ?_
    choose o ho using fun a b => IsLocalRing.residue_surjective (m a b)
    have z : (pi V : K) ^ (-(D + Finsupp.single V 1 : B.HDiv ka K) V) ≠ 0 := zpow_ne_zero _ (pi V).ne_zero
    refine ⟨⟨Pi.single V (of fun a b => (o a b : K) * (pi V : K) ^ (-(D + Finsupp.single V 1 : B.HDiv ka K) V)), E.mem_lat.2 fun W a b => ?_⟩, funext₂ fun a b => ?_⟩
    · by_cases e : W = V
      · subst e; rw [Pi.single_eq_same, Lo.IsDivisibleByUniformizerPow, of_apply, mul_div_cancel_right₀ _ z]; exact (o a b).2
      · simpa [e] using uniformizerPowDvd_zero _
    · rw [← ho]
      refine congrArg (IsLocalRing.residue V.1) (Subtype.ext ?_)
      dsimp only
      rw [Pi.single_eq_same, of_apply, mul_div_cancel_right₀ _ z]
  rw [AddSubgroup.relIndex, e1, AddSubgroup.index_ker, e2, AddSubgroup.card_top]
  simp only [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, (E.loc V).1, ← pow_mul]
  congr 1; ring
theorem q_ne : (Nat.card ka : Om) ≠ 0 := by
  have := E.fr.1; have := E.fr.2.2.1
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
theorem idx {D D' : B.HDiv ka K} (h : D ≤ D') : ((ConstantDivisorMatrixLattice k D).relIndex (ConstantDivisorMatrixLattice k D') : Om) = (Nat.card ka : Om) ^ ((k : ℤ) ^ 2 * (D'.deg - D.deg)) := by
  let Q : B.HDiv ka K → Prop := fun F => 0 ≤ F ∧ ∀ D, ((ConstantDivisorMatrixLattice k D).relIndex (ConstantDivisorMatrixLattice k (D + F)) : Om) = (Nat.card ka : Om) ^ ((k : ℤ) ^ 2 * F.deg)
  have q0 : Q 0 := ⟨le_rfl, fun D => by simp [B.HDiv.deg]⟩
  have qa : ∀ F F', Q F → Q F' → Q (F + F') := fun F F' a b => ⟨add_nonneg a.1 b.1, fun D => by
    rw [deg_add, mul_add, zpow_add₀ E.q_ne, ← a.2 D, ← b.2 (D + F), ← Nat.cast_mul, ← add_assoc, AddSubgroup.relIndex_mul_relIndex]
    · exact E.lat_mono fun _ _ => le_add_of_nonneg_right a.1
    · exact E.lat_mono fun _ _ => le_add_of_nonneg_right b.1⟩
  have q1 : ∀ V (n : ℕ), Q (Finsupp.single V n) := fun V n => by
    induction n with
    | zero => simpa using q0
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add]
      exact qa _ _ ih ⟨by simp, fun D => by rw [E.relIndex_constantDivisorMatrixLattice_add_single, deg_single, one_mul]; norm_cast⟩
  have : Q (D' - D) := by
    rw [← Finsupp.sum_single (D' - D)]
    refine Finset.sum_induction _ Q qa q0 fun V _ => ?_
    have := q1 V ((D' - D) V).toNat
    rwa [Int.toNat_of_nonneg (sub_nonneg.2 h V)] at this
  have e := this.2 D
  rwa [add_sub_cancel, show (D' - D).deg = D'.deg - D.deg from map_sub (B.degHom ka K) _ _] at e
theorem idx_ne {D D' : B.HDiv ka K} (h : D ≤ D') : (ConstantDivisorMatrixLattice k D).relIndex (ConstantDivisorMatrixLattice k D') ≠ 0 := fun e =>
  zpow_ne_zero _ E.q_ne ((E.idx (k := k) h).symm.trans (by rw [e, Nat.cast_zero]))

theorem ft (D : Fin k → Fin k → B.HDiv ka K) : ∃ c : Om, c ≠ 0 ∧ ∀ (y₀ U : AdelicMatrixFamily ka K k), (∃ A, InAdelicMatrixLattice A y₀) → (∃ A, InAdelicMatrixLattice A U) →
    IsMatrixFourierTransform₂ om ψ gen (LatticeCosetCharacter om ψ y₀ D U) fun x => c * bi om ψ y₀ U * LatticeCosetCharacter om ψ (-U) (fun a b => K0 - D b a) y₀ x := by
  have := E.fr.2.2.1
  obtain ⟨lo, hlo⟩ := (Set.finite_range (Function.uncurry D)).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range (Function.uncurry D)).bddAbove
  have l1 : ∀ A ≤ lo, ConstantDivisorMatrixLattice k A ≤ Lat D := fun A h => E.lat_mono fun a b => h.trans (hlo ⟨(a, b), rfl⟩)
  have l2 : ∀ A, hi ≤ A → Lat D ≤ ConstantDivisorMatrixLattice k A := fun A h => E.lat_mono fun a b => (hhi ⟨(a, b), rfl⟩).trans h
  have n0 : ∀ A, (ConstantDivisorMatrixLattice k A).relIndex (Lat D) ≠ 0 := fun A e =>
    E.idx_ne (k := k) (le_sup_left : A ≤ A ⊔ hi) (AddSubgroup.relIndex_eq_zero_of_le_right (l2 _ le_sup_right) e)
  refine ⟨(Nat.card ka : Om) ^ ((k : ℤ) ^ 2 * (lo.deg + 1 - gen)) * (ConstantDivisorMatrixLattice k lo).relIndex (Lat D), mul_ne_zero (zpow_ne_zero _ E.q_ne) (Nat.cast_ne_zero.2 (n0 _)), ?_⟩
  rintro y₀ U ⟨A, hA⟩ ⟨A', hA'⟩
  let D₂ := lo ⊓ (K0 - A')
  let D₁ := hi ⊔ A ⊔ D₂
  have hU : U ∈ Lat fun _ _ => K0 - D₂ := E.lat_mono (fun _ _ => le_sub_comm.1 inf_le_right) hA'
  have uU : ∀ u ∈ ConstantDivisorMatrixLattice k D₂, bi om ψ u U = 1 := fun u hu => by rw [bi, E.om_trace_mul_eq_zero_of_mem_dual_lattice hu hU, ψ.map_zero_eq_one]
  have l3 := l1 D₂ inf_le_left
  have s1 : ∀ y, LatticeCosetCharacter om ψ y₀ D U y ≠ 0 → y ∈ ConstantDivisorMatrixLattice k D₁ := fun y h => by
    have := add_mem (l2 D₁ (le_sup_left.trans le_sup_left) (by_contra fun a => h (if_neg a))) (E.lat_mono (fun _ _ => le_sup_right.trans le_sup_left) hA)
    rwa [sub_add_cancel] at this
  have s2 : ∀ y, ∀ u ∈ ConstantDivisorMatrixLattice k D₂, LatticeCosetCharacter om ψ y₀ D U (y + u) = LatticeCosetCharacter om ψ y₀ D U y := fun y u hu => by
    rw [LatticeCosetCharacter, LatticeCosetCharacter, bi_add, uU u hu, mul_one, add_sub_right_comm, add_mem_cancel_right (l3 hu)]
  let J := AddSubgroup.toSubgroup (ConstantDivisorMatrixLattice k D₂)
  have fi := finite_setOf_out_mem_of_relIndex_ne_zero (J' := J) (J := AddSubgroup.toSubgroup (ConstantDivisorMatrixLattice k D₁)) (E.idx_ne le_sup_right)
  refine ⟨D₁, D₂, fi.toFinset.image fun c => c.out.toAdd, le_sup_right, s1, s2, fun y hy => ?_, fun y hy => ?_, fun x _ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    exact (Set.Finite.mem_toFinset _).1 hc
  · have q : ∀ c : _ ⧸ J, InAdelicMatrixLattice D₂ (y - c.out.toAdd) ↔ c = Multiplicative.ofAdd y := fun c => by
      conv_rhs => rw [← c.out_eq]
      rw [sub_eq_neg_add]
      exact (QuotientGroup.eq (s := J)).symm
    refine ⟨_, ⟨Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ?_), (q _).2 rfl⟩, fun r ⟨a, b⟩ => ?_⟩
    · have := sub_mem (show y ∈ ConstantDivisorMatrixLattice k D₁ from hy) (E.lat_mono (fun _ _ => le_sup_right) ((q _).2 rfl))
      rwa [sub_sub_cancel] at this
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 a
      rw [(q c).1 b]
  dsimp only
  split_ifs with hx
  swap
  · rw [LatticeCosetCharacter, if_neg, mul_zero]
    refine fun a => hx fun u hu => E.om_trace_mul_eq_zero_of_mem_dual_lattice (D := fun _ _ => D₂) hu ?_
    have := sub_mem (E.lat_mono (fun a b => sub_le_sub_left (inf_le_left.trans (hlo ⟨(b, a), rfl⟩)) K0) a) hU
    simpa using this
  let F : Multiplicative (AdelicMatrixFamily ka K k) → Om := fun y => LatticeCosetCharacter om ψ y₀ D U y.toAdd * bi om ψ y.toAdd x
  have rF : IsRightInvariantUnder₆ J F := fun y u hu => by
    simp only [F, toAdd_mul, s2 _ u.toAdd hu, bi_add]
    rw [bi.eq_1 _ _ u.toAdd, hx _ hu, ψ.map_zero_eq_one, mul_one]
  have e1 : ∑ y ∈ fi.toFinset.image fun c => c.out.toAdd, LatticeCosetCharacter om ψ y₀ D U y * ψ (om fun V => (y V * x V).trace) = CosetSum₅ J F := by
    rw [Finset.sum_image (g := fun c : _ ⧸ J => c.out.toAdd) fun c _ c' _ e => Quotient.out_injective e]
    exact (finsum_eq_sum_of_support_subset _ fun c hc => by simpa using s1 _ (left_ne_zero_of_mul hc)).symm
  have e2 : ∀ y, bi om ψ y U * bi om ψ y x = bi om ψ y (x - -U) := fun y => by simp only [bi_comm y, sub_neg_eq_add, bi_add, mul_comm]
  rw [e1, LatticeCosetCharacter]
  split_ifs with a
  · have : (fun y => F (Multiplicative.ofAdd y₀ * y)) = fun y => bi om ψ y₀ U * bi om ψ y₀ x * if y ∈ AddSubgroup.toSubgroup (Lat D) then 1 else 0 := funext fun y => by
      simp only [F, LatticeCosetCharacter, toAdd_mul, toAdd_ofAdd, add_sub_cancel_left, ite_mul, zero_mul, e2, bi_add, mul_ite, mul_zero]
      refine if_ctx_congr Iff.rfl (fun b => ?_) fun _ => rfl
      rw [bi.eq_1 _ _ y.toAdd, E.om_trace_mul_eq_zero_of_mem_dual_lattice (u := y.toAdd) b a, ψ.map_zero_eq_one]
    rw [← (Sm_comp_mul_left J rF (Multiplicative.ofAdd y₀)).1, this, Sm_const_mul, Sm_indicator_eq_relIndex E.kf.2.2.1 (J' := J) (J := AddSubgroup.toSubgroup (Lat D)) l3 (n0 D₂), bi_comm x]
    change _ = _ * (_ * ((ConstantDivisorMatrixLattice k D₂).relIndex (Lat D) : Om))
    rw [← AddSubgroup.relIndex_mul_relIndex (ConstantDivisorMatrixLattice k D₂) (ConstantDivisorMatrixLattice k lo) _ (E.lat_mono fun _ _ => inf_le_left) (l1 _ le_rfl), Nat.cast_mul, E.idx inf_le_left,
      show (k : ℤ) ^ 2 * (lo.deg + 1 - gen) = k ^ 2 * (D₂.deg + 1 - gen) + k ^ 2 * (lo.deg - D₂.deg) by ring, zpow_add₀ E.q_ne]
    ring
  · have := mt E.mem_dual_lattice_of_forall_bi_eq_one a
    push Not at this
    obtain ⟨u, hu, h1⟩ := this
    have e3 : (fun y => F (Multiplicative.ofAdd u * y)) = fun y => bi om ψ u (x - -U) * F y := funext fun y => by
      simp only [F, LatticeCosetCharacter, toAdd_mul, toAdd_ofAdd, add_sub_assoc, add_mem_cancel_left hu, bi_add, ← e2]
      split_ifs <;> ring
    have := (Sm_comp_mul_left J rF (Multiplicative.ofAdd u)).1
    rw [e3, Sm_const_mul] at this
    rw [(mul_left_eq_self₀.1 this).resolve_left h1]; simp
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
