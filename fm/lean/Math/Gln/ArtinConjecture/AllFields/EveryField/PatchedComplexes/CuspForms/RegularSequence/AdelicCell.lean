import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.RegularSequence.IwahoriCell
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.IwahoriFactorization
import Gln.ArtinConjecture.AllFields.Lifts.PrincipalSeries.TensorProduct.CoefficientSplitting
noncomputable section
open scoped Classical
open Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL prodGL transl transl_single)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
open Top.InductionDescent₂
open GaloisLifts.Classicality₂.ClassicalControl (upU mem_upperUnipotent_iff₂ val_diag integralGL_eq_maxCompact loc_mem)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {v : Pl K} {S : Finset (Pl K)} {r : Pl K → ℕ}

def ord (u : (Fv K v)ˣ) : ℤ := -WithZero.log (Valued.v u.1)

theorem ord_mul (a b : (Fv K v)ˣ) : ord (a * b) = ord a + ord b := by
  rw [ord, Units.val_mul, map_mul, WithZero.log_mul (by simp) (by simp), neg_add]; rfl

theorem ord_pow (a : (Fv K v)ˣ) (n : ℕ) : ord (a ^ n) = n * ord a := by simp [ord]

theorem ord_le {a b : (Fv K v)ˣ} : ‖a.1‖ ≤ ‖b.1‖ ↔ ord b ≤ ord a := by
  rw [ord, ord, neg_le_neg_iff, WithZero.log_le_log (by simp) (by simp), ← div_le_one₀ b.norm_pos, ← norm_div, Loc.IwahoriCompletions.norm_le_one, map_div₀,
    div_le_one₀ (by simp [zero_lt_iff])]

theorem ord_zero {a : (Fv K v)ˣ} : ord a = 0 ↔ ‖a.1‖ = 1 := by
  rw [← norm_one (α := Fv K v), ← Units.val_one, le_antisymm_iff, le_antisymm_iff, ord_le, ord_le, and_comm]; simp [ord]

theorem ord_onto (v : Pl K) (n : ℤ) : ∃ u : (Fv K v)ˣ, ord u = n := by
  obtain ⟨x, h⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-n))
  exact ⟨.mk0 x (Valued.v.ne_zero_iff.1 (h.trans_ne WithZero.exp_ne_zero)), by simp [ord, h]⟩

def tau (v : Pl K) (i : Fin N) : (Fv K v)ˣ := (ord_onto v (i + 1)).choose

theorem ord_tau (i : Fin N) : ord (tau v i) = i + 1 := (ord_onto v _).choose_spec

theorem tau_le {i j : Fin N} : ‖(tau v i).1‖ ≤ ‖(tau v j).1‖ ↔ j ≤ i := by rw [ord_le, ord_tau, ord_tau]; omega

theorem contract (t : Fin N → (Fv K v)ˣ) (B : Fin N → Fin N → ℝ) {W : Set (GL (Fin N) (Fv K v))} (hW : W ∈ 𝓝 1) : ∀ᶠ n : ℕ in atTop, ∀ x : GL (Fin N) (Fv K v),
    (∀ i j, ‖(x.1 - 1) i j‖ ≤ B i j) → (∀ i j, ‖(t j).1‖ ≤ ‖(t i).1‖ → (x.1 - 1) i j = 0) → Loc.diag (t ^ n) * x * (Loc.diag (t ^ n))⁻¹ ∈ W := by
  obtain ⟨m, sub, hm⟩ := ((IwahoriCellEigenvector.small hW).and (eventually_gt_atTop 0)).exists
  have pos := pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v)) m
  have : ∀ᶠ n : ℕ in atTop, ∀ i j, ‖(t i).1‖ < ‖(t j).1‖ → (‖(t i).1‖ / ‖(t j).1‖) ^ n * B i j ≤ (SymplecticTransfer.qv v)⁻¹ ^ m := by
    simp only [eventually_all]
    exact fun i j h => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (t j).norm_pos).2 h)).mul_const _).eventually_le_const (by rwa [zero_mul])
  refine this.mono fun n hn x le z => sub _ ((IwahoriCellEigenvector.mem hm).2 fun i j => ?_)
  rw [show ((Loc.diag (t ^ n) * x * (Loc.diag (t ^ n))⁻¹).1 - 1) i j = ((t i).1 / t j) ^ n * (x.1 - 1) i j by
    simp only [← map_inv, Units.val_mul, val_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm]
    by_cases e : i = j <;> simp [e, div_eq_mul_inv, mul_pow], norm_mul, norm_pow, norm_div]
  obtain h | h := lt_or_ge ‖(t i).1‖ ‖(t j).1‖
  · exact (mul_le_mul_of_nonneg_left (le i j) (by positivity)).trans (hn i j h)
  · rw [z i j h, norm_zero, mul_zero]; exact pos.le

def incl : (∀ v : S, GL (Fin N) (Fv K v)) →* GLa K N :=
  MonoidHom.noncommPiCoprod (fun v : S => localToAdelicGL v.1) fun v w ne x y => by
    have := comm_loc (cmp_loc_ne (Subtype.val_injective.ne ne.symm) x) y
    exact this

theorem incl_single (v : S) (x : GL (Fin N) (Fv K v)) : incl (Pi.mulSingle v x) = localToAdelicGL v.1 x := MonoidHom.noncommPiCoprod_mulSingle ..

theorem cmp_incl (v : S) (x : ∀ v : S, GL (Fin N) (Fv K v)) : localComponentGL v.1 (incl x) = x v := by
  refine DFunLike.congr_fun (MonoidHom.pi_ext fun w y => ?_ : (localComponentGL v.1).comp incl = Pi.evalMonoidHom (fun v : S => GL (Fin N) (Fv K v)) v) x
  obtain rfl | ne := eq_or_ne v w
  · simp [incl_single, cmp_loc]
  · simp [incl_single, cmp_loc_ne (Subtype.val_injective.ne ne), ne]

theorem cmp_off (h : v ∉ S) (x : ∀ v : S, GL (Fin N) (Fv K v)) : localComponentGL v (incl x) = 1 := by
  refine DFunLike.congr_fun (MonoidHom.pi_ext fun w y => ?_ : (localComponentGL v).comp (incl (S := S) (N := N)) = 1) x
  simp [incl_single, cmp_loc_ne (ne_of_mem_of_not_mem w.2 h).symm]

theorem cont_incl : Continuous (incl (S := S) (N := N)) := by
  suffices ∀ s : Finset S, Continuous fun x => incl (N := N) (s.piecewise x 1) by simpa only [Finset.piecewise_univ] using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert v s n ih =>
    refine (((GaloisLifts.Fn.TensorCompactInduction.cont_loc v.1).comp (continuous_apply v)).mul ih).congr fun x => ?_
    show localToAdelicGL v.1 (x v) * incl _ = _
    rw [← incl_single, ← map_mul]
    refine congrArg _ (funext fun w => ?_)
    obtain rfl | ne := eq_or_ne w v <;> simp [Finset.piecewise, *]

variable (N S) in
abbrev Tor : Type := ∀ v : S, Fin N → (Fv K v)ˣ

def tor : Tor N S →* GLa K N := incl.comp (.mk' (fun t v => Loc.diag (t v)) fun _ _ => funext fun _ => map_mul ..)

theorem cmp_tor (v : S) (t : Tor N S) : localComponentGL v.1 (tor t) = Loc.diag (t v) := cmp_incl ..

theorem tor_off (h : v ∉ S) (t : Tor N S) : localComponentGL v (tor t) = 1 := cmp_off h _

variable (S) in
theorem ext_at {g h : GLa K N} (a : ∀ v : S, localComponentGL v.1 g = localComponentGL v.1 h) (b : ∀ v ∉ S, localComponentGL v g = localComponentGL v h) : g = h :=
  gl_ext fun v => if m : v ∈ S then a ⟨v, m⟩ else b v m

theorem tor_single (v : S) (t : Fin N → (Fv K v)ˣ) : tor (Pi.mulSingle v t) = localToAdelicGL v.1 (Loc.diag t) := by
  refine (congrArg incl (funext fun w => ?_)).trans (incl_single v _)
  obtain rfl | ne := eq_or_ne w v <;> simp [*]

variable (N r) in
abbrev lv : Subgroup (GLa K N) := prodGL fun w => PrincipalCongruenceSubgroup₆ w N (r w)

variable (N S) in
def uni : Subgroup (GLa K N) := (⨅ v : S, upU.comap (localComponentGL v.1)) ⊓ ⨅ v ∉ S, (Loc.maxCompact _ _).comap (localComponentGL v)

theorem mem_uni {g : GLa K N} : g ∈ uni N S ↔ (∀ v : S, localComponentGL v.1 g ∈ upU) ∧ ∀ v ∉ S, localComponentGL v g ∈ Loc.maxCompact _ _ := by
  simp only [uni, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem transl_dbl (m : ℕ) (x) (f : GLa K N → ℂ) (g) : transl ℂ (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N m) x) f g = hs (PrincipalCongruenceSubgroup₆ v N m) x fun y => f (g * localToAdelicGL v y) := by
  simp only [ArithmeticGroupCohomology.dbl, hs, IwahoriCellEigenvector.sum_eq, map_sum, LinearMap.sum_apply, Finset.sum_apply, transl_single, one_smul]

variable (lev : ∀ v, 0 < r v ↔ v ∈ S)
include lev

theorem km_eq_maxCompact_of_not_mem (h : v ∉ S) : PrincipalCongruenceSubgroup₆ v N (r v) = Loc.maxCompact _ _ := by rw [Nat.eq_zero_of_not_pos (mt (lev v).1 h), IwahoriCellEigenvector.zero, integralGL_eq_maxCompact]

theorem mem_principalLevel_iff₃ {g : GLa K N} : g ∈ lv N r ↔ (∀ v : S, localComponentGL v.1 g ∈ PrincipalCongruenceSubgroup₆ v.1 N (r v)) ∧ ∀ v ∉ S, localComponentGL v g ∈ Loc.maxCompact _ _ :=
  Subgroup.mem_iInf.trans ⟨fun h => ⟨fun v => h v, fun v n => (km_eq_maxCompact_of_not_mem lev n).le (h v)⟩, fun h v => if m : v ∈ S then h.1 ⟨v, m⟩ else (km_eq_maxCompact_of_not_mem lev m).ge (h.2 v m)⟩

theorem incl_mem {x : ∀ v : S, GL (Fin N) (Fv K v)} : incl x ∈ lv N r ↔ ∀ v : S, x v ∈ PrincipalCongruenceSubgroup₆ v.1 N (r v) := by
  simp +contextual only [mem_principalLevel_iff₃ lev, cmp_incl, cmp_off, not_false_eq_true, one_mem, implies_true, and_true]

theorem tor_mem {t : Tor N S} : tor t ∈ lv N r ↔ ∀ v : S, Loc.diag (t v) ∈ PrincipalCongruenceSubgroup₆ v.1 N (r v) := incl_mem lev

theorem isOpen_principalLevel₂ : IsOpen (lv N r : Set (GLa K N)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have : ∀ᶠ g : GLa K N in 𝓝 1, ∀ v : S, localComponentGL v.1 g ∈ PrincipalCongruenceSubgroup₆ v.1 N (r v) := eventually_all.2 fun v => (IwahoriCellEigenvector.isOpen.preimage (continuous_cmp v.1)).mem_nhds (by simp)
  filter_upwards [this, isOpen_Kf.mem_nhds (one_mem _)] with g a b
  exact (mem_principalLevel_iff₃ lev).2 ⟨a, fun v _ => mem_Kf.1 b v⟩

theorem conj_mem_principalLevel {u} (hu : u ∈ uni N S) {t : Tor N S} (h : ∀ v : S, (Loc.diag (t v))⁻¹ * localComponentGL v.1 u * Loc.diag (t v) ∈ PrincipalCongruenceSubgroup₆ v.1 N (r v)) : (tor t)⁻¹ * u * tor t ∈ lv N r :=
  (mem_principalLevel_iff₃ lev).2 ⟨fun v => by simpa only [map_mul, map_inv, cmp_tor] using h v, fun v n => by simpa [tor_off n] using (mem_uni.1 hu).2 v n⟩

variable (N) in
def cell : Cell (Tor N S) (lv N r) where
  L := (Subgroup.pi .univ fun v : S => PrincipalCongruenceSubgroup₆ v.1 N (r v) ⊓ lowerUnitriangular _ N).map incl
  U := uni N S
  d := tor
  τ v := tau v.1
  op := isOpen_principalLevel₂ lev
  cpt := AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_principalLevel₂ lev)) fun g h =>
    mem_Kf.2 fun v => integralGL_eq_maxCompact.le (IwahoriCellEigenvector.le_max (Subgroup.mem_iInf.1 h v))
  le := Subgroup.map_le_iff_le_comap.2 fun x h => (incl_mem lev).2 fun v => (h v trivial).1
  norm t u h := by
    refine mem_uni.2 ⟨fun v => ?_, fun v n => by simpa [tor_off n] using (mem_uni.1 h).2 v n⟩
    obtain ⟨a, b⟩ := mem_upperUnipotent_iff₂.1 ((mem_uni.1 h).1 v)
    simp only [← map_inv, map_mul, cmp_tor, mem_upperUnipotent_iff₂, Units.val_mul, val_diag]
    exact ⟨fun i j h => by simp [a h], by simp [b]⟩
  uniq t u h := by
    rintro ⟨x, hx, e⟩
    have U (v) := mem_upperUnipotent_iff₂.1 ((mem_uni.1 h).1 v)
    have E (v : S) (i j) : (x v).1 i j = (localComponentGL v.1 u).1 i j * t v j := by
      rw [← cmp_incl v x, e, map_mul, cmp_tor, Units.val_mul, val_diag, Matrix.mul_diagonal]
    obtain rfl : x = 1 := funext fun v => Units.ext (Matrix.ext fun i j => by
      obtain c | rfl | c := lt_trichotomy i j
      · simpa [c.ne] using (hx v trivial).2.1 i j c
      · simpa using (hx v trivial).2.2 i
      · simp [E, (U v).1 c, c.ne'])
    obtain rfl : t = 1 := funext fun v => funext fun i => Units.ext (by simpa [(U v).2] using (E v i i).symm)
    simpa using e.symm
  fac j h := by
    choose u hu t ht l hl e using fun v : S => IwahoriCellEigenvector.exists_upper_diag_lower_decomposition ((lev v).2 v.2) (((mem_principalLevel_iff₃ lev).1 h).1 v)
    refine ⟨j * (incl l)⁻¹ * (tor t)⁻¹, mem_uni.2 ⟨fun v => ?_, fun v n => ?_⟩, t, (tor_mem lev).2 ht, incl l, ⟨l, fun v _ => hl v, rfl⟩, by group⟩
    · simpa [cmp_incl, cmp_tor, e] using (hu v).2
    · simpa [cmp_off n, tor_off n] using ((mem_principalLevel_iff₃ lev).1 h).2 v n
  low W hW := by
    have := (cont_incl (S := S)).tendsto' 1 1 (map_one _) hW
    rw [mem_map, nhds_pi, Filter.mem_pi] at this
    obtain ⟨I, -, V, hV, sub⟩ := this
    filter_upwards [eventually_all.2 fun v : S => contract (tau v.1) (fun _ _ => (SymplecticTransfer.qv v.1)⁻¹ ^ r v) (hV v)]
    rintro n hn _ ⟨x, hx, rfl⟩
    rw [tor, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
    refine sub fun v _ => hn v (x v) ((IwahoriCellEigenvector.mem ((lev v).2 v.2)).1 (hx v trivial).1) fun i j h => ?_
    obtain rfl | c := (tau_le.1 h).eq_or_lt
    · simp [(hx v trivial).2.2 i]
    · simp [c.ne, (hx v trivial).2.1 i j c]
  up u hu := by
    filter_upwards [eventually_all.2 fun v : S => contract (tau v.1)⁻¹ (fun i j => ‖((localComponentGL v.1 u).1 - 1) i j‖) ((IwahoriCellEigenvector.isOpen (r := r v)).mem_nhds (one_mem _))] with n hn
    refine conj_mem_principalLevel lev hu fun v => ?_
    obtain ⟨a, b⟩ := mem_upperUnipotent_iff₂.1 ((mem_uni.1 hu).1 v)
    simpa using hn v (localComponentGL v.1 u) (fun _ _ => le_rfl) fun i j h => by
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_le_inv₀ (Units.norm_pos _) (Units.norm_pos _)] at h
      obtain rfl | c := (tau_le.1 h).eq_or_lt
      · simp [b]
      · simp [c.ne', a c]

theorem isCellTranslationOperator_mulSingle (v : S) {t : Fin N → (Fv K v)ˣ} (ht : Antitone fun i => ‖(t i).1‖) {P : Module.End ℂ (Fn (lv N r))}
    (hP : ∀ F, (P F).1 = transl ℂ (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (PrincipalCongruenceSubgroup₆ v.1 N (r v)) (Loc.diag t)) F.1) : (cell N lev).IsCellTranslationOperator P (Pi.mulSingle v t) := by
  have hr (v : S) := (lev v).2 v.2
  have dom (w : S) : Antitone fun i => ‖((Pi.mulSingle v t : Tor N S) w i).1‖ := by
    obtain rfl | ne := eq_or_ne w v
    exacts [by simpa using ht, by simpa [ne] using antitone_const]
  have E : (cell N lev).d _ = _ := tor_single v t
  generalize (Pi.mulSingle v t : Tor N S) = s at dom E
  obtain ⟨I, _, a, R, e⟩ := (IwahoriCellEigenvector.pos (hr v) ht).exists_reps
  refine Cell.isCellTranslationOperator_of_cosets ?_ (fun u hu m => conj_mem_principalLevel lev hu fun w => IwahoriCellEigenvector.conj_up (hr w) (dom w) (((mem_principalLevel_iff₃ lev).1 m).1 w) (mem_upperUnipotent_iff₂.1 ((mem_uni.1 hu).1 w)).1)
    (fun i => localToAdelicGL v.1 (a i * Loc.diag t)) (fun i => ⟨localToAdelicGL v.1 (a i), loc_mem (R.mem i).1, by rw [E, map_mul, inv_mul_cancel]; exact one_mem _⟩) (fun l hl => ?_) fun F g => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(fun w => Loc.diag (s w)) * x * (fun w => Loc.diag (s w))⁻¹, fun w m => ⟨(IwahoriCellEigenvector.pos (hr w) (dom w)).con _ (hx w m).1 (hx w m).2,
      ((IwahoriCellEigenvector.pos (hr w) (dom w)).norm _).2 (hx w m).2⟩, by rw [map_mul, map_mul, map_inv]; rfl⟩
  · have m (x y) : localToAdelicGL v.1 x * l * localToAdelicGL v.1 y ∈ lv N r ↔ x * localComponentGL v.1 l * y ∈ PrincipalCongruenceSubgroup₆ v.1 N (r v) := by
      refine Subgroup.mem_iInf.trans ⟨fun h => by simpa [cmp_loc] using h v, fun h w => ?_⟩
      obtain rfl | ne := eq_or_ne w v.1
      · simpa [cmp_loc] using h
      · simpa [cmp_loc_ne ne] using Subgroup.mem_iInf.1 ((cell N lev).le hl) w
    simp only [E, ← map_inv (localToAdelicGL v.1), ← mul_assoc, m]
    obtain ⟨x, hx, rfl⟩ := hl
    simpa only [cmp_incl, mul_assoc] using R.ex _ (hx v trivial)
  · rw [hP, transl_dbl]
    exact e _ fun x k m => by rw [map_mul, ← mul_assoc]; exact mem_fn.1 F.2 _ _ (loc_mem m)

end ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
