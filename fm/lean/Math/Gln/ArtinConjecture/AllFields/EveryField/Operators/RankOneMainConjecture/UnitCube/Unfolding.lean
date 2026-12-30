import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.IdeleTopClass
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaDefs
noncomputable section
open scoped Classical Pointwise
open Filter Topology
namespace ArtinAllFields.EF.R1Cube
open Matrix Ch ArtinAllFields.Cx Lc ArtinAllFields.Zeta ArtinAllFields.Zeta.RankOneMeasure
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K.Ad (val val_eq integralFiniteAdeles₈ ev_ext ev_idem)
variable {p n : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)} {x a : (Af K)ˣ} {y : Af K} {la F : (Af K)ˣ → R} {χ : Kˣ →* R}

variable (S) in
def nz : Set (Af K) := {y | ∀ v ∈ S, ev v y ≠ 0}

theorem mem_nz (h : ∀ v ∈ S, val v y = val v x.val) : y ∈ nz S := fun v m e => val_ne (v := v) x (by rw [← h v m, val_eq, e, map_zero])

theorem test_nz (fin : S.Finite) (x : (Af K)ˣ) : IsTest (nz S) (x • ball n S ∅) :=
  (test_mul (test_ball fin Set.finite_empty) x).of_sub fun _ h => mem_nz fun v m => ((mem_mul_ball.1 h v).2.1 m).val_eq

theorem test_shell (fin : S.Finite) (a : (Af K)ˣ) : IsTest (nz S) (shell S a) := by
  have : a • ball 0 ∅ S = shell S a := Set.ext fun y => by simp [mem_mul_ball, shell]
  exact (this ▸ test_mul (test_ball (n := 0) Set.finite_empty fin) a).of_sub fun _ h => mem_nz fun v => (h v).2

variable (K) in
def entry : Mat K 1 1 ≃ₜ Af K := (Homeomorph.funUnique (Fin 1) (Fin 1 → Af K)).trans (.funUnique _ _)

theorem nz_inv : entry K ⁻¹' nz S ⊆ {y | ∀ v ∈ S, ev v y.det ≠ 0} := fun y h v m => by rw [det_fin_one]; exact h v m

theorem test_entry {U} (t : IsTest (nz S) U) : IsTest {y | ∀ v ∈ S, ev v y.det ≠ 0} {y : Mat K 1 1 | y 0 0 ∈ U} :=
  ⟨(entry K).isCompact_preimage.2 t.1, t.2.preimage (entry K).continuous, fun _ h => nz_inv (t.3 h)⟩

theorem integ_spread' {μ : Set (Af K) → R} (h : IsDist (nz S) μ) (fin : S.Finite) (h1 : ∀ x, ∀ u ∈ lvl n S, F (x * u) = F x) (Z : Finset (Ray n S))
    (h2 : ∀ g ∉ Z, F g.out = 0) :
    IsSch (nz S) (spread S a · F) ∧ integ μ (spread S a · F) = ∑ g ∈ Z, if IsSUnit S (g.out / a) then F g.out * μ (g.out • ball n S ∅) else 0 := by
  have key (y) (g : Ray n S) : y ∈ g.out • ball n S ∅ ∧ IsSUnit S (g.out / a) ↔
      (IsUnit (idem S * y + idem Sᶜ * a.val) ∧ ∀ v ∉ S, val v y ≤ val v a.val) ∧ g = glue S a y := by
    conv_rhs => rw [← QuotientGroup.out_eq' g, QuotientGroup.eq]
    generalize g.out = x
    rw [mem_mul_ball]
    by_cases u : IsUnit (idem S * y + idem Sᶜ * a.val)
    · simp only [u, true_and, isSUnit_div, mem_lvl, ← forall_and, Units.val_mul, map_mul, map_units_inv, inv_mul_eq_one₀ (val_ne x)]
      refine forall_congr' fun v => ?_
      rw [val_eq (glue S a y).val, ev_glue u]
      have := Near.val_eq (n := n) (v := v) (x := x) (y := y)
      by_cases m : v ∈ S <;> simp +contextual [m, ← val_eq, this]
    · exact iff_of_false (fun h => u (isUnit_glue x fun v m => ((h.1 v).2.1 m).val_eq)) (by simp [u])
  have e (y) : spread S a y F = ∑ g ∈ Z, if y ∈ g.out • ball n S ∅ then (if IsSUnit S (g.out / a) then F g.out else 0) else 0 := by
    simp only [← ite_and, key]
    rw [Finset.sum_eq_single (glue S a y : Ray n S) (by simp +contextual) fun m => by simp [h2 _ m]]
    simp [spread, out_mk F h1]
  simp only [e]
  refine ⟨.sum fun g _ => .ite (test_nz fin _) _, ?_⟩
  rw [integ_sum h fun g _ => IsSch.ite (test_nz fin _) _]
  simp [integ_ite h.empty, mul_comm]

theorem integ_shell' {μ : Set (Af K) → R} (h : Kron.IsDist (nz S) μ) (fin : S.Finite) (inv : ∀ x, ∀ u ∈ lvl n S, la (x * u) = la x) (a : (Af K)ˣ) :
    IsSch (nz S) ((shell S a).indicator fun y => la (glue S a y)) ∧
    integ μ ((shell S a).indicator fun y => la (glue S a y)) = ∑ g ∈ (finite_ideal n fin a).toFinset, la g.out * μ (g.out • ball n S ∅) := by
  have := integ_spread' (a := a) (n := n) (F := fun x => if (x : Ray (K := K) 0 ∅) = a then la x else 0) h fin
    (fun x u m => by simp only [inv x u m, QuotientGroup.mk_mul_of_mem x (lvl_le m)]) (finite_ideal n fin a).toFinset (by simp +contextual)
  have k {f g : Af K → R} {r s} (h : IsSch (nz S) g ∧ integ μ g = r) (e : f = g) (e' : r = s) : IsSch (nz S) f ∧ integ μ f = s := e ▸ e' ▸ h
  refine k this (funext fun y => ?_) (Finset.sum_congr rfl fun g m => ?_)
  · rw [Set.indicator_apply, spread, ← ite_and]
    refine if_congr ?_ rfl rfl
    by_cases u : IsUnit (idem S * y + idem Sᶜ * a.val)
    · simp only [u, true_and, ideal_eq, ← forall_and]
      exact forall_congr' fun v => by by_cases m : v ∈ S <;> simp +contextual [val_eq, ev_glue u, m]
    · exact iff_of_false (fun h => u (isUnit_glue a fun v => (h v).2)) (by simp [u])
  · rw [Set.Finite.mem_toFinset, Set.mem_setOf] at m
    rw [if_pos (isSUnit_div.2 fun v _ => ideal_eq.1 m v), if_pos m]

variable [Fact p.Prime]

variable (X) in
include X in
theorem eventually_inv' (fin : S.Finite) (h : EF.Op.IsTwFn S χ la) : ∀ᶠ n in atTop, ∀ u ∈ lvl n S, ∀ x, la (x * u) = la x := by
  let H : Subgroup (Af K)ˣ := ⟨⟨⟨{u | ∀ x, la (x * u) = la x}, fun a b x => by rw [← mul_assoc, b, a]⟩, by simp⟩,
    fun {u} a x => by simpa using (a (x * u⁻¹)).symm⟩
  refine eventually_lvl fin (H.isOpen_of_mem_nhds (g := 1) ?_) fun u a e x => ?_
  · obtain ⟨T, hT⟩ := exists_classes X (isOpen_lvl (n := 0) fin)
    refine (((T.finite_toSet.image (cl X.P)).isCompact.mul (isCompact_lvl (n := 0) fin)).eventually_forall_of_forall_eventually
      (x₀ := 1) (P := fun u x => la (x * u) = la x) fun x _ => ?_).mono fun u hu x => ?_
    · filter_upwards [(h.smooth.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x),
        (h.smooth.comp_continuous continuous_snd).eventually_eq ((1 : (Af K)ˣ), x)] with z a b
      exact a.trans ((congrArg la (mul_one x)).trans b.symm)
    · obtain ⟨γ, w, a, b⟩ := hT (cl X.P x)
      have := hu (x * princ γ.det) ⟨_, ⟨_, b, rfl⟩, _, inv_mem (cl_mem a X.P), by simp [io, mul_comm]⟩
      rwa [mul_right_comm, h.princ, h.princ, ((Group.isUnit _).map χ).mul_right_inj] at this
  · rw [show u = part Sᶜ u from idele_ext fun v => by by_cases m : v ∈ S <;> simp [m, e]]
    exact h.unram x u fun v _ => (a v).1

variable (X) in
include X in
theorem exists_reps (lev : IsLev p S) : ∃ (I : Type) (_ : Fintype I) (a : I → (Af K)ˣ), (∀ x, ∃! i, ∃ γ, IsSUnit ∅ (x * princ γ / a i)) ∧ ∀ i, part S (a i) = 1 := by
  obtain ⟨N, hN⟩ : ∃ N : Subgroup (Af K)ˣ, ∀ x, x ∈ N ↔ ∃ γ, x * princ γ ∈ lvl 0 ∅ :=
    ⟨⟨⟨⟨{x : (Af K)ˣ | ∃ γ : Kˣ, x * princ γ ∈ lvl 0 ∅}, fun ⟨γ, a⟩ ⟨δ, b⟩ => ⟨γ * δ, by rw [map_mul, mul_mul_mul_comm]; exact mul_mem a b⟩⟩, 1, by simp⟩,
      fun ⟨γ, a⟩ => ⟨γ⁻¹, by rw [map_inv, ← mul_inv]; exact inv_mem a⟩⟩, fun _ => .rfl⟩
  obtain ⟨T, hT⟩ := exists_classes X (isOpen_lvl (n := 0) (Set.finite_empty (α := Pl K)))
  have : Finite (_ ⧸ N) := .of_surjective (fun t : T => QuotientGroup.mk (cl X.P t.1)) <| QuotientGroup.mk_surjective.forall.2 fun x => by
    obtain ⟨γ, u, a, b⟩ := hT (cl X.P x)
    refine ⟨⟨_, b⟩, .symm (QuotientGroup.eq.2 ((hN _).2 ⟨γ.det⁻¹, ?_⟩))⟩
    simpa [io, ← mul_assoc] using cl_mem a X.P
  have : ∀ i : _ ⧸ N, ∃ a : (Af K)ˣ, part S a = 1 ∧ ↑a = i := QuotientGroup.mk_surjective.forall.2 fun x => by
    obtain ⟨a, h, b, m, rfl⟩ := Subgroup.mem_sup.1 (mem_of_unif (n := 0) lev.1 (X.nonempty.1.mono (side_sub X lev)) ((part S).ker ⊔ N)
      (fun γ => Subgroup.mem_sup_right ((hN _).2 ⟨γ⁻¹, by simp⟩)) (fun u m => Subgroup.mem_sup_right ((hN _).2 ⟨1, by simpa using lvl_le m⟩))
      (fun v n => Subgroup.mem_sup_left (MonoidHom.mem_ker.2 (idele_ext fun w => by by_cases e : w = v <;> simp [unif, e, n]))) x)
    exact ⟨a, h, (QuotientGroup.mk_mul_of_mem _ m).symm⟩
  choose a one e using this
  refine ⟨_, .ofFinite _, a, fun x => (existsUnique_congr fun i => ?_).1 (existsUnique_eq' (a' := (x : _ ⧸ N))), one⟩
  conv_lhs => rw [← e i, QuotientGroup.eq_iff_div_mem, hN]
  refine exists_congr fun γ => ?_
  rw [mul_div_right_comm]
  exact ⟨fun h v _ => (h v).1, fun h v => ⟨h v (by simp), by simp⟩⟩

variable [Algebra ℤ_[p] R]

theorem zker_latOne_indicator_eq_spread (lev : IsLev p S) (cls : EF.Op.IsTwFn S χ la) (f : Set (GA K 1) → ℤ) (b : GA K 1) (y : Mat K 1 1) :
    f (X.zetaLattice S (cong p K 1) default (b, y)) • X.zetaKernel S (cong p K 1) stdTest la (fun a => if a ∈ latOne p S then (1 : R) else 0) (b, y) =
      spread S b.det⁻¹ (y 0 0) fun x => f (lat (ideleCongruenceSubgroup₂ p K) x) • weight X la x := by
  obtain ⟨b, rfl⟩ := scl_surjective b
  have ie (y y' : Mat K 1 1) : idem S • y = idem S • y' ↔ ∀ v ∈ S, ev v (y 0 0) = ev v (y' 0 0) :=
    ⟨fun e v m => by simpa [ev_idem, m] using congrArg (fun y : Mat K 1 1 => ev v (y 0 0)) e,
      fun h => Matrix.ext fun i j => ev_ext fun v => by simp +contextual [ev_idem, Subsingleton.elim i 0, Subsingleton.elim j 0, h]⟩
  have mm (y y' : Mat K 1 1) : (y * y') 0 0 = y 0 0 * y' 0 0 := by simp [Matrix.mul_apply]
  rw [det_scalar₂, spread, Side.zetaKernel]
  by_cases u : IsUnit (idem S * y 0 0 + idem Sᶜ * b⁻¹.val)
  swap
  · rw [if_neg fun h => u h.1, finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => u ?_, smul_zero]
    rw [ie, ← scalar_det₂ x.out, rankOneScalar_apply] at e
    generalize GeneralLinearGroup.det x.out = x at e
    exact isUnit_glue (x * b⁻¹) fun v m => congrArg Valued.v (show ev v _ = ev v _ by simp [e v m, mm])
  have z1 (v) (m : v ∈ S) : ev v (y 0 0) = ev v (glue S b⁻¹ (y 0 0)).val := by rw [ev_glue u, if_pos m]
  have z2 (v) (m : v ∉ S) : evU v (glue S b⁻¹ (y 0 0)) = (evU v b)⁻¹ := Units.ext (by simp [val_evalUnits, ev_glue u, m])
  generalize glue S b⁻¹ (y 0 0) = z at z1 z2
  have ie' (x w : (Af K)ˣ) : idem S • (y * (scale₃ x).val) = idem S • (scale₃ w).val ↔ ∀ v ∈ S, evU v w = evU v x * evU v z := by
    simp +contextual [ie, mm, z1, Units.ext_iff, val_evalUnits, mul_comm, eq_comm]
  have ue (x w : (Af K)ˣ) : x = w ↔ ∀ v, evU v x = evU v w := ⟨fun e _ => by rw [e], idele_ext⟩
  have l : X.zetaLattice S (cong p K 1) default (scale₃ b, y) = lat (ideleCongruenceSubgroup₂ p K) z := Set.ext <| scl_surjective.forall.2 fun x => by
    have (w : (Af K)ˣ) : (∀ v ∈ S, evU v w = evU v x * evU v z) ∧ part Sᶜ x = part Sᶜ (b * w) ↔ w = x * z := by
      simp only [ue, ← forall_and]
      refine forall_congr' fun v => ?_
      by_cases m : v ∈ S <;> simp [m, z2, eq_mul_inv_iff_mul_eq]
      rw [mul_comm, eq_comm]
    simp only [Side.zetaLattice, show (default : SubspaceFlagVertex K 1).g = 1 from rfl, map_one, one_mul, Set.mem_setOf, scl_surjective.exists, ie', ← map_mul scale₃, part_scalar_comm,
      scl_injective.eq_iff, this, exists_eq_right, lat, det_scalar₂]
    rfl
  have k (x : (Af K)ˣ) : (scale₃ x : GA K 1 ⧸ (cong p K 1).map (part Sᶜ)) = scale₃ (b * z) ↔
      (∀ v ∈ S, evU v x = evU v b * evU v z) ∧ scale₃ x ∈ latOne p S := by
    rw [eq_comm, QuotientGroup.eq, Subgroup.mem_map, scl_surjective.exists]
    simp only [eq_inv_mul_iff_mul_eq, latOne, Subgroup.mem_comap, part_scalar_comm, ← map_mul scale₃, scl_injective.eq_iff]
    refine ⟨?_, fun h => ⟨_, h.2, idele_ext fun v => by by_cases m : v ∈ S <;> simp [m, z2, h.1]⟩⟩
    rintro ⟨w, h, rfl⟩
    rw [show part Sᶜ (b * z * part Sᶜ w) = part Sᶜ w from idele_ext fun v => by by_cases m : v ∈ S <;> simp [m, z2], ← part_scalar_comm]
    exact ⟨by simp +contextual, part_mem_cong _ h⟩
  rw [l, ← smul_ite_zero, finsum_eq_single _ (scale₃ (b * z) : GA K 1 ⧸ (cong p K 1).map (part Sᶜ))]
  · obtain ⟨x, e⟩ := scl_surjective (scale₃ (b * z) : GA K 1 ⧸ (cong p K 1).map (part Sᶜ)).out
    obtain ⟨h1, h2⟩ := (k x).1 (by rw [e, QuotientGroup.out_eq'])
    have h3 := (mem_latOne lev).1 h2
    have a1 : X.cls (scale₃ b) / X.cls (scale₃ x) * part Sᶜ x = cl X.P z := idele_ext fun v => by
      simp only [map_mul, map_div, evalUnits_cls, ← evalUnits_det, det_scalar₂]
      by_cases m : v ∈ S
      · by_cases k : v ∈ X.P <;> simp [m, k, h1]
      · simp [m, z2, Set.notMem_subset (side_sub X lev) m]
    have a2 : X.orientationGenerator R (scale₃ b) (scale₃ x) = eps p X.P R z⁻¹ := congrArg Units.val <| eps_congr fun v m => by
      simp only [pow_one, map_div, evalUnits_cls, ← evalUnits_det, det_scalar₂]; simp [m, h1 v (side_sub X lev m)]
    rw [← e, if_pos ((ie' _ _).2 h1).symm, if_pos h2, ← cls.unram _ x h3, a1, a2, stdTest, smul_eq_mul, mul_one, mul_boole]
    refine congrArg _ (if_congr ?_ rfl rfl)
    simp only [Fin.forall_fin_one, Matrix.smul_apply, mm, ← map_inv, rankOneScalar_apply, u, true_and]
    refine forall_congr' fun v => ?_
    have : val v (idem Sᶜ) = if v ∈ S then 0 else 1 := by by_cases m : v ∈ S <;> simp [val_eq, ev_idem, m]
    by_cases m : v ∈ S
    · simp [this, m]
    · simp [this, m, h3 v m, ← le_mul_inv_iff₀ (zero_lt_iff.2 (val_ne b))]
  · intro g ne
    obtain ⟨x, e⟩ := scl_surjective g.out
    rw [← QuotientGroup.out_eq' g, ← e, Ne, k, ← ie'] at ne
    rw [← e]
    exact ite_eq_right_iff.2 fun a => by rw [if_neg fun h => ne ⟨a.symm, h⟩, smul_zero]

end ArtinAllFields.EF.R1Cube
