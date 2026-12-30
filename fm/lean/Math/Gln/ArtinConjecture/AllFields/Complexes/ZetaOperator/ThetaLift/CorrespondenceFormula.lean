import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter
attribute [-simp] coe_units_inv
variable {p n N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)}
  {y : Mat K (n + 1) n} {a g : GA K (n + 1)} {x x' : GA K n}

theorem mul_part (A : Mat K n N) (x : GA K n) : idem S • (A * (part S x).val) = idem S • (A * x.val) := by
  rw [← Matrix.mul_smul, part_eq_iff.1 (show part S (part S x) = part S x by simp [part_part]), Matrix.mul_smul]
theorem part_mul (A : Mat K N n) (x : GA K n) : idem S • ((part S x).val * A) = idem S • (x.val * A) := by
  rw [← Matrix.smul_mul, part_eq_iff.1 (show part S (part S x) = part S x by simp [part_part]), Matrix.smul_mul]

theorem mem_congruenceAwayFromPlaces : x ∈ congruenceAwayFromPlaces p n S ↔ part S x = 1 ∧ x ∈ lat p n S :=
  ⟨by rintro ⟨u, m, rfl⟩; exact ⟨by simp [part_part], part_mem_cong _ (part_mem_cong _ m)⟩,
    fun h => ⟨_, h.2, by simpa [part_part, h.1] using part_mul_compl S x⟩⟩
theorem part_lat (x : GA K n) : part S x ∈ lat p n S := by simp [lat, part_part]
theorem quotient_congruenceAwayFromPlaces_eq : (x : GA K n ⧸ congruenceAwayFromPlaces p n S) = x' ↔ part S x = part S x' ∧ (x : GA K n ⧸ lat p n S) = x' := by
  simp [QuotientGroup.eq, mem_congruenceAwayFromPlaces, inv_mul_eq_one, -Subgroup.mem_map]
theorem mk_mix : ((mix S (x, x') : GA K n) : GA K n ⧸ lat p n S) = x' := by simp [QuotientGroup.eq, lat, Tr.part_mix']

def top : Mat K (n + 1) n := (1 : Mat K (n + 1) (n + 1)).submatrix Fin.castSucc id
theorem top_mul (A : Mat K N (n + 1)) (i j) : ((top : Mat K (n + 1) n) * A) i j = A i.castSucc j := congrFun₂ A.one_mul i.castSucc j

variable (S) in
def Base (y : Mat K (n + 1) n) (g : GA K (n + 1)) : Prop := idem S • (y * g.val) = idem S • top
variable (S) in
def pb (w : Fin n → Af K) (m : GA K n × GA K 1) : GA K (n + 1) := part S (rad true w * levi m)

theorem exists_parabolic_mul (w w' : Fin n → Af K) (m m') : ∃ u, pb S w m * pb S w' m' = pb S u (m * m') := ⟨_, by rw [pb, pb, ← map_mul, Blk.par_mul]; rfl⟩
theorem pb_inv (w : Fin n → Af K) (m) : ∃ u, (pb S w m)⁻¹ = pb S u m⁻¹ := ⟨_, by rw [pb, ← map_inv, Blk.par_inv]; rfl⟩
theorem exists_pb_eq_part_levi_mul_pb (w : Fin n → Af K) (m) (t) : ∃ u, pb S w m = part S (levi (1, t)) * pb S u (m.1, t⁻¹ * m.2) :=
  (exists_parabolic_mul (S := S) 0 w (1, t)⁻¹ m).imp fun u e => eq_mul_of_inv_mul_eq (by
    rw [pb, rad_zero, one_mul, map_inv, map_inv] at e; simpa [Prod.mul_def] using e)

theorem base_gen {w t} : Base S y (a * (pb S w (x, t))⁻¹) ↔
    Tr.Rel S ((y * a.val).submatrix id Fin.castSucc) x ∧ idem S • ((y * a.val) · (.last n)) = idem S • (w · * t.val 0 0) := by
  rw [Base, pb, ← map_inv, Units.val_mul, ← Matrix.mul_assoc, mul_part]
  generalize y * a.val = A
  have := (rad true w * levi (x, t)).invertible
  rw [← Matrix.smul_mul, coe_units_inv, Matrix.mul_inv_eq_iff_eq_mul_of_invertible, Matrix.smul_mul]
  simp only [Tr.Rel, ← Matrix.ext_iff, Matrix.smul_apply, top_mul, Fin.forall_fin_succ', forall_and]
  simp [funext_iff, Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem base_iff {w} : Base S y (a * (pb S w (x, 1))⁻¹) ↔
    Tr.Rel S ((y * a.val).submatrix id Fin.castSucc) x ∧ idem S • ((y * a.val) · (.last n)) = idem S • w := by simp [base_gen]
theorem base_iff' : Base S y g ↔ Tr.Rel S ((y * g.val).submatrix id Fin.castSucc) 1 ∧ idem S • ((y * g.val) · (.last n)) = idem S • 0 := by
  rw [← base_iff]; simp [pb, Prod.mk_one_one]
theorem Base.tor (h : Base S y g) (t) : Base S y (g * part S (levi (1, t))) := by
  have := (base_gen (w := 0) (t := t⁻¹)).2 ⟨(base_iff'.1 h).1, (base_iff'.1 h).2.trans (congrArg _ (funext fun _ => (zero_mul _).symm))⟩
  rwa [pb, rad_zero, one_mul, ← map_inv, ← map_inv, Prod.inv_mk, inv_inv, inv_one] at this

variable (R S) in
def testElement (x : GA K n) (y : Mat K N n) (g : GA K N) : R := stdTest (idem Sᶜ • (x⁻¹.val * y * g.val))

theorem tst_mul_mul_of_mem_lat {u v} (hu : u ∈ lat p n S) (hv : v ∈ lat p _ S) : testElement R S (x * u) y (g * v) = testElement R S x y g := by
  have key (x g) {u v} (hu : u ∈ lat p n S) (hv : v ∈ lat p (n + 1) S) (h : ∀ i j, (idem Sᶜ • ((x⁻¹ : GA K n).val * y * Units.val (g : GA K (n + 1)))) i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) (i j) :
      (idem Sᶜ • ((x * u)⁻¹.val * y * (g * v).val)) i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
    rw [show (x * u)⁻¹.val * y * (g * v).val = u⁻¹.val * (x⁻¹.val * y * g.val) * v.val by simp [Matrix.mul_assoc],
      ← mul_part, ← Matrix.smul_mul, ← part_mul, ← Matrix.mul_smul]
    exact sum_mem fun _ _ => mul_mem (sum_mem fun _ _ => mul_mem (entry_mem_integers_of_mem_cong (p := p) ((lat p n S).inv_mem hu) _ _) (h _ _)) (entry_mem_integers_of_mem_cong (p := p) hv _ _)
  exact if_congr ⟨fun h => by simpa only [mul_inv_cancel_right] using key _ _ (inv_mem hu) (inv_mem hv) h, key x g hu hv⟩ rfl rfl
theorem tst_mul_right_of_mem_lat {v} (hv : v ∈ lat p _ S) : testElement R S x y (g * v) = testElement R S x y g := by simpa using tst_mul_mul_of_mem_lat (x := x) (one_mem _) hv
theorem tst_mul_part (v) : testElement R S x y (g * part S v) = testElement R S x y g := tst_mul_right_of_mem_lat (p := 1) (part_lat v)

theorem isLocallyConstant_tst (x : GA K n) : IsLocallyConstant fun z : Mat K N n × GA K N => testElement R S x z.1 z.2 := by
  have c : Continuous fun z : Mat K N n × GA K N => idem Sᶜ • (x⁻¹.val * z.1 * z.2.val) :=
    ((continuous_const.matrix_mul continuous_fst).matrix_mul (Units.continuous_val.comp continuous_snd)).const_smul (idem Sᶜ)
  have o : IsClopen ((ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)).matrix : Set (Mat K N n)) := ⟨ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix.isClosed, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix⟩
  convert (LocallyConstant.charFn R o).2.comp_continuous c using 2
  simp only [testElement, stdTest, Function.comp, LocallyConstant.toFun_eq_coe, LocallyConstant.coe_charFn, Set.indicator, Set.mem_matrix, SetLike.mem_coe, Pi.one_apply]

section
variable (p R S) (Φ : GA K (n + 1) → GA K n → W)
def tm (a : GA K (n + 1)) (y : Mat K (n + 1) n) (x : GA K n) : W :=
  if idem S • x.val = idem S • (y * a.val).submatrix id Fin.castSucc then testElement R S x y a • Φ (a * (pb S ((y * a.val) · (.last n)) (x, 1))⁻¹) x else 0
def kr (y : Mat K (n + 1) n) (a : GA K (n + 1)) : W := ∑ᶠ x : GA K n ⧸ congruenceAwayFromPlaces p n S, tm R S Φ a y x.out
def sm (y : Mat K (n + 1) n) (g : GA K (n + 1)) (x : GA K n) : W := ∑ᶠ l : GA K n ⧸ lat p n S, testElement R S l.out y g • Φ g (mix S (x, l.out))

variable {R} in
structure Good (π : Submodule R (GA K n → W)) (ω : GA K 1 →* R) : Prop where
  mem : ∀ g, Φ g ∈ coef S (cong p K n) π
  off : ∀ u ∈ cong p K _, ∀ g, Φ (g * part Sᶜ u) = Φ g
  tor : ∀ g t, Φ (g * part S (levi (1, t))) = ω t⁻¹ • Φ g
  left : ∀ᶠ u in 𝓝 1, ∀ g, Φ (u * g) = Φ g
  cpt : ∃ C, IsCompact C ∧ ∀ g x, Φ g x ≠ 0 → ∃ t, g * part S (levi (1, t)) ∈ C
  fin : ∃ T : Finset (GA K n ⧸ lat p n S), ∀ g x, Φ g x ≠ 0 → ↑x ∈ T
end

variable {Φ Φ' : GA K (n + 1) → GA K n → W} {π : Submodule R (GA K n → W)} {ω : GA K 1 →* R}

theorem kernel_mul_left₂ (u : GA K (n + 1)) : kr p R S Φ y (u * a) = kr p R S (fun g => Φ (u * g)) (y * u.val) a := by
  simp only [kr, tm, testElement, Units.val_mul, Matrix.mul_assoc, mul_assoc]

theorem exists_rel_of_kr_ne_zero (h : kr p R S Φ y a ≠ 0) : ∃ x, Tr.Rel S ((y * a.val).submatrix id Fin.castSucc) x ∧ testElement R S x y a ≠ 0 ∧
    Φ (a * (pb S ((y * a.val) · (.last n)) (x, 1))⁻¹) x ≠ 0 :=
  let ⟨_, h⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  let ⟨e, h⟩ := ite_ne_right_iff.1 h
  ⟨_, e.symm, left_ne_zero_of_smul h, right_ne_zero_of_smul h⟩

theorem exists_near {Z : Type} {l : Filter Z} {A : Z → Mat K n n} {A₀} (fin : S.Finite) (t : Tendsto A l (𝓝 A₀)) (r : Tr.Rel S A₀ 1) :
    ∃ L : Z → GA K n, Tendsto L l (𝓝 1) ∧ ∀ᶠ z in l, Tr.Rel S (A z) (L z) := by
  obtain ⟨L, k, rel⟩ := Tr.exists_lift (N := n) fin
  obtain ⟨L', e⟩ : ∃ L' : Mat K n n → GA K n, ∀ A : invOn n S, L' A = part S (L A) :=
    ⟨fun A => if m : A ∈ invOn n S then part S (L ⟨A, m⟩) else 1, fun A => dif_pos A.2⟩
  have o := (Tr.isOpen_invOn fin).mem_nhds r.invOn
  have k' : ContinuousOn L' (invOn n S) := continuousOn_iff_continuous_restrict.2 (((continuous_part S).comp k).congr fun A => (e A).symm)
  have t' := (k'.continuousAt o).tendsto.comp t
  rw [e ⟨_, r.invOn⟩, part_eq_iff.2 ((Eq.symm (rel ⟨_, r.invOn⟩)).trans r), map_one] at t'
  exact ⟨_, t', (t.eventually_mem o).mono fun z m => (rel ⟨_, m⟩).congr (by simp [e ⟨_, m⟩, part_part])⟩

theorem tendsto_parabolic_one {Z : Type} {l : Filter Z} {w : Z → Fin n → Af K} {L : Z → GA K n} {w₀} (s : Tendsto w l (𝓝 w₀)) (t : Tendsto L l (𝓝 1))
    (e : idem S • w₀ = idem S • 0) : Tendsto (fun z => pb S (w z) (L z, 1)) l (𝓝 1) := by
  have k : Continuous fun u : (Fin n → Af K) × GA K n => pb S u.1 (u.2, 1) := by unfold pb; fun_prop
  have one : pb S w₀ (1, 1) = 1 := by simp [pb, part_rad, e, Prod.mk_one_one]
  simpa only [Function.comp_def, one] using (k.tendsto (w₀, 1)).comp (s.prodMk_nhds t)

namespace Good
variable (h : Good p S Φ π ω)
include h

theorem term_congr₂ (e : (x : GA K n ⧸ congruenceAwayFromPlaces p n S) = x') : tm R S Φ a y x' = tm R S Φ a y x := by
  obtain ⟨s, l⟩ := quotient_congruenceAwayFromPlaces_eq.1 e
  obtain ⟨u, m, q⟩ := QuotientGroup.eq.1 e
  have t : testElement R S x' y a = testElement R S x y a := by simpa using tst_mul_mul_of_mem_lat (x := x) (g := a) (QuotientGroup.eq.1 l) (one_mem _)
  have f (g) : Φ g x' = Φ g x := by simpa [q] using (h.mem g).2.1 u m x
  simp only [tm, pb, map_mul, part_levi, s, part_eq_iff.1 s, t, f]

theorem kernel_mul_right (e : GA K n) : kr p R S Φ (e.val * y) a = kr p R S (fun g x => Φ (g * (part S (levi (e, 1)))⁻¹) (e * x)) y a := by
  rw [kr, ← finsum_comp_equiv (MulAction.toPerm e)]
  refine finsum_congr fun x => (h.term_congr₂ ((MulAction.Quotient.mk_smul_out _ e x).trans (Quotient.out_eq _).symm)).trans ?_
  generalize x.out = x
  simp only [tm, smul_eq_mul, Matrix.mul_assoc, show testElement R S (e * x) (e.val * y) a = testElement R S x y a by simp [testElement, ← Matrix.mul_assoc]]
  generalize y * a.val = A
  refine if_congr ?_ ?_ rfl
  · rw [← e.mul_right_inj (b := idem S • x.val), Matrix.mul_smul, Matrix.mul_smul]; rfl
  · rw [mul_assoc, ← _root_.mul_inv_rev, pb, pb, ← map_mul, ← mul_assoc, levi_mul_rad, mul_assoc, ← map_mul,
      show radAct true (e, 1) = e.val by simp [radAct], Prod.mk_mul_mk, one_mul]; rfl

theorem kr_eq_sm_of_base {w} (b : Base S y (a * (pb S w (x, 1))⁻¹)) : kr p R S Φ y a = sm p R S Φ y (a * (pb S w (x, 1))⁻¹) x := by
  obtain ⟨r, e⟩ := base_iff.1 b
  unfold Tr.Rel at r
  let i (l : GA K n ⧸ lat p n S) : GA K n ⧸ congruenceAwayFromPlaces p n S := (mix S (x, l.out) : GA K n)
  have inj : Function.Injective i := fun _ _ e => by simpa [mk_mix] using (quotient_congruenceAwayFromPlaces_eq.1 e).2
  rw [kr, ← Set.indicator_eq_self (s := Set.range i) (f := fun x => tm R S Φ a y x.out) |>.2, ← finsum_mem_def, finsum_mem_range inj]
  · refine finsum_congr fun l => (h.term_congr₂ (Quotient.out_eq _).symm).trans ?_
    have t : testElement R S (mix S (x, l.out)) y a = testElement R S l.out y (a * (pb S w (x, 1))⁻¹) := by
      simpa using (tst_mul_mul_of_mem_lat (x := mix S (x, l.out)) (v := (pb S w (x, 1))⁻¹) (QuotientGroup.eq.1 (mk_mix (p := p) (x := x) (x' := l.out))) (inv_mem (part_lat _))).symm
    rw [tm, r, if_pos (part_eq_iff.1 Tr.part_mix), t]
    simp only [pb, map_mul, part_levi, part_rad, e, Tr.part_mix]
  · exact fun z ne => ⟨z.out, (quotient_congruenceAwayFromPlaces_eq.2 ⟨Tr.part_mix.trans (part_eq_iff.2 ((ite_ne_right_iff.1 ne).1.trans r).symm),
      mk_mix.trans (Quotient.out_eq _)⟩).trans z.out_eq⟩

theorem kr_mul_pb_eq_smul_sm (b : Base S y g) (w m) : kr p R S Φ y (g * pb S w m) = ω m.2⁻¹ • sm p R S Φ y g m.1 := by
  obtain ⟨u, e⟩ := exists_pb_eq_part_levi_mul_pb (S := S) w m m.2
  rw [e, inv_mul_cancel, ← mul_assoc, h.kr_eq_sm_of_base (w := u) (x := m.1) (by simpa using b.tor m.2), mul_inv_cancel_right]
  simp only [sm, h.tor, tst_mul_part, Pi.smul_apply, ← smul_comm (ω _)]
  exact ((DistribMulAction.toAddEquiv W (ω.toHomUnits m.2⁻¹)).map_finsum _).symm

theorem eventually_sum_eq_finset_sum : ∀ᶠ T : Finset (GA K n ⧸ lat p n S) in atTop, ∀ y g x, sm p R S Φ y g x = ∑ l ∈ T, testElement R S l.out y g • Φ g (mix S (x, l.out)) :=
  let ⟨T, m⟩ := h.fin
  (eventually_ge_atTop T).mono fun _ le _ _ _ => finsum_eq_sum_of_support_subset _ fun l ne => le (by
    simpa [mk_mix] using m _ _ (right_ne_zero_of_smul ne))

theorem kr_smul_add {r : R} (h' : Good p S Φ' π ω) (k : Good p S (r • Φ + Φ') π ω) :
    kr p R S (r • Φ + Φ') y a = r • kr p R S Φ y a + kr p R S Φ' y a := by
  by_cases! c : ∀ x : GA K n, idem S • x.val ≠ idem S • (y * a.val).submatrix id Fin.castSucc
  · simp [kr, tm, c]
  obtain ⟨x, e⟩ := c
  have b := base_iff.2 ⟨e.symm, rfl⟩
  obtain ⟨T, e₁, e₂, e₃⟩ := (h.eventually_sum_eq_finset_sum.and (h'.eventually_sum_eq_finset_sum.and k.eventually_sum_eq_finset_sum)).exists
  rw [h.kr_eq_sm_of_base b, h'.kr_eq_sm_of_base b, k.kr_eq_sm_of_base b, e₁, e₂, e₃]
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r]

theorem supp : ∃ C, IsCompact C ∧ ∀ y a, kr p R S Φ y a ≠ 0 → ∃ g ∈ C, Base S y g ∧ ∃ w m, a = g * pb S w m := by
  refine h.cpt.imp fun C => .imp_right fun k y a ne => ?_
  obtain ⟨x, r, -, ne⟩ := exists_rel_of_kr_ne_zero ne
  obtain ⟨t, m⟩ := k _ _ ne
  obtain ⟨u, e⟩ := exists_pb_eq_part_levi_mul_pb (S := S) ((y * a.val) · (.last n)) (x, 1) t
  exact ⟨_, m, (base_iff.2 ⟨r, rfl⟩).tor t, u, _, by rw [mul_assoc, ← e, inv_mul_cancel_right]⟩

theorem orbit (y a) : ∃ f ∈ π, ∀ w m, kr p R S Φ y (a * pb S w m) = ω m.2⁻¹ • f m.1 := by
  by_cases! c : ∀ w m, kr p R S Φ y (a * pb S w m) = 0
  · exact ⟨0, zero_mem _, by simp [c]⟩
  obtain ⟨g, b, u, l, rfl⟩ : ∃ g, Base S y g ∧ ∃ w m, a = g * pb S w m := by
    obtain ⟨w, m, ne⟩ := c
    obtain ⟨g, -, b, u, l, e⟩ := h.supp.choose_spec.2 _ _ ne
    obtain ⟨v, e₁⟩ := pb_inv (S := S) w m
    obtain ⟨v', e₂⟩ := exists_parabolic_mul (S := S) u v l m⁻¹
    exact ⟨g, b, v', _, by rw [← e₂, ← e₁, ← mul_assoc, ← e, mul_inv_cancel_right]⟩
  refine ⟨ω l.2⁻¹ • fun x => sm p R S Φ y g (l.1 * x), π.smul_mem _ ?_, fun w m => ?_⟩
  · obtain ⟨T, e⟩ := h.eventually_sum_eq_finset_sum.exists
    convert π.sum_mem (t := T) fun i _ => π.smul_mem (testElement R S i.out y g) ((h.mem g).1 (mix S (l.1, i.out))) using 2
    simp [e, part, ← map_mul]
  · obtain ⟨v, e⟩ := exists_parabolic_mul (S := S) u w l m
    rw [mul_assoc, e, h.kr_mul_pb_eq_smul_sm b]; simp [mul_smul]

theorem near (fin : S.Finite) (b : Base S y g) : ∀ᶠ z in 𝓝 (y, g), ∀ w m, kr p R S Φ z.1 (z.2 * pb S w m) = ω m.2⁻¹ • sm p R S Φ y g m.1 := by
  obtain ⟨r, e⟩ := base_iff'.1 b
  have c : Continuous fun z : Mat K (n + 1) n × GA K (n + 1) => z.1 * z.2.val := continuous_fst.matrix_mul (Units.continuous_val.comp continuous_snd)
  obtain ⟨L, t, rel⟩ := exists_near fin ((c.matrix_submatrix id Fin.castSucc).tendsto (y, g)) r
  have t' : Tendsto (fun z => (z.1, z.2 * (pb S ((z.1 * z.2.val) · (.last n)) (L z, 1))⁻¹)) (𝓝 (y, g)) (𝓝 (y, g)) := by
    have := tendsto_parabolic_one ((continuous_pi fun i => c.matrix_elem i (.last n)).tendsto (y, g)) t e
    simpa using (continuous_fst.tendsto (y, g)).prodMk_nhds ((continuous_snd.tendsto (y, g)).mul this.inv)
  have lc : ∀ᶠ z in 𝓝 (y, g), ∀ x, sm p R S Φ z.1 z.2 x = sm p R S Φ y g x := by
    obtain ⟨T, e⟩ := h.eventually_sum_eq_finset_sum.exists
    filter_upwards [T.eventually_all.2 fun l _ => (isLocallyConstant_tst (R := R) (S := S) l.out).eventually_eq (y, g),
      ((Ind.lc_of_smooth h.left).eventually_eq g).prod_inr_nhds y] with z a b x
    rw [e, e, b]; exact Finset.sum_congr rfl fun l m => by rw [a l m]
  filter_upwards [rel, t'.eventually lc, (((continuous_part S).tendsto' 1 1 (map_one _)).comp t).eventually (h.mem g).2.2.1] with z r a k w m
  obtain ⟨u, e⟩ := exists_parabolic_mul (S := S) ((z.1 * z.2.val) · (.last n)) w (L z, 1) m
  have := h.kr_mul_pb_eq_smul_sm (base_iff.2 ⟨r, rfl⟩) u ((L z, 1) * m)
  rw [← e, mul_assoc, inv_mul_cancel_left, a, Prod.snd_mul, one_mul] at this
  refine this.trans (congrArg _ (finsum_congr fun l => ?_))
  rw [← k (mix S (m.1, l.out))]; simp [part, ← map_mul]

theorem smooth (fin : S.Finite) : IsLocallyConstant (kr p R S Φ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  obtain ⟨C, c, su⟩ := h.supp
  have cl : IsClosed {z : Mat K (n + 1) n × GA K (n + 1) | Base S z.1 z.2} :=
    isClosed_eq ((continuous_fst.matrix_mul (Units.continuous_val.comp continuous_snd)).const_smul (idem S)) continuous_const
  have key : ∀ᶠ y' in 𝓝 y, ∀ g ∈ C, Base S y' g ∨ Base S y g → ∀ w m, kr p R S Φ y' (g * pb S w m) = kr p R S Φ y (g * pb S w m) := by
    refine c.eventually_forall_of_forall_eventually fun g _ => ?_
    by_cases b : Base S y g
    · have e := h.near fin b
      filter_upwards [e, e.curry_nhds.self_of_nhds.prod_inr_nhds y] with z a b _ w m using (a w m).trans (b w m).symm
    · have e := cl.isOpen_compl.eventually_mem (x := (y, g)) b
      filter_upwards [e, e.curry_nhds.self_of_nhds.prod_inr_nhds y] with z a b o using (o.elim a b).elim
  refine key.mono fun y' k => funext fun a => by_contra fun ne => ?_
  rcases Ne.ne_or_ne 0 ne with z | z <;> obtain ⟨g, m, b, w, l, rfl⟩ := su _ _ z
  exacts [ne (k g m (.inl b) w l), ne (k g m (.inr b) w l)]

theorem compact : HasCompactSupport (kr p R S Φ) := by
  obtain ⟨C, c, su⟩ := h.supp
  obtain ⟨T, fin⟩ := h.fin
  let f (x : GA K n) (z : Mat K (n + 1) n × GA K (n + 1)) : Mat K (n + 1) n := (idem S • (top : Mat K (n + 1) n) + x.val * z.1) * z.2⁻¹.val
  have k (x) : Continuous (f x) :=
    (continuous_const.add (continuous_const.matrix_mul continuous_fst)).matrix_mul (Units.continuous_coe_inv.comp continuous_snd)
  refine .of_support_subset_isCompact (T.isCompact_biUnion fun l _ => (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix.prod c).image (k l.out)) fun y ne => ?_
  obtain ⟨a, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨x, -, t, z⟩ := exists_rel_of_kr_ne_zero ne
  refine Set.mem_biUnion (fin _ _ z) ?_
  obtain ⟨g, m, b, w, l, rfl⟩ := su _ _ ne
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (lat p n S) x
  rw [pb, tst_mul_part, ← tst_mul_mul_of_mem_lat u.2 (one_mem _), mul_one] at t
  rw [e]
  generalize x * u = x at t
  refine ⟨(idem Sᶜ • (x⁻¹.val * y * g.val), g), ⟨(ite_ne_right_iff.1 t).1, m⟩, ?_⟩
  simp only [f]
  rw [← b, Matrix.mul_smul, Matrix.mul_assoc _ y, ← Matrix.mul_assoc x.val, x.mul_inv, Matrix.one_mul, ← add_smul, idem_add_compl, one_smul,
    Matrix.mul_assoc, g.mul_inv, Matrix.mul_one]

omit h in
theorem kr_mem_coef_ind₂ [Fact p.Prime] [Algebra ℤ_[p] R] {X : Side p K} {χ} (h : Good p S Φ π (chr X S χ)) (fin : S.Finite) (ε : eps p X.P R = 1) (y) :
    kr p R S Φ y ∈ coef S (cong p K _) (X.ind S π χ) := by
  refine ⟨fun a b => ?_, fun u m a => finsum_congr fun x => ?_, ?_, ?_⟩
  · obtain ⟨f, m, e⟩ := h.orbit y (a * part S b)
    simp only [map_mul, part_part, Set.inter_self, ← mul_assoc, ε]
    generalize a * part S b = a at e
    have e₀ := e 0
    have e₁ := (e · 1)
    simp only [pb, rad_zero, one_mul, map_one, mul_one] at e₀ e₁
    have e₂ : kr p R S Φ y a = f 1 := by simpa using e₁ 0
    simpa [e₀, e₁, e₂, chr] using m
  · have e : idem S • (y * (a * part Sᶜ u).val) = idem S • (y * a.val) := by rw [← mul_part]; simp [part_part, mul_part]
    have e₁ : idem S • (y * (a * part Sᶜ u).val).submatrix id Fin.castSucc = idem S • (y * a.val).submatrix id Fin.castSucc :=
      congrArg (Matrix.submatrix · id Fin.castSucc) e
    have e₂ : idem S • ((y * (a * part Sᶜ u).val) · (.last n)) = idem S • ((y * a.val) · (.last n)) := funext (congrFun₂ e · _)
    rw [tm, e₁, tst_mul_right_of_mem_lat (mem_congruenceAwayFromPlaces.1 ⟨u, m, rfl⟩).2, pb, mul_assoc, (part_commute Sᶜ S disjoint_compl_left _ _).inv_right.eq, ← mul_assoc, h.off u m]
    simp only [tm, pb, map_mul, part_rad, e₂]
  · have t : Tendsto (fun u : GA K (n + 1) => y * u.val) (𝓝 1) (𝓝 y) := (continuous_const.matrix_mul Units.continuous_val).tendsto' _ _ (by simp)
    filter_upwards [h.left, t.eventually ((h.smooth fin).eventually_eq y)] with u a b _
    simp only [kernel_mul_left₂, a, b]
  · obtain ⟨C, c, su⟩ := h.supp
    refine ⟨_, c.image (continuous_part Sᶜ), fun a => not_imp_comm.1 fun ne => ?_⟩
    obtain ⟨g, m, -, w, l, rfl⟩ := su _ _ ne
    exact ⟨g, m, by simp [pb, part_part]⟩

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace.Good
