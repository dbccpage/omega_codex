import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
section
open scoped Matrix commutatorElement
namespace TotallyRealModularity.SubgroupsNormalizedBySLTwo
variable {F : Type} [Field F] {H : Subgroup (GL (Fin 2) F)} {M M' : Matrix (Fin 2) (Fin 2) F} {p q r s : F}

def In (H : Subgroup (GL (Fin 2) F)) (M : Matrix (Fin 2) (Fin 2) F) : Prop := ∃ h ∈ H, h.val = M
def SLe (H : Subgroup (GL (Fin 2) F)) : Prop := ∀ s : GL (Fin 2) F, s.val.det = 1 → s ∈ H
lemma In.mul (a : In H M) (b : In H M') : In H (M * M') := by
  obtain ⟨g, a, rfl⟩ := a; obtain ⟨h, b, rfl⟩ := b; exact ⟨_, mul_mem a b, rfl⟩
lemma In.inv (a : In H M) (e : M * M' = 1) : In H M' := by
  obtain ⟨g, a, rfl⟩ := a; exact ⟨_, inv_mem a, Units.inv_eq_of_mul_eq_one_right e⟩
lemma In.of (a : In H M) (e : ∀ i j, M i j = M' i j) : In H M' := Matrix.ext e ▸ a
lemma In.det (a : In H !![p, q; r, s]) : p * s - q * r ≠ 0 := by
  obtain ⟨g, -, e⟩ := a; simpa [e] using (Matrix.isUnits_det_units g).ne_zero
lemma In.eta {h} (a : h ∈ H) : In H !![h.val 0 0, h.val 0 1; h.val 1 0, h.val 1 1] := ⟨h, a, Matrix.eta_fin_two _⟩

lemma gen (U : ∀ t, In H !![1, t; 0, 1]) (L : ∀ t, In H !![1, 0; t, 1]) : SLe H := fun s hs => by
  obtain ⟨g, a, e⟩ := Matrix.SL2.transvection_induction (fun A => In H A.val) (fun i j h c => by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
    · exact (U c).of (by simp [Fin.forall_fin_two, Matrix.SpecialLinearGroup.transvection_coe])
    · exact (L c).of (by simp [Fin.forall_fin_two, Matrix.SpecialLinearGroup.transvection_coe]))
    (fun _ _ => In.mul) ⟨s.val, hs⟩
  exact Units.ext e ▸ a

def IsNormalizedBySL2 (H : Subgroup (GL (Fin 2) F)) : Prop :=
  ∀ s : GL (Fin 2) F, s.val.det = 1 → ∀ h ∈ H, s * h * s⁻¹ ∈ H

lemma nrm (hN : IsNormalizedBySL2 H) {S S' : Matrix (Fin 2) (Fin 2) F} (a : In H M) (e : S * S' = 1) (d : S.det = 1) :
    In H (S * M * S') := by
  obtain ⟨g, a, rfl⟩ := a
  exact ⟨_, hN ⟨S, S', e, mul_eq_one_comm.1 e⟩ d g a, rfl⟩

lemma of_L (hN : IsNormalizedBySL2 H) (L : ∀ t, In H !![1, 0; t, 1]) : SLe H :=
  gen (fun t => (nrm hN (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0]) (L (-t)) (by simp [Matrix.one_fin_two])
    (by simp [Matrix.det_fin_two])).of (by simp)) L

lemma of_D (hN : IsNormalizedBySL2 H) {a b x : F} (ab : a * b = 1) (h : 1 - b ^ 2 ≠ 0) (D : In H !![a, 0; x, b]) : SLe H :=
  of_L hN fun t => by
    have E := (nrm hN (S := !![1, 0; t / (1 - b ^ 2), 1]) (S' := !![1, 0; -(t / (1 - b ^ 2)), 1]) D
      (by simp [Matrix.one_fin_two]) (by simp [Matrix.det_fin_two])).mul
      (D.inv (M' := !![b, 0; -x, a]) (by
        simp [Matrix.one_fin_two, ab, mul_comm b a]; ring))
    refine E.of ?_
    simp [Fin.forall_fin_two]
    have hw : t / (1 - b ^ 2) * (1 - b ^ 2) = t := div_mul_cancel₀ _ h
    exact ⟨ab, by linear_combination t / (1 - b ^ 2) * ab + hw, by rw [mul_comm]; exact ab⟩

lemma corner (hN : IsNormalizedBySL2 H) {h} (a : h ∈ H) (b : ∀ c : F, h.val ≠ c • 1) :
    ∃ u r v : F, u ≠ 0 ∧ r ≠ 0 ∧ In H !![0, u; r, v] := by
  have A : ∃ p q r s : F, r ≠ 0 ∧ In H !![p, q; r, s] := by
    have c := In.eta a
    by_cases r0 : h.val 1 0 = 0
    · by_cases q0 : h.val 0 1 = 0
      · have : h.val 0 0 - h.val 1 1 ≠ 0 := fun e => b (h.val 0 0) (by
          rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, r0, q0, sub_eq_zero.1 e |>.symm])
        exact ⟨h.val 0 0, 0, h.val 0 0 - h.val 1 1, h.val 1 1, this, (nrm hN (S := !![1, 0; 1, 1]) (S' := !![1, 0; -1, 1]) c
          (by simp [Matrix.one_fin_two]) (by simp [Matrix.det_fin_two])).of (by simp [r0, q0, sub_eq_add_neg])⟩
      · exact ⟨h.val 1 1, 0, -h.val 0 1, h.val 0 0, neg_ne_zero.2 q0, (nrm hN (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0]) c
          (by simp [Matrix.one_fin_two]) (by simp [Matrix.det_fin_two])).of (by simp [r0])⟩
    · exact ⟨_, _, _, _, r0, c⟩
  obtain ⟨p, q, r, s, r0, c⟩ := A
  have B : In H !![0, q - p * s / r; r, s + p] := (nrm hN (S := !![1, -p / r; 0, 1]) (S' := !![1, p / r; 0, 1]) c
    (by simp [Matrix.one_fin_two]; field_simp; simp) (by simp [Matrix.det_fin_two])).of (by
      simp [Fin.forall_fin_two]; field_simp; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring)
  generalize q - p * s / r = u, s + p = v at B
  exact ⟨u, r, v, fun e => by simpa [e] using B.det, r0, B⟩

lemma n2 (h : (30 : F) ≠ 0) : (2 : F) ≠ 0 := fun e => h (by linear_combination 15 * e)
lemma n3 (h : (30 : F) ≠ 0) : (3 : F) ≠ 0 := fun e => h (by linear_combination 10 * e)
lemma n15 (h : (30 : F) ≠ 0) : (15 : F) ≠ 0 := fun e => h (by linear_combination 2 * e)

theorem d2 (h30 : (30 : F) ≠ 0) (hN : IsNormalizedBySL2 H) {h} (a : h ∈ H) (b : ∀ c : F, h.val ≠ c • 1) : SLe H := by
  obtain ⟨u, r, v, u0, r0, B⟩ := corner hN a b
  have h2 := n2 h30
  have h4 : (4 : F) ≠ 0 := fun e => mul_ne_zero h2 h2 (by linear_combination e)
  have C : In H !![0, 4 * u; r / 4, v] := (nrm hN (S := !![2, 0; 0, 2⁻¹]) (S' := !![2⁻¹, 0; 0, 2]) B
    (by simp [Matrix.one_fin_two, *]) (by simp [Matrix.det_fin_two, *])).of (by
      simp [Fin.forall_fin_two]; field_simp; norm_num)
  have D := C.mul (B.inv (M' := !![-v / (u * r), r⁻¹; u⁻¹, 0]) (by
    simp [Matrix.one_fin_two, *]; field_simp; simp))
  have D' : In H !![4, 0; 3 * v / (4 * u), 4⁻¹] := D.of (by simp [Fin.forall_fin_two]; field_simp; norm_num)
  refine of_D hN (a := 4) (b := 4⁻¹) (by simp [h4]) ?_ D'
  intro e
  apply n15 h30
  field_simp at e
  linear_combination e

def DetOneSubgroup₂ (F : Type) [Field F] : Subgroup (GL (Fin 2) F) := (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)).ker

lemma mem_Sg_iff_det_eq_one {s : GL (Fin 2) F} : s ∈ DetOneSubgroup₂ F ↔ s.val.det = 1 := by
  rw [DetOneSubgroup₂, MonoidHom.mem_ker, Units.ext_iff]; rfl

lemma commutator_mem_Sg (s t : GL (Fin 2) F) : ⁅s, t⁆ ∈ DetOneSubgroup₂ F := by
  rw [DetOneSubgroup₂, MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

theorem perf (h30 : (30 : F) ≠ 0) : DetOneSubgroup₂ F ≤ ⁅DetOneSubgroup₂ F, DetOneSubgroup₂ F⁆ := by
  have h2 := n2 h30
  let a : GL (Fin 2) F := ⟨!![2, 0; 0, 2⁻¹], !![2⁻¹, 0; 0, 2], by simp [Matrix.one_fin_two, h2], by
    simp [Matrix.one_fin_two, h2]⟩
  let n : GL (Fin 2) F := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two], by
    simp [Matrix.one_fin_two]⟩
  have am : a ∈ DetOneSubgroup₂ F := mem_Sg_iff_det_eq_one.2 (by simp [a, Matrix.det_fin_two, h2])
  have nm : n ∈ DetOneSubgroup₂ F := mem_Sg_iff_det_eq_one.2 (by simp [n, Matrix.det_fin_two])
  have hc := Subgroup.commutator_mem_commutator am nm
  have hS : (DetOneSubgroup₂ F).Normal := MonoidHom.normal_ker _
  have cN : IsNormalizedBySL2 ⁅DetOneSubgroup₂ F, DetOneSubgroup₂ F⁆ := fun s _ h hh => Subgroup.Normal.conj_mem inferInstance h hh s
  intro s hs
  refine d2 h30 cN hc (fun c e => n3 h30 ?_) s (mem_Sg_iff_det_eq_one.1 hs)
  have e01 := congrFun (congrFun e 0) 1
  have e00 := congrFun (congrFun e 0) 0
  simp [commutatorElement_def, a, n] at e01 e00
  rw [mul_inv_cancel₀ h2] at e01
  linear_combination e01

lemma comm_central {A : Type} [Group A] {z w : A} (hz : z ∈ Subgroup.center A) (hw : w ∈ Subgroup.center A) (s t : A) :
    ⁅z * s, w * t⁆ = ⁅s, t⁆ := by
  have a := fun x => Subgroup.mem_center_iff.1 hz x
  have b := fun x => Subgroup.mem_center_iff.1 hw x
  have e1 : z * s * (w * t) * (z * s)⁻¹ = w * (s * t * s⁻¹) := by
    calc _ = z * (s * (w * t) * s⁻¹) * z⁻¹ := by group
      _ = s * (w * t) * s⁻¹ := by rw [← a]; group
      _ = _ := by rw [← mul_assoc, b s]; group
  rw [commutatorElement_def, commutatorElement_def, e1]
  calc _ = w * (s * t * s⁻¹ * t⁻¹) * w⁻¹ := by group
    _ = _ := by rw [← b]; group
end TotallyRealModularity.SubgroupsNormalizedBySLTwo
end
section
namespace TotallyRealModularity.SubgroupsNormalizedBySLTwo
open Matrix ResidualImage
variable {k : Type} [Field k] {F : Subfield k}

def mp (F : Subfield k) : GL (Fin 2) F →* GL (Fin 2) k := GeneralLinearGroup.map F.subtype
lemma mp_val (s : GL (Fin 2) F) (a b) : (mp F s).val a b = (s.val a b : k) := rfl
lemma mp_det (s : GL (Fin 2) F) : (mp F s).val.det = (s.val.det : F) := (F.subtype.map_det s.val).symm
def S0 (F : Subfield k) : Subgroup (GL (Fin 2) k) := (DetOneSubgroup₂ F).map (mp F)

lemma mem_S0_iff {g : GL (Fin 2) k} : g ∈ S0 F ↔ g.val.det = 1 ∧ ∀ a b, g.val a b ∈ F := by
  refine ⟨?_, fun ⟨d, e⟩ => ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by rw [mp_det, mem_Sg_iff_det_eq_one.1 hs]; rfl, fun a b => (s.val a b).2⟩
  · let s : Matrix (Fin 2) (Fin 2) F := Matrix.of fun a b => ⟨_, e a b⟩
    have hs : F.subtype.mapMatrix s = g.val := rfl
    have ds : s.det = 1 := F.subtype.injective (by rw [RingHom.map_det, hs, d, map_one])
    exact ⟨GeneralLinearGroup.mkOfDetNeZero s (ds ▸ one_ne_zero), mem_Sg_iff_det_eq_one.2 ds, Units.ext hs⟩

lemma cen {h g : GL (Fin 2) k} {c : k} (e : h.val = c • g.val) : ∃ z ∈ Subgroup.center (GL (Fin 2) k), h = z * g := by
  have : (h * g⁻¹).val = c • 1 := by rw [Units.val_mul, e, Matrix.smul_mul, Units.mul_inv]
  refine ⟨h * g⁻¹, Subgroup.mem_center_iff.2 fun x => Units.ext ?_, by group⟩
  rw [Units.val_mul x, Units.val_mul _ x, this]; simp

theorem rootData_S0 : RootData (S0 F) F (fun a b x => single a b x) where
  add a b x y := single_add _ _ _ _
  r1 a b hab x hx := by
    have hab' : (a : ℕ) < b := hab
    obtain ⟨u, hu, hd⟩ := exists_unit (A := 1 + single a b x)
      (by simpa using M_mono (single_mem_M a b x) (by omega))
    refine ⟨u, mem_S0_iff.2 ⟨hd, fun i j => ?_⟩, single_mem_M a b x, by simp [hu]⟩
    rw [hu, Matrix.add_apply]
    refine add_mem (one_entry_mem _ _ _) ?_
    rw [single_apply]; split_ifs
    · exact hx
    · exact zero_mem _
  r2 h hh u hu hu' :=
    ⟨fun a b => ((u : Mat 2 k) - 1) a b,
      fun a b => sub_mem ((mem_S0_iff.1 hu).2 a b) (one_entry_mem _ _ _), sub_hp hu'⟩
  r3 a c b hc hcb x hx := by
    refine ⟨x, hx, 1, one_mem _, ?_⟩
    have : b ≠ a := by rintro rfl; rw [Fin.lt_def] at hcb; omega
    simp [single_mul_single_of_ne _ _ _ _ this]
  r4 t ht a b x _ := diagonal_conj_single ht.2 a b x
  r6 a b _ := ⟨1, one_mem _, by simp⟩

lemma tor {x : k} (hx : x ∈ F) (x0 : x ≠ 0) : ∃ t ∈ Tsub (S0 F), t.val = !![x, 0; 0, x⁻¹] := by
  let t : GL (Fin 2) k := GeneralLinearGroup.mkOfDetNeZero !![x, 0; 0, x⁻¹] (by simp [x0])
  have ht : t.val = !![x, 0; 0, x⁻¹] := rfl
  exact ⟨t, ⟨mem_S0_iff.2 ⟨by simp [ht, x0], by simp [Fin.forall_fin_two, ht, hx]⟩, by simp [IsDiagonalElement, Fin.forall_fin_two, ht]⟩, ht⟩

lemma wt (h : (30 : k) ≠ 0) : ∃ t ∈ Tsub (S0 F), t.val 0 0 / t.val 1 1 = 4 ∧
    ∀ a b c d : Fin 2, a ≠ b → t.val a a / t.val b b = t.val c c / t.val d d → c = a ∧ d = b := by
  have h2 := n2 h
  obtain ⟨t, m, ht⟩ := tor (F := F) (x := 2) (by simp) h2
  refine ⟨t, m, by simp [ht]; norm_num, ?_⟩
  simp only [Fin.forall_fin_two, ht]
  simp [h2]
  and_intros <;> intro e <;> field_simp at e <;> apply n15 h <;> first
    | linear_combination e | linear_combination -e | linear_combination 5 * e | linear_combination -5 * e

lemma gs (h : (30 : k) ≠ 0) : GoodSpan (S0 F) := by
  obtain ⟨t, ht, -, w⟩ := wt (F := F) h
  refine goodSpan_of (fun a b c d h e => w a b c d h (DFunLike.congr_fun e ⟨t, ht⟩)) fun i j h' => ?_
  let u : GL (Fin 2) k := ⟨!![1, 1; 1, 1 + 1], !![1 + 1, -1; -1, 1], by simp [← one_fin_two], by simp [← one_fin_two]⟩
  have h2 : (1 + 1 : k) ≠ 0 := by simpa [one_add_one_eq_two] using n2 h
  refine ⟨u, mem_S0_iff.2 ⟨by simp [u], by simp [Fin.forall_fin_two, u, add_mem]⟩, ?_⟩
  revert i j
  simp [Fin.forall_fin_two, u, h2]

lemma r5 (h : (30 : k) ≠ 0) : R5 (S0 F) F fun a b x => single a b x := by
  obtain ⟨t, ht, t4, w⟩ := wt (F := F) h
  have h2 := n2 h
  intro c d Φ ha hT
  let φ : F →+ k := AddMonoidHom.mk' (fun x => Φ (single 0 1 x.1)) fun x y => ha 0 1 rfl x x.2 y y.2
  refine ⟨Φ (single 0 1 1), fun a b hab x hx => ?_⟩
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
  by_cases cd : c = 0 ∧ d = 1
  · obtain ⟨rfl, rfl⟩ := cd
    have sq : ∀ y : F, φ (y * y) = y * y * φ 1 := fun y => by
      by_cases y0 : y = 0
      · simp [y0]
      obtain ⟨s, hs, e⟩ := tor y.2 (fun e => y0 (Subtype.ext e))
      simpa [e, φ] using hT s hs 0 1 rfl 1 (one_mem _)
    have m2 : (2 : k) ∈ F := by simp
    let p : F := ⟨(x + 1) / 2, div_mem (add_mem hx (one_mem _)) m2⟩
    let q : F := ⟨(x - 1) / 2, div_mem (sub_mem hx (one_mem _)) m2⟩
    have e : (⟨x, hx⟩ : F) = p * p - q * q := Subtype.ext (by simp [p, q]; field_simp; ring)
    have := congrArg φ e
    rw [map_sub, sq, sq] at this
    refine this.trans ?_
    simp [p, q, φ]; field_simp; ring
  · have e := hT t ht 0 1 rfl x hx
    have k4 : Φ (single 0 1 (4 * x)) = 4 * Φ (single 0 1 x) := by
      have := map_nsmul φ 4 ⟨x, hx⟩
      simp [φ] at this
      exact this
    simp only [] at e
    rw [t4, k4, ← t4] at e
    have z : Φ (single 0 1 x) = 0 := by
      by_contra z
      exact cd (w 0 1 c d (by decide) (mul_right_cancel₀ z e))
    simp only [z]
    split_ifs with e
    · exact absurd (by omega) cd
    · rfl

theorem adequate₂ (l : ℕ) [Fact l.Prime] [CharP k l] (h30 : (30 : k) ≠ 0) [Finite F] {H : Subgroup (GL (Fin 2) k)}
    (hle : S0 F ≤ H) (hH : ∀ h ∈ H, h.val.det = 1 ∧ ∃ (c : k) (s : GL (Fin 2) F), h.val = c • (mp F s).val) :
    Adequate H := by
  have c2 : ∀ {h : GL (Fin 2) k} {c s}, h.val.det = 1 → h.val = c • (mp F s).val → c ^ 2 ∈ F := fun {h c s} d e => by
    rw [e, det_smul, mp_det, Fintype.card_fin] at d
    rw [eq_inv_of_mul_eq_one_left d]
    exact inv_mem (s.val.det).2
  have fT : {x : k | x ^ 2 ∈ F}.Finite := by
    classical
    refine Set.Finite.preimage' (f := fun x : k => x ^ 2) (s := (F : Set k)) (Set.toFinite _) fun b _ => ?_
    exact (Polynomial.nthRoots 2 b).toFinset.finite_toSet.subset fun x hx => by
      simpa [Polynomial.mem_nthRoots] using hx
  have := fT.to_subtype
  have fin : Finite H := Finite.of_injective (fun g a b => (⟨g.1.val a b, by
      obtain ⟨d, c, s, e⟩ := hH g.1 g.2
      show _ ^ 2 ∈ F
      rw [e, Matrix.smul_apply, smul_eq_mul, mul_pow]
      exact mul_mem (c2 d e) (pow_mem (s.val a b).2 2)⟩ : {x : k | x ^ 2 ∈ F})) fun g g' e => by
    ext a b; exact congrArg Subtype.val (congrFun (congrFun e a) b)
  have nm : ((S0 F).subgroupOf H).Normal := ⟨fun u hu g => by
    obtain ⟨v, hv, ev⟩ := hu
    obtain ⟨-, c, s, e⟩ := hH g.1 g.2
    obtain ⟨z, hz, e⟩ := cen e
    refine ⟨s * v * s⁻¹, (MonoidHom.normal_ker _).conj_mem v hv s, ?_⟩
    show _ = g.1 * u.1 * g.1⁻¹
    have ev : mp F v = u.1 := ev
    rw [map_mul, map_mul, map_inv, e, ev]
    calc _ = mp F s * u.1 * (mp F s)⁻¹ * z * z⁻¹ := by group
      _ = _ := by rw [Subgroup.mem_center_iff.1 hz]; group⟩
  have ind : ¬ l ∣ (S0 F).relIndex H := fun hd => by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ (S0 F).subgroupOf H) l hd
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have : (g : H ⧸ (S0 F).subgroupOf H) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_pow, mem_S0_iff]
      obtain ⟨d, c, s, e⟩ := hH g.1 g.2
      refine ⟨(hH _ (pow_mem g.2 2)).1, fun a b => ?_⟩
      rw [Units.val_pow_eq_pow_val, e, smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
      exact mul_mem (c2 d e) ((s ^ 2).val a b).2
    have := orderOf_dvd_of_pow_eq_one this
    rw [hx] at this
    exact n2 h30 (by exact_mod_cast (CharP.cast_eq_zero_iff k l 2).2 this)
  obtain ⟨h1, h2⟩ := H1_pair l le_rfl hle ind rootData_S0.simple (rootData_S0.keyHom (r5 h30))
  exact ⟨fin, h1, h2, ((gs (F := F) h30).conj 1 (by rintro _ ⟨x, hx, rfl⟩; simpa using hle hx)).traceCond⟩
end TotallyRealModularity.SubgroupsNormalizedBySLTwo
end
section
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open TotallyRealModularity.G
noncomputable section
namespace TotallyRealModularity.SubgroupsNormalizedBySLTwo
section grp
variable {K A B : Type} [Group K] [Group A] [Group B]
def W (f : K →* A) (ψ : B →* A) (U : Subgroup K) : Subgroup B where
  carrier := {s | ∃ g ∈ U, ∃ z ∈ Subgroup.center A, f g = z * ψ s}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro s t ⟨g, hg, z, hz, e⟩ ⟨h, hh, w, hw, e'⟩
    refine ⟨g * h, mul_mem hg hh, z * w, mul_mem hz hw, ?_⟩
    rw [map_mul, map_mul, e, e', mul_assoc, ← mul_assoc (ψ s), Subgroup.mem_center_iff.1 hw]; group
  inv_mem' := by
    rintro s ⟨g, hg, z, hz, e⟩
    refine ⟨g⁻¹, inv_mem hg, z⁻¹, inv_mem hz, ?_⟩
    rw [map_inv, map_inv, e, ← Subgroup.mem_center_iff.1 hz]; group

lemma comm_W {f : K →* A} {ψ : B →* A} {U V C : Subgroup K} {S : Subgroup B} (p : S ≤ ⁅S, S⁆) (hU : S ≤ W f ψ U)
    (hV : S ≤ W f ψ V) (hC : ⁅U, V⁆ ≤ C) : S ≤ (C.map f).comap ψ := by
  refine p.trans (Subgroup.commutator_le.2 fun s hs t ht => ?_)
  obtain ⟨g, hg, z, hz, e⟩ := hU hs
  obtain ⟨h, hh, w, hw, e'⟩ := hV ht
  refine ⟨⁅g, h⁆, hC (Subgroup.commutator_mem_commutator hg hh), ?_⟩
  rw [map_commutatorElement, map_commutatorElement, e, e', comm_central hz hw]
end grp

variable {l : ℕ} [Fact l.Prime] {F L : Fld} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)}
def ps (k₀ : Subfield (kl l)) (Y : GL (Fin 2) (kl l)) : GL (Fin 2) k₀ →* GL (Fin 2) (kl l) :=
  (MulAut.conj Y).toMonoidHom.comp (mp k₀)
lemma ps_eq (s) : em k₀ Y s = ps k₀ Y s := rfl
lemma ps_def (s) : ps k₀ Y s = Y * mp k₀ s * Y⁻¹ := rfl
def rK (h : IsHom (Gal F) ρb) : Gal F →* GL (Fin 2) (kl l) := MonoidHom.mk' (fun g => ρb g) fun a b => h a a.2 b b.2

lemma h30 (hl : 7 ≤ l) : (30 : kl l) ≠ 0 := fun e => by
  have hp : l.Prime := Fact.out
  have : l ∣ 2 * 3 * 5 := (CharP.cast_eq_zero_iff (kl l) l 30).1 (by exact_mod_cast e)
  rcases (Nat.Prime.dvd_mul hp).1 this with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
  · have := Nat.le_of_dvd (by norm_num) h; omega
lemma h30' (hl : 7 ≤ l) : (30 : k₀) ≠ 0 := fun e => h30 hl (by have := congrArg k₀.subtype e; rwa [map_ofNat, map_zero] at this)

lemma of_sl (hm : IsHom (Gal F) ρb) (hFL : F ≤ L) (h : HasLargeImage₂ (Gal L) ρb k₀ Y) :
    DetOneSubgroup₂ k₀ ≤ (((Gal L).subgroupOf (Gal F)).map (rK hm)).comap (ps k₀ Y) := fun s hs => by
  obtain ⟨g, hg, e⟩ := h.sl s (mem_Sg_iff_det_eq_one.1 hs)
  exact ⟨⟨g, Gal_anti hFL hg⟩, hg, e⟩
lemma to_sl (hm : IsHom (Gal F) ρb) (hFL : F ≤ L) (h : HasLargeImage₂ (Gal F) ρb k₀ Y)
    (k : DetOneSubgroup₂ k₀ ≤ (((Gal L).subgroupOf (Gal F)).map (rK hm)).comap (ps k₀ Y)) : HasLargeImage₂ (Gal L) ρb k₀ Y :=
  ⟨h.fin, fun s hs => by
    obtain ⟨g, hg, e⟩ := k (mem_Sg_iff_det_eq_one.2 hs)
    exact ⟨g, hg, e⟩, fun g hg => h.pr g (Gal_anti hFL hg)⟩
lemma to_W {f : Gal F →* GL (Fin 2) (kl l)} {U} (k : DetOneSubgroup₂ k₀ ≤ (Subgroup.map f U).comap (ps k₀ Y)) :
    DetOneSubgroup₂ k₀ ≤ W f (ps k₀ Y) U := fun s hs => by
  obtain ⟨g, hg, e⟩ := k hs
  exact ⟨g, hg, 1, one_mem _, by rw [e, one_mul]⟩
lemma nml (h : GalOver F L) : ((Gal L).subgroupOf (Gal F)).Normal := ⟨fun x hx g => h.2 g g.2 x hx⟩
lemma perf' (hl : 7 ≤ l) : (DetOneSubgroup₂ k₀).map (ps k₀ Y) ≤ ⁅(DetOneSubgroup₂ k₀).map (ps k₀ Y), (DetOneSubgroup₂ k₀).map (ps k₀ Y)⁆ := by
  rw [← Subgroup.map_commutator]; exact Subgroup.map_mono (perf (h30' hl))

lemma ps_det (s) : (ps k₀ Y s).val.det = (s.val.det : k₀) := by
  rw [ps_def, Units.val_mul, Units.val_mul, Matrix.det_units_conj, mp_det]

def D1 (hm : IsHom (Gal F) ρb) : Subgroup G := ((DetOneSubgroup₂ (kl l)).comap (rK hm)).map (Gal F).subtype
lemma mem_D1 (hm : IsHom (Gal F) ρb) {g} : g ∈ D1 hm ↔ g ∈ Gal F ∧ (ρb g).val.det = 1 :=
  ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, mem_Sg_iff_det_eq_one.1 hx⟩, fun ⟨a, b⟩ => ⟨⟨g, a⟩, mem_Sg_iff_det_eq_one.2 b, rfl⟩⟩

lemma adD (hl : 7 ≤ l) (hm : IsHom (Gal F) ρb) (h : HasLargeImage₂ (Gal F) ρb k₀ Y) : Adequate (ρb '' (D1 hm)) := by
  have := h.fin
  let H : Subgroup (GL (Fin 2) (kl l)) :=
    (((DetOneSubgroup₂ (kl l)).comap (rK hm)).map (rK hm)).comap (MulAut.conj Y).toMonoidHom
  have key : ρb '' (D1 hm) = (fun g => Y * g * Y⁻¹) '' (H : Set (GL (Fin 2) (kl l))) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨Y⁻¹ * rK hm g * Y, ⟨g, hg, by simp [mul_assoc]⟩, by simp [mul_assoc]; rfl⟩
    · rintro ⟨y, ⟨g, hg, e⟩, rfl⟩
      exact ⟨g, ⟨g, hg, rfl⟩, e⟩
  refine key ▸ TameTaylorWilesSystems.Ad.adequate_conj _ Y (GaloisComparison.adequate_of _ (adequate₂ l (h30 hl) (F := k₀) ?_ ?_))
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg, e⟩ := h.sl s (mem_Sg_iff_det_eq_one.1 hs)
    exact ⟨⟨g, hg⟩, mem_Sg_iff_det_eq_one.2 (by show (ρb g).val.det = 1; rw [e, ps_eq, ps_det, mem_Sg_iff_det_eq_one.1 hs]; rfl), e⟩
  · rintro y ⟨g, hg, e⟩
    have e : ρb g = Y * y * Y⁻¹ := e
    have d : (ρb g).val.det = 1 := mem_Sg_iff_det_eq_one.1 hg
    obtain ⟨c, s, e'⟩ := h.pr g g.2
    refine ⟨by rwa [e, Units.val_mul, Units.val_mul, Matrix.det_units_conj] at d, c, s, ?_⟩
    have : y = Y⁻¹ * ρb g * Y := by rw [e]; group
    rw [this, Units.val_mul, Units.val_mul, e', ps_eq, ps_def, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul,
      ← Units.val_mul]
    congr 2; group

lemma ek_eq_one_iff {g : G} : ek l g = 1 ↔ g ∈ Gal (cyc l) := by
  refine ⟨fun e => SLTwoPerfect.mem_gal_cyclotomic_of_modCyclotomic_eq_one ((ZMod.castHom (dvd_refl l) (kl l)).injective ?_), fun h => ?_⟩
  · rw [map_one, ← e, ek, ZMod.castHom_apply, ZMod.cast_eq_val]
  · have := Fact.mk (Fact.out : l.Prime).one_lt
    rw [ek, SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc h, ZMod.val_one, Nat.cast_one]

theorem lgK : LgK := by
  intro l _ F ρb k₀ Y hl _ ⟨hm, _⟩ h
  have ad := adD hl hm h
  have ir := AutomorphicRepresentationsGL.irr_of_adequate (fun a ha b hb => hm a ((mem_D1 hm).1 ha).1 b ((mem_D1 hm).1 hb).1) ad
  have p := perf (h30' (k₀ := k₀) hl)
  refine ⟨⟨fun V hV => ir V fun g hg => hV g ((mem_D1 hm).1 hg).1, fun hd => ?_⟩, fun L ⟨hL, _, n, q⟩ => ?_,
    fun L hL ⟨g, hg, ns⟩ => ?_, fun L L' hL hL' a b => ?_⟩
  · have : D1 hm = Gal F ⊓ Gal (cyc l) := Subgroup.ext fun g => by
      rw [mem_D1, Subgroup.mem_inf, ← ek_eq_one_iff]
      refine and_congr_right fun hg => ⟨fun e => ?_, fun e => ?_⟩ <;> simpa [e] using hd g hg
    exact ⟨this ▸ ir, this ▸ ad, fun e => by omega⟩
  · obtain ⟨m, d⟩ := SLTwoPerfect.der_le ((Gal L).subgroupOf (Gal F))
    refine to_sl hm hL h (Subgroup.map_le_iff_le_comap.1 ?_)
    exact (SLTwoPerfect.le_map_derivedSeries_of_perfect (rK hm) _ _ (perf' hl) (Subgroup.map_le_iff_le_comap.2 (of_sl hm le_rfl h)) m).trans
      (Subgroup.map_mono ((SLTwoPerfect.dS_le_derivedSeries _ _).trans d))
  · obtain ⟨c, s, e⟩ := h.pr g (Gal_anti hL.1 hg)
    obtain ⟨z, hz, ez⟩ := cen e
    have k : DetOneSubgroup₂ k₀ ≤ W (rK hm) (ps k₀ Y) ((Gal L).subgroupOf (Gal F)) := fun t ht =>
      d2 (H := W (rK hm) (ps k₀ Y) ((Gal L).subgroupOf (Gal F))) (h30' hl) (h := s) (fun u hu v ⟨x, hx, w, hw, ew⟩ => by
        obtain ⟨y, hy, ey⟩ := h.sl u hu
        have ey : rK hm ⟨y, hy⟩ = ps k₀ Y u := ey
        refine ⟨_, (nml hL).conj_mem x hx ⟨y, hy⟩, w, hw, ?_⟩
        simp only [map_mul, map_inv, ey, ew]
        rw [← mul_assoc, Subgroup.mem_center_iff.1 hw]; group) ⟨⟨g, Gal_anti hL.1 hg⟩, hg, z, hz, ez⟩
        (fun a ea => ns (c * a) (by
          have : (mp k₀ s).val = (a : kl l) • 1 := by
            ext i j; rw [mp_val, ea]; simp [Matrix.one_apply]; split_ifs <;> simp
          rw [e, ps_eq, ps_def, Units.val_mul, Units.val_mul, this]; simp [smul_smul])) t (mem_Sg_iff_det_eq_one.1 ht)
    exact to_sl hm hL.1 h (comm_W p k k (SLTwoPerfect.comm_self _))
  · have := nml hL
    have := nml hL'
    refine to_sl hm (hL.1.trans le_sup_left) h (comm_W p (to_W (of_sl hm hL.1 a)) (to_W (of_sl hm hL'.1 b)) ?_)
    rw [Gal_sup]
    intro x hx
    have k := Subgroup.commutator_le_inf _ _ hx
    exact ⟨k.1, k.2⟩

theorem intersectionSolubleTotallyReal_aux : IntersectionSolubleTotallyReal := by
  intro l _ F T L X r k₀ Y hl tr sT fL fX gL gX ⟨hm, _⟩ res resL hg hc
  obtain ⟨-, -, n2, q2⟩ := sT
  have := fL
  have LH : Gal L ≤ SLTwoPerfect.GaloisSubgroupProduct F L X gL gX := fun h hh => ⟨Gal_anti gL.1 hh, h, hh, by simp [one_mem]⟩
  have XH : Gal X ≤ SLTwoPerfect.GaloisSubgroupProduct F L X gL gX := fun x hx => ⟨Gal_anti gX.1 hx, 1, one_mem _, by simpa using hx⟩
  obtain ⟨B, fB, eB⟩ := SLTwoPerfect.fix _ LH
  have HF : Gal B ≤ Gal F := fun x hx => (eB ▸ hx : x ∈ SLTwoPerfect.GaloisSubgroupProduct F L X gL gX).1
  have nB : ((Gal B).subgroupOf (Gal F)).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf, eB] at hx ⊢
    obtain ⟨-, h, hL, e⟩ := hx
    have gF := g.2
    refine ⟨mul_mem (mul_mem gF x.2) (inv_mem gF), g * h * (g : G)⁻¹, gL.2 g gF h hL, ?_⟩
    have := gX.2 g gF _ e
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group⟩
  obtain ⟨m, d2⟩ := SLTwoPerfect.der_le ((Gal T).subgroupOf (Gal F))
  have hf : derivedSeries (Gal F) (m + 1) ≤ ((DetOneSubgroup₂ k₀).map (ps k₀ Y)).comap (rK hm) := by
    rw [derivedSeries_succ]
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    obtain ⟨c, s, e⟩ := res.pr a a.2
    obtain ⟨z, hz, ez⟩ := cen e
    obtain ⟨c', t, e'⟩ := res.pr b b.2
    obtain ⟨w, hw, ew⟩ := cen e'
    refine ⟨⁅s, t⁆, commutator_mem_Sg s t, ?_⟩
    rw [map_commutatorElement, map_commutatorElement, ← comm_central hz hw]
    exact congrArg₂ _ ez.symm ew.symm
  have key : derivedSeries (Gal F) (m + 1) ≤ (Gal B).subgroupOf (Gal F) := fun x hx => by
    obtain ⟨y, yd, ey⟩ := SLTwoPerfect.le_map_derivedSeries_of_perfect (rK hm) _ _ (perf' hl) (Subgroup.map_le_iff_le_comap.2 (of_sl hm gL.1 resL))
      (m + 1) (hf hx)
    have yL := SLTwoPerfect.derivedSeries_le _ _ yd
    have zd := mul_mem (inv_mem (SLTwoPerfect.dS_le_derivedSeries _ _ yd)) hx
    have z2 := d2 (SLTwoPerfect.der_anti (by omega) zd)
    have rz : r (y⁻¹ * x : Gal F).1 = 1 := by
      show rK hm (y⁻¹ * x) = 1
      rw [map_mul, map_inv, ey, inv_mul_cancel]
    obtain ⟨h, hL, e⟩ := hg _ z2 rz
    rw [Subgroup.mem_subgroupOf, eB]
    refine ⟨x.2, y * h, mul_mem yL hL, ?_⟩
    convert e using 1
    show ((y : G) * h)⁻¹ * (x : G) = h⁻¹ * ((y : G)⁻¹ * (x : G))
    group
  exact ⟨B, ⟨SLTwoPerfect.gal_le HF, fB, nB, SLTwoPerfect.sol_of _ key⟩, SLTwoPerfect.tr_of fB fun c cc => eB ▸ ⟨SLTwoPerfect.cc_mem tr cc, hc c cc⟩,
    SLTwoPerfect.gal_le (eB ▸ LH), SLTwoPerfect.gal_le (eB ▸ XH), fun g h => (eB ▸ h : g ∈ SLTwoPerfect.GaloisSubgroupProduct F L X gL gX).2⟩
end TotallyRealModularity.SubgroupsNormalizedBySLTwo
end
end
section
namespace TotallyRealModularity.G
theorem lgK : LgK := SubgroupsNormalizedBySLTwo.lgK
theorem intersectionSolubleTotallyReal_holds : IntersectionSolubleTotallyReal := SubgroupsNormalizedBySLTwo.intersectionSolubleTotallyReal_aux
end TotallyRealModularity.G
end
