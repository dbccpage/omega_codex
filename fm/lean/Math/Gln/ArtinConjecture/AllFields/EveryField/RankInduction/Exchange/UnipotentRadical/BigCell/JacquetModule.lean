import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.PeriodChart
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
open CategoryTheory Topology Filter Function Sh _root_.ArtinAllFields.Cx Lc
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

theorem exists_phase (D : Type) [Nonempty D] : ∃ ψ : (ℤ → D) → ℤ, ∀ d, Periodic d (ψ (fun i => d (i + 1)) + 1 - ψ d) := by
  have k (d : ℤ → D) := Classical.epsilon_spec (p := fun e => ∃ m, e = fun i => d (i + m)) ⟨_, 0, rfl⟩
  choose ψ h using k
  refine ⟨ψ, fun d i => ?_⟩
  have e (e : ℤ → D) : (∃ m, e = fun i => d (i + (m + 1))) ↔ ∃ m, e = fun i => d (i + m) :=
    ((add_right_surjective (1 : ℤ)).exists (p := fun m => e = fun i => d (i + m))).symm
  have := h fun i => d (i + 1)
  simp only [add_assoc, e] at this
  convert congrFun (this.symm.trans (h d)) (i - ψ d) using 2 <;> ring

theorem dvd_period {D : Type} {d : ℤ → D} {n : ℤ} {k e : ℕ} (h : Periodic d n) (hk : Periodic d (p ^ k : ℕ)) (he : ¬ Periodic d (p ^ e : ℕ)) : (p : ℤ) ^ e ∣ n := by
  obtain ⟨j, -, x⟩ := (Nat.dvd_prime_pow hp.out).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right n (p ^ k : ℕ)))
  have g : Periodic d (p ^ j : ℕ) := by rw [← x, Int.gcd_eq_gcd_ab, mul_comm, mul_comm (Nat.cast _)]; exact (h.zsmul _).add_period (hk.zsmul _)
  obtain l | l := le_total e j
  · exact (pow_dvd_pow _ l).trans (by rw [← Nat.cast_pow, ← x]; exact Int.gcd_dvd_left ..)
  · exact (he (by simpa [pow_sub_mul_pow _ l] using g.nsmul (p ^ (e - j)))).elim

section
variable {G H D D' E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (S : Subgroup G) {𝔅 : Set (G × H × R)} {π : Rep.{0} R H}
  (L : indSub 𝔅 π →ₗ[R] R)

structure OnQuot (F : G → D) : Prop where
  lc : IsLocallyConstant F
  inv : ∀ a, ∀ h ∈ S, F (a * h) = F a

def NullOn (O : Set G) : Prop := ∃ F, OnQuot S F ∧ (∀ a ∈ O, F a) ∧ ∀ f, (∀ a, ¬ F a → f.1 a = 0) → L f = 0

variable {S L} {F : G → D}
theorem OnQuot.comp₂ {F' : G → D'} (h : OnQuot S F) (k : OnQuot S F') (φ : D → D' → E) : OnQuot S fun a => φ (F a) (F' a) :=
  ⟨h.lc.comp₂ k.lc φ, fun a b m => by rw [h.inv a b m, k.inv a b m]⟩
theorem OnQuot.left (h : OnQuot S F) (u : G) : OnQuot S fun a => F (u * a) :=
  ⟨h.lc.comp_continuous (continuous_const_mul u), fun a b m => by rw [← mul_assoc, h.inv _ b m]⟩

theorem exists_balls {U : ℕ → Subgroup G} (t : Ind.Tower U) (S) : ∃ q : ℕ → G → Set G, (∀ n, OnQuot S (q n)) ∧ (∀ m n, m ≤ n → ∀ x y, q n x = q n y → q m x = q m y) ∧
    ∀ x, ∀ O ∈ 𝓝 x, ∃ n, ∀ y, q n x = q n y → ∃ h ∈ S, y * h ∈ O := by
  obtain ⟨q, e, mono, l, r⟩ := t.balls S
  refine ⟨q, fun n => ⟨Ind.lc_of_smooth ((t.nhds n).mono (l n)), fun a h m => r n h m a⟩, mono, fun x O o =>
    (t.small ((· * x) ⁻¹' O) ((continuous_mul_const x).tendsto' 1 x (one_mul x) o)).imp fun n k y z => ?_⟩
  obtain ⟨u, a, h, b, rfl⟩ := (e ..).1 z
  exact ⟨_, inv_mem b, by simpa using k u a⟩

theorem null_of_nhds {U : ℕ → Subgroup G} (t : Ind.Tower U) {x O} (o : O ∈ 𝓝 x) (h : ∀ f, (∀ a, f.1 a ≠ 0 → ∃ h ∈ S, a * h ∈ O) → L f = 0) : NullOn S L {x} := by
  obtain ⟨q, oq, -, k⟩ := exists_balls t S
  obtain ⟨n, k⟩ := k x O o
  exact ⟨_, (oq n).comp₂ (oq n) fun _ y => q n x = y, by simp, fun f z => h f fun a ne => k a (not_not.1 (mt (z a) ne))⟩

variable (cp : Cpt 𝔅) (le : ∀ b ∈ 𝔅, b.1 ∈ S)
include cp le

theorem OnQuot.exists_smul (h : OnQuot S F) (φ : D → R) (f : indSub 𝔅 π) : ∃ g : indSub 𝔅 π, ∀ a, g.1 a = φ (F a) • f.1 a :=
  ⟨⟨_, cp.diag (F := fun a => φ (F a) • f) (fun b m a => by rw [h.inv a _ (le b m)]) (h.lc.comp (φ · • f))⟩, fun _ => rfl⟩

theorem eq_zero_of_local {f} (h : ∀ a, f.1 a ≠ 0 → NullOn S L {a}) : L f = 0 := by
  have ⟨C, c, m⟩ := cp
  obtain ⟨F, q, sub, z⟩ : NullOn S L (C ∩ f.1 ⁻¹' {0}ᶜ) := by
    refine (c.inter_right (lc_val f {0}).isClosed_compl).induction_on
      ⟨fun _ => False, ⟨.const _, by simp⟩, by simp, fun f h => (congrArg L (Subtype.ext (funext fun a => h a id))).trans L.map_zero⟩
      (fun _ _ l ⟨F, a, b, c⟩ => ⟨F, a, fun x m => b x (l m), c⟩)
      (fun _ _ ⟨F, a, b, c⟩ ⟨F', a', b', c'⟩ => ⟨_, a.comp₂ a' Or, fun x => Or.imp (b x) (b' x), fun f z => ?_⟩)
      fun x m => let ⟨F, a, b, c⟩ := h x m.2; ⟨_, nhdsWithin_le_nhds ((a.lc {P | P}).mem_nhds (b x rfl)), F, a, fun _ => id, c⟩
    obtain ⟨g, e⟩ := a.exists_smul cp le (if · then 1 else 0) f
    simpa [c g (by simp +contextual [e])] using c' (f - g) fun x n => by by_cases k : F x <;> simp [e, k, n, z x]
  refine z f fun a n => ?_
  obtain ⟨b, m, k⟩ := m a
  rw [← f.2.1 b m, show f.1 (a * b.1) = 0 from by_contra fun x => n (q.inv a _ (le b m) ▸ sub _ ⟨k, x⟩), map_zero, smul_zero]

theorem eq_zero_of_moved {e : ℕ} (nil : (p : R) ^ e = 0) {u : G} (t : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1)) (inv : ∀ f, L (indRho 𝔅 π u⁻¹ f) = L f)
    (h : OnQuot S F) {f : indSub 𝔅 π} (fix : ∀ a, f.1 (u * a) = f.1 a) (mv : ∀ a, f.1 a ≠ 0 → F (u ^ p ^ e * a) ≠ F a) : L f = 0 := by
  have ⟨C, c, m⟩ := cp
  have lc : IsLocallyConstant fun x a => F (x * a) := lc_fam c (h.lc.comp_continuous continuous_mul) fun a =>
    let ⟨b, m, k⟩ := m a; ⟨_, k, by simp [← mul_assoc, h.inv _ _ (le b m)]⟩
  obtain ⟨k, hk⟩ := (t.eventually (lc.eventually_eq 1)).exists
  let I (a) (i : ℤ) := F (u ^ i * a)
  have per (a) : Periodic (I a) (p ^ k : ℕ) := fun i => by simp only [I, add_comm i, zpow_add, zpow_natCast, mul_assoc, congrFun hk, one_mul]
  have oq : OnQuot S I := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, fun a b m => funext fun i => (h.left _).inv a b m⟩
    refine ((Set.finite_Ico (0 : ℤ) (p ^ k : ℕ)).eventually_all.2 fun i _ => (h.left (u ^ i)).lc.eventually_eq a).mono fun b x => funext fun i => ?_
    have pos : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos hp.out.pos k
    exact ((per b).sub_zsmul_eq _).symm.trans ((x _ (toIcoMod_mem_Ico' pos i)).trans ((per a).sub_zsmul_eq _))
  have : Nonempty D := ⟨F 1⟩
  obtain ⟨ψ, hψ⟩ := exists_phase D
  obtain ⟨g, hg⟩ := oq.exists_smul cp le (fun d => ψ d) f
  suffices f = g - indRho 𝔅 π u⁻¹ g by rw [this, map_sub, inv, sub_self]
  ext a
  simp only [Submodule.coe_sub, Pi.sub_apply, indRho_apply, inv_inv, hg, fix, ← sub_smul]
  by_cases z : f.1 a = 0
  · simp [z]
  obtain ⟨n, hn⟩ := dvd_period (e := e) (hψ (I a)) (per a) fun x => mv a z (by simpa only [I, zpow_natCast, zpow_zero, one_mul] using x.eq)
  rw [show (fun i => I a (i + 1)) = I (u * a) by simp [I, zpow_add, mul_assoc]] at hn
  simp [show ψ (I a) = ψ (I (u * a)) + 1 - p ^ e * n by omega, nil]

theorem eq_zero_of_free {U : ℕ → Subgroup G} (tw : Ind.Tower U) (cl : IsClosed (S : Set G)) (nil : IsNilpotent (p : R)) {u : G}
    (t : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1)) (inv : ∀ f, L (indRho 𝔅 π u f) = L f) {f : indSub 𝔅 π}
    (mv : ∀ a, f.1 a ≠ 0 → ∀ k, a⁻¹ * u ^ p ^ k * a ∉ S) : L f = 0 := by
  have ⟨C, c, m⟩ := cp
  obtain ⟨e, nil⟩ := nil
  obtain ⟨j, fix⟩ := (t.eventually f.2.2.1).exists
  obtain ⟨q, oq, mono, k⟩ := exists_balls tw S
  have pw (n : ℕ) : ∀ f, L (indRho 𝔅 π (u ^ n) f) = L f := by induction n <;> simp_all [pow_succ, -Subtype.forall]
  obtain ⟨n, hn⟩ := (c.inter_right (lc_val f {0}).isClosed_compl).elim_directed_cover (fun n => {a | q n (u ^ p ^ (j + e) * a) ≠ q n a})
    (fun n => (((oq n).left _).comp₂ (oq n) Ne).lc {P | P})
    (fun a x => Set.mem_iUnion.2 <| (k (u ^ p ^ (j + e) * a) _ ((cl.preimage (continuous_const_mul a⁻¹)).compl_mem_nhds (by simpa [mul_assoc] using mv a x.2 _))).imp
      fun n k x => by simpa using k a x) (Monotone.directed_le fun m n l a => mt (mono m n l _ _))
  refine eq_zero_of_moved cp le nil (u := u ^ p ^ j) (by simpa only [← pow_mul, ← pow_add, add_comm j] using (tendsto_add_atTop_iff_nat j).2 t)
    (fun f => by rw [← pw (p ^ j), Representation.self_inv_apply]) (oq n) fix fun a ne => ?_
  obtain ⟨b, m, k⟩ := m a
  simpa [← mul_assoc, (oq n).inv _ _ (le b m), pow_add, pow_mul] using hn ⟨k, fun x : _ = 0 => ne (by rw [← f.2.1 b m, x, map_zero, smul_zero])⟩
end

open Matrix
variable {N M : ℕ} {K : Type} [Field K] [NumberField K] [Algebra ℤ_[p] R] {X : Side p K} {δ : Fin N → (Af K)ˣ →* Rˣ} {T : Set (Pl K)}

theorem exists_inv_ne {F : Type} [CommRing F] (a : GL (Fin N) F) {j l} (lt : l < j) (h : a.val j l ≠ 0) : ∃ k i, l < k ∧ i ≤ l ∧ a⁻¹.val k i ≠ 0 := by
  by_contra! z
  have := a⁻¹.invertible
  have := blockTriangular_inv_of_blockTriangular (M := a⁻¹.val) (b := fun i => if l < i then 1 else 0) (fun k i x => z k i (by grind) (by grind)) (i := j) (j := l) (by simp [lt])
  rw [← coe_units_inv, inv_inv] at this
  exact h this

variable (N M) in
def IsUp (V : Set (Pl K)) (a : GA K N) : Prop := ∀ v ∈ V, ∀ i j : Fin N, j.1 < M → M ≤ i.1 → ev v (a.val i j) = 0

def up (N M : ℕ) (V : Set (Pl K)) : Subgroup (GA K N) where
  carrier := {a | ∀ v ∈ V, (evG v a).val.BlockTriangular fun i => decide (M ≤ i.1)}
  one_mem' _ _ := by rw [map_one]; exact blockTriangular_one
  mul_mem' a b v m := by rw [map_mul]; exact (a v m).mul (b v m)
  inv_mem' {b} h v m := by
    have := (evG v b).invertible
    rw [map_inv, coe_units_inv]; exact blockTriangular_inv_of_blockTriangular (h v m)

theorem mem_up {a} : a ∈ up N M T ↔ IsUp N M T a := by simp [up, IsUp, BlockTriangular, Bool.lt_iff, val_evalGL]
theorem continuous_entry (v : Pl K) (i j) : Continuous fun a : GA K N => ev v (a.val i j) := (Units.continuous_val.comp (continuous_evalGL v)).matrix_elem i j
theorem isClosed_up : IsClosed (up N M T : Set (GA K N)) := by
  change IsClosed {a | a ∈ up N M T}
  simp only [mem_up, IsUp, Set.setOf_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_entry ..) continuous_const
theorem borel_le_up : BorelIwasawa.borel₂ N K ≤ up N M T := fun b h => mem_up.2 fun v _ i j x y => by rw [h (show j < i by omega), map_zero]

theorem jacquet (nil : IsNilpotent (p : R)) (L : ps X (wild p K) δ →ₗ[R] R) (van : ∀ f : ps X (wild p K) δ, (∀ a ∈ up N M T, f.1 a = 0) → L f = 0)
    (eig : ∀ v (i j : Fin N), i < j → (v ∈ T → (i.1 < M ↔ j.1 < M)) → ∀ (u : GA K N) t, u.val = 1 + single i j (idem {v} * t) →
      ∃ z : ℤ, ∀ f, L ((ps X _ δ).ρ u f) = z * L f) {f : ps X (wild p K) δ} (z : f.1 1 = 0) : L f = 0 := by
  let S := (BorelIwasawa.borel₂ N K).comap (part (wild p K))
  have ms (a) : a ∈ S ↔ ∀ v ∈ wild p K, ∀ j l, l < j → ev v (a.val j l) = 0 := by
    have k (v) {j l} (lt : l < j) : ev v ((part (wild p K) a).val j l) = 0 ↔ v ∈ wild p K → ev v (a.val j l) = 0 := by simp [val_part, lt.ne', ArtinSoluble.Z.K.Ad.ev_idem]
    exact ⟨fun h v m j l lt => (k v lt).1 (by rw [h lt, map_zero]) m, fun h j l lt => ArtinSoluble.Z.K.Ad.ev_ext fun v => ((k v lt).2 (h v · j l lt)).trans (map_zero _).symm⟩
  have cl : IsClosed {a | a ∈ S} := by
    simp only [ms, Set.setOf_forall]
    repeat refine isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_entry ..) continuous_const
  have le : ∀ b ∈ psRel X (wild p K) δ, b.1 ∈ S := fun b ⟨t, h, _⟩ i j (lt : j < i) => by simp [h i j lt.le, nat_diag, val_diag, lt.ne']
  refine eq_zero_of_local (cpt_ps X _ δ) le fun a ne => ?_
  obtain q | q := em' (a ∈ up N M (T ∩ wild p K))
  · refine null_of_nhds BorelIwasawa.tower (isClosed_up.compl_mem_nhds q) fun f h => van f fun b m => by_contra fun n => ?_
    obtain ⟨c, x, y⟩ := h b n
    exact y (Subgroup.mul_mem _ (fun v k => m v k.1) (mem_up.2 fun v k i j _ _ => (ms c).1 x v k.2 i j (by omega)))
  have out : a ∉ S := fun m => by
    obtain ⟨_, t, h⟩ := Par.exists_tri X (B := Par.noBlk N K) Set.finite_empty (Par.borel_le_parabolic m)
    have k := (Par.mem_ps (finite_wild p K)).1 f.2
    exact ne (by simpa [z, k.off] using k.eqv (Par.noBlk_tri.1 h) 1)
  rw [ms] at out; push Not at out
  obtain ⟨v, w, j, l, lj, n₁⟩ := out
  obtain ⟨k, i, lk, il, n₂ : ev v (a⁻¹.val k i) ≠ 0⟩ := exists_inv_ne (evG v a) lj n₁
  have ij := il.trans_lt lj
  obtain ⟨u, hu⟩ : IsUnit (transvection i j (idem {v})) := by simp [isUnit_iff_isUnit_det, ij.ne]
  have pw (n : ℕ) : (u ^ n).val = transvection i j (idem {v} * n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Units.val_mul, ih, hu, transvection_mul_transvection_same _ _ ij.ne]; simp [mul_add]
  choose c hc using fun n => eig v i j ij (fun m => by
    have x := mem_up.1 q v ⟨m, w⟩ j l
    have y := mem_up.1 (inv_mem q) v ⟨m, w⟩ k i
    simp only [n₁, n₂, imp_false] at x y; omega) _ _ (pw n)
  obtain ⟨n, inv⟩ : ∃ n, ∀ f, L ((ps X _ δ).ρ (u ^ (n + 1)) f) = L f := by
    obtain ⟨e, nil⟩ := nil
    obtain ⟨m, n, lt, x⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun n => (c n : ZMod (p ^ e))) fun _ => Set.mem_univ _
    obtain ⟨n, rfl⟩ : ∃ d, n = d + 1 + m := ⟨n - m - 1, by omega⟩
    obtain ⟨d, x⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 x
    refine ⟨n, ((ps X _ δ).ρ.apply_bijective (u ^ m)).2.forall.2 fun f => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, ← pow_add, hc, hc, sub_eq_iff_eq_add.1 x]; simp [nil]
  refine null_of_nhds BorelIwasawa.tower (((continuous_entry v j l).continuousAt.eventually_ne n₁).and (((continuous_entry v k i).comp continuous_inv).continuousAt.eventually_ne n₂))
    fun f h => eq_zero_of_free (cpt_ps X _ δ) le BorelIwasawa.tower cl nil ?_ inv fun b ne m mem => ?_
  · obtain ⟨s, cs, -, hs⟩ := BruhatCochains.BruhatPeriod.exists_single v
    let r (x : Af K) : GA K N := ⟨transvection i j x, transvection i j (-x), by simp [transvection_mul_transvection_same _ _ ij.ne], by simp [transvection_mul_transvection_same _ _ ij.ne]⟩
    have ct : Continuous fun x : Af K => transvection i j x := continuous_const.add (continuous_matrix fun _ _ => continuous_id.if_const _ continuous_const)
    have cr : Continuous r := Units.continuous_iff.2 ⟨ct, ct.comp continuous_neg⟩
    have t : Tendsto ((p : v.adicCompletion K) ^ ·) atTop (𝓝 0) := Valued.tendsto_zero_pow_of_v_lt_one <| by
      simpa [ArtinSoluble.Z.K.Ad.val_eq] using (ArtinSoluble.Z.K.Ad.val_alg (w := v) (p : K)).trans_lt (mem_wild.1 w)
    refine (((cr.comp cs).tendsto' _ 1 (Units.ext ?_)).comp (t.const_mul (n + 1 : v.adicCompletion K))).congr fun m => Units.ext ?_
    · simp [r, show s 0 = 0 by simpa using hs 0]
    · rw [← pow_mul, pw, ← hs]; simp [r]
  obtain ⟨c, x, y, y' : ev v ((b * c)⁻¹.val k i) ≠ 0⟩ := h b ne
  have := (ms ((b * c)⁻¹ * u ^ ((n + 1) * p ^ m) * (b * c))).1 (by simpa [mul_assoc, pow_mul] using mul_mem (mul_mem (inv_mem x) mem) x) v w k l lk
  generalize b * c = d at y y' this
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  rename_i E
  rw [Units.val_mul, Units.val_mul, pw, Matrix.transvection, mul_add, add_mul, mul_one, Units.inv_mul] at E
  simp [lk.ne', Matrix.mul_apply, Matrix.single_apply, ite_and, y, y', ArtinSoluble.Z.K.Ad.ev_idem, hp.out.ne_zero, Nat.cast_add_one_ne_zero, -coe_units_inv] at E

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
