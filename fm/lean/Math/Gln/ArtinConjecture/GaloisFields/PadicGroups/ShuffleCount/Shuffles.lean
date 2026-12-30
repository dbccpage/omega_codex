import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Factorisation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv

variable {x : LocalCorrespondence.LF} {n i : ℕ}

def IsSh (i : ℕ) (w : Perm (Fin n)) : Prop := ∀ a b : Fin n, (a.val < i ↔ b.val < i) → a < b → w a < w b

abbrev Shuffle₂ (n i : ℕ) : Type := {w : Perm (Fin n) // IsSh i w}

def P0 (w : Perm (Fin n)) : GL (Fin n) x.K := SymplecticTransfer.permGL x.K w

theorem mul_P0 (w : Perm (Fin n)) (g : GL (Fin n) x.K) (a c : Fin n) : (g * P0 w).val a c = g.val a (w c) :=
  SymplecticTransfer.mul_permGL w g a c

theorem P0_inv (w : Perm (Fin n)) (g : GL (Fin n) x.K) (a c : Fin n) : ((P0 w)⁻¹ * g).val a c = g.val (w a) c :=
  SymplecticTransfer.permGL_inv_mul w g a c

theorem conj_permMatrix_apply (w : Perm (Fin n)) (g : GL (Fin n) x.K) (a c : Fin n) :
    ((P0 w)⁻¹ * g * P0 w).val a c = g.val (w a) (w c) := by rw [mul_P0, P0_inv]

theorem sh_bij {w w' : Shuffle₂ n i} (h : ∀ r, (∃ a : Fin n, a.val < i ∧ w.1 a = r) ↔ ∃ a : Fin n, a.val < i ∧ w'.1 a = r) :
    w = w' := by
  have key : ∀ p : Prop → Prop, (p = id ∨ p = Not) → ∀ a : Fin n, p (a.val < i) → w.1 a = w'.1 a := by
    intro p hp a ha
    have mono : ∀ u : Shuffle₂ n i, StrictMono fun c : {c : Fin n // p (c.val < i)} => u.1 c.1 := fun u c d hcd =>
      u.2 c.1 d.1 (by rcases hp with rfl | rfl; exacts [iff_of_true c.2 d.2, iff_of_false c.2 d.2]) hcd
    have e : Set.range (fun c : {c : Fin n // p (c.val < i)} => w.1 c.1) = Set.range (fun c : {c : Fin n // p (c.val < i)} => w'.1 c.1) := by
      ext r
      simp only [Set.mem_range, Subtype.exists, exists_prop]
      rcases hp with rfl | rfl
      · exact h r
      · have hh := not_congr (h r)
        simp only [not_exists, not_and] at hh
        constructor
        · rintro ⟨c, hc, rfl⟩
          exact ⟨w'.1.symm (w.1 c), fun l => hh.1 (fun d hd e => hc (w.1.injective e ▸ hd)) _ l (by simp), by simp⟩
        · rintro ⟨c, hc, rfl⟩
          exact ⟨w.1.symm (w'.1 c), fun l => hh.2 (fun d hd e => hc (w'.1.injective e ▸ hd)) _ l (by simp), by simp⟩
    exact congrFun ((StrictMono.range_inj (mono w) (mono w')).1 e) ⟨a, ha⟩
  refine Subtype.ext (Equiv.ext fun a => ?_)
  by_cases ha : a.val < i
  · exact key id (Or.inl rfl) a ha
  · exact key Not (Or.inr rfl) a ha

theorem sh_split (i : ℕ) (σ : Perm (Fin n)) :
    ∃ (w : Shuffle₂ n i) (s : Perm (Fin n)), (∀ a : Fin n, (s a).val < i ↔ a.val < i) ∧ σ = w.1 * s := by
  let T : Finset (Perm (Fin n)) := Finset.univ.filter fun s => ∀ a : Fin n, (s a).val < i ↔ a.val < i
  obtain ⟨s, hs, hmax⟩ := T.exists_max_image (fun s => ∑ a : Fin n, a.val * (σ (s a)).val)
    ⟨1, by simp [T]⟩
  have hb : ∀ a, (s a).val < i ↔ a.val < i := (Finset.mem_filter.1 hs).2
  have hw : IsSh i (σ * s) := fun a b hab hlt => by
    by_contra hcon
    have hne : σ (s a) ≠ σ (s b) := fun e => hlt.ne (s.injective (σ.injective e))
    have h' : σ (s b) < σ (s a) := lt_of_le_of_ne (not_lt.1 hcon) hne.symm
    have hmem : s * Equiv.swap a b ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c => by
      rw [Perm.mul_apply, hb, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact hab.symm
      · subst h2; exact hab
      · exact Iff.rfl⟩
    have hle := hmax _ hmem
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlt.ne', Finset.mem_univ b⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlt.ne', Finset.mem_univ b⟩),
      Finset.sum_congr rfl (fun c hc => by
        simp only [Finset.mem_erase] at hc
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc.2.1 hc.1])] at hle
    simp only [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
    have h1 : (a : ℕ) < b := hlt
    have h2 : ((σ (s b) : Fin n) : ℕ) < σ (s a) := h'
    nlinarith
  refine ⟨⟨σ * s, hw⟩, s⁻¹, fun a => ?_, by simp [mul_assoc]⟩
  conv_rhs => rw [← (show s (s⁻¹ a) = a by simp), hb]

def wt (w : Shuffle₂ n i) : ℕ := ∑ a : {a : Fin n // a.val < i}, (w.1 a.1).val

def mu (w : Shuffle₂ n i) (g : GL (Fin n) x.K) : x.K :=
  (g.val.submatrix (fun a : {a : Fin n // a.val < i} => w.1 a.1) (fun a => a.1)).det

theorem mu_self (w : Shuffle₂ n i) : mu (x := x) w (P0 w.1) = 1 := by
  unfold mu
  rw [← Matrix.det_one (R := x.K) (n := {a : Fin n // a.val < i})]
  congr 1
  ext a c
  simp [P0, SymplecticTransfer.permGL, Matrix.one_apply, Subtype.ext_iff]

theorem uni_col (u : RamanujanSelberg.Blk n i → x.K) (d c : Fin n) (hc : c.val < i) :
    (RamanujanSelberg.uni u).val d c = if d = c then 1 else 0 := by
  rw [ArtinGaloisProofs.f43.uni_val u, Matrix.add_apply, Matrix.one_apply]
  simp [RamanujanSelberg.blk, not_le.2 hc]

theorem lev_col (M : GL (Fin n) x.K) {l : GL (Fin n) x.K} (hl : IsLev i l) (u : RamanujanSelberg.Blk n i → x.K) (r c : Fin n)
    (hc : c.val < i) : (M * l * RamanujanSelberg.uni u).val r c = ∑ d : {d : Fin n // d.val < i}, M.val r d.1 * l.val d.1 c := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [uni_col u c c hc, if_pos rfl, mul_one, Units.val_mul, Matrix.mul_apply,
      ← Finset.sum_subtype (Finset.univ.filter fun d : Fin n => d.val < i) (by simp) (fun d => M.val r d * l.val d c)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [hl d c (by simp [hd, hc]), mul_zero]
  · intro d _ hd
    rw [uni_col u d c hc, if_neg hd, mul_zero]
  · simp

theorem mu_ne {w w' : Shuffle₂ n i} {b l : GL (Fin n) x.K} (hb : b.val.BlockTriangular id) (hl : IsLev i l)
    (u : RamanujanSelberg.Blk n i → x.K) (h : mu w (b * P0 w'.1 * l * RamanujanSelberg.uni u) ≠ 0) : wt w ≤ wt w' ∧ (wt w = wt w' → w = w') := by
  let M : Matrix {a : Fin n // a.val < i} {a : Fin n // a.val < i} x.K :=
    Matrix.of fun a d => b.val (w.1 a.1) (w'.1 d.1)
  let L : Matrix {a : Fin n // a.val < i} {a : Fin n // a.val < i} x.K := Matrix.of fun d c => l.val d.1 c.1
  have e : (b * P0 w'.1 * l * RamanujanSelberg.uni u).val.submatrix (fun a : {a : Fin n // a.val < i} => w.1 a.1) (fun a => a.1) =
      M * L := Matrix.ext fun a c => by
    rw [Matrix.submatrix_apply, lev_col _ hl u _ _ c.2, Matrix.mul_apply]
    simp [M, L, mul_P0]
  rw [mu, e, Matrix.det_mul] at h
  have hM := left_ne_zero_of_mul h
  rw [Matrix.det_apply] at hM
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  have hle : ∀ a, w.1 (π a).1 ≤ w'.1 a.1 := fun a => by
    by_contra hc
    refine hπ ?_
    have h0 : ∏ c, M (π c) c = 0 := Finset.prod_eq_zero (Finset.mem_univ a) (hb (not_le.1 hc))
    exact (congrArg _ h0).trans (smul_zero _)
  have hs : ∑ a : {a : Fin n // a.val < i}, (w.1 (π a).1).val = wt w := Equiv.sum_comp π fun a => (w.1 a.1).val
  refine ⟨hs ▸ Finset.sum_le_sum fun a _ => hle a, fun he => sh_bij fun r => ?_⟩
  have heq : ∀ a, w.1 (π a).1 = w'.1 a.1 := fun a => Fin.ext
    ((Finset.sum_eq_sum_iff_of_le (f := fun a => (w.1 (π a).1).val) (g := fun a => (w'.1 a.1).val)
      fun a _ => Fin.le_def.1 (hle a)).1 (hs.trans he) a (Finset.mem_univ _))
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(π.symm ⟨a, ha⟩).1, (π.symm ⟨a, ha⟩).2, by rw [← heq, π.apply_symm_apply]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(π ⟨a, ha⟩).1, (π ⟨a, ha⟩).2, heq ⟨a, ha⟩⟩

theorem uni_ent (u : RamanujanSelberg.Blk n i → x.K) (q : RamanujanSelberg.Blk n i) : (RamanujanSelberg.uni u).val q.1.1 q.1.2 = u q := ArtinGaloisProofs.f43.uni_apply u q

def TransversalCoordinates (w : Shuffle₂ n i) : Set (RamanujanSelberg.Blk n i) := {p | w.1 p.1.2 < w.1 p.1.1}

theorem bound {w : Shuffle₂ n i} {p k : GL (Fin n) x.K} {u : RamanujanSelberg.Blk n i → x.K}
    (hp : ∀ a c, w.1 c < w.1 a → p.val a c = 0) (hk : ∀ a c, ‖k.val a c‖ ≤ 1) (e : p * RamanujanSelberg.uni u = k)
    {ε : ℝ} (hε : 0 < ε) (hd : ε ≤ ‖(k.val.submatrix (fun a : {a : Fin n // a.val < i} => a.1) (fun a => a.1)).det‖) :
    ∀ q ∈ TransversalCoordinates w, ‖u q‖ ≤ (max 1 ε⁻¹) ^ n := by
  have col : ∀ a c : Fin n, c.val < i → k.val a c = p.val a c := fun a c hc => by
    rw [← e, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c]
    · rw [uni_col u c c hc, if_pos rfl, mul_one]
    · intro d _ hd'; rw [uni_col u d c hc, if_neg hd', mul_zero]
    · simp
  have tri : (k.val.submatrix (fun a : {a : Fin n // a.val < i} => a.1) (fun a => a.1)).BlockTriangular id :=
    fun a c hac => by
      rw [Matrix.submatrix_apply, col _ _ c.2]
      exact hp _ _ (w.2 c.1 a.1 (iff_of_true c.2 a.2) hac)
  rw [Matrix.det_of_isUpperTriangular tri, norm_prod] at hd
  have hdiag : ∀ a : Fin n, a.val < i → ε ≤ ‖p.val a a‖ := fun a ha => by
    refine hd.trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : {a : Fin n // a.val < i})), ← col a a ha]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun c _ => hk _ _)
  set E := max 1 ε⁻¹ with hE
  have h1 : (1 : ℝ) ≤ E := le_max_left _ _
  suffices H : ∀ (d : ℕ) (q : RamanujanSelberg.Blk n i), q ∈ TransversalCoordinates w → i ≤ q.1.1.val + d → ‖u q‖ ≤ E ^ d from fun q hq =>
    (H i q hq (by omega)).trans (pow_le_pow_right₀ h1 (by have := q.1.2.isLt; have := q.2.2; omega))
  intro d
  induction d with
  | zero => intro q _ hd'; exact absurd q.2.1 (by omega)
  | succ d ih =>
    rintro ⟨⟨a, c⟩, ha, hc⟩ hq hd'
    simp only [TransversalCoordinates, Set.mem_ofPred_eq] at hq hd'
    have hs : k.val a c = ∑ a' : Fin n, p.val a a' * (RamanujanSelberg.uni u).val a' c := by
      rw [← e, Units.val_mul, Matrix.mul_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hs
    have ua : (RamanujanSelberg.uni u).val a c = u ⟨(a, c), ha, hc⟩ := uni_ent u ⟨(a, c), ha, hc⟩
    rw [ua] at hs
    have hrest : ‖∑ a' ∈ Finset.univ.erase a, p.val a a' * (RamanujanSelberg.uni u).val a' c‖ ≤ E ^ d := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (zero_le_one.trans h1) _) fun a' ha' => ?_
      by_cases hz : p.val a a' = 0
      · rw [hz, zero_mul, norm_zero]; positivity
      have hle : w.1 a ≤ w.1 a' := not_lt.1 fun l => hz (hp a a' l)
      rw [norm_mul]
      by_cases h' : a'.val < i
      · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
        · rw [← col a a' h']; exact hk _ _
        · have hlt : a < a' := by
            rcases lt_trichotomy a a' with l | l | l
            · exact l
            · exact absurd l.symm (Finset.ne_of_mem_erase ha')
            · exact absurd (w.2 a' a (iff_of_true h' ha) l) (not_lt.2 hle)
          rw [show (RamanujanSelberg.uni u).val a' c = u ⟨(a', c), h', hc⟩ from uni_ent u ⟨(a', c), h', hc⟩]
          exact ih _ (lt_of_lt_of_le hq hle) (by have : (a : ℕ) < a' := hlt; simp only; omega)
      · have e0 : (RamanujanSelberg.uni u).val a' c = if a' = c then 1 else 0 := by
          rw [show (RamanujanSelberg.uni u).val = 1 + RamanujanSelberg.blk u from rfl, Matrix.add_apply, Matrix.one_apply]; simp [RamanujanSelberg.blk, h']
        rw [e0]
        split_ifs with l
        · subst l; exact absurd hq (not_lt.2 hle)
        · rw [norm_zero, mul_zero]; positivity
    have key : p.val a a * u ⟨(a, c), ha, hc⟩ = k.val a c - ∑ a' ∈ Finset.univ.erase a, p.val a a' * (RamanujanSelberg.uni u).val a' c := by
      rw [hs]; ring
    have hn : ε * ‖u ⟨(a, c), ha, hc⟩‖ ≤ E ^ d := by
      refine (mul_le_mul_of_nonneg_right (hdiag a ha) (norm_nonneg _)).trans ?_
      rw [← norm_mul, key, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hk a c).trans (one_le_pow₀ h1)) ?_)
      rw [norm_neg]; exact hrest
    calc ‖u ⟨(a, c), ha, hc⟩‖ ≤ ε⁻¹ * E ^ d := by rw [le_inv_mul_iff₀ hε]; exact hn
      _ ≤ E * E ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans h1) _)
      _ = E ^ (d + 1) := (pow_succ' E d).symm


end ArtinGaloisProofs.ShuffleOrbitFiltration
