import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.OrdinaryCentre
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericParallelBlock
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
section
variable {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {G : Type} {K : Ideal R} {x y : Tay E (𝔹 O D) R} {χ : DetChar O D}

theorem Cob.strict {c c' : G → Mat n R} (h : Cob K c c') (so : SocleIdeal K) (t : ∀ g i j, j < i → R.r (c g i j) = 0) {γ}
    (inj : Function.Injective fun i => R.r (c γ i i)) (sl : ∀ i j, j < i → c' γ i j = c γ i j) (g i j) (l : j ≤ i) : c' g i j = c g i j := by
  obtain ⟨Z, m, H⟩ := h
  have k (g i j) (a : ∀ k, i < k → Z k j = 0) (b : ∀ k < j, Z i k = 0) : (c g * Z - Z * c g) i j = (R.r (c g i i) - R.r (c g j j)) • Z i j := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_smul]
    simp only [mul_comm (Z _ _), so.mul _ _ (m _ _)]
    congr 1 <;> refine Fintype.sum_eq_single _ fun k ne => ?_ <;> obtain l | l := ne.lt_or_gt <;> simp [t, a, b, l]
  have up (d : ℕ) : ∀ i j : Fin (n + 1), j < i → n + j < d + i → Z i j = 0 := by
    induction d with
    | zero => omega
    | succ d ih =>
      intro i j lt _
      have := H γ i j lt.le
      rw [sl i j lt, left_eq_add, k γ i j (fun k _ => ih _ _ (by omega) (by omega)) fun k _ => ih _ _ (by omega) (by omega)] at this
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (inj.ne lt.ne'))
  replace up (i j : Fin (n + 1)) (lt) := up (n + 1) i j lt (by omega)
  rw [H g i j l, k g i j (fun k h => up _ _ (l.trans_lt h)) fun k h => up _ _ (h.trans_le l)]
  obtain rfl | lt := l.eq_or_lt
  · simp
  · simp [up _ _ lt]

def jetParameterPullback (x : Tay E (𝔹 O D) R) : Tay E (Ser O Unit) R := x.comp (Ser.ev O fun _ => (uB O D).w)

theorem evalWeight_eq_of_weight_eq (l : IsLocalHom x.pt) (h : (bk x.f).w = (bk y.f).w) : jetParameterPullback x = jetParameterPullback y := RealPair.jet_ext (RealPair.loc_comp l _) fun i => by
  have := Ser.ev_X (O := O) (a := fun _ : Unit => (uB O D).w) (fun _ => Ser.X_mem _) i
  exact (congrArg x.f this).trans (h.trans (congrArg y.f this).symm)

theorem det_le : χ.ideal ≤ x.ker ↔ ∀ v g, ((bk x.f).c v g).det = (jetParameterPullback x).f (χ.X v g) * ∏ i, (bk x.f).δ v g i := by
  have k (v g) : ((uB O D).c v g).det - Ser.ev O (fun _ => (uB O D).w) (χ.X v g) * ∏ i, (uB O D).δ v g i ∈ x.ker ↔
      ((bk x.f).c v g).det = (jetParameterPullback x).f (χ.X v g) * ∏ i, (bk x.f).δ v g i := by
    rw [Tay.ker, RingHom.sub_mem_ker_iff, map_mul, map_prod, AlgHom.map_det]; rfl
  exact Ideal.span_le.trans ⟨fun h v g => (k v g).1 (h ⟨v, g, rfl⟩), by rintro h _ ⟨v, g, rfl⟩; exact (k v g).2 (h v g)⟩

structure Rel (M : DistinguishedWildPrimes D → Mat (2 * D.b) R) (x y : Tay E (𝔹 O D) R) : Prop where
  one : ∀ v, (M v).map R.r = 1
  pt : y.pt = x.pt
  le : blks O D ⊔ parallelBlockIdeal O D ≤ y.ker
  w : (bk y.f).w = (bk x.f).w
  δ : (bk y.f).δ = (bk x.f).δ
  c : ∀ v g, (bk x.f).c (bs v) g * M (bs v) = M (bs v) * (bk y.f).c (bs v) g

theorem pt_fix (l : blks O D ⊔ parallelBlockIdeal O D ≤ x.prime) {g : 𝔹 O D →ₐ[O] 𝔹 O D} (h : ∀ r, r - g r ∈ blks O D ⊔ parallelBlockIdeal O D) : (x.comp g).pt = x.pt :=
  AlgHom.ext fun r => ((RingHom.sub_mem_ker_iff x.pt).1 (l (h r))).symm

namespace Rel
variable {M M' : DistinguishedWildPrimes D → Mat (2 * D.b) R}

theorem exists_ (l : IsLocalHom x.pt) (le : blks O D ⊔ parallelBlockIdeal O D ≤ x.ker) (one : ∀ v, (M v).map R.r = 1) : ∃ y, Rel M x y := by
  obtain ⟨y, pt, bl, w, δ, c⟩ := exists_conj x l (le_sup_left.trans le) one
  refine ⟨y.comp (prH O D), one, (pt_fix (by rw [Tay.prime, pt]; exact le.trans (ker_le x)) sub_parallelHom_mem).trans pt, le_ker_comp blks_sup_parB_le_comap_prH bl, ?_, ?_, fun v => ?_⟩ <;>
    rw [Tay.comp_f, bk_comp_prH]
  · exact w
  · rw [← (parallelBlockIdeal_le_ker_iff x.f).1 (le_sup_right.trans le)]; simp only [pr, δ]
  · rw [pr_apply_bs.2]; exact c _

variable (h : Rel M x y)
include h
theorem par : pr (bk y.f) = bk y.f := (parallelBlockIdeal_le_ker_iff y.f).1 (le_sup_right.trans h.le)

theorem trans {z} (k : Rel M' y z) : Rel (fun v => M v * M' v) x z := ⟨fun v => (map_mul R.r.mapMatrix _ _).trans (by simp [h.one, k.one]), k.pt.trans h.pt, k.le,
  k.w.trans h.w, k.δ.trans h.δ, fun v g => by rw [← mul_assoc, h.c, mul_assoc, k.c, mul_assoc]⟩

theorem map (f : R →ₐ[E.κ] R') : Rel (fun v => (M v).map f) (x.map f) (y.map f) :=
  ⟨fun v => .trans (by ext; exact Lat.r_map f _) (h.one v), h.pt, h.le.trans (RealPair.ker_map y f), congrArg f h.w,
    funext₃ fun v g i => congrArg f (congrFun₃ h.δ v g i), fun v g => by have := congrArg f.mapMatrix (h.c v g); rw [map_mul, map_mul] at this; exact this⟩

theorem unique {z} (l : IsLocalHom y.pt) (k : Rel M' x z) (e : M = M') : y = z := jet_ext y l <| by
  subst e
  rw [← h.par, ← k.par]
  exact parallelBlock_congr (h.w.trans k.w.symm) fun u => ⟨by rw [h.δ, k.δ], funext fun g =>
    ((Matrix.isUnit_iff_isUnit_det _).2 (unit_mat (h.one (bs u)))).mul_left_cancel ((h.c u g).symm.trans (k.c u g))⟩

theorem det (l : IsLocalHom y.pt) (d : χ.ideal ≤ x.ker) : χ.ideal ≤ y.ker := det_le.2 fun v g => by
  have e (g) : ((bk y.f).c (bs v) g).det = (jetParameterPullback y).f (χ.X _ g) * ∏ i, (bk y.f).δ _ g i := by
    rw [evalWeight_eq_of_weight_eq l h.w, h.δ, ← det_le.1 d]
    exact (unit_mat (h.one (bs v))).mul_left_cancel (by rw [← Matrix.det_mul, ← h.c, Matrix.det_mul, mul_comm])
  rw [χ.par v (bs v) g _ rfl (Lo.pull_iff.1 rfl), ← h.par]
  generalize bk y.f = P at e
  simp only [pr]
  cases up v.1.1 <;> simp [sd, sg, e]

theorem all (par : pr (bk x.f) = bk x.f) (v) : ∃ M : Mat (2 * D.b) R, M.map R.r = 1 ∧ ∀ g, (bk x.f).c v g * M = M * (bk y.f).c v g := by
  have c := h.c v
  have one := h.one (bs v)
  rw [← h.par, ← par]
  generalize bk y.f = Q, bk x.f = P, M (bs v) = X at c one
  simp only [pr]
  cases up v.1.1
  swap; · exact ⟨X, one, fun g => c _⟩
  obtain ⟨X, rfl⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (unit_mat one)
  refine ⟨X⁻¹.1ᵀ, ?_, fun g => ?_⟩
  · have := congrArg R.r.mapMatrix X.mul_inv
    rw [map_mul, map_one, show R.r.mapMatrix X.1 = 1 from one, one_mul] at this
    exact Matrix.transpose_eq_one.2 this
  · simp only [sd, Bool.false_eq_true, if_false, ← Matrix.transpose_mul]
    exact congrArg _ (SemiconjBy.units_inv_symm_left (c _).symm)
end Rel

theorem exists_fix {V : ℕ → Ideal (𝔹 O D)} {m} (h : RankInduction₂.IsLocal V (genericBlockIdeal O D)) (l : IsLocalHom x.pt) (so : SocleIdeal K) (le : blks O D ⊔ parallelBlockIdeal O D ≤ x.ker)
    (t : ordinaryBlockIdeal O D ≤ y.prime) (mem : V (m + 1) ⊔ parallelBlockIdeal O D ≤ y.ker) (sub : ∀ r, y.f r - x.f r ∈ K) (w : (bk y.f).w = (bk x.f).w) (δ : (bk y.f).δ = (bk x.f).δ)
    (cob : ∀ v, Cob K ((bk x.f).c (bs v)) ((bk y.f).c (bs v))) : ∃ M z, Rel M x z ∧ V (m + 1) ≤ z.ker := by
  have ex (u) : ∃ Z : Mat (2 * D.b) R, (∀ i j, Z i j ∈ K) ∧ (u ∈ Set.range bs → ∀ g i j, j ≤ i →
      (bk y.f).c u g i j = (bk x.f).c u g i j + ((bk x.f).c u g * Z - Z * (bk x.f).c u g) i j) := by
    obtain ⟨v, rfl⟩ | n := em (u ∈ Set.range bs)
    exacts [(cob v).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨0, fun _ _ => K.zero_mem, (n · |>.elim)⟩]
  choose Z mZ H using ex
  have one {B : Type} [CommRing B] [Algebra E.κ B] (f : R →ₐ[E.κ] B) (k : ∀ a ∈ K, f a = 0) (v) : (1 + Z v).map f = 1 := by
    ext i j; simp [Matrix.one_apply, k _ (mZ v i j)]
  obtain ⟨z, r⟩ := Rel.exists_ l le (one R.r so.r)
  obtain ⟨R', f, -, ker⟩ := Form.exists_quot R K so.ne_top
  have e : z.map f = x.map f := (r.map f).unique (M' := fun _ => 1) (show IsLocalHom z.pt from r.pt ▸ l)
    ⟨by simp, rfl, le.trans (RealPair.ker_map x f), rfl, rfl, fun _ _ => by rw [mul_one, one_mul]⟩ (funext (one f fun a => (ker a).2))
  have s (a) : z.f a - x.f a ∈ K := (ker _).1 ((map_sub ..).trans (sub_eq_zero.2 (congrArg (·.f a) e)))
  refine ⟨_, z, r, of_strict h so (x := y) (fun a => by simpa using K.sub_mem (s a) (sub a)) t (le_sup_left.trans mem) (le_sup_left.trans r.le)
    (r.w.trans w.symm) (r.δ.trans δ.symm) fun v g i j l => ?_⟩
  rw [← r.par, ← (parallelBlockIdeal_le_ker_iff y.f).1 (le_sup_right.trans mem)]
  simp only [pr, sd_sd]
  generalize Lo.pull v.1 g = g
  rw [H _ ⟨v, rfl⟩ _ i j l, ← Matrix.add_apply]
  have c := r.c v g
  have k : Z (bs v) * (bk z.f).c (bs v) g = Z (bs v) * (bk x.f).c (bs v) g := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_comm (Z _ _ _), so.mul _ _ (mZ _ _ _)]
    exact congrArg (· • _) (sub_eq_zero.1 ((map_sub ..).symm.trans (so.r _ (s _))))
  rw [mul_one_add, one_add_mul, k] at c
  rw [← add_sub_assoc, c, add_sub_cancel_right]

theorem sd_tri {B : Type} [CommRing B] [Group G] {s} {c : G → Mat n B} (one : c 1 = 1) (mul : ∀ g h, c (g * h) = c g * c h) {g}
    (t : ∀ i k, Out s i k → c g i k = 0) (i j) (l : j < i) : sd s c g i j = 0 := by
  cases s
  swap; · exact t i j l
  have e : (c g⁻¹)ᵀ * (c g)ᵀ = 1 := by rw [← Matrix.transpose_mul, ← mul, mul_inv_cancel, one, Matrix.transpose_one]
  let _ := (IsUnit.of_mul_eq_one_right _ e).invertible
  have := Matrix.blockTriangular_inv_of_blockTriangular (M := (c g)ᵀ) (b := id) fun i j l => t j i l
  rw [Matrix.inv_eq_left_inv e] at this
  exact this l

theorem strict_parallelBlock {V : ℕ → Ideal (𝔹 O D)} {m} (h : IsCond V χ) (l : IsLocalHom y.pt) (so : SocleIdeal K) (mem : V m ≤ y.ker) (t : ordinaryBlockIdeal O D ≤ y.prime) {u : DistinguishedWildPrimes D}
    (cob : Cob K (sd (up u.1.1) ((bk y.f).c u)) (sd (up u.1.1) ((pr (bk y.f)).c u))) :
    ∀ g i j, j ≤ i → sd (up u.1.1) ((pr (bk y.f)).c u) g i j = sd (up u.1.1) ((bk y.f).c u) g i j := by
  obtain ⟨γ, H⟩ := h.slice
  obtain ⟨g, e, I, ne, sl⟩ := H u
  obtain ⟨g', e', -, -, sl'⟩ := H (bs u)
  have J : JetBlk (bk y.f) := jet_blk y l ((h.ge _).trans mem)
  have T : IsTri ((bk y.f).map R.r) := tri_res y t
  have a := sd_tri (J.one u) (J.mul u) (g := g) fun i k o => mem (sl m i k o)
  have b := sd_tri (J.one (bs u)) (J.mul _) (g := g') fun i k o => mem (sl' m i k o)
  obtain rfl : Lo.pull u.1 g = g' := Lo.pull_iff.2 (by
    rw [e, ← at_base (fun _ g => g.1.1) g', Lo.pull_val, mul_assoc, e', inv_mul_cancel_left, Lo.base_base])
  generalize bk y.f = P at J T a b cob
  refine cob.strict so (γ := g) (fun g i j l => ?_) (fun i j e => (h_anti D).injective (eps_inj O ne (Units.ext (padicInt_ringHom_injective₂ (zp E) (by simp [NeZero.ne p]) ?_))))
    fun i j l => ?_
  · cases e : up u.1.1 <;> exact T.tri u _ _ _ (by simpa [out_iff, e])
  · have k (i) : R.r (sd (up u.1.1) (P.c u) g i i) = zp E (D.K.ε g.1 ^ D.h i).1 := by
      rw [zp_val_zpow, ← J.wt u g i I]; cases up u.1.1 <;> exact T.diag ..
    exact (k i).symm.trans (e.trans (k j))
  · rw [a i j l, ← b i j l]; simp only [pr, sd_sd, Lo.up_base, sd_true]

theorem exists_next {V : ℕ → Ideal (𝔹 O D)} {k} {z : 𝔹 O D →ₐ[O] E.Λ} (pos : k ≠ 0) (le : V (k + 1) ≤ V k) (s : Steps (V k ⊔ parallelBlockIdeal O D) k z)
    (s' : Steps (V (k + 1)) (k + 1) z) : ∃ (R : ArtinLocalAlgebra E.κ) (w : R) (y : _), RealPair.IsJetRing k w ∧ SocleIdeal (.span {w ^ k}) ∧ JetWithConstantDelta (V (k + 1)) z w y ∧
      ∀ r ∈ V k ⊔ parallelBlockIdeal O D, y.f r ∈ Ideal.span {w ^ k} := by
  obtain ⟨R, w, J⟩ := exists_artinLocal_jet E.κ k
  have so : SocleIdeal (.span {w ^ k}) := .of (by simp [J.r_w, pos]) fun s => by rw [mul_comm, J.top_mul]
  obtain ⟨R', f, su, ker⟩ := Form.exists_quot R _ so.ne_top
  obtain ⟨y', o⟩ := s.exists_on R' (f w) (by rw [← map_pow, ker]; exact Ideal.subset_span rfl)
  obtain ⟨y, on, e⟩ := s'.raise su so ker J.pow ⟨o.pt, le.trans (le_sup_left.trans o.le), o.w, o.δ⟩
  exact ⟨R, w, y, J, so, on, fun r m => (ker _).1 ((e r).trans (o.le m))⟩

def Uniq (χ : DetChar O D) (z : 𝔹 O D →ₐ[O] E.Λ) (Tr : ∀ R : ArtinLocalAlgebra E.κ, DistinguishedWildPrimes D → Blk D R → Prop) : Prop :=
  ∀ ⦃R⦄ (x y : Tay E (𝔹 O D) R) (u) {ϑ : R}, ϑ ≠ 0 → SocleIdeal (.span {ϑ}) → (∀ r, y.f r - x.f r ∈ Ideal.span {ϑ}) → x.pt = z → y.pt = z →
    blks O D ≤ x.ker → blks O D ≤ y.ker → χ.ideal ≤ x.ker → χ.ideal ≤ y.ker → (bk y.f).w = (bk x.f).w → (bk y.f).δ = (bk x.f).δ →
    Tr R u (bk x.f) → Tr R u (bk y.f) → Cob (.span {ϑ}) (sd (up u.1.1) ((bk x.f).c u)) (sd (up u.1.1) ((bk y.f).c u))

theorem par_next {V : ℕ → Ideal (𝔹 O D)} {k} {z : 𝔹 O D →ₐ[O] E.Λ} (h : IsCond V χ) (pos : k ≠ 0) (s : Steps (V k ⊔ parallelBlockIdeal O D) k z) (s' : Steps (V (k + 1)) (k + 1) z)
    (Tr : ∀ R : ArtinLocalAlgebra E.κ, DistinguishedWildPrimes D → Blk D R → Prop) (cg : ∀ {R : ArtinLocalAlgebra E.κ} {u} {P Q : Blk D R}, Tr R u P → P.δ = Q.δ → P.c u = Q.c u → Tr R u Q)
    (base : ∀ {R u P}, Tr R (bs u) P → pr P = P → Tr R u P) (un : Uniq χ z Tr)
    (H : ∀ (R : ArtinLocalAlgebra E.κ) (y y₀ : Tay E (𝔹 O D) R) (u), IsArc (k + 1) y → IsArc (k + 1) y₀ → y₀.pt = z → V (k + 1) ≤ y.ker → parallelBlockIdeal O D ≤ y₀.ker →
      y.f (uB O D).w = y₀.f (uB O D).w → (∀ r, y.f (uB O D).w ^ k ∣ y.f r - y₀.f r) → (bk y.f).c u = (bk y₀.f).c u → Tr R u (bk y₀.f)) :
    (uB O D).w ^ k ∉ sat (V (k + 1) ⊔ parallelBlockIdeal O D) (RingHom.ker z) := by
  obtain ⟨R, w, y, J, so, on, mem⟩ := exists_next pos (h.anti k.le_succ) s s'
  have ne : w ^ k ≠ 0 := mt (J.len k).1 (by omega)
  have bl := (h.ge _).trans on.le
  have t : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ y.prime := by rw [Tay.prime, on.pt]; exact s.tri
  have arc {I} {y : Tay E (𝔹 O D) R} (o : JetWithConstantDelta I z w y) (l : blks O D ≤ I) : IsArc (k + 1) y :=
    ⟨by rw [o.w]; exact J.gen, by rw [o.w]; exact J.len, l.trans o.le, by rw [o.pt]; exact congrFun₃ o.δ⟩
  have copy (g : 𝔹 O D →ₐ[O] 𝔹 O D) (b : blks O D ≤ (blks O D).comap g) (sub : ∀ r, r - g r ∈ blks O D ⊔ parallelBlockIdeal O D) (c)
      (e : bk (y.f.comp g) = { bk y.f with c := c }) :
      ∃ x, JetWithConstantDelta (blks O D ⊔ parallelBlockIdeal O D) z w x ∧ bk x.f = pr { bk y.f with c := c } ∧ ∀ r, y.f r - x.f r ∈ Ideal.span {w ^ k} := by
    have sub (r) : r - g.comp (prH O D) r ∈ blks O D ⊔ parallelBlockIdeal O D := sub_add_sub_cancel r _ _ ▸ add_mem (sub_parallelHom_mem r) (sub (prH O D r))
    have e : bk (y.comp (g.comp (prH O D))).f = pr { bk y.f with c := c } := by rw [Tay.comp_f, ← AlgHom.comp_assoc, bk_comp_prH, e]
    refine ⟨_, ⟨(pt_fix ((sup_le_sup_right le_sup_left _).trans t) sub).trans on.pt, fun _ m => bl (b (blks_sup_parB_le_comap_prH m)), (congrArg Blk.w e).trans on.w, ?_⟩, e,
      fun r => map_sub y.f r _ ▸ mem _ (sup_le_sup_right (h.ge k) (parallelBlockIdeal O D) (sub r))⟩
    rw [e, ← (parallelBlockIdeal_le_ker_iff z).1 (le_sup_right.trans s.tri), parallelBlock_map]; simp only [pr, on.δ]
  have tr (u) : Tr R u (bk y.f) := by
    obtain ⟨x, o, e, sub⟩ := copy _ (blks_le_comap_mvH u) (sub_mv u) _ (bk_comp_mvH y.f u)
    have c : (bk x.f).c u = (bk y.f).c u := by rw [e]; exact map_action_compat
    exact cg (H R y x u (arc on (h.ge _)) (arc o le_sup_left) o.pt on.le (le_sup_right.trans o.le) (on.w.trans o.w.symm)
      (fun r => by rw [on.w]; exact Ideal.mem_span_singleton.1 (sub r)) c.symm) (o.δ.trans on.δ.symm) c
  obtain ⟨x, o, (e : _ = pr (bk y.f)), sub⟩ := copy (.id O _) (fun _ m => m) (by simp) (bk y.f).c rfl
  replace sub r := sub_mem_comm_iff.1 (sub r)
  have r : Rel (fun _ => 1) y x := ⟨by simp, o.pt.trans on.pt.symm, o.le, o.w.trans on.w.symm, o.δ.trans on.δ.symm, fun v g => by rw [e, pr_apply_bs.2, mul_one, one_mul]⟩
  have d := (h.det _).trans on.le
  have le := of_strict h.toIsLocal so sub (le_sup_left.trans t) on.le (le_sup_left.trans o.le) r.w r.δ fun u => by
    have := un y x u ne so sub on.pt o.pt bl (le_sup_left.trans o.le) d (r.det (o.pt ▸ s.loc) d) r.w r.δ (tr u)
      (base (cg (tr _) r.δ.symm (by rw [e, pr_apply_bs.2])) r.par)
    rw [e] at this ⊢
    exact strict_parallelBlock h (on.pt ▸ s.loc) so on.le (le_sup_left.trans t) this
  rw [← o.pt]
  exact fun m => ne (by rw [← o.w, ← map_pow]; exact sat_le_ker x (sup_le le (le_sup_right.trans o.le)) m)

theorem exists_rel {V : ℕ → Ideal (𝔹 O D)} {m} {z : 𝔹 O D →ₐ[O] E.Λ} (h : IsCond V χ) (s : Steps (V (m + 1) ⊔ parallelBlockIdeal O D) (m + 1) z)
    (Tr : ∀ R : ArtinLocalAlgebra E.κ, DistinguishedWildPrimes D → Blk D R → Prop) (un : Uniq χ z Tr)
    (mp : ∀ {R R' : ArtinLocalAlgebra E.κ} {u P} (Q : Blk D R'), Tr R (bs u) P → ∀ (f : R →ₐ[E.κ] R'), Q.δ = (P.map f).δ → ∀ M : Mat (2 * D.b) R', M.map R'.r = 1 →
      (∀ g, (P.c (bs u) g).map f * M = M * Q.c (bs u) g) → Tr R' (bs u) Q)
    (H : ∀ (R) (y : Tay E (𝔹 O D) R) (u), y.pt = z → V (m + 1) ⊔ parallelBlockIdeal O D ≤ y.ker → Tr R u (bk y.f)) (R : ArtinLocalAlgebra E.κ) :
    ∀ x : Tay E (𝔹 O D) R, x.pt = z → blks O D ⊔ parallelBlockIdeal O D ≤ x.ker → χ.ideal ≤ x.ker → x.f (uB O D).w ^ (m + 1) = 0 → (∀ u, Tr R (bs u) (bk x.f)) →
      ∃ M y, Rel M x y ∧ V (m + 1) ≤ y.ker := by
  induction R using artinian_small_extension_induction with
  | zero R inj =>
    refine fun x pt le _ _ _ => ⟨fun _ => 1, x, ⟨by simp, rfl, le, rfl, rfl, fun _ _ => by rw [mul_one, one_mul]⟩, fun r m => RingHom.mem_ker.2 (inj ?_)⟩
    rw [x.res, pt, RingHom.mem_ker.1 (s.le (Ideal.mem_sup_left m)), map_zero, map_zero]
  | step R R' f ϑ ne so su ker ih =>
    intro x pt le d nil tr
    obtain ⟨M', y', r', mem⟩ := ih (x.map f) pt (le.trans (RealPair.ker_map x f)) (d.trans (RealPair.ker_map x f)) ((map_pow f _ _).symm.trans ((congrArg f nil).trans (map_zero f)))
      fun u => mp _ (tr u) f rfl 1 (by simp) fun g => by rw [mul_one, one_mul]; rfl
    choose σ hσ using su
    obtain ⟨y, r⟩ := Rel.exists_ (M := fun v => (M' v).map σ) (pt ▸ s.loc) le fun v => .trans (by ext; simp [← Lat.r_map f, hσ]) (r'.one v)
    have py := r.pt.trans pt
    have l : IsLocalHom y.pt := py ▸ s.loc
    obtain rfl := (r.map f).unique l r' (by ext; exact hσ _)
    obtain ⟨v, pv, sub, δ, w, mv⟩ := s.step y so py (fun a m => (ker _).1 (sup_le mem (le_sup_right.trans r'.le) m))
      ((congrArg (· ^ (m + 1)) r.w).trans nil) (le_ker_comp triB_sup_parB_le_comap_dgH r.le)
    have mV := le_sup_left.trans mv
    obtain ⟨M, t, k, mem⟩ := exists_fix h.toIsLocal l so r.le (by rw [Tay.prime, pv]; exact le_sup_left.trans s.tri) mv sub w δ fun u => by
      simpa only [Lo.up_base, sd_true] using un y v (bs u) ne so sub py pv (le_sup_left.trans r.le) ((h.ge _).trans mV) (r.det l d) ((h.det _).trans mV) w δ
        (mp _ (tr u) (.id _ _) r.δ _ (r.one _) (r.c u)) (H R v _ pv mv)
    exact ⟨_, t, r.trans k, mem⟩
end

variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C]
  [Algebra O C] {N : Num O C}

theorem uniq (bd : ∀ a : O, ‖algebraMap O C a‖ ≤ 1) (χ : DetChar O D) {z : 𝔹 O D →ₐ[O] N.Λ} (ge : genericBlockIdeal O D ≤ RingHom.ker z)
    (v : HasLocalConditionAtP ((uB O D).map (N.Λ.val.comp z))) {Tr : ∀ R : ArtinLocalAlgebra C, DistinguishedWildPrimes D → Blk D R → Prop} (h : ∀ u, ∃ π : LocalGroupEmbedding u, ∀ R P, Tr R u P → π.Periods C P) :
    Uniq (E := N.E) χ z Tr := by
  rintro R x y u ϑ ne so sub rfl pt b b' d d' w δ t t'
  obtain ⟨π, h⟩ := h u
  exact unique bd π b (le_sup_left.trans (triangular_sup_parallel_le_genericBlockIdeal.trans ge)) b' pt v ne so sub δ
    (fun g => (det_le.1 d' u g).trans (.trans (by rw [evalWeight_eq_of_weight_eq (x := y) (num_local _) w, δ]) (det_le.1 d u g).symm)) (h _ _ t) (h _ _ t')

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
