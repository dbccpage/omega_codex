import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariants.LerayHirsch
noncomputable section
namespace ArtinAllFields.Zeta.DerivedInvariants
open Ch Fix
set_option backward.isDefEq.respectTransparency false
variable {A M M' T T' P : Type} [CommRing A] {q k : ℕ} {e n : ℤ} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc A q) M]
  [AddCommGroup M'] [DifferentialGrading M'] [Module (Cyc A q) M'] [AddCommGroup T] [DifferentialGrading T] [Module A T] [AddCommGroup T'] [DifferentialGrading T'] [Module A T']
  [AddCommGroup P] [DifferentialGrading P] [Module A P] {red : M → T} {red' : M' → T'} {F F' : M →ₗ[Cyc A q] M'} {κ : T → T} {κ' : T' → T'}

theorem Lin.htpy {f g H : P → T} (h : Lin (.id A) (e + 1) H) (eq : ∀ x, f x - g x = d (H x) + H (d x)) : Htpy A e f g := ⟨h.map, h.deg, eq⟩

variable (h : IsRed A q red)
include h

theorem lin_red : Lin (Cyc.aug A q).toRingHom 0 red := ⟨h.add, h.smul, h.hom.deg⟩
theorem red_sub (x y) : red (x - y) = red x - red y := (lin_red h).map.map_sub x y
theorem red_zsmul (n : ℤ) (x) : red (n • x) = n • red x := map_zsmul (lin_red h).map n x
theorem red_alg (a : A) (x) : red (algebraMap A (Cyc A q) a • x) = a • red x := by rw [h.smul, AlgHom.commutes]; rfl

theorem factor {N : Type} [AddCommGroup N] (f : M →+ N) (z : ∀ x, f (per A q 0 • x) = 0) (x) : f (Function.invFun red (red x)) = f x := by
  obtain ⟨y, e⟩ := h.ker (Function.invFun red (red x) - x) (by rw [red_sub h, Function.invFun_eq (h.surj _), sub_self])
  rw [← sub_eq_zero, ← map_sub, e, z]

omit [Module A P] in
theorem descend {B : Type} [CommRing B] [Module B P] {χ : Cyc A q →+* B} {g : M → P} (hg : Lin χ e g) {f : T → P} (eq : ∀ x, f (red x) = g x) :
    Lin (χ.comp (algebraMap A _)) e f :=
  ⟨h.surj.forall₂.2 fun x y => by simp only [← h.add, eq, hg.add], fun a => h.surj.forall.2 fun x => by rw [← red_alg h, eq, eq, hg.smul]; rfl,
    fun n x m => by obtain ⟨x, m, rfl⟩ := (lin_red h).homog h.up h.down m ((h.surj x).imp fun _ => Eq.symm); rw [eq]; exact hg.deg ‹_›⟩

variable (c : IsCyc A q)
include c

theorem red_per (k x) : red (per A q k • x) = 0 := by rw [h.smul, aug_per c, zero_smul]
theorem red_eq_zero {x} : red x = 0 ↔ per A q 1 • x = 0 := by
  have := h.proj
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨y, rfl⟩ := h.ker x e; rw [smul_smul, mul_comm, per_mul c, zero_smul]
  · obtain ⟨y, rfl⟩ := per_exact c e; exact red_per h c ..

theorem projective : Module.Projective A T := by
  obtain ⟨s, hs⟩ := h.proj.out
  obtain ⟨f, hf⟩ : ∃ f : T → M →₀ A, ∀ x, f (red x) = (s x).mapRange (Cyc.aug A q) (map_zero _) :=
    let g := (Finsupp.mapRange.addMonoidHom (Cyc.aug A q).toAddMonoidHom).comp s.toAddMonoidHom
    ⟨fun t => g (Function.invFun red t), factor h g fun x => by ext; simp [g, aug_per c]⟩
  refine .of_split ⟨⟨f, h.surj.forall₂.2 fun x y => by ext; simp [← h.add, hf]⟩, fun a => h.surj.forall.2 fun x => by
    dsimp only; rw [← red_alg h, hf, hf, map_smul, algebraMap_smul]; ext; simp⟩ (Finsupp.linearCombination A red) (LinearMap.ext (h.surj.forall.2 fun x => ?_))
  refine .trans ?_ (congrArg (lin_red h).map (hs x))
  simp [hf, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]; rfl

theorem norm_red (x : M) : norm A q red (red x) = one A q 0 (per A q 1 • x) :=
  congrArg (one A q 0) (factor h (DistribSMul.toAddMonoidHom M (per A q 1)) (fun x => (red_eq_zero h c).1 (red_per h c 0 x)) x)
theorem lin_norm : Lin (.id A) 0 (norm A q red) :=
  Lin.one (descend h (lin_smul h.up (per A q 1)) (f := fun x => norm A q red x 0) fun x => congrFun (norm_red h c x) 0) 0
theorem d_norm : ∀ x, d (norm A q red x) = norm A q red (d x) := h.surj.forall.2 fun x => funext fun k => by
  rcases k with _ | _ | k <;> simp [h.hom.comm, norm_red h c, d_zero, d_succ, h.up.d_smul, smul_smul, per_mul c]
theorem norm_inj : Function.Injective (norm A q red) := (injective_iff_map_eq_zero (lin_norm h c).map).2 <|
  h.surj.forall.2 fun x e => (red_eq_zero h c).2 (congrFun ((norm_red h c x).symm.trans e) 0)
theorem map_norm (h' : IsRed A q red') (x) : map F (norm A q red (red x)) = norm A q red' (red' (F x)) :=
  funext fun k => by cases k <;> simp [norm_red h c, norm_red h' c]

theorem map_norm_htpy (h' : IsRed A q red') {f : T → T'}
    (eq : ∃ H : M →ₛₗ[(Cyc.aug A q).toRingHom] T', Deg (e + 1) H ∧ ∀ x, red' (F x) - f (red x) = d (H x) + H (d x)) :
    Htpy A e (Fix.map F ∘ norm A q red) (norm A q red' ∘ f) := by
  obtain ⟨H, deg, eq⟩ := eq
  obtain ⟨K, hK⟩ : ∃ K : T → T', ∀ x, K (red x) = H x := ⟨fun t => H (Function.invFun red t), factor h H.toAddMonoidHom (by simp [aug_per c])⟩
  refine Lin.htpy ((lin_norm h' c).comp ((descend h (.of H deg) hK).ring (χ := .id A) (Cyc.aug A q).commutes)) (h.surj.forall.2 fun x => ?_)
  simp [map_norm h c h', sub_eq_iff_eq_add.1 (eq x), (lin_norm h' c).add, d_norm h' c, h.hom.comm, hK]

theorem exact_pow (ex : ExactAt T n) (i : ℕ) {x : M} (m : x ∈ DifferentialGrading.X n) (cy : per A q 0 ^ i • d x = 0) :
    ∃ y : M, y ∈ DifferentialGrading.X (n + 1) ∧ per A q 0 ^ i • d y = per A q 0 ^ i • x := by
  have := h.proj
  induction hj : q - i generalizing i x with
  | zero => exact ⟨0, zero_mem _, by simp [pow_eq_zero_of_le (Nat.le_of_sub_eq_zero hj) (pow_q c)]⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := pow_exact c (j := j + 1) (by omega) cy
    obtain ⟨t, mt, dt⟩ := h.down.exists_homog (n := n) (cast (h.hom.deg m))
      (ex _ (cast (h.hom.deg m)) (by rw [h.hom.comm, hw, pow_succ', mul_smul, red_per h c]))
    obtain ⟨y, my, rfl⟩ := (lin_red h).homog h.up h.down mt ((h.surj t).imp fun _ => Eq.symm)
    obtain ⟨x', mx, e⟩ := (lin_smul h.up (per A q 0)).homog h.up h.up (sub_mem m (cast (h.up.d_mem my)))
      (h.ker _ (by rw [red_sub h, ← h.hom.comm, dt, sub_self]))
    obtain ⟨y', my', e'⟩ := ih (i + 1) mx (by rw [pow_succ, mul_smul, ← h.up.d_smul, ← e, map_sub, h.up.dd, sub_zero, cy]) (by omega)
    refine ⟨y + per A q 0 • y', add_mem my (h.up.smul_mem _ my'), ?_⟩
    rw [map_add, h.up.d_smul, sub_eq_iff_eq_add.1 e]; linear_combination (norm := module) e'

variable (ex : ∀ m > n, ExactAt T m)
include ex

theorem control {y : Fix A q M} (m : y ∈ DifferentialGrading.X e) (cy : ∀ k, d y (k + 1) = 0) : ∃ t ∈ DifferentialGrading.X e, ∃ z ∈ DifferentialGrading.X (e + 1), y - d z = norm A q red t := by
  have := h.proj
  let S (w) := ∃ z ∈ DifferentialGrading.X (e + 1), y - d z = w
  have good {w} : S w → (∀ k : ℕ, w k ∈ DifferentialGrading.X (e + k)) ∧ ∀ k, d w (k + 1) = 0 := by
    rintro ⟨z, mz, rfl⟩; exact ⟨mem_iff.1 (sub_mem m (cast (d_mem h.up mz))), by simp [dd h.up c, cy]⟩
  have move {w z} (mz : z ∈ DifferentialGrading.X (e + 1)) : S w → S (w - d z) := by
    rintro ⟨z', m, rfl⟩; exact ⟨_, add_mem m mz, by rw [map_add, sub_sub]⟩
  obtain ⟨K, w, s, top⟩ : ∃ K w, S w ∧ ∀ k > K, w k = 0 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (n - e)
    obtain ⟨w, s, pw⟩ : ∃ w, S w ∧ per A q K • w K = 0 := by
      have : per A q K • d (y K) = 0 := by simpa [d_succ, h.up.dd, h.up.d_smul] using congrArg d (cy K)
      rw [per_eq] at this ⊢
      obtain ⟨z, mz, dz⟩ := exact_pow h c (ex (e + K) (by omega)) _ (mem_iff.1 m K) this
      refine ⟨_, ⟨one A q K ((-1 : ℤ) ^ K • z), one_mem (zsmul_mem (cast mz) _), rfl⟩, ?_⟩
      rw [sub_ap, d_low fun l lt => by simp [lt.ne], one_ap, if_pos rfl, map_zsmul, sq, smul_sub, dz, sub_self]
    obtain ⟨z, mz, dz, -⟩ := tail h.up c (n := e) (l := K + 1) (y := mk A q fun k => if k ≤ K then 0 else w k)
      (fun m _ x mx cy => (exact_pow h c (ex m (by omega)) 0 mx (by simp [cy])).imp fun _ a => by simpa using a.2)
      (mem_iff.2 fun k => by rw [mk_ap]; split_ifs; exacts [zero_mem _, (good s).1 k]) (funext fun
        | 0 => by simp [d_zero]
        | k + 1 => by
          rcases lt_trichotomy k K with l | rfl | l
          · simp [d_succ, l, l.le]
          · simpa [d_succ, pw] using (good s).2 k
          · simpa [d_succ, l.not_gt, l.not_ge] using (good s).2 k) fun k l => if_pos (by omega)
    exact ⟨K, _, move mz s, fun k l => by simp [dz, not_le.2 l]⟩
  have last {K w} (s : S w) (top : ∀ k > K, w k = 0) := (lin_smul h.up (per A q (K + 1))).homog h.up h.up ((good s).1 K)
    (per_exact c (by simpa [d_succ, top] using (good s).2 K))
  induction K generalizing w with
  | zero =>
    obtain ⟨x, mx, e⟩ := last s top
    have : w = norm A q red (red x) := funext fun k => by cases k <;> simp [norm_red h c, e, top]
    exact ⟨red x, cast (h.hom.deg mx), this ▸ s⟩
  | succ K ih =>
    obtain ⟨x, mx, e⟩ := last s top
    refine ih _ (move (z := one A q K x) (one_mem (cast mx)) s) fun k l => ?_
    obtain ⟨_ | k, rfl⟩ := Nat.exists_eq_add_of_lt l
    · simp [d_succ, e, per_two]
    · rw [sub_ap, top _ (by omega), d_succ, one_ap, one_ap, if_neg (by omega), if_neg (by omega)]; simp

variable (hP : IsDifferentialGraded A P) [Module.Projective A P]
include hP

theorem cone (k : ℕ) {a : P → T} {f : P → Fix A q M} (ha : Lin (.id A) (e - 1) a) (hf : Lin (.id A) e f)
    (da : ∀ x, (-1 : ℤ) ^ k • d (a x) = a (d x)) (df : ∀ x, (-1 : ℤ) ^ k • (norm A q red (a x) - d (f x)) = f (d x)) :
    ∃ (g : P →ₗ[A] T) (K : P →ₗ[A] Fix A q M), Deg e g ∧ Deg (e + 1) K ∧ (∀ x, a x = (-1 : ℤ) ^ k • d (g x) + g (d x)) ∧
      ∀ x, f x = (-1 : ℤ) ^ k • (norm A q red (g x) - d (K x)) + K (d x) := by
  let D : Module.End A (Fix A q M) := ⟨⟨d, map_add _⟩, d_smul h.up⟩
  let δ : Module.End A (T × Fix A q M) := .prod ((lin_d h.down).map ∘ₗ .fst ..) ((lin_norm h c).map ∘ₗ .fst A T (Fix A q M) - D ∘ₗ .snd A T (Fix A q M))
  obtain ⟨H, u, v⟩ := hP.exists_nullHtpy ((-1 : ℤ) ^ k • δ)
    (fun n => (h.down.piece (n + (e - 1))).prod { DifferentialGrading.X (M := Fix A q M) (n + e) with smul_mem' := fun r _ => smul_mem h.up r })
    (fun n ⟨t, y⟩ m cy => by
      replace cy : δ (t, y) = 0 := by simpa only [LinearMap.smul_apply, sq, smul_zero] using congrArg ((-1 : ℤ) ^ k • ·) cy
      replace cy : norm A q red t = d y := sub_eq_zero.1 (congrArg Prod.snd cy)
      obtain ⟨t', mt, z, mz, eq⟩ := control h c ex (y := y) (e := n + e) m.2 fun k => by rw [← cy]; rfl
      refine ⟨(-1 : ℤ) ^ k • (t', -z), zsmul_mem (Submodule.mem_prod.2 ⟨cast mt, cast (neg_mem mz)⟩) _, ?_⟩
      rw [map_zsmul, LinearMap.smul_apply, sq]
      show (d t', norm A q red t' - d (-z)) = _
      exact Prod.ext (norm_inj h c (by simp [← d_norm h c, ← eq, cy, dd h.up c])) (by simp [← eq]))
    (ha.map.prod hf.map) (fun n x m => ⟨ha.deg m, hf.deg m⟩) fun x => Prod.ext (da x) (df x)
  exact ⟨.fst _ _ _ ∘ₗ H, .snd _ _ _ ∘ₗ H, fun n x m => cast (u n x m).1, fun n x m => cast (u n x m).2,
    fun x => congrArg Prod.fst (v x), fun x => congrArg Prod.snd (v x)⟩

theorem norm_lift {f : P →ₗ[A] Fix A q M} (hf : IsHom e f) : ∃ g : P →ₗ[A] T, IsHom e g ∧ Htpy A e (norm A q red ∘ g) f := by
  obtain ⟨g, K, dg, dK, a, b⟩ := cone h c ex hP 1 lin_zero (.of f hf.deg) (by simp) (by simp [(lin_norm h c).zero, hf.comm])
  exact ⟨-g, .neg ⟨dg, fun x => neg_add_eq_zero.1 (by simpa using (a x).symm)⟩, .symm ⟨K, dK, fun x => by simp [b, (lin_norm h c).neg]; abel⟩⟩

theorem norm_cancel {f g : P →ₗ[A] T} (hf : IsHom e f) (hg : IsHom e g) : Htpy A e (norm A q red ∘ f) (norm A q red ∘ g) → Htpy A e f g := by
  rintro ⟨H, deg, eq⟩
  obtain ⟨t, -, dt, -, a, -⟩ := cone h c ex hP 0 (e := e + 1) (.of (f - g) ((hf.sub hg).cast (by omega)).deg) (.of H deg) (by simp [hf.comm, hg.comm])
    fun x => by rw [pow_zero, one_smul]; exact sub_eq_of_eq_add' (((lin_norm h c).map.map_sub ..).trans (eq x))
  exact ⟨t, dt, by simpa using a⟩

end ArtinAllFields.Zeta.DerivedInvariants
