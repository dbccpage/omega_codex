import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.Tor
noncomputable section
namespace ArtinAllFields.Tr.IwasawaLayers
open Filter Finset Function
variable {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] (K : ℕ → Ideal A) (c : ℕ → A)

def null : Submodule A (ℕ → A) where
  carrier := {x | ∀ᶠ n in atTop, x n ∈ K n}
  zero_mem' := .of_forall fun _ => zero_mem _
  add_mem' a b := (Eventually.and a b).mono fun _ h => add_mem h.1 h.2
  smul_mem' r _ a := Eventually.mono a fun _ => Ideal.mul_mem_left _ r
def germs : Submodule A (ℕ → A) := (null fun n => K (n + 1)).comap (.pi fun n => .proj (n + 1) - c n • .proj n)
abbrev Lim : Type := germs K c ⧸ (null K).comap (germs K c).subtype
def Maps : Prop := ∀ n, ∀ a ∈ K n, c n * a ∈ K (n + 1)

variable {K c} {K' : ℕ → Ideal A} {c' w : ℕ → A}
theorem mem_germs {x} : x ∈ germs K c ↔ ∀ᶠ n in atTop, x (n + 1) - c n * x n ∈ K (n + 1) := .rfl
def cls : germs K c → Lim K c := Submodule.Quotient.mk
theorem cls_surj : Surjective (cls (K := K) (c := c)) := Submodule.mkQ_surjective _
theorem cls_zero {x : germs K c} : cls x = 0 ↔ ∀ᶠ n in atTop, x.1 n ∈ K n := Submodule.Quotient.mk_eq_zero _
theorem cls_eq {x y : germs K c} : cls x = cls y ↔ ∀ᶠ n in atTop, x.1 n - y.1 n ∈ K n := Submodule.Quotient.eq _

def gen (m : ℕ) (a : A) : germs K c := ⟨fun n => (∏ i ∈ Ico m n, c i) * a, mem_germs.2 <|
  (eventually_ge_atTop m).mono fun n h => by rw [prod_Ico_succ_top h]; convert zero_mem (K (n + 1)); ring⟩

theorem Maps.exists_gen (h : Maps K c) (x : Lim K c) : ∃ m a, x = cls (gen m a) := by
  obtain ⟨x, rfl⟩ := cls_surj x
  obtain ⟨m, H⟩ := eventually_atTop.1 (mem_germs.1 x.2)
  refine ⟨m, x.1 m, cls_eq.2 (eventually_atTop.2 ⟨m, Nat.le_induction (by simp [gen]) fun n le ih => ?_⟩)⟩
  convert add_mem (H n le) (h _ _ ih) using 1
  simp only [gen, prod_Ico_succ_top le]; ring

theorem Maps.smul_gen (h : Maps K c) {m a b} (hb : b ∈ K m) : b • cls (gen m a : germs K c) = 0 := by
  show cls (b • gen m a) = 0
  rw [cls_zero, eventually_atTop]
  refine ⟨m, Nat.le_induction (Ideal.mul_mem_right _ _ hb) fun n le ih => ?_⟩
  convert h _ _ ih using 1
  simp [gen, prod_Ico_succ_top le]; ring

theorem lim_equiv (e : ℕ → X) (hc : ∀ n, c n • e (n + 1) = e n) (hK : ∀ n a, a • e n = 0 ↔ a ∈ K n) (gen' : ∀ x, ∃ n, ∃ a : A, a • e n = x) :
    Nonempty (Lim K c ≃ₗ[A] X) := by
  have (x : germs K c) : ∃ y, ∀ᶠ n in atTop, x.1 n • e n = y := by
    obtain ⟨m, H⟩ := eventually_atTop.1 (mem_germs.1 x.2)
    exact ⟨x.1 m • e m, eventually_atTop.2 ⟨m, Nat.le_induction rfl fun n le ih => by
      rw [← ih, ← hc n, smul_smul, ← sub_eq_zero, ← sub_smul, hK, mul_comm]; exact H n le⟩⟩
  choose f hf using this
  have eq {x y} (h : ∀ᶠ n in atTop, (x : germs K c).1 n • e n = y) : f x = y := let ⟨_, a, b⟩ := ((hf x).and h).exists; a.symm.trans b
  let F : germs K c →ₗ[A] X := ⟨⟨f, fun x y => eq (by filter_upwards [hf x, hf y] with n a b; simp [add_smul, a, b])⟩,
    fun r x => eq ((hf x).mono fun n a => by simp [mul_smul, a])⟩
  refine ⟨Submodule.quotEquivOfEq _ _ (Submodule.ext fun x => ?_) ≪≫ₗ F.quotKerEquivOfSurjective fun x => ?_⟩
  · exact ⟨fun h => eq (Eventually.mono h fun n => (hK n _).2), fun h => (hf x).mono fun n a => (hK n _).1 (a.trans h)⟩
  obtain ⟨m, a, rfl⟩ := gen' x
  refine ⟨gen m a, eq (eventually_atTop.2 ⟨m, Nat.le_induction (by simp [gen]) fun n le ih => ?_⟩)⟩
  rw [← ih, ← hc n, smul_smul]; congr 1
  simp only [gen, prod_Ico_succ_top le]; ring

theorem exists_mul (le : ∀ n, K n ≤ K' n) (hw : ∀ n, w (n + 1) * c n = c' n * w n) :
    ∃ (f : Lim K c →ₗ[A] Lim K' c') (g : germs K c → germs K' c'), (∀ x, f (cls x) = cls (g x)) ∧ ∀ x n, (g x).1 n = w n * x.1 n := by
  let g : germs K c →ₗ[A] germs K' c' := (LinearMap.mulLeft A w).restrict fun x h => mem_germs.2 ((mem_germs.1 h).mono fun n h => by
    convert le _ (Ideal.mul_mem_left _ (w (n + 1)) h) using 1; simp [mul_sub, ← mul_assoc, hw])
  exact ⟨Submodule.mapQ _ _ g fun x h => Eventually.mono h fun n h => le n (Ideal.mul_mem_left _ _ h), g, fun _ => rfl, fun _ _ => rfl⟩

theorem exists_div (hK : Maps K c') (hw : ∀ n, w (n + 1) * c n = c' n * w n) (reg : ∀ n, Reg (K n) (w n)) {x : germs K c'}
    (h : ∀ᶠ n in atTop, x.1 n ∈ K n ⊔ .span {w n}) : ∃ y : germs K c, ∀ᶠ n in atTop, w n * y.1 n - x.1 n ∈ K n := by
  obtain ⟨y, hy⟩ := Eventually.choice (r := fun n y => w n * y - x.1 n ∈ K n) (h.mono fun n h => by
    obtain ⟨y, k, hk, e⟩ := Ideal.mem_span_singleton_sup.1 (sup_comm (K n) _ ▸ h)
    exact ⟨y, by simpa [← e, mul_comm]⟩)
  refine ⟨⟨y, mem_germs.2 ?_⟩, hy⟩
  filter_upwards [hy, (tendsto_add_atTop_nat 1).eventually hy, mem_germs.1 x.2] with n a b d
  exact reg _ _ (by convert sub_mem (add_mem b d) (hK _ _ a) using 1; linear_combination -y n * hw n)

variable {p j : ℕ} {g : A} {I N : Ideal A} {C : CochainComplex (ModuleCat.{0} A) ℤ}

def nrm (p : ℕ) (g : A) (n : ℕ) : A := ∑ k ∈ range p, (g ^ p ^ n) ^ k
theorem nrm_mul (n) : nrm p g n * (g ^ p ^ n - 1) = g ^ p ^ (n + 1) - 1 := by rw [nrm, geom_sum_mul, pow_succ, pow_mul]

theorem Maps.sup (h : Maps K c) : Maps (fun n => K n ⊔ .span {g ^ p ^ n - 1}) fun n => nrm p g n * c n := fun n a ha => by
  obtain ⟨y, k, hk, rfl⟩ := Ideal.mem_span_singleton_sup.1 ((sup_comm (K n) _).le ha)
  exact (sup_comm (K (n + 1)) _).ge (Ideal.mem_span_singleton_sup.2 ⟨c n * y, _, Ideal.mul_mem_left _ (nrm p g n) (h _ _ hk), by rw [← nrm_mul]; ring⟩)

theorem Pure.step (hp : p.Prime) (h : Pure I C (Lim K c)) (hK : Maps K c) (hj : ∀ n, (p : A) ^ j ∈ K n) (reg : ∀ n m : ℕ, Reg (K n) (g ^ p ^ m - 1))
    (rad : g - 1 ∈ I.radical) : Pure I C (Lim (fun n => K n ⊔ .span {g ^ p ^ n - 1}) fun n => nrm p g n * c n) := by
  let c' n := nrm p g n * c n
  have hV : Maps K c' := fun n a h => by simpa only [c', mul_assoc] using Ideal.mul_mem_left _ _ (hK n a h)
  have hw (n) : (g ^ p ^ (n + 1) - 1) * c n = c' n * (g ^ p ^ n - 1) := by simp only [← nrm_mul, c']; ring
  have reg0 (n) : Reg (K n) (g - 1) := by simpa using reg n 0
  have self (n a) : a ∈ K n ⊔ .span {a} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  obtain ⟨f, f', f1, f2⟩ := exists_mul (K := K) (w := fun n => g ^ p ^ n - 1) (fun _ => le_rfl) hw
  obtain ⟨q, q', q1, q2⟩ := exists_mul (K := K) (K' := fun n => K n ⊔ .span {g ^ p ^ n - 1}) (w := fun _ => 1) (c := c') (c' := c')
    (fun _ => le_sup_left) (by simp)
  simp only [one_mul] at q2
  refine h.shift f q ((injective_iff_map_eq_zero f).2 (cls_surj.forall.2 fun x e => ?_)) (cls_surj.forall.2 fun x => ⟨fun e => ?_, ?_⟩) (fun x => ?_) rad
    ⟨(injective_iff_map_eq_zero (LinearMap.lsmul A _ (g - 1))).2 (cls_surj.forall.2 fun x e => ?_), fun x => ?_⟩ fun x => ?_
  · simp only [f1, cls_zero, f2] at e ⊢; exact e.mono fun n => reg n n _
  · simp only [q1, cls_zero, q2] at e
    obtain ⟨y, hy⟩ := exists_div (w := fun n => g ^ p ^ n - 1) hV hw (fun n => reg n n) e
    exact ⟨cls y, by simpa only [f1, cls_eq, f2]⟩
  · rintro ⟨y, e⟩
    obtain ⟨y, rfl⟩ := cls_surj y
    rw [← e, f1, q1]; exact cls_zero.2 (.of_forall fun n => by rw [q2, f2]; exact Ideal.mul_mem_right _ _ (self n _))
  · obtain ⟨m, a, rfl⟩ := hK.sup.exists_gen x
    exact ⟨cls (gen m a), (q1 _).trans (congrArg cls (Subtype.ext (funext (q2 _))))⟩
  · exact cls_zero.2 ((cls_zero (x := (g - 1) • x).1 e).mono fun n => reg0 n _)
  · obtain ⟨m, a, rfl⟩ := hV.exists_gen x
    obtain ⟨y, hy⟩ := exists_div (c := c') (w := fun _ => g - 1) (x := gen m a) hV (fun _ => mul_comm ..) reg0
      ((eventually_ge_atTop (j + m)).mono fun n le => Ideal.mul_mem_right _ _ (by
        rw [prod_mul_distrib]
        refine Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        simpa [nrm, Ideal.Quotient.eq.2 (self n (g - 1))] using Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_sup_left (T := .span {g - 1}) (Ideal.pow_mem_of_pow_mem _ (hj n) (Nat.le_sub_of_add_le le)))))
    exact ⟨cls y, (cls_eq (x := (g - 1) • y)).2 hy⟩
  · obtain ⟨m, a, rfl⟩ := hK.sup.exists_gen x
    have := ArtinSoluble.Iwasawa.sub_one_mem_radical_of_pow hp (J := (K m ⊔ .span {g ^ p ^ m - 1}).radical) ⟨j, Ideal.mem_sup_left (hj m)⟩
      (Ideal.le_radical (self m _))
    rw [Ideal.radical_idem] at this
    exact Exists.imp (fun _ => hK.sup.smul_gen) this

theorem Pure.lim (hp : p.Prime) (h : Pure I C (A ⧸ N)) (hj : (p : A) ^ j ∈ N) {ι : Type} (g : ι → A) (rad : ∀ i, g i - 1 ∈ I.radical)
    (reg : ∀ s : Set ι, ∀ i ∉ s, ∀ n m : ℕ, Reg (N ⊔ .span ((g · ^ p ^ n - 1) '' s)) (g i ^ p ^ m - 1)) (s : Finset ι) :
    ∃ K c, Maps K c ∧ Pure I C (Lim K c) ∧ ∀ n, K n = N ⊔ .span ((g · ^ p ^ n - 1) '' s) ∧ c n = ∏ i ∈ s, nrm p (g i) n := by
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨fun _ => N, 1, by simp [Maps], h.congr (lim_equiv (fun _ => 1) (by simp) (by simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem])
      (Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨0, a, by simp [Algebra.smul_def]⟩)).some.symm, by simp⟩
  | cons i s hi ih =>
    obtain ⟨K, c, hK, h, e⟩ := ih
    refine ⟨_, _, hK.sup, h.step hp hK (fun n => (e n).1 ▸ Ideal.mem_sup_left hj) (fun n m => (e n).1 ▸ reg s i hi n m) (rad i), fun n => ?_⟩
    simp only [e, prod_cons, coe_cons, Set.image_insert_eq, Ideal.span_insert, and_true]; ac_rfl

end ArtinAllFields.Tr.IwasawaLayers
