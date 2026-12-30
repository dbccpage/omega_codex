import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.SectionRing
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.UniformSerre
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.FormalSectionRing

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function
variable {k : Type} [Field k] {X Y : Variety k} (I : Ideal X.A) [X.Homog I] (n : ℕ)

structure Copy (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra k R]
  equiv : A ≃ₐ[k] R

def Germs.copy : Copy k (X.formal X.A I) := Classical.choice ⟨_, .refl⟩

def Germs : Type := (Germs.copy I).R

namespace Germs
instance instCommRing : CommRing (Germs I) := (copy I).ring
instance instAlgebra : Algebra k (Germs I) := (copy I).algebra

def mk : X.formal X.A I ≃ₐ[k] Germs I := (copy I).equiv

instance : Algebra X.A (Germs I) := ((mk I).toAlgHom.toRingHom.comp (algebraMap ..)).toAlgebra
instance : IsScalarTower k X.A (Germs I) := .of_algebraMap_eq fun c => ((mk I).commutes c).symm

def deg (g : X.G) : Submodule k (Germs I) := (X.O.formalDeg I g).comap (mk I).symm.toLinearMap

variable {I}

theorem mk_algebraMap (a : X.A) : mk I (algebraMap _ _ a) = algebraMap _ _ a := (rfl)

theorem mk_smul (a : X.A) (F : X.formal X.A I) : mk I (a • F) = algebraMap _ _ a * mk I F := by rw [← mk_algebraMap, ← map_mul, Algebra.smul_def]

theorem mk_mem {g : X.G} {F : X.formal X.A I} : mk I F ∈ deg I g ↔ F ∈ X.O.formalDeg I g := by
  change (mk I).symm (mk I F) ∈ X.O.formalDeg I g ↔ _; rw [AlgEquiv.symm_apply_apply]

instance : SetLike.GradedMonoid (deg I) where
  one_mem := map_one (mk I) ▸ mk_mem.2 (SetLike.one_mem_graded _)
  mul_mem _ _ F G a b := Set.mem_of_eq_of_mem (s := X.O.formalDeg I _) (map_mul (mk I).symm F G) (SetLike.mul_mem_graded (A := X.O.formalDeg I) a b)

attribute [irreducible] deg mk
end Germs

def Jet.ideal : Ideal (X.formal X.A I) where
  carrier := {F | X.Approx F n 1 0}
  zero_mem' := approx_zero n 1
  add_mem' a b := by simpa using Approx.add a b
  smul_mem' G F h := by
    have : (G * F).1 n = 0 := Lefschetz₂.section_eq_zero fun x _ => (exists_approx G n x).imp fun s ⟨hs, m, e⟩ => ⟨hs, by simpa [Approx] using e.mul h⟩
    simpa [Approx]

def Jet.copy : Copy k (Germs I ⧸ (Jet.ideal I n).comap (Germs.mk I).symm) := Classical.choice ⟨_, .refl⟩

def Jet : Type := (Jet.copy I n).R

namespace Jet
instance instCommRing : CommRing (Jet I n) := (copy I n).ring

def tr : Germs I →+* Jet I n := letI := (copy I n).ring; letI := (copy I n).algebra; (copy I n).equiv.toAlgHom.toRingHom.comp (Ideal.Quotient.mk _)

def of : X.A →+* Jet I n := (tr I n).comp (algebraMap ..)

theorem tr_surjective : Surjective (tr I n) := letI := (copy I n).ring; letI := (copy I n).algebra; (copy I n).equiv.surjective.comp Ideal.Quotient.mk_surjective

variable {I n} {F G : Germs I} {a m : X.A} {g : X.G} {j : ℕ} {Λ : Type} [CommRing Λ]

@[simp] theorem tr_algebraMap (a : X.A) : tr I n (algebraMap _ _ a) = of I n a := (rfl)

theorem tr_eq_zero {F : X.formal X.A I} : tr I n (Germs.mk I F) = 0 ↔ F.1 n = 0 :=
  letI := (copy I n).ring; letI := (copy I n).algebra
  (map_eq_zero_iff _ (copy I n).equiv.injective).trans <| Ideal.Quotient.eq_zero_iff_mem.trans <| by
    rw [Ideal.mem_comap, AlgEquiv.symm_apply_apply]; exact show X.Approx F n 1 0 ↔ _ by simp [Approx]

attribute [irreducible] of tr

def Frac (F : Germs I) (n : ℕ) (a m : X.A) : Prop := of I n a * tr I n F = of I n m

theorem approx_iff : Frac F n a m ↔ of I n a * tr I n F = of I n m := .rfl

theorem approx_mk {F : X.formal X.A I} : X.Approx F n a m ↔ Frac (Germs.mk I F) n a m := by
  rw [Frac, ← sub_eq_zero, ← tr_algebraMap, ← tr_algebraMap, ← map_mul, ← map_sub, ← Germs.mk_smul, ← Germs.mk_algebraMap, ← map_sub, tr_eq_zero, algebraMap_formal]
  exact sub_eq_zero.symm

theorem tr_mono (h : tr I n F = tr I n G) (l : j ≤ n) : tr I j F = tr I j G := by
  obtain ⟨H, e⟩ := (Germs.mk I).surjective (F - G)
  rw [← sub_eq_zero, ← map_sub, ← e, tr_eq_zero] at h ⊢
  rw [← H.2 j n l, h, map_zero]

theorem frac_mono (h : of I n a * tr I n F = of I n m * tr I n G) (l : j ≤ n) : of I j a * tr I j F = of I j m * tr I j G := by
  rw [← tr_algebraMap, ← tr_algebraMap, ← map_mul, ← map_mul] at h ⊢
  exact tr_mono h l

theorem Frac.mono {n' : ℕ} (h : Frac F n a m) (l : n' ≤ n) : Frac F n' a m := by simpa [Frac] using frac_mono (G := 1) (h.trans (by rw [map_one, mul_one])) l

theorem Frac.mul_left (h : Frac F n a m) (b : X.A) : Frac F n (b * a) (b • m) := by rw [Frac, smul_eq_mul, map_mul, map_mul, mul_assoc, h]

theorem ext (h : ∀ n, tr I n F = tr I n G) : F = G := by
  obtain ⟨H, e⟩ := (Germs.mk I).surjective (F - G)
  rw [← sub_eq_zero, ← e, show H = 0 from Subtype.ext (funext fun n => tr_eq_zero.1 (by rw [e, map_sub, h, sub_self])), map_zero]

theorem of_eq_zero : of I n a = 0 ↔ ∀ x : X.Point, a ∈ x.near (I ^ n) := by
  rw [← tr_algebraMap, ← Germs.mk_algebraMap, tr_eq_zero, algebraMap_formal]; exact Power.toH_eq_zero

theorem of_mem (h : a ∈ I ^ n) : of I n a = 0 := of_eq_zero.2 fun _ => Point.le_near h

theorem eq_of_local {u v : Jet I n} (h : ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ of I n s.val * u = of I n s.val * v) : u = v := by
  obtain ⟨F, e⟩ : ∃ F, tr I n (Germs.mk I F) = u - v := ((tr_surjective I n).comp (Germs.mk I).surjective) _
  refine sub_eq_zero.1 (e ▸ tr_eq_zero.2 (Lefschetz₂.section_eq_zero fun x hx => (h x hx).imp fun s p => ⟨p.1, ?_⟩))
  simpa [Approx] using (approx_mk (F := F) (n := n) (a := s.val) (m := 0)).2 (by rw [Frac, e]; simp [mul_sub, p.2])

theorem exists_frac' (F : Germs I) (n : ℕ) (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, Frac F n s.val m := by
  obtain ⟨F, rfl⟩ := (Germs.mk I).surjective F
  simpa only [approx_mk] using Variety.exists_approx F n x

theorem exists_frac'' (h : F ∈ Germs.deg I g) (n : ℕ) (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ X.deg (s.deg + g), Frac F n s.val m := by
  obtain ⟨F, rfl⟩ := (Germs.mk I).surjective F
  obtain ⟨s, a, m, b, e⟩ := Mod.exists_approx (Germs.mk_mem.1 h) n x
  exact ⟨s, a, m, b, approx_mk.1 e⟩

theorem exists_den (u : Jet I n) (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, of I n s.val * u = of I n m :=
  (tr_surjective I n u).elim fun F e => e ▸ exists_frac' F n x

theorem exists_frac (h : F ∈ Germs.deg I g) (n : ℕ) (x : X.Point) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ X.deg (s.deg + g), of I n s.val * tr I n F = of I n m := exists_frac'' h n x

theorem exists_form (h : F ∈ Germs.deg I g) (G : (X.O.modIdeal (I ^ n)).Good g) : ∃ m ∈ X.deg g, tr I n F = of I n m := by
  obtain ⟨F, rfl⟩ := (Germs.mk I).surjective F
  obtain ⟨_, ⟨m, hm, rfl⟩, e⟩ := G.exists (Germs.mk_mem.1 h n)
  exact ⟨m, hm, by simpa [Frac] using (approx_mk (F := F) (n := n) (a := 1) (m := m)).1 ((one_smul ..).trans e.symm)⟩

theorem algebraMap_mem (h : a ∈ X.deg g) : algebraMap _ (Germs I) a ∈ Germs.deg I g := by
  rw [← Germs.mk_algebraMap, Germs.mk_mem, algebraMap_formal]; exact Mod.toFormal_mem (M := X.O) h

theorem tr_mul (p : tr I n F = 0) (q : tr I j G = 0) : tr I (n + j) (F * G) = 0 := eq_of_local fun x _ => by
  have key {i F} (l : i ≤ n + j) (p : tr I i F = 0) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ I ^ i, of I (n + j) s.val * tr I _ F = of I _ m := by
    obtain ⟨s, hs, m, e⟩ := exists_frac' F (n + j) x
    obtain ⟨t, ht, h⟩ := (of_eq_zero (I := I) (n := i) (a := m)).1 (by rw [← approx_iff.1 (e.mono l), p, mul_zero]) x
    exact ⟨t * s, x.isPrime.mul_notMem ht hs, _, h, by simp [mul_assoc, approx_iff.1 e]⟩
  obtain ⟨⟨s, hs, a, ha, e⟩, t, ht, b, hb, f⟩ := And.intro (key le_self_add p) (key le_add_self q)
  have := of_mem (pow_add I n j ▸ Ideal.mul_mem_mul ha hb)
  refine ⟨s * t, x.isPrime.mul_notMem hs ht, ?_⟩
  simp only [Form.val_mul, map_mul, ← e, ← f] at this ⊢
  linear_combination this

theorem tr_pow (p : tr I n F = 0) : ∀ j, tr I (n * j) (F ^ j) = 0
  | 0 => by simpa using of_mem (I := I) (n := 0) (a := 1) (by simp)
  | j + 1 => pow_succ F j ▸ tr_mul (tr_pow p j) p

theorem exists_eval (φ : X.A →+* Λ) (x : X.Point) (u : ∀ s : X.Form, s.val ∉ x.ideal → IsUnit (φ s.val)) (h : ∀ a ∈ I ^ n, φ a = 0) :
    ∃ ψ : Jet I n →+* Λ, ∀ a, ψ (of I n a) = φ a :=
  exists_extension _ φ (fun _ e => let ⟨s, hs, m⟩ := of_eq_zero.1 e x; (u s hs).mul_right_eq_zero.1 (by simpa using h _ m))
    fun f => let ⟨s, hs, m, e⟩ := exists_den f x; ⟨_, m, u s hs, e⟩

theorem exists_arc (φ : X.A →+* Λ) (x : X.Point) (u : ∀ s : X.Form, s.val ∉ x.ideal → IsUnit (φ s.val)) (J : Ideal Λ) [IsAdicComplete J Λ] {w : ℕ}
    (pos : 0 < w) (h : I ≤ (J ^ w).comap φ) :
    ∃ ψ : Germs I →+* Λ, (∀ a, ψ (algebraMap _ _ a) = φ a) ∧ ∀ n F, tr I n F = 0 → ψ F ∈ J ^ (w * n) := by
  have le (n : ℕ) : I ^ n ≤ (J ^ (w * n)).comap φ := (Ideal.pow_right_mono h n).trans (pow_mul J w n ▸ Ideal.le_comap_pow ..)
  choose e he using fun n => exists_eval (I := I) (n := n) ((Ideal.Quotient.mk (J ^ n)).comp φ) x (fun s h => (u s h).map (Ideal.Quotient.mk (J ^ n)))
    fun a h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n pos) (le n h))
  have spec {n F a m} (h : Frac F n a m) : Ideal.Quotient.mk _ (φ a) * e n (tr I n F) = Ideal.Quotient.mk _ (φ m) := by
    simpa [he] using congrArg (e n) (approx_iff.1 h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Germs I →+* Λ, ∀ n F, Ideal.Quotient.mk (J ^ n) (ψ F) = e n (tr I n F) :=
    ⟨_, IsAdicComplete.mk_liftRingHom J (fun n => (e n).comp (tr I n)) fun {i n} l => RingHom.ext fun F => by
      obtain ⟨s, hs, m, p⟩ := exists_frac' F n x
      refine ((u s hs).map (Ideal.Quotient.mk (J ^ i))).mul_left_cancel (.trans ?_ (spec (p.mono l)).symm)
      simpa using congrArg (Ideal.Quotient.factorPow J l) (spec p)⟩
  refine ⟨ψ, fun a => (IsHausdorff.eq_iff_smodEq (I := J)).2 fun n => ?_, fun n F z => ?_⟩
  · rw [smul_eq_mul, Ideal.mul_top]
    exact (hψ n _).trans (by rw [tr_algebraMap, he]; rfl)
  · obtain ⟨s, hs, m, p⟩ := exists_frac' F (w * n) x
    obtain ⟨t, ht, q⟩ := (of_eq_zero (I := I) (n := n) (a := m)).1 (by rw [← approx_iff.1 (p.mono (Nat.le_mul_of_pos_left n pos)), z, mul_zero]) x
    rw [← Ideal.Quotient.eq_zero_iff_mem, hψ]
    exact ((u (t * s) (x.isPrime.mul_notMem ht hs)).map (Ideal.Quotient.mk (J ^ (w * n)))).mul_right_eq_zero.1
      ((spec (p.mul_left t.val)).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le n q)))

set_option maxHeartbeats 600000 in
theorem exists_sections [IsDomain Y.A] (θ : Y.Form) (φ : Y.A →ₐ[k] Germs I) (d : Y.G →+ X.G) (hφ : ∀ {g a}, a ∈ Y.deg g → φ a ∈ Germs.deg I (d g))
    (h : ∀ x ∈ X.zeros I, ∃ y : Y.Point, θ.val ∉ y.ideal ∧ ∀ (b : Y.Form) n, b.val ∉ y.ideal →
      ∃ s m : X.Form, m.deg = s.deg + d b.deg ∧ m.val ∉ x.ideal ∧ of I n s.val * tr I n (φ b.val) = of I n m.val) :
    ∃ ψ : Sat θ →ₐ[k] Germs I, (∀ a, ψ (Sat.of θ a) = φ a) ∧ ∀ {g f}, f ∈ Sat.deg θ g → ψ f ∈ Germs.deg I (d g) := by
  have cancel (f f' : Sat θ) {n} {u v : Jet I n}
      (e : ∀ b a a', Sat.of θ b * f = Sat.of θ a → Sat.of θ b * f' = Sat.of θ a' → tr I n (φ b) ^ 2 * u = tr I n (φ b) ^ 2 * v) : u = v := eq_of_local fun x hx => by
    obtain ⟨y, hy, H⟩ := h x hx
    obtain ⟨⟨b, hb, a, p⟩, c, hc, a', q⟩ := And.intro (Sat.exists_den f hy) (Sat.exists_den f' hy)
    obtain ⟨s, m, -, hm, r⟩ := H (b * c) n (y.isPrime.mul_notMem hb hc)
    refine ⟨m * m, x.isPrime.mul_notMem hm hm, ?_⟩
    rw [Form.val_mul, map_mul, ← r]
    linear_combination of I n s.val ^ 2 * e (b * c).val (a * c.val) (b.val * a') (by simp [← p]; ring) (by simp [← q]; ring)
  have (f : Sat θ) : ∃ F, (∀ b a, Sat.of θ b * f = Sat.of θ a → φ b * F = φ a) ∧ ∀ g, f ∈ Sat.deg θ g → F ∈ Germs.deg I (d g) := by
    let R n (s m : X.A) := ∀ b a, Sat.of θ b * f = Sat.of θ a → of I n m * tr I n (φ b) = of I n s * tr I n (φ a)
    have cover (n x) (hx : x ∈ X.zeros I) (g : Y.G) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, R n s.val m ∧ (f ∈ Sat.deg θ g → m ∈ X.deg (s.deg + d g)) := by
      obtain ⟨y, hy, H⟩ := h x hx
      obtain ⟨b, hb, a, p⟩ := Sat.exists_den f hy
      obtain ⟨s, m, e, hm, r⟩ := H b n hb
      obtain ⟨t, ht, c, hc, q⟩ : ∃ t : X.Form, t.val ∉ x.ideal ∧ ∃ c, (f ∈ Sat.deg θ g → c ∈ X.deg (t.deg + d (b.deg + g))) ∧ of I n t.val * tr I n (φ a) = of I n c := by
        by_cases hf : f ∈ Sat.deg θ g
        · simpa only [hf, true_imp_iff] using exists_frac (hφ (Sat.num_mem b.mem hf p)) n x
        · simpa [hf] using exists_den _ x
      refine ⟨t * m, x.isPrime.mul_notMem ht hm, s.val * c, fun b' a' p' => ?_, fun hf => X.mul_mem s.mem (hc hf) (by simp only [Form.deg_mul, e, map_add]; abel)⟩
      have := congrArg (fun a => tr I n (φ a)) (Sat.of_injective θ (by simp only [map_mul, ← p, ← p']; ring) : a * b' = b.val * a')
      simp only [Form.val_mul, map_mul, ← q, ← r] at this ⊢
      linear_combination of I n s.val * of I n t.val * this
    obtain ⟨F, hF⟩ := exists_formal (I := I) R (fun n x hx => let ⟨s, a, m, b, _⟩ := cover n x hx 0; ⟨s, a, m, b⟩) fun n n' s s' m m' l p q x _ => by
      rw [smul_eq_mul (I ^ n), Ideal.mul_top]
      refine of_eq_zero.1 (cancel f f fun b a _ e _ => ?_) x
      have := frac_mono (q b a e) l
      simp only [map_mul, map_sub, smul_eq_mul]
      linear_combination tr I n (φ b) * (of I n s' * p b a e - of I n s * this)
    refine ⟨Germs.mk I F, fun b a e => ext fun n => eq_of_local fun x hx => (cover n x hx 0).imp fun s ⟨hs, m, r, _⟩ => ⟨hs, ?_⟩,
      fun g hf => Germs.mk_mem.2 <| Mod.mem_formalDeg fun n x hx => let ⟨s, hs, m, r, hm⟩ := cover n x hx g; ⟨s, hs, m, hm hf, hF _ _ _ r⟩⟩
    rw [← r b a e, ← approx_iff.1 (approx_mk.1 (hF _ _ _ r)), map_mul]; ring
  choose ψ e hψ using this
  have base (a) : ψ (Sat.of θ a) = φ a := by simpa using e (Sat.of θ a) 1 a (by simp)
  replace e {f b a} (n) (p : Sat.of θ b * f = Sat.of θ a) : tr I n (φ a) = tr I n (φ b) * tr I n (ψ f) := by rw [← e f b a p, map_mul]
  refine ⟨⟨.mk' ⟨⟨ψ, by simpa using base 1⟩, fun f v => ext fun n => cancel f v fun b a a' p q => ?_⟩ fun f v => ext fun n => cancel f v fun b a a' p q => ?_,
    fun c => show ψ _ = _ by simpa using base (algebraMap k _ c)⟩, base, hψ _ _⟩
  · have := e (f := f * v) (b := b * b) (a := a * a') n (by simp only [map_mul, ← p, ← q]; ring)
    simp only [map_mul, e n p, e n q] at this ⊢
    linear_combination -this
  · have := e (f := f + v) (b := b) (a := a + a') n (by simp only [map_add, ← p, ← q]; ring)
    simp only [map_add, e n p, e n q, MonoidHom.coe_mk, OneHom.coe_mk] at this ⊢
    linear_combination -tr I n (φ b) * this

end Jet
end ArthurParameters.Cut
