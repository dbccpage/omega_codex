import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.WeakLefschetzBirational
import Gln.GaussianModel.Ramanujan.Laminations.Product.Pullback
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Restriction
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Coefficients

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Covering Function Filter Lefschetz₂ TensorProduct
variable {k : Type} [Field k] {X Y : Variety k} {Γ V : Type} [Group Γ] [AddCommGroup V] [Module k V]

theorem germ_eq_zero {x : X.Point} {J : Ideal X.A} {m : X.A ⊗[k] V} : (1 : x.Germ J) ⊗ₜ[X.A] m = 0 ↔ ∀ i, (X.constBasis V).coord i m ∈ x.near J := by
  rw [← ((X.constBasis V).baseChange (x.Germ J)).forall_coord_eq_zero_iff]
  refine forall_congr' fun i => (lTensor_coord_eq_zero ..).symm.trans ?_
  rw [LinearMap.lTensor_tmul, Point.one_tmul_eq_zero, smul_eq_mul, Ideal.mul_top]; rfl

namespace Pre
variable (r : Pre X Y)

def const : X.A ⊗[k] V →ₗ[k] Y.A ⊗[k] V := r.ring.toLinearMap.rTensor V

@[simp] theorem const_tmul (a) (v : V) : r.const (a ⊗ₜ v) = r.ring a ⊗ₜ v := rfl

@[simp] theorem const_smul (a : X.A) (m : X.A ⊗[k] V) : r.const (a • m) = r.ring a • r.const m := by induction m <;> simp_all [smul_tmul']

theorem const_mem {g m} (h : m ∈ X.constDeg V g) : r.const m ∈ Y.constDeg V (r.deg g) :=
  constDeg_induction h (fun _ h _ => tmul_mem_constDeg (r.map_mem h) _) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem coord_const (i m) : (Y.constBasis V).coord i (r.const m) = r.ring ((X.constBasis V).coord i m) := by
  induction m with
  | tmul => simp [constBasis]
  | add _ _ a b => simp only [map_add, a, b]

end Pre

section
variable [X.Projective] [Y.Projective] {f : Map X Y} {D : Y.Covering Γ} {g : X.G} (P : Pushes f X.O D.I g) {T : (D.comap f).Piece} {J : Ideal X.A}
  [X.Homog J] {y : Y.Point} {n : ℕ} {t : Y.Form} (base : X.zeros J ⊆ T.base) (le : D.I.map f.ring ^ n ≤ J) (ht : t.val ∉ y.ideal)
  (mul : ∀ a ∈ J, f.ring t.val * a ∈ D.I.map f.ring ^ n)
include P

include base le ht mul in
theorem Pushes.scalar {φ} (h : φ ∈ (D.comap f).formal X.O g) :
    ∃ s : Y.Form, s.val ∉ y.ideal ∧ ∃ a, f.ring s.val • φ - toGerms _ a ∈ (D.comap f).vanish X.A T J := by
  obtain ⟨μ, e⟩ : ∃ μ : X.O.modIdeal J →ₗ[X.A] X.O.modIdeal (D.I.map f.ring ^ n), ∀ a, μ (Submodule.Quotient.mk a) = Submodule.Quotient.mk (f.ring t.val * a) :=
    ⟨Submodule.mapQ _ _ (.mulLeft X.A (f.ring t.val)) fun a => by simpa using mul a, fun _ => rfl⟩
  have deg : μ ∈ Mod.homDeg _ _ (f.deg t.deg) := by rintro l _ ⟨a, m, rfl⟩; exact ⟨_, X.mul_mem (f.map_mem t.mem) m, (e a).symm⟩
  have flat : X.FlatOn (D.comap f).Z X.O := flatOn_of_flat
  obtain ⟨s, hs, a, q⟩ := P.surj n y t.deg _ (add_comm g _ ▸ Mod.mapH_mem deg (res_mem flat base h))
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine ⟨s * t, y.isPrime.mul_notMem hs ht, a, (smul_res_eq_iff flat base h).1 ?_⟩
  let p : X.O.modIdeal (D.I.map f.ring ^ n) →ₗ[X.A] X.O.modIdeal J := Submodule.factor (Submodule.smul_mono_left le)
  have c : p ∘ₗ μ = f.ring t.val • .id := LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun a => congrArg p (e a))
  replace q := congrArg (X.mapH 0 p) q
  rw [map_smul, mapH_mapH, c, mapH_smul, mapH_id] at q
  rw [Form.val_mul, map_mul, mul_smul]; exact q.symm

include base le ht mul in
theorem Pushes.vector {φ} (h : φ ∈ (D.comap f).formal (X.const V) g) : 
    φ ∈ above f y ((D.comap f).toGerms.range ⊔ (D.comap f).vanish (X.A ⊗[k] V) T J) := by
  let B := X.constBasis V
  let l (i) := LinearMap.toSpanSingleton X.A _ (B i)
  obtain ⟨N, s, H, cover⟩ := exists_forms_of_closed isClosed_univ fun x _ => exists_numerator_at (M := X.const V) flatOn_of_flat base h x
  choose m _ H using H
  obtain ⟨S, sum⟩ := (eventually_all.2 fun j => eventually_ge_atTop (B.repr (m j)).support).exists
  let p (i) := (D.comap f).mapGerms (l i) ∘ₗ mapGerms _ (B.coord i)
  rw [← sub_add_cancel φ (∑ i ∈ S, p i φ)]
  refine add_mem ⟨1, y.ideal.one_notMem, Submodule.smul_mem _ _ (Submodule.mem_sup_right (mem_vanish_of_forms fun x _ => ?_))⟩ (sum_mem fun i _ => ?_)
  · obtain ⟨j, n⟩ := cover x trivial
    have e : ∑ i ∈ S, p i (toGerms _ (m j)) = toGerms _ (m j) := by
      simp only [p, LinearMap.comp_apply, mapGerms_toGerms, ← map_sum]
      exact congrArg _ ((Finsupp.linearCombination_apply_of_mem_supported X.A (sum j)).symm.trans (B.linearCombination_repr _))
    have v : _ - ∑ i ∈ S, p i _ ∈ _ := sub_mem (H j) (sum_mem fun i _ => mapGerms_mem_vanish (l i) (mapGerms_mem_vanish (B.coord i) (H j)))
    simp only [map_sub, map_smul, Finset.sum_sub_distrib, e, sub_sub_sub_cancel_right] at v
    exact ⟨_, n, by rwa [smul_sub, Finset.smul_sum]⟩
  obtain ⟨s, hs, a, v⟩ := P.scalar base le ht mul
    (add_zero g ▸ mapGerms_mem (N := X.O) (f := B.coord i) (fun _ _ m => by rw [add_zero]; exact coord_mem i m) h)
  exact ⟨s, hs, Submodule.mem_sup.2 ⟨_, ⟨l i a, rfl⟩, _, mapGerms_mem_vanish (l i) v, by rw [map_sub, map_smul]; exact add_sub_cancel ..⟩⟩

theorem Pushes.exists_fraction [D.Small] {φ} (h : φ ∈ (D.comap f).formal (X.const V) g) (y : Y.Point) (n γ) :
    ∃ s : Y.Form, s.val ∉ y.ideal ∧ ∃ m ∈ X.constDeg V (f.deg s.deg + g),
      ∀ x, f.pt x ∈ D.Z → f.pt x ≤ y → ∀ i ≤ n, ∀ δ, δ * D.move (f.pt x) y = γ → f.ring s.val • φ x i δ = 1 ⊗ₜ m := by
  obtain ⟨T, around⟩ := Small.out (C := D) y γ
  obtain ⟨J, _, base, le, t, ht, mul⟩ := around.exists_ideal n
  replace base : X.zeros (J.map f.ring) ⊆ (T.comap f).base := fun _ m => base (f.le_pt.2 m)
  replace mul : J.map f.ring ≤ Submodule.comap (LinearMap.mulLeft X.A (f.ring t.val)) (D.I.map f.ring ^ n) :=
    Ideal.map_le_iff_le_comap.2 fun a m => by simpa [Ideal.map_pow] using Ideal.mem_map_of_mem f.ring (mul a m)
  obtain ⟨s, hs, v⟩ := P.vector base (Ideal.map_pow f.ring .. ▸ Ideal.map_mono le) ht (fun _ m => mul m) h
  obtain ⟨_, ⟨m, rfl⟩, _, v, e⟩ := Submodule.mem_sup.1 v
  replace v := numerator_proj (M := X.const V) flatOn_of_flat base h (f.map_mem s.mem) (eq_sub_of_add_eq' e ▸ v)
  refine ⟨t * s, y.isPrime.mul_notMem ht hs, _, (X.const V).smul_mem' (f.map_mem t.mem) (Mod.proj_mem _ (f.deg s.deg + g) m) (by simp [add_assoc]),
    fun x z l i hi δ e => ?_⟩
  rw [Form.val_mul, map_mul, mul_smul, tmul_smul, ← sub_eq_zero]
  refine (smul_sub ..).symm.trans ?_
  exact Submodule.smul_induction_on (p := (f.ring t.val • · = 0)) (mem_vanish.1 v x δ (around _ z l δ e) i)
    (fun a m _ _ => (mul_smul ..).symm.trans (Point.smul_germ (Ideal.pow_le_pow_right hi (mul m)) _)) fun _ _ a b => by rw [smul_add, a, b, add_zero]

end

namespace Model
variable (G : Model Y) {D : Y.Covering Γ}

variable {G} in
theorem Faithful.const {I : Ideal Y.A} {g d m y} {n : ℕ} (h : G.Faithful I g) (hm : m ∈ G.V.constDeg V (G.π.deg d + g))
    (z : ∀ x, G.π.pt x = y → (1 : x.Germ (I.map G.π.ring ^ n)) ⊗ₜ[G.V.A] m = 0) : (1 : y.Germ (I ^ n)) ⊗ₜ[Y.A] G.ev.const m = 0 :=
  germ_eq_zero.2 fun i => G.ev.coord_const i m ▸ h n y d _ (coord_mem i hm) fun x e => germ_eq_zero.1 (z x e) i

theorem smul_back {ψ : D.Germs (Y.A ⊗[k] V)} {x n δ m} {a : Y.A} (e : a • ψ (G.π.pt x) (1 * n) δ = 1 ⊗ₜ m) :
    G.π.ring a • (D.arrow G.π).back ψ x n δ = 1 ⊗ₜ G.π.const V m :=
  (((D.arrow G.π).pullAt x n (G.π.const V)).map_smulₛₗ a _).symm.trans <| (congrArg _ e).trans <| by rw [Arrow.pullAt_tmul, map_one]

variable [Y.Projective]

theorem exists_push [D.Small] {e : G.V.Form} (faith : G.Faithful D.I e.deg) (P : Pushes G.π G.V.O D.I e.deg) {φ}
    (h : φ ∈ (D.comap G.π).formal (G.V.const V) e.deg) :
    ∃ ψ ∈ D.formal (Y.const V) (G.ev.deg e.deg), e.val • (D.arrow G.π).back ψ = G.π.ring (G.ev.ring e.val) • φ := by
  choose s hs m hm app using P.exists_fraction h
  have ex (y n γ) : ∃ z : y.Germ (D.I ^ n) ⊗[Y.A] (Y.A ⊗[k] V), (s y n γ).val • z = 1 ⊗ₜ G.ev.const (m y n γ) :=
    (Point.isUnit_germ (J := D.I ^ n) (hs y n γ)).exists_right_inv.elim fun c e => ⟨c ⊗ₜ _, by rw [smul_tmul', Algebra.smul_def, e]⟩
  choose ψ hψ using ex
  refine ⟨ψ, fun y n γ => ⟨_, hs y n γ, _, by simpa [add_comm] using G.ev.const_mem (hm y n γ), fun y' z l i hi δ q => ?_⟩, germs_ext fun x z n δ => ?_⟩
  · have := faith.const (n := i) (y := y') (d := (s y n γ).deg + (s y' i δ).deg)
      (sub_mem ((G.V.const V).smul_mem' (G.π.map_mem (s y n γ).mem) (hm y' i δ) (by rw [map_add]; abel))
        ((G.V.const V).smul_mem' (G.π.map_mem (s y' i δ).mem) (hm y n γ) (by rw [map_add]; abel))) <| by
      rintro x rfl
      show (1 : x.Germ ((D.comap G.π).I ^ i)) ⊗ₜ[G.V.A] _ = 0
      rw [tmul_sub, tmul_smul, tmul_smul, ← app y n γ x z l i hi δ q, ← app _ i δ x z le_rfl i le_rfl δ (by rw [D.move_self z, mul_one]), smul_comm, sub_self]
    rw [map_sub, Pre.const_smul, Pre.const_smul, G.ev_π, G.ev_π, tmul_sub, tmul_smul, tmul_smul, sub_eq_zero, ← hψ, smul_comm] at this
    exact (Point.germ_cancel (hs y' i δ)).1 this
  replace z := (D.hom _).mem_Z.1 z
  refine (Point.germ_cancel (s := G.π.form (s (G.π.pt x) (1 * n) δ)) ((G.π.mem_pt (Form.mem _)).not.1 (hs _ _ _))).1 ?_
  simp only [Pi.smul_apply, Map.form_val]
  rw [smul_comm, G.smul_back (hψ ..), smul_comm, app _ _ δ x z le_rfl n (one_mul n).ge δ (by rw [D.move_self z, mul_one]), ← tmul_smul, ← tmul_smul]
  refine congrArg _ (constDeg_induction (hm (G.π.pt x) (1 * n) δ) (fun a h v => congrArg (· ⊗ₜ[k] v) ?_) fun _ _ a b => by simp only [map_add, smul_add, a, b])
  exact G.ext (G.V.mul_mem e.mem (G.π.map_mem (G.ev.map_mem h)) rfl) (G.V.mul_mem (G.π.map_mem (G.ev.map_mem e.mem)) h (by simp; abel)) (by simp)

variable [IsDomain Y.A] [Y.Integral]

theorem cancel {e : G.V.Form} (he : e.val ≠ 0) {g ψ χ} (hψ : ψ ∈ D.formal (Y.const V) g) (hχ : χ ∈ D.formal (Y.const V) g)
    (z : e.val • (D.arrow G.π).back ψ = e.val • (D.arrow G.π).back χ) : ψ = χ := by
  replace z (x n γ) : e.val • (D.arrow G.π).back (ψ - χ) x n γ = 0 := by
    rw [map_sub]; exact (smul_sub ..).trans (sub_eq_zero.2 congr($z x n γ))
  rw [← sub_eq_zero]
  have h := sub_mem hψ hχ
  generalize ψ - χ = φ at *
  obtain ⟨u, hu, faith⟩ := G.exists_faithful D.I e.deg
  have ne : G.ev.ring (u.val * e.val) ≠ 0 := mt (G.eq_zero (u * e).mem) (mul_ne_zero (fun z => hu (z ▸ zero_mem _)) he)
  obtain ⟨c, H⟩ := artinRees D.I (LinearMap.mulLeft Y.A (G.ev.ring (u.val * e.val)))
  refine germs_ext fun y _ n γ => ?_
  obtain ⟨s, hs, m, hm, a⟩ := h y (n + c) γ
  have := faith.const (n := n + c) (y := y) (d := g + s.deg) ((G.V.const V).smul_mem' (G.V.mul_mem u.mem e.mem rfl) (G.π.const_mem _ _ hm)) <| by
    rintro x rfl
    show (1 : x.Germ ((D.comap G.π).I ^ _)) ⊗ₜ[G.V.A] _ = 0
    rw [tmul_smul, ← G.smul_back (a.mono (one_mul _).le).apply, smul_comm, mul_smul, z, smul_zero, smul_zero]
  rw [Pre.const_smul, show G.ev.const (G.π.const V m) = m from TensorProduct.inductionOn (motive := fun m => G.ev.const (G.π.const V m) = m) m
    (by simp) (by simp +contextual), germ_eq_zero] at this
  refine (Point.germ_cancel hs).1 ((a.mono (n.le_add_right c)).apply.trans (.trans (germ_eq_zero.2 fun i => ?_) (smul_zero _).symm))
  refine Point.near_of_map (f := LinearMap.mulLeft Y.A (G.ev.ring (u.val * e.val))) (T := D.I ^ (n + c)) (fun b m => ?_) 
    (by simpa [mul_assoc] using this i)
  obtain ⟨_, m, e⟩ := H n b (by simpa using m)
  exact Point.le_near (by simpa [← mul_left_cancel₀ ne e] using m)

end Model
end ArthurParameters.Cut.Orbifold₂
