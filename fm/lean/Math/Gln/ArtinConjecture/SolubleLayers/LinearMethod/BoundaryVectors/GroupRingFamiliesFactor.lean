import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.LocalTwistsFactor
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.GroupRingFactorisation
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G α β I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Site K E} (hS : S.IsUniv)
  (F : Model 𝔈 K) (𝒱 : Weight N)

variable (𝔈) in
inductive Meas : (Ch p → (Kˣ →ₜ* ℂ_[p]ˣ) → ℂ_[p]) → Prop
  | ch (z) : Meas fun ϰ _ => ϰ z
  | add {m m'} : Meas m → Meas m' → Meas fun ϰ χ => m ϰ χ + m' ϰ χ
  | smul {m r} : Meas m → Bdry.IsOver r → Meas fun ϰ χ => va 𝔈 hS r χ * m ϰ χ

def fam (ϰ : I → Ch p) : Subring (I → Pt K → ℂ_[p]) where
  carrier := {w | ∃ m, Meas 𝔈 hS m ∧ ∀ i, (fun x => m (ϰ i) x.χ) =ᶠ[pf F 𝒱] w i}
  one_mem' := ⟨_, .ch 1, fun _ => .of_forall (by simp)⟩
  add_mem' := by
    rintro _ _ ⟨m, a, h⟩ ⟨m', b, k⟩
    refine ⟨fun ϰ χ => m ϰ χ + m' ϰ χ, a.add b, fun i => ?_⟩
    filter_upwards [h i, k i] with x e f
    exact congrArg₂ (· + ·) e f
  zero_mem' := by
    obtain ⟨r, hr, e⟩ := exists_isOver_va_eq_const (𝔈 := 𝔈) hS (zero_mem _)
    exact ⟨_, (Meas.ch 1).smul hr, fun i => (e.filter_mono positiveFilter_le_far).mono fun x e => by simp [e]⟩
  neg_mem' := fun ⟨_, a, h⟩ => by
    obtain ⟨r, hr, e⟩ := exists_isOver_va_eq_const (𝔈 := 𝔈) hS (neg_mem (one_mem _))
    exact ⟨_, a.smul hr, fun i => ((e.filter_mono positiveFilter_le_far).and (h i)).mono fun x e => by simpa [e.1] using e.2⟩
  mul_mem' := by
    rintro _ _ ⟨m, a, h⟩ ⟨m', b, k⟩
    refine ⟨fun ϰ χ => m ϰ χ * m' ϰ χ, ?_, fun i => (h i).mul (k i)⟩
    clear h k
    induction a with
    | add _ _ a b => simpa only [add_mul] using a.add b
    | smul _ r a => simpa only [mul_assoc] using a.smul r
    | ch z => induction b with
      | add _ _ a b => simpa only [mul_add] using a.add b
      | smul _ r a => simpa only [mul_left_comm] using a.smul r
      | ch y => simpa using Meas.ch (𝔈 := 𝔈) (hS := hS) (z * y)

variable {hS F 𝒱} {ϰ : I → Ch p}

theorem Meas.cont {m} (h : Meas 𝔈 hS m) (s ϰ) : ∀ᶠ x in far 𝔈 K, Cont s (m ϰ) x.χ := by
  induction h with
  | ch z => exact .of_forall fun _ => tendsto_const_nhds
  | add _ _ a b => filter_upwards [a, b] with _ a b using a.add b
  | smul _ r a => obtain ⟨c, r⟩ := r.eventually.exists; filter_upwards [a, eventually_continuous_value hS s c] with _ a b using (b c _ r).mul a

theorem Meas.congr {m} (h : Meas 𝔈 hS m) (ϰ) {χ χ' : Kˣ →ₜ* ℂ_[p]ˣ} (e : ∀ z : Kˣ, ‖z.1‖ = 1 → χ z = χ' z) : m ϰ χ = m ϰ χ' := by
  induction h with
  | ch z => rfl
  | add _ _ a b => exact congrArg₂ (· + ·) a b
  | smul _ r a => exact congrArg₂ (· * ·) (congrArg (E.val inc _) (ContinuousMonoidHom.ext fun g => e _ ((exists_sec hS).choose_spec.1 g).1)) a

theorem fam_congr {w w'} (h : w ∈ fam hS F 𝒱 ϰ) (e : ∀ i, ∀ᶠ x in pf F 𝒱, w i x = w' i x) : w' ∈ fam hS F 𝒱 ϰ :=
  let ⟨m, a, h⟩ := h; ⟨m, a, fun i => (h i).trans (e i)⟩

theorem character_mem_family (z) : (fun i _ => (ϰ i z).1) ∈ fam hS F 𝒱 ϰ := ⟨_, .ch z, fun _ => .rfl⟩
theorem value_mem_family_of_isOver {r} (h : Bdry.IsOver r) : (fun _ x => va 𝔈 hS r x.χ) ∈ fam hS F 𝒱 ϰ := ⟨_, (Meas.ch 1).smul h, fun _ => by simp⟩
theorem fam_const {c} (h : c ∈ W2 p) : (fun _ _ => c) ∈ fam hS F 𝒱 ϰ :=
  let ⟨_, hr, e⟩ := exists_isOver_va_eq_const (𝔈 := 𝔈) hS h; fam_congr (value_mem_family_of_isOver hr) fun _ => e.filter_mono positiveFilter_le_far

variable [Fintype I]

theorem exists_meas_inv {ϰ : Ch p} (h : IsOfFinOrder ϰ) {r : E.𝔸 (Z2 p)} (hr : r.IsOver) (u : IsUnit r) {μ : I → E.𝔸 (Z2 p)}
    (hμ : ∀ j, (μ j).IsOver) (z : I → (Z2 p)ˣ) : ∃ m, Meas 𝔈 hS m ∧ ∀ᶠ x in pf F 𝒱,
      (va 𝔈 hS r x.χ + ∑ j, va 𝔈 hS (μ j) x.χ * (ϰ (z j) * tame ϰ (z j)⁻¹ - 1)) * m ϰ x.χ = 1 := by
  let R := Bdry.dagger (E.I (Z2 p)) (E.T (Z2 p))
  have : IsLocalRing (E.𝔸 (Z2 p)) := E.isLocalRing hS.D_eq
  have loc : IsLocalHom R.val.toRingHom := ⟨fun a h => let ⟨b, e⟩ := h.exists_right_inv
    isUnit_iff_exists_inv.2 ⟨⟨b, Bdry.IsOver.of_mul_eq_one a.2 e⟩, Subtype.ext e⟩⟩
  have := R.val.toRingHom.domain_isLocalRing
  have P := isPoint_inc (p := p)
  let γ := Germ.coeRingHom (R := ℂ_[p]) (pf F 𝒱)
  obtain ⟨φ, hφ⟩ : ∃ φ : R →+* Germ (pf F 𝒱) ℂ_[p], ∀ r, φ r = γ fun x => va 𝔈 hS r.1 x.χ := ⟨
    { toFun r := γ fun x => va 𝔈 hS r.1 x.χ
      map_zero' := Germ.coe_eq.2 (positiveFilter_le_far (of_near hS (E.val_zero P)))
      map_one' := Germ.coe_eq.2 (positiveFilter_le_far (of_near hS (E.val_one P)))
      map_add' x y := Germ.coe_eq.2 (positiveFilter_le_far (of_near hS (E.val_add P x.2 y.2)))
      map_mul' x y := Germ.coe_eq.2 (positiveFilter_le_far (of_near hS (E.val_mul P x.2 y.2))) }, fun _ => rfl⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tame_lim h)
  obtain ⟨_, ⟨w, ⟨m, hm, e⟩, rfl : γ (w ()) = _⟩, k⟩ := exists_inv (p := p) (fun u => (E.isUnit_iff hS.D_eq).1 (u.map R.val.toRingHom) (by
      rw [map_natCast, ← map_natCast (algebraMap (Iwasawa (Z2 p) G) _)]; exact Ideal.mem_map_of_mem _ (E.natCast_mem_I _)))
    φ ((fam hS F 𝒱 fun _ : Unit => ϰ).map (γ.comp (Pi.evalRingHom _ ()))) (fun r => ⟨_, value_mem_family_of_isOver r.2, (hφ r).symm⟩) (loc.1 ⟨r, hr⟩ u)
    (fun j => ⟨μ j, hμ j⟩) (fun j => γ fun _ => ϰ (z j) * tame ϰ (z j)⁻¹)
    (fun j => ⟨_, Subring.mul_mem _ (character_mem_family (z j)) (fam_const (tame_mem ϰ (z j)⁻¹)), rfl⟩) (2 * n) fun j => by
      rw [← map_pow, ← map_one γ]
      refine congrArg γ (funext fun _ => congrArg Units.val (?_ : (ϰ (z j) * tame ϰ (z j)⁻¹) ^ p ^ (2 * n) = 1))
      rw [mul_pow, ← hn n le_rfl, ← pow_mul, ← pow_add, ← mul_add, hn n le_rfl, hn _ (by omega)]; simp
  simp only [hφ, ← map_one γ, ← map_sub γ, ← map_mul γ, ← map_sum γ, ← map_add γ] at k
  refine ⟨m, hm, ?_⟩
  filter_upwards [e (), Germ.coe_eq.1 k] with x e k
  rw [e]; simpa using k

theorem fam_inv {U} (h : U ∈ fam hS F 𝒱 ϰ) {m : I → _} (hm : ∀ i, Meas 𝔈 hS (m i)) (e : ∀ i, ∀ᶠ x in pf F 𝒱, U i x * m i (ϰ i) x.χ = 1) :
    (fun i x => m i (ϰ i) x.χ) ∈ fam hS F 𝒱 ϰ := by
  suffices ∀ t : Finset I, ∃ v ∈ fam hS F 𝒱 ϰ, ∀ i ∈ t, ∀ᶠ x in pf F 𝒱, v i x = m i (ϰ i) x.χ from
    let ⟨v, a, b⟩ := this .univ; fam_congr a fun i => b i (Finset.mem_univ i)
  refine Finset.cons_induction ⟨U, h, by simp⟩ fun j t _ ⟨v, a, b⟩ => ?_
  have k : (fun i x => m j (ϰ i) x.χ) ∈ fam hS F 𝒱 ϰ := ⟨_, hm j, fun _ => .rfl⟩
  refine ⟨_, sub_mem (add_mem a k) (mul_mem (mul_mem h k) a), (Finset.forall_mem_cons _ _).2 ⟨(e j).mono fun x e => by simp [e], fun i hi => ?_⟩⟩
  filter_upwards [e i, b i hi] with x e b
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, b]; linear_combination -m j (ϰ i) x.χ * e

theorem fam_glue (fin : ∀ i, IsOfFinOrder (ϰ i)) {w : Ch p → I → Pt K → ℂ_[p]} (h : ∀ τ, w τ ∈ fam hS F 𝒱 ϰ) :
    (fun i => w (tame (ϰ i)) i) ∈ fam hS F 𝒱 ϰ := by
  classical
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => tame_lim (fin i)).exists
  have (a : I) : (fun i _ => if tame (ϰ i) = tame (ϰ a) then 1 else 0) ∈ fam hS F 𝒱 ϰ := by
    have (b : I) : ∃ e ∈ fam hS F 𝒱 ϰ, (∀ i x, tame (ϰ i) = tame (ϰ a) → e i x = 1) ∧ ∀ x, tame (ϰ b) ≠ tame (ϰ a) → e b x = 0 := by
      by_cases ne : tame (ϰ a) = tame (ϰ b); · exact ⟨1, one_mem _, by simp [ne]⟩
      obtain ⟨z, c, hc, e⟩ := tame_sep ne
      exact ⟨_, mul_mem (sub_mem (character_mem_family (z ^ p ^ (2 * n))) (fam_const (tame_mem (ϰ b) z))) (fam_const hc), by simp +contextual [hn, e]⟩
    choose e m e1 e0 using this
    refine fam_congr (prod_mem (t := .univ) fun b _ => m b) fun i => .of_forall fun x => ?_
    simp only [Finset.prod_apply]; split_ifs with k
    exacts [Finset.prod_eq_one fun b _ => e1 b i x k, Finset.prod_eq_zero (Finset.mem_univ i) (e0 i x k)]
  exact fam_congr (sum_mem (t := .image (fun i => tame (ϰ i)) .univ) (f := fun τ => (fun i _ => if tame (ϰ i) = τ then 1 else 0) * w τ)
    (Finset.forall_mem_image.2 fun a _ => mul_mem (this a) (h _))) (by simp)

theorem fam_ind {w} (h : w ∈ fam hS F 𝒱 ϰ) (P : (Pt K → α → ℂ_[p]) → Prop) (b : I → Pt K → α → ℂ_[p])
    (congr : ∀ {v v'}, P v → (∀ᶠ x in pf F 𝒱, ∀ a, v x a = v' x a) → P v') (add : ∀ {v v'}, P v → P v' → P (v + v'))
    (mul : ∀ {v r}, P v → Bdry.IsOver r → P fun x a => va 𝔈 hS r x.χ * v x a) (ch : ∀ z, P fun x a => ∑ i, ϰ i z * b i x a) :
    P fun x a => ∑ i, w i x * b i x a := by
  obtain ⟨m, h, e⟩ := h
  refine congr (v := fun x a => ∑ i, m (ϰ i) x.χ * b i x a) ?_ ((eventually_all.2 e).mono fun x e a => by simp only [← e])
  clear e
  induction h with
  | ch z => exact ch z
  | add _ _ a b => simp only [add_mul, Finset.sum_add_distrib]; exact add a b
  | smul _ r a => simpa only [Finset.mul_sum, mul_assoc] using mul a r

end ArtinSoluble.L.Vec.GroupRingFactorisation
