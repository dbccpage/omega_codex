import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Coordinates
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Coset
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.TrivialZeros
open ArtinSoluble ArtinSoluble.L
variable {O B C G X : Type} [CommRing O] [Ring B] [Algebra O B] [NormedField C] [CommGroup G] [TopologicalSpace G] [Group X] {j : O →+* C} {v v' u u' : B} {a b r : C}

variable (j) in
def Sim (v : B) (a : C) (u : B) : Prop := ∀ l : B →ₗ[O] O, j (l v) = a * j (l u)
theorem Sim.refl (v : B) : Sim j v 1 v := fun _ => (one_mul _).symm
theorem Sim.mul (h : Sim j v a u) (k : Sim j v' b u') : Sim j (v * v') (a * b) (u * u') := fun l =>
  (h (l ∘ₗ .mulRight O v')).trans ((congrArg (a * ·) (k (l ∘ₗ .mulLeft O u))).trans (mul_assoc ..).symm)

variable (j) in
structure Extends (κ w : X →* C) (J : Subgroup X) (T : Set X) (σ Ψ : X → B) : Prop where
  le : ↑J ⊆ T
  mul : ∀ {a b}, a ∈ T → b ∈ T → a * b ∈ T
  anti : ∀ {a b}, a ∈ T → b ∈ T → Ψ (a * b) = Ψ b * Ψ a
  sim : ∀ g ∈ J, Sim j (σ g) (κ g * w g) (Ψ g)

theorem char_ne (w : X →* C) (x) : w x ≠ 0 := ((Group.isUnit x).map w).ne_zero

section
variable {κ w : X →* C} {J : Subgroup X} {T : Set X} {σ Ψ H : X → B} (E : Extends j κ w J T σ Ψ) (l : B →ₗ[O] O)
include E

theorem Extends.act {g h} (mg : g ∈ J) (mh : h ∈ J) (x) :
    (κ (g * h))⁻¹ * (w (g⁻¹ * x * h⁻¹) * j (l (σ h * T.indicator Ψ (g⁻¹ * x * h⁻¹) * σ g))) = w x * j (l (T.indicator Ψ x)) := by
  have e : g * (g⁻¹ * x * h⁻¹ * h) = x := by group
  by_cases m : g⁻¹ * x * h⁻¹ ∈ T
  · have m' := E.mul m (E.le mh)
    rw [Set.indicator_of_mem m, Set.indicator_of_mem (e ▸ E.mul (E.le mg) m' : x ∈ T), ((E.sim h mh).mul (.refl _)).mul (E.sim g mg) l,
      ← E.anti m (E.le mh), ← E.anti (E.le mg) m', e]
    simp only [map_mul, map_inv]; field_simp [char_ne w g, char_ne w h, char_ne κ g, char_ne κ h]
  · simp [m, show x ∉ T from fun k => m (E.mul (E.mul (E.le (inv_mem mg)) k) (E.le (inv_mem mh)))]

theorem Extends.sum {y ζ} (P : IsPlus J T (ζ * y)) (c : ∀ x, Commute ζ x) (out : ∀ x, (¬ ∃ g ∈ J, ∃ k ∈ J, x = g * y * k) → H x = 0)
    (act : ∀ g ∈ J, ∀ k ∈ J, H (g * y * k) = σ k * v * σ g) (sim : Sim j v (r * (κ (ζ * y) * w (ζ * y))) (Ψ (ζ * y))) (x) :
    ∑ᶠ q : X ⧸ J, κ q.out * ((κ ζ)⁻¹ * (w (x * q.out * ζ⁻¹) * j (l (H q.out⁻¹ * T.indicator Ψ (x * q.out * ζ⁻¹))))) = r * (w x * j (l ((T \ J).indicator Ψ x))) := by
  refine (finsum_congr fun q => ?_).trans ((P.sum c x (r * (w x * j (l (Ψ x))))).trans (by by_cases a : x ∈ T <;> by_cases b : x ∈ J <;> simp [a, b]))
  split_ifs with h
  · obtain ⟨⟨g, mg, k, hk, e⟩, m⟩ := h
    have m' := E.mul P.mem (E.le hk)
    rw [Set.indicator_of_mem m, e, act g mg k hk, (((E.sim k hk).mul sim).mul (E.sim g mg)).mul (.refl _) l, ← E.anti P.mem (E.le hk), ← E.anti (E.le mg) m',
      ← E.anti m (E.mul (E.le mg) m'), inv_eq_iff_eq_inv.1 e,
      show x * (g * y * k)⁻¹ * ζ⁻¹ * (g * (ζ * y * k)) = x by rw [mul_assoc ζ, ← (c g).left_comm]; group]
    simp only [map_mul, map_inv]; field_simp [char_ne w g, char_ne w k, char_ne w y, char_ne w ζ, char_ne κ g, char_ne κ k, char_ne κ y, char_ne κ ζ]
  · obtain h | h := not_and_or.1 h
    · simp [out _ h]
    · simp [h]

theorem Extends.split (out : ∀ x ∉ J, σ x = 0) (x) : w x * j (l (T.indicator Ψ x)) = (κ x)⁻¹ * j (l (σ x)) + w x * j (l ((T \ J).indicator Ψ x)) := by
  by_cases m : x ∈ J
  · simp [m, E.le m, E.sim x m l, mul_assoc, char_ne κ x]
  · simp [Set.indicator_apply, m, out x m]
end

variable {p N : ℕ} [Fact p.Prime] {K : PField p} (χ : Chars G C) (ψ : Kˣ →ₜ* G)

def tw : GL (Fin N) K →* C := (Units.coeHom C).comp ((χ.comp ψ).toMonoidHom.comp Matrix.GeneralLinearGroup.det)

theorem twistedTranslate_apply (g h : GL (Fin N) K) (f x) : mvF χ ψ g h f x = (tw χ ψ (g * h))⁻¹ * f (g⁻¹ * x * h⁻¹) := by
  rw [mvF, map_inv ψ, map_inv χ, Units.val_inv_eq_inv_val]; rfl

def dil (ζ : GL (Fin N) K) (Φ : (B →ₗ[O] O) → GL (Fin N) K → C) : (B →ₗ[O] O) → GL (Fin N) K → C := tw χ ψ ζ • fun l x => Φ l (ζ * x * 1)

variable {χ ψ} {J : Subgroup (GL (Fin N) K)} {σ Ψ H : GL (Fin N) K → B} {Φ Φ' : (B →ₗ[O] O) → GL (Fin N) K → C} {ζ y : GL (Fin N) K} {w : GL (Fin N) K →* C} {T : Set (GL (Fin N) K)}

theorem dil_apply (l x) : dil χ ψ ζ Φ l x = tw χ ψ ζ * Φ l (ζ * x) := congrArg (_ * Φ l ·) (mul_one _)
theorem dil_one : dil χ ψ 1 Φ = Φ := funext₂ fun l x => by rw [dil_apply, map_one, one_mul, one_mul]
theorem dil_dil : dil χ ψ y (dil χ ψ ζ Φ) = dil χ ψ (ζ * y) Φ := funext₂ fun l x => by simp only [dil_apply, map_mul, mul_assoc]; ring

theorem Extends.eqv (E : Extends j (tw χ ψ) w J T σ Ψ) : Eqv χ ψ J σ (fam j w (T.indicator Ψ)) := fun _ a _ b l => funext fun x =>
  (twistedTranslate_apply ..).trans (E.act l a b x)

variable (c : ∀ x, Commute ζ x)
include c

theorem Eqv.dil (e : Eqv χ ψ J σ Φ) : Eqv χ ψ J σ (dil χ ψ ζ Φ) := fun g a h b l => funext fun x => by
  rw [twistedTranslate_apply, dil_apply, dil_apply, ← e g a h b l, twistedTranslate_apply, ← (c g⁻¹).left_comm, mul_assoc ζ, mul_left_comm]

theorem Eqv.hec (e : Eqv χ ψ J σ Φ) (one : σ 1 = 1) (out : ∀ x ∉ J, σ x = 0) : Hec χ ψ J (fun x => σ (ζ⁻¹ * x)) Φ (TrivialZeros.dil χ ψ ζ⁻¹ Φ) := by
  refine ⟨{QuotientGroup.mk ζ⁻¹}, fun q n => out _ fun m => n (Finset.mem_singleton.2 (q.out_eq'.symm.trans (QuotientGroup.eq.2 ((c _).inv_left.eq ▸ m)))),
    fun l => funext fun x => ?_⟩
  obtain ⟨⟨k, m⟩, hk⟩ := QuotientGroup.mk_out_eq_mul J ζ⁻¹
  have : LinearMap.mulLeftRight O (σ k⁻¹, σ 1) = .mulLeft O (σ (ζ⁻¹ * (ζ⁻¹ * k)⁻¹)) := by
    rw [(c k).inv_left.eq, mul_inv_rev, mul_inv_cancel_left, one]; exact LinearMap.ext fun _ => mul_one _
  rw [Finset.sum_singleton, hk, dil_apply, ← e 1 (one_mem _) _ (inv_mem m) l, twistedTranslate_apply, twistedTranslate_apply, this, (c x).inv_left.eq]
  simp only [one_mul, inv_one, inv_inv, map_inv, map_mul, mul_assoc]

theorem Extends.hec (E : Extends j (tw χ ψ) w J T σ Ψ) (P : IsPlus J T (ζ * y)) (op : IsOpen (J : Set (GL (Fin N) K))) (cp : IsCompact (J : Set (GL (Fin N) K)))
    (out : ∀ x, (¬ ∃ g ∈ J, ∃ k ∈ J, x = g * y * k) → H x = 0) (act : ∀ g ∈ J, ∀ k ∈ J, H (g * y * k) = σ k * v * σ g)
    (sim : Sim j v (r * (tw χ ψ (ζ * y) * w (ζ * y))) (Ψ (ζ * y))) :
    Hec χ ψ J H (dil χ ψ ζ⁻¹ (fam j w (T.indicator Ψ))) (r • fam j w ((T \ J).indicator Ψ)) := by
  have := QuotientGroup.discreteTopology op
  obtain ⟨S, z⟩ : ∃ S : Finset (_ ⧸ J), ∀ q ∉ S, H q.out⁻¹ = 0 :=
    ⟨(((cp.mul (isCompact_singleton (x := y))).mul cp).inv.image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.toFinset, fun q n =>
      out _ fun ⟨g, a, h, b, e⟩ => n ((Set.Finite.mem_toFinset _).2 ⟨q.out, ⟨_, ⟨g, a, y, rfl, rfl⟩, h, b, e.symm⟩, q.out_eq'⟩)⟩
  refine ⟨S, z, fun l => funext fun x => (E.sum l P c out act sim x).symm.trans ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := S) _ (Function.support_subset_iff'.2 fun q n => by simp only [z q n, zero_mul, map_zero, mul_zero]), Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [twistedTranslate_apply, dil_apply, (c _).inv_left.eq, inv_one, one_mul, one_mul, map_inv, map_inv, inv_inv, inv_inv]; rfl
end ArtinAllFields.EF.An.TrivialZeros
