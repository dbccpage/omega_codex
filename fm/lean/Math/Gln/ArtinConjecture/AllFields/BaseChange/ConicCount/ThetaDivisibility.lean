import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.AuxiliaryPrime
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃.ConicCount
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T U V : F.Lev} {W : Type} [CommRing W] [IsCoef p W]
  {𝓝 : Set (Ideal S.Λ)} {ψ : F.G → ℤ_[p]} {υ θ Θ : ∀ T : F.Lev, Iwasawa W T.LevelClassGroup} {m : ℕ} {P : Ideal (Iwasawa W T.LevelClassGroup)} {w w' : Place p}
  {g g' τ φ τ' φ' : F.G} {α : W}

variable (𝓝 ψ υ θ Θ m) in
structure Sys : Prop where
  frame : IsFrame S 𝓝 ψ υ
  small : IsSystem S 𝓝 υ 1 θ
  big : IsSystem S 𝓝 υ m Θ
  inert : IsInertPow S 𝓝 ψ m θ Θ
  links : HasLinks S 𝓝 ψ υ θ Θ

variable (𝓝 υ P) in
structure At : Prop where
  adm : Adm S 𝓝 T
  prime : P.IsPrime
  le : fib T W ≤ P
  unit : υ T ∉ P

variable (𝓝 ψ P w τ φ) in
structure Arm : Prop where
  conicConditions : AuxiliaryElementConditions ψ φ 𝓝
  new : IsNew T ⟨w, τ, φ⟩
  kurihara₂ : ∀ η ∈ (T.add w).homs ℤ_[p], η τ = 1 → coef _ W ((T.add w).zetaMul η) ∉ P.comap (low (T.le_add w))

variable (T) in
def xy (α : W) (τ φ : F.G) : Fin 2 → Iwasawa W T.LevelClassGroup := ![el T 1 τ, el T α φ]
theorem xy0 : xy T α τ φ 0 = el T 1 τ := rfl
theorem xy1 : xy T α τ φ 1 = el T α φ := rfl

theorem isDer_de_xy_mul (hq : IsNew T ⟨w, τ, φ⟩) (i : Bool) : ∀ a x, (isDerivation_of_bool i).D (xy V α τ φ a * x) = xy V α τ φ a * (isDerivation_of_bool i).D x := by
  have z : ∀ g : F.G, ↑g ∈ w.D → F.dε g = 0 := fun g hg => by
    simpa [show F.ε g = 1 from hq.deep.deep.2 ⟨hg, g.2⟩, F.cast_q_ne_zero, -Nat.cast_eq_zero] using F.ε_eq g
  have k : ∀ g : F.G, ↑g ∈ w.D → de F i g = 0 := fun g hg => by
    cases i
    exacts [neg_eq_zero.2 (z g⁻¹ (w.D.inv_mem hg)), z g hg]
  exact Fin.forall_fin_two.2 ⟨IsDer.D_el_mul_of_eq_zero _ (k τ (w.I_le_D hq.deep.isTau.1.1)), IsDer.D_el_mul_of_eq_zero _ (k φ hq.deep.isFrob.mem_D)⟩

theorem xy_mem (hq : IsNew U ⟨w, τ, φ⟩) (le : fib T W ≤ P) (hα : α - 1 ∈ maximalIdeal W) (hw : w' ∈ w.prime F.G)
    (c : T.Collides (P.comap (coef T W)) w') : ∀ a, xy T α τ φ a ∈ P := by
  obtain ⟨a, ha, rfl⟩ := hw
  have c := collides_of_smul ha c
  exact Fin.forall_fin_two.2 ⟨(el_mem_iff le (by simp)).2 (c τ (w.I_le_D hq.deep.isTau.1.1)), (el_mem_iff le hα).2 (c φ hq.deep.isFrob.mem_D)⟩

theorem Gen.comap {R R' : Type} [CommRing R] [CommRing R'] {π : R' →+* R} (su : Function.Surjective π) {I P : Ideal R} {a b x y x' y' : R'}
    (h : Gen I [π a, π b, π y, π y'] P) (hI : ∀ Q : Ideal R, Q.IsPrime → π a ∈ Q → I ≤ Q) (hx : π x = 0) (hx' : π x' = 0)
    (ker : ∀ r s, π r = π s → ∃ c d, r - s = x * c + x' * d) (J : Ideal R') : Gen J [a, b, x, y, x', y'] (P.comap π) := by
  refine ⟨by simpa [hx, hx'] using h.mem, fun Q le _ _ k => ?_⟩
  have l : RingHom.ker π ≤ Q := fun r hr => by
    obtain ⟨c, d, e⟩ := ker r 0 (by rwa [map_zero])
    rw [← sub_zero r, e]
    exact add_mem (Q.mul_mem_right _ (k x (by simp))) (Q.mul_mem_right _ (k x' (by simp)))
  obtain ⟨Q, pQ, rfl⟩ : ∃ Q' : Ideal R, Q'.IsPrime ∧ Q'.comap π = Q :=
    ⟨_, Ideal.map_isPrime_of_surjective su l, by rw [Ideal.comap_map_of_surjective' _ su, sup_eq_left.2 l]⟩
  exact Ideal.comap_mono (h.min Q ((Ideal.comap_le_comap_iff_of_surjective _ su _ _).1 le) pQ (hI Q pQ (k a (by simp))) (by simpa [hx, hx'] using k))

theorem tors_le (pr : P.IsPrime) (h : (p : Iwasawa W T.LevelClassGroup) ∈ P) : tors W T.LevelClassGroup ≤ P := augIdeal_le.2 fun a ha => by
  obtain ⟨n, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ha
  refine pr.radical.le (sub_one_mem_radical_of_pow hp.out h (n := n) ?_)
  rw [← map_pow, e, map_one, sub_self]
  exact P.zero_mem

theorem mem_of_mem_geom {R : Type} [CommRing R] {J : Ideal R} {Y Y' r m y y' t c : R} (a : Y ∈ J) (b : Y' ∈ J)
    (h : r * ((m + Y' * y') * (m + Y * y) * t * c) ∈ J) : r * c * (m ^ 2 * t) ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem] at *
  simp only [map_mul, map_add, map_pow, a, b] at h ⊢
  linear_combination h

theorem natCast_mem_of_le {R : Type} [CommRing R] {J Q : Ideal R} [pr : J.IsPrime] (hQ : Q ≠ ⊤) (le : J ≤ Q) (h : (p : R) ∈ Q) (m0 : m ≠ 0)
    (hm : (m : R) ∈ J) : (p : R) ∈ J := by
  obtain ⟨k, n, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.out.ne_one
  obtain ⟨a, b, e⟩ := (hp.out.coprime_iff_not_dvd.2 nd).cast (R := R)
  push_cast at hm
  exact pr.mem_of_pow_mem k ((pr.mem_or_mem hm).resolve_right fun k => hQ (Q.eq_top_iff_one.2 (e ▸ add_mem (Q.mul_mem_left a h) (Q.mul_mem_left b (le k)))))

namespace Sys
variable (X : Sys 𝓝 ψ υ θ Θ m)
include X

theorem full (h : Adm S 𝓝 T) : T.Full := full_mono X.frame.large.toFull h.1
theorem mem (h : At 𝓝 υ P) : θ T ∈ P ↔ coef T W T.zeta ∈ P := (theta_mem (pr := h.prime) X.small h.adm h.le h.unit).1
theorem der (h : At 𝓝 υ P) (z : θ T ∈ P) {f} (d : IsDer T f) : d.D (θ T) ∈ P ↔ coef T W (T.zetaMul f) ∈ P :=
  (theta_mem (pr := h.prime) X.small h.adm h.le h.unit).2 z d
theorem der_unit (h : At 𝓝 υ P) (z : θ T ∈ P) {f} (d : IsDer T f) (u : (Iwasawa W T.LevelClassGroup)ˣ) : d.D (θ T * u.1) ∈ P ↔ coef T W (T.zetaMul f) ∈ P := by
  have := h.prime
  rw [d.mul_mem h.le z, or_iff_left (P.notMem_of_isUnit u.isUnit), X.der h z]

theorem up (h : At 𝓝 υ P) (le : T ≤ V) (hV : Adm S 𝓝 V) : At 𝓝 υ (P.comap (low le)) :=
  ⟨hV, h.prime.comap _, fib_le_comap le h.le, fun k => h.unit (P.mem_of_dvd (X.frame.lower T V le h.adm hV).dvd k)⟩

theorem exists_hasNonzeroKuriharaNumber (h : At 𝓝 υ P) (hs : IsSimple T (P.comap (coef T W))) (t : AuxiliaryElementConditions ψ g 𝓝) (hg : el T 1 g ∈ P) (U : F.Lev) :
    ∃ w ∉ U, ∃ τ φ, T.toCl φ = T.toCl g ∧ Arm 𝓝 ψ P w τ φ := by
  have tie : ∀ {a}, T.toCl a = T.toCl g → AuxiliaryElementConditions ψ a 𝓝 := fun {a} e =>
    ⟨by rw [← T.desc_toCl T.has_ε, e, T.desc_toCl T.has_ε, t.deep], by rw [bar, hom_congr (S.homs_mono h.adm.1.le X.frame.hom) e]; exact t.inert,
      by rw [← Lev.Sd.lower_toCl h.adm.1.le, e, Lev.Sd.lower_toCl]; exact t.spares⟩
  obtain ⟨a, ha, kurihara₂⟩ := exists_colliding (X.full h.adm) hs t.deep ((el_mem_iff h.le (by simp)).1 hg)
  obtain ⟨q, hq, fr, -, av⟩ := exists_new T (tie ha).deep Filter.univ_mem U.isLevel.finite
  obtain ⟨w, τ, φ, rfl⟩ := exists_eq_mk hq
  have e : T.toCl (a⁻¹ * φ) = 1 := (cl_coe _).symm.trans (cl_eq_one_of_mem_ramKer fr)
  rw [map_mul, map_inv, inv_mul_eq_one, ha] at e
  refine ⟨w, fun k => av 1 (by rwa [one_smul]), τ, φ, e.symm, tie e.symm, hq, fun η hη h1 k => kurihara₂ _ hq fr _ (bar_hom hη) (fun b => ?_) ?_⟩
  · simpa [bar, h1] using (T.mem_homs_zmod.1 b).2.2 w hq.notMem τ hq.deep.isTau.1.1
  · rw [Ideal.mem_comap, low_coef] at k
    exact (dzeta_bar_mem (𝔭 := (P.comap (coef T W)).comap (down (T.le_add w))) (by rw [Ideal.mem_comap, map_natCast]; exact hs.p_mem) hη).2 k

theorem step (hT : Adm S 𝓝 T) (hq : IsNew T ⟨w, τ, φ⟩) (t : AuxiliaryElementConditions ψ φ 𝓝) : ∃ α : W, α - 1 ∈ maximalIdeal W ∧
    Associated (el T α φ * θ T) (low (T.le_add w) (θ _)) ∧ ∃ z, Associated (el T α φ * ((m + el T α φ * z) * Θ T)) (low (T.le_add w) (Θ _)) := by
  obtain ⟨α, h1, h2, h3⟩ := X.inert T hT w hq.notMem (adm_add hT hq t.spares) φ hq.deep.isFrob t.inert
  have : ∀ {R : Type} [CommRing R] (x : R), ∃ z, 1 - x ^ m = (1 - x) * (m + (1 - x) * z) := fun x => by
    obtain ⟨z, e⟩ := sq_dvd_add_pow_sub_sub (x - 1) 1 m
    simp only [one_pow, add_sub_cancel] at e
    exact ⟨-z, by linear_combination -e⟩
  obtain ⟨z, e⟩ := this (algebraMap W _ α * of W (T.toCl φ))
  rw [e, mul_assoc] at h3
  exact ⟨α, h1, h2.symm, z, h3.symm⟩

theorem half (h : At 𝓝 υ P) (z : θ T ∈ P) (A : Arm 𝓝 ψ P w τ φ) (A' : Arm 𝓝 ψ P w' τ' φ') (n : w' ∉ T.add w) (free : Free T φ φ') (le : T ≤ V)
    (e : V = (T.add w).add w') : ∃ α' β : W, α' - 1 ∈ maximalIdeal W ∧ Associated (el T α' φ' * el T β φ * θ T) (low le (θ V)) ∧
      (∃ z z', Associated (el T α' φ' * ((m + el T α' φ' * z') * (el T β φ * ((m + el T β φ * z) * Θ T)))) (low le (Θ V))) ∧
      ∃ D : Fin 2 → Iwasawa W V.LevelClassGroup →+ Iwasawa W V.LevelClassGroup, (∀ j, ∃ η, ∃ h : η ∈ V.homs ℤ_[p], D j = (isDer_hom h).D) ∧
        ∀ α, Side (P.comap (low le)) (xy V α τ φ) (xy V α' τ' φ') D (θ V) (Θ V) := by
  have new : IsNew (T.add w) ⟨w', τ', φ'⟩ := { A'.new with notMem := n }
  have hU := X.up h (T.le_add w) (adm_add h.adm A.new A.conicConditions.spares)
  obtain ⟨β, -, b1, y, b2⟩ := X.step h.adm A.new A.conicConditions
  obtain ⟨α', hα, a1, y', a2⟩ := X.step hU.adm new A'.conicConditions
  subst e
  have a3 := a1.map (low (T.le_add w))
  have a4 := a2.map (low (T.le_add w))
  simp only [RingHom.map_mul, RingHom.map_add, map_natCast, low_iwasawaElement, low_low] at a3 a4
  obtain ⟨η, hη, η1, η2, η3⟩ : ∃ η ∈ (T.add w).homs ℤ_[p], η τ = 1 ∧ η φ = 0 ∧ η φ' = 0 := by
    obtain ⟨η, hη, e⟩ := hom_new (X.full h.adm) A.new
    obtain ⟨ξ, hξ, e1, e2⟩ := free (η φ) (η φ')
    exact ⟨η - ξ, sub_mem hη (T.homs_mono (T.le_add w) hξ), by simp [e, e1, e2, hom_tau A.new hξ]⟩
  obtain ⟨ξ, hξ, ξ1, ξ2⟩ := free 1 0
  have ηV := Lev.homs_mono _ ((T.add w).le_add w') hη
  have ξV := T.homs_mono le hξ
  have lb : ∀ {V : F.Lev} {f} (h : f ∈ V.homs ℤ_[p]) (x y : Iwasawa W V.LevelClassGroup), (isDer_hom h).D (x * y) = (isDer_hom h).D x * y + x * (isDer_hom h).D y :=
    fun h x y => by rw [(isDer_hom h).leibniz (c := 0) fun a b => by rw [h.1]; ring, RingHom.map_zero]; ring
  have lift : ∀ {x r}, Associated (el (T.add w) α' φ' * r) (low ((T.add w).le_add w') x) →
      ∃ a b, x = el _ 1 τ' * a + el _ α' φ' * b ∧ ∃ u : (Iwasawa W (T.add w).LevelClassGroup)ˣ, low ((T.add w).le_add w') b = r * u.1 := by
    rintro x r ⟨u, e⟩
    obtain ⟨b, hb⟩ := low_surjective ((T.add w).le_add w') (r * u.1)
    obtain ⟨a, ha⟩ := dvd_of_low new (x := x) (y := el _ α' φ' * b) (by rw [RingHom.map_mul, low_iwasawaElement, hb, ← e, mul_assoc])
    exact ⟨a, b, eq_add_of_sub_eq ha, u, hb⟩
  refine ⟨α', β, hα, by rw [mul_assoc]; exact (b1.mul_left _).trans a3, ⟨y, _, ((b2.mul_left _).mul_left _).trans a4⟩,
    ![(isDer_hom ηV).D, (isDer_hom ξV).D], Fin.forall_fin_two.2 ⟨⟨η, ηV, rfl⟩, ξ, ξV, rfl⟩, fun α => ?_⟩
  constructor <;> simp only [Fin.forall_fin_two, xy0, xy1, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_ne_one, one_ne_zero, if_false]
  · exact ⟨lb ηV, lb ξV⟩
  · exact ⟨⟨IsDer.D_el_of_eq_one _ η1, IsDer.D_el_of_eq_zero _ η2⟩, IsDer.D_el_of_eq_zero _ (hom_tau A.new hξ), IsDer.D_el_of_eq_one _ ξ1⟩
  · exact ⟨⟨IsDer.D_el_of_eq_zero _ (hom_tau new hη), IsDer.D_el_of_eq_zero _ η3⟩, IsDer.D_el_of_eq_zero _ (hom_tau A'.new hξ), IsDer.D_el_of_eq_zero _ ξ2⟩
  · exact (exists_retr ηV η1).imp fun e k => ⟨k.1, ⟨k.2.1 _ _ (hom_tau new hη), k.2.1 _ _ η3⟩, k.2.2⟩
  · obtain ⟨a, b, e, u, hb⟩ := lift a1
    refine ⟨a, b, e, ?_⟩
    rw [Ideal.mem_comap, ← low_low (T.le_add w) ((T.add w).le_add w'), (isDer_hom hη).low_D, hb, ← Ideal.mem_comap,
      X.der_unit hU (P.mem_of_dvd b1.dvd (P.mul_mem_left _ z))]
    exact A.kurihara₂ η hη η1
  · obtain ⟨a, b, e, -⟩ := lift a2
    exact ⟨a, b, e⟩

theorem both (hT : Adm S 𝓝 T) (ch : PrimeChainAbove (tors W T.LevelClassGroup) 4 P) (A : Arm 𝓝 ψ P w τ φ) (A' : Arm 𝓝 ψ P w' τ' φ') (n : w' ∉ T.add w) :
    ∃ V, ∃ le : T ≤ V, V = (T.add w).add w' ∧ V = (T.add w').add w ∧ w ∉ T.add w' ∧ Adm S 𝓝 V ∧ PrimeChainAbove (tors W V.LevelClassGroup) 6 (P.comap (low le)) ∧
      ∀ x y : Iwasawa W V.LevelClassGroup, low le x = low le y → ∃ a b, x - y = el V 1 τ * a + el V 1 τ' * b := by
  have new : IsNew (T.add w) ⟨w', τ', φ'⟩ := { A'.new with notMem := n }
  have hU := adm_add hT A.new A.conicConditions.spares
  refine ⟨_, (T.le_add w).trans ((T.add w).le_add w'), rfl, by simp only [Lev.add, Set.union_right_comm], ?_, adm_add hU new A'.conicConditions.spares, ?_, fun x y e => ?_⟩
  · rintro (k | ⟨a, ha, rfl⟩)
    exacts [A.new.notMem k, n ((Lev.smul_mem_iff _ ha).1 (T.mem_add_self _))]
  · have := (ch.add (X.full hT) A.new).add (X.full hU) new
    rwa [Ideal.comap_comap, show (low (W := W) (T.le_add w)).comp (low ((T.add w).le_add w')) = low ((T.le_add w).trans ((T.add w).le_add w')) from
      RingHom.ext fun x => by rw [RingHom.comp_apply, low_low]] at this
  · obtain ⟨a, ha⟩ := dvd_of_low A.new (x := low ((T.add w).le_add w') x) (y := low ((T.add w).le_add w') y) (by rwa [low_low, low_low])
    obtain ⟨a, rfl⟩ := low_surjective ((T.add w).le_add w') a
    obtain ⟨b, hb⟩ := dvd_of_low new (x := x - y) (y := el _ 1 τ * a) (by rw [RingHom.map_sub, RingHom.map_mul, low_iwasawaElement, ha])
    exact ⟨a, b, eq_add_of_sub_eq' hb⟩

theorem gen (h : At 𝓝 υ P) (k : Knot P g g') {α α' : W} (hα : α - 1 ∈ maximalIdeal W) (hα' : α' - 1 ∈ maximalIdeal W) (u : (Iwasawa W T.LevelClassGroup)ˣ) :
    Gen (tors W T.LevelClassGroup) [(p : Iwasawa W T.LevelClassGroup), θ T * u, el T α g, el T α' g'] P := by
  have : ∀ {Q : Ideal (Iwasawa W T.LevelClassGroup)}, At 𝓝 υ Q →
      ((∀ a ∈ [θ T * u, el T α g, el T α' g'], a ∈ Q) ↔ ∀ a ∈ [coef T W T.zeta, el T 1 g, el T 1 g'], a ∈ Q) := fun h => by
    simp only [List.forall_mem_cons, Ideal.mul_unit_mem_iff_mem _ u.isUnit, X.mem h, el_mem_iff h.le hα, el_mem_iff h.le hα', el_mem_iff (α := (1 : W)) h.le (by simp)]
  refine ⟨List.forall_mem_cons.2 ⟨(fib_le.1 h.le).1, (this h).2 k.gen.mem⟩, fun Q a b c d => ?_⟩
  rw [List.forall_mem_cons] at d
  have l := fib_le.2 ⟨d.1, c⟩
  exact k.gen.min Q a b l ((this ⟨h.adm, b, l, fun e => h.unit (a e)⟩).1 d.2)

theorem memAt_knot (h : At 𝓝 υ P) (t : AuxiliaryElementConditions ψ g 𝓝) (t' : AuxiliaryElementConditions ψ g' 𝓝) (k : Knot P g g') (nc : ∀ w ∈ T, ¬ T.Collides (P.comap (coef T W)) w)
    (h' : coef T W T.zeta' ∉ P) : ∃ Y Y', Gen (tors W T.LevelClassGroup) [(p : Iwasawa W T.LevelClassGroup), θ T, Y, Y'] P ∧
      ∀ J, tors W T.LevelClassGroup ≤ J → θ T ∈ J → Y ∈ J → Y' ∈ J → MemAt P J (m ^ 2 * Θ T) := by
  have z := (X.mem h).2 (k.gen.mem _ List.mem_cons_self)
  have hs := isSimple_of_dzeta ⟨h.prime.comap (coef T W), p_mem h.le, nc, (X.mem h).1 z⟩ T.σ_mem (mt (dzeta_σ_mem (p_mem h.le)).1 h')
  obtain ⟨w, -, τ, φ, e, A⟩ := X.exists_hasNonzeroKuriharaNumber h hs t (k.gen.mem _ (by simp)) T
  obtain ⟨w', n, τ', φ', e', A'⟩ := X.exists_hasNonzeroKuriharaNumber h hs t' (k.gen.mem _ (by simp)) (T.add w)
  replace k : Knot P φ φ' := ⟨fun a b => (k.free a b).imp fun ξ c => ⟨c.1, by rw [hom_congr c.1 e, hom_congr c.1 e']; exact c.2⟩,
    by rw [el, el, e, e']; exact k.gen, k.le, k.ch⟩
  obtain ⟨V, le, eV, eV', n', hV, ch, ker⟩ := X.both h.adm k.ch A A' n
  obtain ⟨α', β, hα', a1, ⟨y, y', c', a2⟩, D, hD, s⟩ := X.half h z A A' n k.free le eV
  obtain ⟨α, β', hα, b1, -, D', -, s'⟩ := X.half h z A' A n' k.free.symm le eV'
  obtain rfl := k.free.root_eq hα hα' (fun e => h' ((X.der h z (isDerivation_of_bool true)).1 ((fib_le.1 h.le).2 (IsDer.mem_tors _ e)))) (b1.trans a1.symm).dvd
  obtain ⟨c, a1⟩ := a1
  obtain ⟨θ₀, e0⟩ := low_surjective (W := W) le (θ T * c)
  obtain ⟨Θ₀, e1⟩ := low_surjective (W := W) le ((m + el T α' φ' * y') * (m + el T β φ * y) * Θ T * c')
  have x0 : low le (el V (1 : W) τ) = 0 := (low_iwasawaElement le).trans (el_one_eq_zero_of_isNew A.new)
  have x1 : low le (el V (1 : W) τ') = 0 := (low_iwasawaElement le).trans (el_one_eq_zero_of_isNew A'.new)
  obtain ⟨r, hr, mem⟩ := (s β).conic (s' α') (ϖ := p) (θ₀ := θ₀) (Θ₀ := Θ₀)
    (ker _ _ (by simp only [xy1, RingHom.map_mul, low_iwasawaElement, e0, ← a1]; ring)) (ker _ _ (by simp only [xy1, RingHom.map_mul, low_iwasawaElement, e1, ← a2]; ring))
    (fun i => (isDerivation_of_bool i).D) (isDer_de_xy_mul A.new) (isDer_de_xy_mul A'.new)
    (fun i => by rwa [Ideal.mem_comap, (isDerivation_of_bool i).low_D, e0, X.der_unit h z, coef_zetaMul_de_mem_iff h.le]) ch
    (Gen.comap (I := tors W T.LevelClassGroup) (low_surjective le) (by simp only [xy1, low_iwasawaElement, e0, map_natCast]; exact X.gen h k hα hα' c)
      (fun Q pr e => tors_le pr (by rwa [map_natCast] at e)) x0 x1 ker _) (by
      rintro Q l pr tQ pQ zQ ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨j, hj⟩
      have q : At 𝓝 υ Q := ⟨hV, pr, fib_le.2 ⟨pQ, tQ⟩, fun e => (X.up h le hV).unit (l e)⟩
      obtain ⟨η, hη, e⟩ := hD j
      rw [e, X.der q zQ] at hj
      refine memAt_link X.frame X.small X.big X.links hV q.unit (isSimple_of_dzeta ⟨pr.comap _, p_mem q.le, fun v hv col => ?_, (X.mem q).1 zQ⟩
        (bar_hom hη) (mt (dzeta_bar_mem (p_mem q.le) hη).1 hj)) ((coef_zetaMul_de_mem_iff q.le i).1 ((X.der q zQ _).1 hi))
      rw [eV] at hv
      obtain (hv | hv) | hv := hv
      · refine nc v hv fun x hx => (el_mem_iff (α := (1 : W)) h.le (by simp)).1 ?_
        rw [← low_iwasawaElement le]
        exact l ((el_mem_iff q.le (by simp)).2 (col x hx))
      exacts [ha (xy_mem A.new q.le hα hv col a), hb (xy_mem A'.new q.le hα' hv col b)])
  have := h.prime
  refine ⟨el T β φ, el T α' φ', by simpa only [Units.val_one, mul_one] using X.gen h k hα hα' 1, fun J j0 j1 j2 j3 =>
    ⟨low le r * c', this.mul_notMem hr (P.notMem_of_isUnit c'.isUnit), ?_⟩⟩
  have : r * Θ₀ ∈ J.comap (low le) := by
    refine (sup_le ((tors_le_comap le).trans (Ideal.comap_mono j0)) ?_ : _ ≤ J.comap (low le)) mem
    simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, xy0, xy1, x0, x1, e0]
    rw [low_iwasawaElement, low_iwasawaElement]
    exact ⟨J.mul_mem_right _ j1, J.zero_mem, j2, J.zero_mem, j3⟩
  rw [Ideal.mem_comap, RingHom.map_mul, e1] at this
  exact mem_of_mem_geom j2 j3 this

theorem dvdAt (hT : Adm S 𝓝 T) (hP : IsGood T ψ (υ T) P) : DvdAt T P (θ T) (Θ T) := by
  by_contra nd
  obtain ⟨⟨pr, le⟩, min⟩ := hP.minimal
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at le
  have h : At 𝓝 υ P := ⟨hT, pr, le.1, hP.notMem⟩
  have z := (X.mem h).2 le.2
  obtain ⟨pP, tP⟩ := fib_le.1 le.1
  obtain ⟨s, hs, away⟩ := minimal_of_not_dvd (ϖ := (p : Iwasawa W T.LevelClassGroup)) (θ := θ T) pr tP ⟨by simp [pP, z], fun Q a b c d => by
      have l := fib_le.2 ⟨d _ List.mem_cons_self, c⟩
      exact min ⟨b, sup_le l (Q.span_singleton_le_iff_mem.2 ((X.mem ⟨hT, b, l, fun e => h.unit (a e)⟩).1 (d _ (by simp))))⟩ a⟩
    (fun a ha b hb e => by
      have := tP ((isDerivation_of_bool true).mem_tors e)
      rw [map_sub, P.sub_mem_iff_left (((isDerivation_of_bool true).mul_mem le.1 ha).2 (.inr hb)), X.der h z] at this
      exact hP.zeta' this) nd
  have : ∀ v : T.primes, ∃ x : F.G, ↑x ∈ v.1.place.D ∧ el T (1 : W) x ∉ P := fun v => by
    by_contra! n
    exact hP.zero.free _ (T.mem_primes.1 v.2) fun x hx => (el_mem_iff le.1 (by simp)).1 (n x hx)
  choose x x1 x2 using this
  have k : ∀ (Q : Ideal (Iwasawa W T.LevelClassGroup)), Q.IsPrime → (s * υ T * coef T W T.zeta' * ∏ v, el T 1 (x v) ∉ Q ↔
      s ∉ Q ∧ υ T ∉ Q ∧ coef T W T.zeta' ∉ Q ∧ ∀ v, el T 1 (x v) ∉ Q) := fun Q pr => by
    simp only [pr.mul_mem_iff_mem_or_mem, Ideal.IsPrime.prod_mem_iff, not_or, not_exists, Finset.mem_univ, true_and, and_assoc]
  obtain ⟨g, g', Q, nf, t, t', kn⟩ := exists_knot X.frame hT hP ((k P pr).2 ⟨hs, h.unit, hP.zeta', x2⟩)
  obtain ⟨n1, n2, n3, n4⟩ := (k Q kn.ch.prime).1 nf
  obtain ⟨Y, Y', gen, mem⟩ := X.memAt_knot ⟨hT, kn.ch.prime, kn.le, n2⟩ t t' kn (fun w hw c => n4 ⟨_, T.prime_mem_primes.2 hw⟩
    ((el_mem_iff kn.le (by simp)).2 (collides_of_smul (w := (F.prime w).place) (inv_mem (F.mover_mem w)) (by rwa [← F.mover_smul, inv_smul_smul]) _
      (x1 ⟨_, T.prime_mem_primes.2 hw⟩)))) n3
  refine absurd (kn.ch.le_length (l := [θ T, Y, Y']) ⟨(List.forall_mem_cons.1 gen.mem).2, fun J a b c d =>
    gen.min J a b c (List.forall_mem_cons.2 ⟨?_, d⟩)⟩) (by simp)
  simp only [List.forall_mem_cons] at d
  obtain ⟨r, hr, e⟩ := mem J c d.1 d.2.1 d.2.2.1
  obtain e | e := b.mem_or_mem ((b.mem_or_mem e).resolve_left fun e => hr (a e))
  · exact natCast_mem_of_le kn.ch.prime.ne_top a (fib_le.1 kn.le).1 X.big.pos.ne' (b.mem_of_pow_mem 2 e)
  · exact away J b c d.1 e (fun e => n1 (a e)) pP
end Sys
end ArtinAllFields.BaseChange₃.ConicCount
