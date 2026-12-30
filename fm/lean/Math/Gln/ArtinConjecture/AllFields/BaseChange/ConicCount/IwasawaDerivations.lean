import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.BaseChange₃.ConicCount
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T U V : F.Lev} {W : Type} [CommRing W] [IsCoef p W]
  {P : Ideal (Iwasawa W T.LevelClassGroup)} {f : F.G → ℤ_[p]} {x y : Iwasawa W T.LevelClassGroup} {α : W} {g : F.G}

omit hp in
theorem regular_quot (A Γ : Type) [CommRing A] [IsRegularLocalRing A] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p A] :
    IsRegularLocalRing (Iwasawa A Γ ⧸ tors A Γ) := by
  let π : Γ →ₜ* Γ ⧸ CommGroup.torsion Γ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have e : RingHom.ker (push A π).toRingHom = tors A Γ := (ker_push π).trans (congrArg _ (Set.ext QuotientGroup.eq_one_iff))
  rw [← e]
  exact .of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := (push A π).toRingHom) (push_surjective QuotientGroup.mk_surjective)).symm

instance regular_tors : IsRegularLocalRing (Iwasawa W T.LevelClassGroup ⧸ tors W T.LevelClassGroup) := by
  have : (maximalIdeal W).IsPrincipal := ⟨⟨_, IsCoef.maximalIdeal_eq⟩⟩
  have : IsPrincipalIdealRing W := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain W).out 5 1).1 this
  exact regular_quot W T.LevelClassGroup

theorem regular_ker {R R' : Type} [CommRing R] [CommRing R'] {π : R →+* R'} (su : Function.Surjective π) (I : Ideal R') [IsRegularLocalRing (R' ⧸ I)] {J : Ideal R}
    (e : I.comap π = J) : IsRegularLocalRing (R ⧸ J) := by
  subst e
  exact .of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap I π le_rfl) ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective su⟩).symm

theorem onto (T : F.Lev) : Function.Surjective T.toCl := fun c => ⟨_, T.toCl_out c⟩

instance regular_fib : IsRegularLocalRing (Iwasawa W T.LevelClassGroup ⧸ fib T W) := by
  have : PComplete p (ResidueField W) := .of_isNilpotent ⟨1, by
    rw [pow_one, ← map_natCast (residue W), residue_eq_zero_iff]; exact PComplete.mem_maximalIdeal p W⟩
  have := regular_quot (ResidueField W) T.LevelClassGroup
  have su := mapCoeff_surjective (G := T.LevelClassGroup) (residue_surjective (R := W))
  have e : tors (ResidueField W) T.LevelClassGroup = (tors W T.LevelClassGroup).map (mapCoeff T.LevelClassGroup (residue W)) := by
    simp only [tors, augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one, mapCoeff_of]
  refine regular_ker su (tors (ResidueField W) T.LevelClassGroup) ?_
  rw [e, Ideal.comap_map_of_surjective' _ su, ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, sup_comm, fib]

theorem prime_tors : (tors W T.LevelClassGroup).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)
theorem prime_fib : (fib T W).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)

theorem fib_eq : fib T W = Ideal.span {(p : Iwasawa W T.LevelClassGroup)} ⊔ tors W T.LevelClassGroup := by
  rw [fib, IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]
theorem fib_le : fib T W ≤ P ↔ (p : Iwasawa W T.LevelClassGroup) ∈ P ∧ tors W T.LevelClassGroup ≤ P := by rw [fib_eq, sup_le_iff, Ideal.span_singleton_le_iff_mem]
theorem p_mem (h : fib T W ≤ P) : (p : T.Λ) ∈ P.comap (coef T W) := by rw [Ideal.mem_comap, map_natCast]; exact (fib_le.1 h).1

theorem tors_lt_fib : tors W T.LevelClassGroup < fib T W := SetLike.lt_iff_le_and_exists.2 ⟨le_sup_right, (p : Iwasawa W T.LevelClassGroup), (fib_le.1 le_rfl).1, fun h => by
  have : tors W T.LevelClassGroup ≤ RingHom.ker (aug W T.LevelClassGroup) := augIdeal_le.2 (by simp)
  simpa [hp.out.ne_zero] using this h⟩

def low (h : T ≤ V) : Iwasawa W V.LevelClassGroup →+* Iwasawa W T.LevelClassGroup := (push W (Lev.lower h)).toRingHom
variable (T) in
def el (α : W) (g : F.G) : Iwasawa W T.LevelClassGroup := 1 - algebraMap W _ α * of W (T.toCl g)

theorem low_of (h : T ≤ V) (a) : low h (of W a) = of W (Lev.lower h a) := push_of _ _
theorem low_iwasawaElement (h : T ≤ V) : low h (el V α g) = el T α g := by
  rw [el, map_sub, map_mul, low_of, Lev.Sd.lower_toCl, map_one]
  exact congrArg (1 - · * _) ((push W (Lev.lower h)).commutes α)
theorem low_low (h : T ≤ U) (h' : U ≤ V) (x : Iwasawa W V.LevelClassGroup) : low h (low h' x) = low (h.trans h') x :=
  (push_push _ _ _).trans (congrArg (push W · x) (ContinuousMonoidHom.ext ((onto V).forall.2 fun _ => by simp only [ContinuousMonoidHom.comp_toFun, Lev.Sd.lower_toCl])))
theorem low_surjective (h : T ≤ V) : Function.Surjective (low (W := W) h) := push_surjective ((onto T).forall.2 fun g => ⟨V.toCl g, Lev.Sd.lower_toCl h g⟩)
theorem low_coef (h : T ≤ V) (x) : low h (coef V W x) = coef T W (down h x) := push_mapCoeff _ _ _
theorem tors_le_comap (h : T ≤ V) : tors W V.LevelClassGroup ≤ (tors W T.LevelClassGroup).comap (low h) := augIdeal_le.2 fun a ha => by
  rw [Ideal.mem_comap, map_sub, map_one, low_of]
  exact of_sub_one_mem_augIdeal ((Lev.lower h).toMonoidHom.isOfFinOrder ha)
theorem fib_le_comap (h : T ≤ V) (k : fib T W ≤ P) : fib V W ≤ P.comap (low h) :=
  fib_le.2 ⟨by rw [Ideal.mem_comap, map_natCast]; exact (fib_le.1 k).1, (tors_le_comap h).trans (Ideal.comap_mono (fib_le.1 k).2)⟩

theorem el_mem_iff (h : fib T W ≤ P) (hα : α - 1 ∈ maximalIdeal W) : el T α g ∈ P ↔ of ℤ_[p] (T.toCl g) - 1 ∈ P.comap (coef T W) := by
  rw [← P.add_mem_iff_left (P.mul_mem_right (of W (T.toCl g)) (h (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hα)))), ← P.neg_mem_iff, Ideal.mem_comap]
  simp only [el, map_sub, map_one, mapCoeff_of]
  exact iff_of_eq (congrArg (· ∈ P) (by ring))

theorem exists_desc (h : f ∈ T.homs ℤ_[p]) : ∃ π : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], ∀ g, π (T.toCl g) = .ofAdd (f g) := by
  obtain ⟨c, rfl⟩ := Lev.isFn_of_mem h
  exact ⟨⟨.mk' (fun a => .ofAdd (c a)) ((onto T).forall₂.2 h.1), c.continuous⟩, fun _ => rfl⟩

variable (T) in
structure IsDer (f : F.G → ℤ_[p]) : Prop where
  fn : T.IsFn f
  mul : ∃ c : ℤ_[p], ∀ a b, f (a * b) = f a + f b + p * c * f a * f b
  zero : ∀ g, IsOfFinOrder (T.toCl g) → f g = 0

theorem isDer_hom (h : f ∈ T.homs ℤ_[p]) : IsDer T f := ⟨Lev.isFn_of_mem h, ⟨0, fun a b => by rw [h.1]; ring⟩, fun g hg =>
  let ⟨π, e⟩ := exists_desc h; (e g).symm.trans (π.toMonoidHom.isOfFinOrder hg).eq_one'⟩

variable (F) in
def de : Bool → F.G → ℤ_[p]
  | true => F.dε
  | false => fun g => -F.dε g⁻¹

theorem isDerivation_of_bool (i : Bool) : IsDer T (de F i) := by
  obtain ⟨c, hc⟩ := Nat.cast_dvd_cast (α := ℤ_[p]) (show p ∣ F.q from F.q_spec.elim fun _ h => h.2 ▸ dvd_pow_self p h.1.ne')
  have z : ∀ g, IsOfFinOrder (T.toCl g) → F.dε g = 0 := fun g hg => by
    obtain ⟨c, c1, -, -, c3, -⟩ := F.exists_cyc
    refine mul_left_cancel₀ F.cast_q_ne_zero ?_
    rw [← sub_eq_of_eq_add' (F.ε_eq g), (c3 g).1 ((isDer_hom (c1 T)).zero g hg)]; simp
  cases i
  · obtain ⟨k, e⟩ := T.isFn_dε
    exact ⟨⟨⟨fun a => -k a⁻¹, (k.continuous.comp continuous_inv).neg⟩, by simp only [de, e]; rfl⟩,
      ⟨-c, fun a b => by simp only [de, mul_inv_rev, F.dε_mul, F.ε_eq, hc]; ring⟩, fun g hg => neg_eq_zero.2 (z _ hg.inv)⟩
  · exact ⟨T.isFn_dε, ⟨c, fun a b => by simp only [de, F.dε_mul, F.ε_eq, hc]; ring⟩, z⟩

namespace IsDer
variable (h : IsDer T f)

def D : Iwasawa W T.LevelClassGroup →+ Iwasawa W T.LevelClassGroup :=
  .mk' (fun x => T.int ((Pt.univ W T.LevelClassGroup).taylor x) f) fun x y => by rw [map_add]; exact moment_add_left _ _ h.fn.continuous

theorem D_apply (x) : h.D x = T.int ((Pt.univ W T.LevelClassGroup).taylor x) f := rfl

theorem leibniz {c : ℤ_[p]} (e : ∀ a b, f (a * b) = f a + f b + p * c * f a * f b) (x y : Iwasawa W T.LevelClassGroup) :
    h.D (x * y) = h.D x * y + x * h.D y + p * padicIntHom p _ c * h.D x * h.D y := by
  simp only [D_apply]
  rw [map_mul, h.fn.int_mul _ _ ![f, 1, (p * c) • f] ![1, f, f] (by simp [Fin.forall_fin_succ, h.fn, h.fn.smul, Lev.isFn_one])
    fun a b => by simp [Fin.sum_univ_three, e]]
  simp only [Fin.sum_univ_three, Matrix.cons_val, Lev.int_one, Pt.aug_taylor, h.fn.int_smul, map_mul, map_natCast]
  rfl

theorem derivation_iwasawaElement : h.D (el T α g) = algebraMap W _ (padicIntHom p W (f g)) * (el T α g - 1) := by
  have k : ∀ (α : W) g, h.D (algebraMap W _ α * of W (T.toCl g)) = algebraMap W _ (α * padicIntHom p W (f g)) * of W (T.toCl g) := fun α g => by
    refine (moment_taylor_dirac h.fn.continuous _ _).trans ?_
    obtain ⟨c, e⟩ := h.fn
    rw [e, Lev.comp_out]; rfl
  have k1 := k 1 1
  simp only [h.zero 1 (by rw [map_one]; exact .one), map_one, map_zero, mul_one, mul_zero, zero_mul] at k1
  rw [el, map_sub, k, k1, map_mul]; ring

theorem D_el_of_eq_zero (e : f g = 0) : h.D (el T α g) = 0 := by rw [derivation_iwasawaElement, e, map_zero, map_zero, zero_mul]
theorem D_el_of_eq_one (e : f g = 1) : h.D (el T α g) = el T α g - 1 := by rw [derivation_iwasawaElement, e, map_one, map_one, one_mul]

theorem D_el_mul_of_eq_zero (e : f g = 0) (x) : h.D (el T α g * x) = el T α g * h.D x := by
  obtain ⟨c, hc⟩ := h.mul
  rw [h.leibniz hc, h.D_el_of_eq_zero e]; ring

theorem mem_tors (hx : x ∈ tors W T.LevelClassGroup) : h.D x ∈ tors W T.LevelClassGroup := by
  obtain ⟨c, hc⟩ := h.mul
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := (onto T) a
    have := h.D_el_of_eq_zero (α := (1 : W)) (h.zero g ha)
    rw [el, map_one, one_mul, ← neg_sub, map_neg, neg_eq_zero] at this
    exact this ▸ zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul a x hx ih =>
    rw [smul_eq_mul, h.leibniz hc]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ ih)) (Ideal.mul_mem_left _ _ ih)

theorem mem_fib (hx : x ∈ fib T W) : h.D x ∈ fib T W := by
  rw [fib_eq, Ideal.mem_span_singleton_sup] at hx ⊢
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨h.D a, _, h.mem_tors hb, by rw [map_add, ← nsmul_eq_mul', ← nsmul_eq_mul', map_nsmul]⟩

theorem mul_mem [pr : P.IsPrime] (hP : fib T W ≤ P) (hx : x ∈ P) : h.D (x * y) ∈ P ↔ h.D x ∈ P ∨ y ∈ P := by
  obtain ⟨c, hc⟩ := h.mul
  rw [h.leibniz hc, mul_assoc, mul_assoc, P.add_mem_iff_left (P.mul_mem_right _ (fib_le.1 hP).1), P.add_mem_iff_left (P.mul_mem_right _ hx),
    pr.mul_mem_iff_mem_or_mem]

theorem low_D (le : T ≤ V) (h' : IsDer V f) (x : Iwasawa W V.LevelClassGroup) : low le (h'.D x) = h.D (low le x) := by
  rw [D_apply, D_apply, Lev.map_int _ h'.fn, ← Pt.taylor_apply, ← Lev.int_lower h.fn le]
  exact congrArg (T.int · f) (RingHom.congr_fun ((Pt.univ W T.LevelClassGroup).taylor_pull (Lev.lower le)) x).symm

theorem D_zeta : h.D (coef T W T.zeta) = coef T W (T.zetaMul f) := by
  rw [D_apply, Lev.apply_zetaMul h.fn, Pt.taylor_mapCoeff]; rfl
end IsDer

theorem coef_zetaMul_de_mem_iff (hP : fib T W ≤ P) (i) : coef T W (T.zetaMul (de F i)) ∈ P ↔ coef T W T.zeta' ∈ P := by
  have : T.zetaMul (de F i) - T.zeta' ∈ P.comap (coef T W) := Ideal.mem_of_dvd _ ((isDerivation_of_bool i).fn.p_dvd_int_sub _ T.isFn_dε fun g => by
    cases i
    · exact (map_neg _ _).trans (neg_eq_iff_eq_neg.2 ((MonoidHom.mk' (fun g => Multiplicative.ofAdd (F.σ g)) T.σ_mem.1).map_inv g))
    · rfl) (p_mem hP)
  rw [Ideal.mem_comap, map_sub, ← Ideal.Quotient.eq] at this
  simp only [← Ideal.Quotient.eq_zero_iff_mem (I := P), this]

variable {𝓝 : Set (Ideal S.Λ)} {υ θ : ∀ T : F.Lev, Iwasawa W T.LevelClassGroup}

theorem theta_mem [pr : P.IsPrime] (hθ : IsSystem S 𝓝 υ 1 θ) (hT : Adm S 𝓝 T) (hP : fib T W ≤ P) (hυ : υ T ∉ P) :
    (θ T ∈ P ↔ coef T W T.zeta ∈ P) ∧ (θ T ∈ P → ∀ {f} (h : IsDer T f), h.D (θ T) ∈ P ↔ coef T W (T.zetaMul f) ∈ P) := by
  obtain ⟨u, e⟩ := hθ.reduce T hT
  rw [pow_one, mul_left_comm] at e
  have n : u * υ T ∉ P := by rwa [P.unit_mul_mem_iff_mem u.isUnit]
  have k : ∀ {x y}, x - y ∈ fib T W → (x ∈ P ↔ y ∈ P) := fun h => by simp only [← Ideal.Quotient.eq_zero_iff_mem (I := P), Ideal.Quotient.eq.2 (hP h)]
  have i := (k e).trans (pr.mul_mem_iff_mem_or_mem.trans (or_iff_left n))
  refine ⟨i, fun m f h => ?_⟩
  have := h.mem_fib e
  rw [map_sub] at this
  rw [k this, h.mul_mem hP (i.1 m), h.D_zeta, or_iff_left n]

theorem exists_retr (h : f ∈ T.homs ℤ_[p]) (hg : f g = 1) : ∃ e : Iwasawa W T.LevelClassGroup →+* Iwasawa W T.LevelClassGroup, e (el T 1 g) = 0 ∧
    (∀ α a, f a = 0 → e (el T α a) = el T α a) ∧ ∀ x, el T 1 g ∣ x - e x := by
  obtain ⟨π, hπ⟩ := exists_desc h
  obtain ⟨z, hz⟩ := IsFiniteZpModule.exists_zpow (T.toCl g)
  obtain ⟨r, hr⟩ : ∃ r : T.LevelClassGroup →ₜ* T.LevelClassGroup, ∀ a, r a = a / z (π a) := ⟨.id _ / z.comp π, fun _ => rfl⟩
  refine ⟨push W r, by simp [el, hr, hπ, hg, hz], fun α a ha => by simp [el, hr, hπ, ha], fun x => ?_⟩
  rw [el, map_one, one_mul, ← neg_sub, neg_dvd, ← Ideal.mem_span_singleton]
  have m := Ideal.mem_span_singleton_self (of W (T.toCl g) - 1)
  generalize Ideal.span {of W (T.toCl g) - 1} = J at m ⊢
  have k : ∀ t : ℤ_[p], z (.ofAdd t) ∈ (Lev.Sd.ch J).ker := fun t =>
    PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => z (.ofAdd t) ∈ (Lev.Sd.ch J).ker) t ((Lev.Sd.isClosed_ker J).preimage z.continuous)
      fun n => by rw [← nsmul_one, ofAdd_nsmul, map_pow, hz]; exact Subgroup.pow_mem _ (Lev.Sd.character_eq_one_iff_sub_one_mem.2 m) n
  have := RingHom.congr_fun (Pt.pull_congr (Ideal.Quotient.mk J) (φ := r) (ψ := .id _) fun a => by
    rw [hr, map_div]; exact div_eq_self.2 (k _)) x
  rw [Pt.pull_apply, Pt.pull_apply, push_id] at this
  exact Ideal.Quotient.eq.1 this.symm

variable (T) in
def Free (g g' : F.G) : Prop := ∀ a b, ∃ ξ ∈ T.homs ℤ_[p], ξ g = a ∧ ξ g' = b

theorem Free.symm {g'} (h : Free T g g') : Free T g' g := fun a b => (h b a).imp fun _ k => ⟨k.1, k.2.symm⟩

theorem Free.root_eq {g'} (h : Free T g g') {α' β : W} (hα : α - 1 ∈ maximalIdeal W) (hα' : α' - 1 ∈ maximalIdeal W) (hx : x ∉ tors W T.LevelClassGroup)
    (d : el T α g * y * x ∣ el T α' g' * el T β g * x) : β = α := by
  have pm := PComplete.mem_maximalIdeal p W
  have ch : ∀ {g g'}, Free T g g' → ∀ {α c : W}, α - 1 ∈ maximalIdeal W → c - 1 ∈ maximalIdeal W → ∃ χ : T.LevelClassGroup →* W,
      (∀ a, residue W (χ a) = 1) ∧ (∀ a, IsOfFinOrder a → χ a = 1) ∧ α * χ (T.toCl g) = c ∧ χ (T.toCl g') = 1 := by
    intro g g' h α c hα hc
    have hα : residue W α = 1 := Ideal.Quotient.eq.2 hα
    obtain ⟨b, rfl⟩ := ((residue_ne_zero_iff_isUnit α).1 (hα.trans_ne one_ne_zero)).dvd (a := c)
    obtain ⟨χ, h1, h2⟩ := exists_char_padicInt (maximalIdeal W) pm (b := b) (by
      simpa only [← residue_eq_zero_iff, map_sub, map_mul, hα, one_mul] using hc)
    obtain ⟨ξ, hξ, a1, a0⟩ := h 1 0
    obtain ⟨π, hπ⟩ := exists_desc hξ
    refine ⟨(Units.coeHom W).comp (χ.comp π), fun a => Ideal.Quotient.eq.2 (h1 _), fun a ha => ?_, by simp [hπ, a1, h2], by simp [hπ, a0]⟩
    simp [show π a = 1 from (π.toMonoidHom.isOfFinOrder ha).eq_one']
  obtain ⟨χ, a1, a2, a3, a4⟩ := ch h (c := 1) hα (by simp)
  obtain ⟨χ', b1, b2, b3, b4⟩ := ch h.symm (c := p + 1) hα' (by rwa [add_sub_cancel_right])
  obtain ⟨v, v1, v2⟩ := exists_ringHom (.id W) (maximalIdeal W) pm (χ * χ') fun a => (residue_eq_zero_iff _).1 (by simp [a1, b1])
  have le : tors W T.LevelClassGroup ≤ RingHom.ker v := augIdeal_le.2 fun a ha => by simp [v2, a2 a ha, b2 a ha]
  obtain ⟨c, e⟩ := d
  have := le ((prime_tors.mem_or_mem_of_mul_eq_zero (x := el T α' g' * el T β g - el T α g * y * c) (y := x) (by linear_combination e)).resolve_right hx)
  simp only [RingHom.mem_ker, el, map_sub, map_mul, map_one, v1, v2, RingHom.id_apply, MonoidHom.mul_apply, a4, b4, one_mul, mul_one, a3, b3] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) (by linear_combination α * this - p * β * a3)
end ArtinAllFields.BaseChange₃.ConicCount
