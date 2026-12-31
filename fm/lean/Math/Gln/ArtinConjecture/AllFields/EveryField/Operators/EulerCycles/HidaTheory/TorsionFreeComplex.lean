import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Ch
variable {O R M N D C E : Type} [CommRing O] [CommRing R] [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] [AddCommGroup D] [Module O D]
  [AddCommGroup C] [Module O C] [DifferentialGrading C] [AddCommGroup E] [Module R E] [DifferentialGrading E] {n : ℤ}

theorem extend [IsPrincipalIdealRing O] (div : ∀ a ≠ (0 : O), ∀ x : D, ∃ y : D, a • y = x) (f : M →ₗ[O] N) (g : M →ₗ[O] D) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ k : N →ₗ[O] D, ∀ x, k (f x) = g x := by
  have B : Module.Baer O D := fun I u => by
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    obtain ⟨y, e⟩ : ∃ y : D, a • y = u ⟨a, Submodule.mem_span_singleton_self a⟩ := by
      rcases eq_or_ne a 0 with rfl | z
      exacts [⟨0, (smul_zero _).trans u.map_zero.symm⟩, div a z _]
    refine ⟨.toSpanSingleton O D y, fun x m => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    rw [map_smul, LinearMap.toSpanSingleton_apply, e, ← map_smul]; rfl
  obtain ⟨k, e⟩ := B.extension_property (f.ker.liftQ f le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) (f.ker.liftQ g h)
  exact ⟨k, fun x => LinearMap.congr_fun e (f.ker.mkQ x)⟩

theorem div_field {L : Type} [Field L] [Algebra O L] (inj : Injective (algebraMap O L)) (a) (z : a ≠ (0 : O)) (x : L) : ∃ y : L, a • y = x :=
  ⟨_, (Algebra.smul_def ..).trans (mul_inv_cancel_left₀ ((map_ne_zero_iff _ inj).2 z) x)⟩

theorem fg_comap [IsNoetherianRing O] {L Y : Type} [Field L] {e : O →+* L} (inj : Injective e) {𝔄 : Submodule L (Y → L)} (fg : 𝔄.FG) {S : Submodule O (Y → O)}
    (h : ∀ f ∈ S, e ∘ f ∈ 𝔄) : S.FG := by
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨_, ⟨s, rfl⟩, k⟩ := IsArtinian.set_has_minimal (.range fun s : Finset Y => (vanish L L (s : Set Y)).comap 𝔄.subtype) (Set.range_nonempty _)
  refine Module.Finite.iff_fg.1 (.of_injective (LinearMap.funLeft O O (Subtype.val : s → Y) ∘ₗ S.subtype) ((injective_iff_map_eq_zero _).2 fun f z => ?_))
  ext y
  have l := eq_of_le_of_not_lt (by exact fun _ m a b => m a (Finset.mem_insert_of_mem b)) (k _ ⟨insert y s, rfl⟩)
  exact (map_eq_zero_iff e inj).1 (l.ge (x := ⟨_, h f f.2⟩) (fun a b => (map_eq_zero_iff e inj).2 (congrFun z ⟨a, b⟩)) y (Finset.mem_insert_self ..))

theorem exists_gens [IsNoetherian O N] (f : M →ₗ[O] N) : ∃ (k : ℕ) (g : Fin k → M), ∀ x, ∃ c : Fin k → O, f (x - ∑ j, c j • g j) = 0 := by
  obtain ⟨k, s, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian f.range)
  choose g hg using fun j => LinearMap.mem_range.1 (e.le (Submodule.subset_span ⟨j, rfl⟩))
  exact ⟨k, g, fun x => ((Submodule.mem_span_range_iff_exists_fun O).1 (e.ge ⟨x, rfl⟩)).imp fun c h => by simp [hg, h]⟩

variable (O C n) in
def HasFiniteHomology : Prop := ∃ L : Submodule O C, L.FG ∧ ∀ z ∈ DifferentialGrading.X n, d z = 0 → ∃ y, z - d y ∈ L

def dL (h : IsDifferentialGraded O C) : C →ₗ[O] C := { DifferentialGrading.d (M := C) with map_smul' := h.d_smul }
def cyc (h : IsDifferentialGraded O C) (n : ℤ) : Submodule O C := h.piece n ⊓ (dL h).ker

theorem HasFiniteHomology.exists_hom [IsNoetherianRing O] (f : HasFiniteHomology O C n) (h : IsDifferentialGraded O C) : ∃ (H : Type) (_ : AddCommGroup H) (_ : Module O H) (_ : Module.Finite O H)
    (c : cyc h n →ₗ[O] H), Surjective c ∧ ∀ z, c z = 0 ↔ ∃ y, d y = z.1 := by
  obtain ⟨L, fg, k⟩ := f
  refine ⟨_, inferInstance, inferInstance, Module.Finite.iff_fg.2 ((fg.map (dL h).range.mkQ).of_le ?_), _, (dL h).range.mkQ.submoduleMap_surjective (cyc h n),
    fun z => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)⟩
  rintro _ ⟨z, m, rfl⟩
  obtain ⟨y, e⟩ := k z m.1 m.2
  exact ⟨_, e, ((Submodule.Quotient.eq (dL h).range).2 ⟨y, (sub_sub_cancel ..).symm⟩).symm⟩

structure IsRed {φ : O →+* R} (r : C →ₛₗ[φ] E) : Prop where
  dg : IsDifferentialGraded R E
  hom : IsHom 0 r
  onto : Surjective r
  ring : Surjective φ
  ker : ∃ c ≠ 0, φ c = 0 ∧ ∀ x, r x = 0 → ∃ y, c • y = x

section
variable {φ : O →+* R} {r : C →ₛₗ[φ] E} (h : IsRed r) (η : C →ₗ[O] O)

include h in
theorem IsRed.exists_bar : ∃ k : E →ₗ[R] R, ∀ x, k (r x) = φ (η x) := by
  have e (x) : φ (η (surjInv h.onto (r x))) = φ (η x) := by
    obtain ⟨c, -, z, k⟩ := h.ker
    obtain ⟨y, e⟩ := k (surjInv h.onto (r x) - x) (by simp [surjInv_eq])
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← e]; simp [z]
  refine ⟨⟨⟨fun y => φ (η (surjInv h.onto y)), h.onto.forall₂.2 fun x y => ?_⟩, h.ring.forall.2 fun a => h.onto.forall.2 fun x => ?_⟩, e⟩
  · simp only [← r.map_add, e]; simp
  · simp only [← r.map_smulₛₗ, e]; simp

def IsRed.bar : E →ₗ[R] R := (h.exists_bar η).choose
theorem IsRed.bar_eq (x) : h.bar η (r x) = φ (η x) := (h.exists_bar η).choose_spec x

theorem IsRed.bar_congr {η : C →ₗ[O] O} (cl : ∀ y, η (d y) = 0) {x x'} (e : ∃ y, d y = x - x') : h.bar η x = h.bar η x' := by
  obtain ⟨y, e⟩ := h.onto.exists.1 e
  rw [← sub_eq_zero, ← map_sub, ← e, h.hom.comm, h.bar_eq, cl, map_zero]
end

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem factor (f : N →ₗ[O] D) (inj : Injective f) (g : M →ₗ[O] D) (h : ∀ x, ∃ y, f y = g x) : ∃ k : M →ₗ[O] N, ∀ x, f (k x) = g x := by
  choose k e using h
  exact ⟨⟨⟨k, fun _ _ => inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, e⟩

variable (O M) in
theorem exists_exp [Module.Finite O M] : ∃ t ≠ (0 : O), ∀ x ∈ Submodule.torsion O M, t • x = 0 := by
  obtain ⟨t, a, b⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (Submodule.torsion_isTorsion (R := O) (M := M))
  exact ⟨t, nonZeroDivisors.ne_zero b, fun x m => congrArg Subtype.val (Submodule.mem_annihilator.1 a ⟨x, m⟩ trivial)⟩

theorem clear_den [Module.Finite O N] (f : M →ₗ[O] N) (g : M →ₗ[O] O) (h : ∀ x, f x = 0 → g x = 0) : ∃ m ≠ 0, ∃ k : N →ₗ[O] O, ∀ x, k (f x) = m * g x := by
  have inj := IsFractionRing.injective O (FractionRing O)
  have := Module.finitePresentation_of_finite O N
  obtain ⟨u, e⟩ := extend (div_field inj) f (Algebra.linearMap _ _ ∘ₗ g) (by simpa)
  obtain ⟨k, s, l⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule (nonZeroDivisors O) (Algebra.linearMap O (FractionRing O)) u
  exact ⟨s, nonZeroDivisors.ne_zero s.2, k, fun x => inj (by simpa [e, Submonoid.smul_def, Algebra.smul_def] using LinearMap.congr_fun l (f x))⟩

variable [IsAdicComplete (maximalIdeal O) O]

theorem extend_int (f : M →ₗ[O] N) (tf : ∀ c ≠ (0 : O), ∀ x : N, c • x = 0 → x = 0) (η : f.ker →ₗ[O] O) : ∃ k : M →ₗ[O] O, ∀ x : f.ker, k x = η x := by
  obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨L, _, _, inj⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra O L), Injective (algebraMap O L) := ⟨_, _, _, IsFractionRing.injective O (FractionRing O)⟩
  have z := (map_ne_zero_iff _ inj).2 ir.ne_zero
  have md (k : ℕ) (a b : O) : a ≡ b [SMOD maximalIdeal O ^ k • (⊤ : Ideal O)] ↔ ϖ ^ k ∣ a - b := by
    simp [SModEq.sub_mem, ir.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨q, su, eq⟩ : ∃ q : L →ₗ[O] L ⧸ (Algebra.linearMap O L).range, Surjective q ∧ ∀ x y, q x = q y ↔ ∃ a, algebraMap O L a = x - y :=
    ⟨_, Submodule.mkQ_surjective _, fun _ _ => Submodule.Quotient.eq _⟩
  have dv (a) (n : a ≠ (0 : O)) := (su.forall (p := fun x => ∃ y, a • y = x)).2 fun x => (div_field inj a n x).elim fun y e => ⟨q y, by simp [← e]⟩
  obtain ⟨u, hu⟩ := extend (div_field inj) f.ker.subtype (Algebra.linearMap _ _ ∘ₗ η) fun x e => by rw [show x = 0 from Subtype.ext e, map_zero]
  obtain ⟨g, hg⟩ := extend dv f (q ∘ₗ u) fun x e => ((eq _ 0).2 ⟨_, ((sub_zero _).trans (hu ⟨x, e⟩)).symm⟩).trans q.map_zero
  choose s hs using fun g => extend dv (ϖ • LinearMap.id (M := N)) g fun x e => by rw [tf ϖ ir.ne_zero x e, map_zero]
  obtain ⟨ξ, hξ⟩ := factor (.pi fun k : ℕ => q ∘ₗ LinearMap.mulLeft O (algebraMap O L ϖ ^ k)⁻¹) ((injective_iff_map_eq_zero _).2 fun x e => by
      choose a e using fun k : ℕ => (eq ((algebraMap O L ϖ ^ k)⁻¹ * x) 0).1 ((congrFun e k).trans q.map_zero.symm)
      have := IsHausdorff.haus' (a 0) fun k => (md k _ _).2 ⟨a k, inj (by simp [e, z])⟩
      simpa [this] using (e 0).symm) (.pi fun k => s^[k] g) fun x => by
    choose l hl using fun k => su (s^[k] g x)
    choose a ha using fun k => (eq (ϖ • l (k + 1)) (l k)).1 (by rw [map_smul, hl, hl, iterate_succ_apply', ← map_smul]; exact hs _ x)
    obtain ⟨b, hb⟩ := IsPrecomplete.prec' (fun k => ∑ i ∈ .range k, ϖ ^ i * a i) fun {i j} le => ((md i _ _).2 (by
      rw [← Finset.sum_Ico_eq_sub _ le]; exact Finset.dvd_sum fun _ m => (pow_dvd_pow _ (Finset.mem_Ico.1 m).1).mul_right _)).symm
    refine ⟨l 0 + algebraMap O L b, funext fun k => .trans ((eq _ _).2 ?_).symm (hl k)⟩
    refine ((md ..).1 (hb k)).imp fun c e => ?_
    have e := congrArg (algebraMap O L) e
    simp only [map_sub, map_sum, map_mul, map_pow, ha, Algebra.smul_def, mul_sub, ← mul_assoc, ← pow_succ] at e
    rw [Finset.sum_range_sub fun i => algebraMap O L ϖ ^ i * l i] at e
    rw [LinearMap.mulLeft_apply]; field_simp; linear_combination -e
  obtain ⟨k, e⟩ := factor (Algebra.linearMap O L) inj (u - ξ ∘ₗ f) fun x => (eq _ _).1 (by simpa [hg] using (congrFun (hξ (f x)) 0).symm)
  exact ⟨k, fun x => inj ((e x).trans (by simpa using hu x))⟩

variable (h : IsDifferentialGraded O C) (tf : ∀ c ≠ (0 : O), ∀ x : C, c • x = 0 → x = 0) (fin : ∀ n, HasFiniteHomology O C n)
include tf fin

theorem exists_dual (n) : ∃ t ≠ (0 : O), ∃ (k : ℕ) (η : Fin k → C →ₗ[O] O) (z : Fin k → cyc h n), (∀ b y, η b (d y) = 0) ∧
    ∀ x ∈ cyc h n, ∃ y, d y = t • (x - ∑ b, η b x • (z b).1) := by
  obtain ⟨H, _, _, _, c, su, ker⟩ := (fin n).exists_hom h
  obtain ⟨t, t0, ht⟩ := exists_exp O H
  obtain ⟨k, B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := H ⧸ Submodule.torsion O H)
  let q := (Submodule.torsion O H).mkQ ∘ₗ c
  choose z hz using fun b => show ∃ z, q z = B b from (Submodule.mkQ_surjective _).comp su _
  let P : (dL h).ker →ₗ[O] cyc h n := (h.part n).restrict fun x (m : d x = 0) => ⟨h.part_mem _ _, (h.d_part ..).trans (by simp [m])⟩
  choose η e using fun b => extend_int (dL h) tf (B.coord b ∘ₗ q ∘ₗ P)
  refine ⟨t, t0, k, η, z, fun b y => (e b ⟨_, h.dd y⟩).trans ?_, fun x m => ?_⟩
  · simp [q, (ker (P ⟨_, h.dd y⟩)).2 ⟨h.part (n + 1) y, by rw [h.d_part, add_sub_cancel_right]; rfl⟩]
  · have e (b) : η b x = B.repr (q ⟨x, m⟩) b := (e b ⟨x, m.2⟩).trans (congrArg (fun x => B.repr (q x) b) (Subtype.ext (h.part_self m.1)))
    simpa using (ker _).1 ((c.map_smul ..).trans (ht _ ((Submodule.Quotient.mk_eq_zero _).1 (show q (⟨x, m⟩ - ∑ b, η b x • z b) = 0 by simp [hz, e]))))

variable {R E : ℕ → Type} [∀ e, CommRing (R e)] [∀ e, AddCommGroup (E e)] [∀ e, Module (R e) (E e)] [∀ e, DifferentialGrading (E e)] {φ : ∀ e, O →+* R e}
  {r : ∀ e, C →ₛₗ[φ e] E e} (red : ∀ e, IsRed (r e))

theorem exists_dual_red (n) : ∃ t ≠ (0 : O), ∃ (k : ℕ) (η : Fin k → C →ₗ[O] O) (z : Fin k → cyc h n), (∀ b y, η b (d y) = 0) ∧
    ∀ e, ∀ x ∈ DifferentialGrading.X n, d x = 0 → ∃ y, d y = φ e t • (x - ∑ b, (red e).bar (η b) x • r e (z b)) := by
  obtain ⟨t, t0, k, η, z, cl, ht⟩ := exists_dual h tf fin n
  obtain ⟨H, _, _, _, c, -, ker⟩ := (fin (n - 1)).exists_hom h
  obtain ⟨s, s0, hs⟩ := exists_exp O H
  refine ⟨_, mul_ne_zero t0 s0, k, η, z, cl, fun e x m' dx => ?_⟩
  obtain ⟨x, m, rfl⟩ : ∃ y ∈ DifferentialGrading.X n, r e y = x := ((red e).onto x).elim fun y k => ⟨_, h.part_mem n y, by
    rw [← (red e).dg.part_self m', ← k]
    refine h.induct (p := fun y => r e (h.part n y) = (red e).dg.part n (r e y)) (fun i x m => ?_) (by simp +contextual) y
    rw [h.part_apply n m, IsDifferentialGraded.part_apply _ n ((red e).hom.deg m), add_zero, apply_ite (r e), map_zero]⟩
  obtain ⟨a, a0, za, ha⟩ := (red e).ker
  obtain ⟨w, mw, hw⟩ : ∃ w ∈ DifferentialGrading.X (n - 1), a • w = d x := (ha (d x) (by rwa [← (red e).hom.comm])).elim fun w k => ⟨_, h.part_mem _ w, by
    rw [← map_smul, k, h.part_self (h.d_mem m)]⟩
  let w' : cyc h (n - 1) := ⟨w, mw, tf a a0 (d w) (by rw [← h.d_smul, hw, h.dd])⟩
  obtain ⟨u, mu, hu⟩ := h.exists_homog (h.smul_mem s mw) ((ker (s • w')).1 ((c.map_smul ..).trans
    (hs _ ⟨⟨a, mem_nonZeroDivisors_of_ne_zero a0⟩, (c.map_smul a w').symm.trans ((ker _).2 ⟨x, hw.symm⟩)⟩)))
  obtain ⟨y, hy⟩ := ht (s • x - a • u) ⟨(DifferentialGrading.X n).sub_mem (h.smul_mem _ m) (h.smul_mem _ (by simpa using mu)), show d _ = 0 by
    rw [map_sub, h.d_smul, h.d_smul, hu, ← hw, smul_comm, sub_self]⟩
  exact ⟨r e y, by simp [(red e).hom.comm, hy, za, (red e).bar_eq, mul_smul, smul_sub, Finset.smul_sum]⟩

variable (𝓛 : AddSubmonoid ((∀ e, Module.End (R e) (E e)) × O)) (smul : ∀ t, ∀ A ∈ 𝓛, (fun e => φ e t • A.1 e, t * A.2) ∈ 𝓛) (hom : ∀ A ∈ 𝓛, ∀ e, IsHom 0 (A.1 e))
  (val : ∀ A ∈ 𝓛, ∀ η : C →ₗ[O] O, (∀ y, η (d y) = 0) → ∀ z : cyc h n, ∃ v, ∀ e, (red e).bar η (A.1 e (r e z)) = φ e v)
  (occ : ∀ A ∈ 𝓛, (∀ e, ∀ z ∈ DifferentialGrading.X n, d z = 0 → ∃ y, d y = A.1 e z) → A.2 = 0)
include smul hom val occ

theorem exists_coeff : ∃ m ≠ (0 : O), ∃ (k : ℕ) (η : Fin k → C →ₗ[O] O) (z : Fin k → cyc h n), (∀ b y, η b (d y) = 0) ∧
    ∀ A ∈ 𝓛, ∀ e, ∑ b, (red e).bar (η b) (A.1 e (r e (z b))) = φ e (m * A.2) := by
  obtain ⟨t, t0, k, η, z, cl, ht⟩ := exists_dual_red h tf fin red n
  let G : Submodule O ((Fin k × Fin k → O) × O) :=
    { carrier := {x | ∃ A ∈ 𝓛, A.2 = x.2 ∧ ∀ i j e, (red e).bar (η i) (A.1 e (r e (z j))) = φ e (x.1 (i, j))}
      zero_mem' := ⟨0, zero_mem _, rfl, by simp⟩
      add_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, add_mem a a', by simp [b, b', c, c']⟩
      smul_mem' := fun t _ ⟨_, a, b, c⟩ => ⟨_, smul t _ a, by simp [b, c]⟩ }
  obtain ⟨m, m0, l, hl⟩ := clear_den (LinearMap.fst .. ∘ₗ G.subtype) (LinearMap.snd .. ∘ₗ G.subtype) <| by
    rintro ⟨⟨v, c⟩, A, mA, rfl : A.2 = c, o⟩ (rfl : v = 0)
    refine show A.2 = 0 from (mul_eq_zero.1 (occ _ (smul (t * t) A mA) fun e x mx dx => ?_)).resolve_left (mul_ne_zero t0 t0)
    have H := hom A mA e
    obtain ⟨y, hy⟩ := ht e x mx dx
    have o (b) : φ e t * (red e).bar (η b) (A.1 e x) = 0 := by
      simpa [hy, o] using (red e).bar_congr (cl b) ⟨_, (H.comm y).trans (sub_zero _).symm⟩
    simpa [o, mul_smul] using ht e (φ e t • A.1 e x) ((red e).dg.smul_mem _ (by simpa using H.deg mx)) (by simp [(red e).dg.d_smul, H.comm, dx])
  obtain ⟨c, hc⟩ : ∃ c : _ → O, ∀ v, l v = ∑ i, v i * c i := ⟨_, l.pi_apply_eq_sum_univ⟩
  refine ⟨m, m0, k, η, fun i => ∑ j, c (i, j) • z j, cl, fun A mA e => ?_⟩
  choose v hv using fun i j => val A mA (η i) (cl i) (z j)
  rw [← show l (fun i => v i.1 i.2) = m * A.2 from hl ⟨(fun i => v i.1 i.2, A.2), A, mA, rfl, hv⟩]
  simp [hc, hv, Fintype.sum_prod_type, mul_comm]

theorem exists_module {ι : Type} (T : ι → Module.End O C) (hT : ∀ i, IsHom 0 (T i)) (a : ι → O)
    (st : ∀ i, ∀ A ∈ 𝓛, ∃ A' ∈ 𝓛, A'.2 = a i * A.2 ∧ ∀ e z, d z = 0 → ∃ y, d y = A.1 e (r e (T i z)) - A'.1 e (r e z)) :
    ∃ (k l : ℕ) (η : Fin k → C →ₗ[O] O) (z : Fin l → Fin k → cyc h n) (m : Fin l → O), m ≠ 0 ∧ (∀ b y, η b (d y) = 0) ∧
      (∀ j, ∀ A ∈ 𝓛, ∀ e, ∑ b, (red e).bar (η b) (A.1 e (r e (z j b))) = φ e (m j * A.2)) ∧
      ∀ i j, ∃ c : Fin l → O, a i * m j = ∑ j, c j * m j ∧ ∀ b, ∃ y, d y = T i (z j b) - ∑ j, c j • (z j b).1 := by
  obtain ⟨m, m0, k, η, z, cl, hz⟩ := exists_coeff h tf fin red 𝓛 smul hom val occ
  obtain ⟨H, _, _, _, c, -, ker⟩ := (fin n).exists_hom h
  let G : Submodule O ((Fin k → cyc h n) × O) :=
    { carrier := {x | ∀ A ∈ 𝓛, ∀ e, ∑ b, (red e).bar (η b) (A.1 e (r e (x.1 b))) = φ e (x.2 * A.2)}
      zero_mem' := by simp
      add_mem' := fun a b A m e => by simp [Finset.sum_add_distrib, a A m, b A m, add_mul]
      smul_mem' := fun t _ a A m e => by simp [← Finset.mul_sum, a A m, mul_assoc] }
  obtain ⟨l, g, hg⟩ := exists_gens (M := G) ((c.compLeft (Fin k)).prodMap (.id (M := O)) ∘ₗ G.subtype)
  have key (z m) (mem : (z, m) ∈ G) : ∃ c : Fin l → O, m = ∑ j, c j * (g j).1.2 ∧ ∀ b, ∃ y, d y = (z b).1 - ∑ j, c j • ((g j).1.1 b).1 :=
    (hg ⟨_, mem⟩).imp fun u e => ⟨by simpa [sub_eq_zero, Prod.snd_sum] using congrArg Prod.snd e, fun b => by
      simpa [Prod.fst_sum] using (ker _).1 (congrFun (congrArg Prod.fst e) b)⟩
  refine ⟨k, l, η, fun j => (g j).1.1, fun j => (g j).1.2, fun e => m0 ?_, cl, fun j => (g j).2, fun i j => ?_⟩
  · obtain ⟨u, rfl, -⟩ := key z m hz
    simp [show ∀ j, (g j).1.2 = 0 from congrFun e]
  · have dz (b) : d ((g j).1.1 b).1 = 0 := ((g j).1.1 b).2.2
    refine key (fun b => ⟨T i ((g j).1.1 b), show _ ∈ DifferentialGrading.X n by simpa using (hT i).deg ((g j).1.1 b).2.1, ((hT i).comm _).trans (by simp [dz])⟩) _ fun A mA e => ?_
    obtain ⟨A', m', e', k⟩ := st i A mA
    rw [mul_assoc, mul_left_comm, ← e', ← (g j).2 A' m']
    exact Finset.sum_congr rfl fun b _ => (red e).bar_congr (cl b) (k e _ (dz b))

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
