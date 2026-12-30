import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.NoetherNormalisation
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Algebra.Module.Torsion.Basic

noncomputable section
namespace Arakelov.Analysis
open MvPolynomial Finset Function
open scoped nonZeroDivisors

section
variable {R M κ : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem exists_kills (S : Submonoid R) {s : Set M} (top : Submodule.span R s = ⊤) (h : ∀ m ∈ s, ∃ a ∈ S, a • m = 0) : ∃ a ∈ S, ∀ m : M, a • m = 0 := by
  have le : ⊤ ≤ Submodule.torsion' R M S := top ▸ Submodule.span_le.2 fun m i => by simpa using h m i
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose a m z using fun i => show ∃ a ∈ S, a • g i = 0 by simpa using @le (g i) trivial
  refine ⟨∏ i, a i, prod_mem fun i _ => m i, fun x => ?_⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hg.ge (x := x) trivial)
  rw [smul_sum]
  exact sum_eq_zero fun i k => by rw [smul_comm, ← prod_erase_mul _ _ k, mul_smul, z]; simp

theorem exists_retraction [IsDomain R] [IsNoetherianRing R] {N : Type} [AddCommGroup N] [Module R N] [Module.Finite R N] {f : N →ₗ[R] M} (h : Injective f) :
    ∃ (δ : R) (π : M →ₗ[R] N), δ ≠ 0 ∧ ∀ x, π (f x) = δ • x := by
  have := Module.finitePresentation_of_finite R M
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (K := FractionRing R) (LocalizedModule.map R⁰ f) (LinearMap.ker_eq_bot.2 (LocalizedModule.map_injective _ _ h))
  obtain ⟨π, a, e⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule R⁰ (LocalizedModule.mkLinearMap R⁰ N) (g.restrictScalars R ∘ₗ LocalizedModule.mkLinearMap R⁰ M)
  obtain ⟨b, e⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule R⁰ (LocalizedModule.mkLinearMap R⁰ N) (π ∘ₗ f) (a • .id) <| LinearMap.ext fun x =>
    congr($e (f x)).trans (by simpa using congr(a • $hg (.mk x 1)))
  exact ⟨(b * a : R⁰), b • π, nonZeroDivisors.coe_ne_zero _, fun x => congr($e x).trans (mul_smul b a x).symm⟩
end

variable {σ M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {r r' : ℝ}

section
variable [Module (MvPolynomial σ ℂ) M] [IsScalarTower ℂ (MvPolynomial σ ℂ) M] [Module (MvPolynomial σ ℂ) N] [IsScalarTower ℂ (MvPolynomial σ ℂ) N]

abbrev dilate (q : ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval (q • X ·)

theorem dilate_injective {q : ℂ} (h : q ≠ 0) : Injective (dilate (σ := σ) q) :=
  LeftInverse.injective (g := dilate q⁻¹) (AlgHom.congr_fun (show (dilate q⁻¹).comp (dilate q) = .id .. from algHom_ext (by simp [h])))

variable (σ M) in
structure Grading where
  q : ℕ
  one_lt : 1 < q
  θ : Module.End ℂ M
  map_smul {k} {b : MvPolynomial σ ℂ} : b.IsHomogeneous k → ∀ m, θ (b • m) = (q : ℂ) ^ k • b • θ m
  span : Submodule.span ℂ {m | ∃ μ ≠ (0 : ℂ), θ m = μ • m} = ⊤

variable (σ) in
def Bounded (p : Seminorm ℂ M) (r : ℝ) : Prop := ∀ i, Bd p (X i : MvPolynomial σ ℂ) r

def Strict (i : N →ₗ[MvPolynomial σ ℂ] M) : Prop := ∀ ⦃r r' p⦄, 0 < r → r < r' → Bounded σ p r → ∃ q, Bounded σ q r' ∧ ∀ m, p m ≤ q (i m)

namespace Grading
variable (g : Grading σ M)

def quot (F : Submodule (MvPolynomial σ ℂ) M) (h : ∀ m ∈ F, g.θ m ∈ F) : Grading σ (M ⧸ F) where
  q := g.q
  one_lt := g.one_lt
  θ := (F.restrictScalars ℂ).mapQ (F.restrictScalars ℂ) g.θ h
  map_smul k := F.mkQ_surjective.forall.2 fun m => congrArg F.mkQ (g.map_smul k m)
  span := by
    rw [← top_le_iff, ← LinearMap.range_eq_top (f := F.mkQ.restrictScalars ℂ) |>.2 F.mkQ_surjective, ← Submodule.map_top, ← g.span, Submodule.map_span_le]
    exact fun _ ⟨μ, n, e⟩ => Submodule.subset_span ⟨μ, n, congrArg F.mkQ e⟩

theorem quot_apply {F h m} {μ : ℂ} (e : g.θ m = μ • m) : (g.quot F h).θ (F.mkQ m) = μ • F.mkQ m := congrArg F.mkQ e

def sub (F : Submodule (MvPolynomial σ ℂ) M) (h : ∀ m ∈ F, g.θ m ∈ F) : Grading σ F where
  q := g.q
  one_lt := g.one_lt
  θ := g.θ.restrict (p := F.restrictScalars ℂ) (q := F.restrictScalars ℂ) h
  map_smul k m := Subtype.ext (g.map_smul k m)
  span := top_unique fun m _ => by
    obtain ⟨x, a, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp (fun μ : ℂˣ => g.θ.eigenspace μ) m.1).1 <|
      (show ⊤ ≤ ⨆ μ : ℂˣ, g.θ.eigenspace μ by
        rw [← g.span, Submodule.span_le]; rintro _ ⟨μ, n, e⟩; exact Submodule.mem_iSup_of_mem (Units.mk0 μ n) (Module.End.mem_eigenspace_iff.2 e)) trivial
    have z := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 ((g.quot F h).θ.eigenspaces_iSupIndep.comp Units.val_injective) x.support (F.mkQ <| x ·)
      (fun μ _ => Module.End.mem_eigenspace_iff.2 (g.quot_apply (Module.End.mem_eigenspace_iff.1 (a μ)))) (by rw [← map_sum]; exact (congrArg _ e).trans (by simp))
    rw [show m = ∑ μ : x.support, ⟨x μ, by simpa using z μ μ.2⟩ by ext; simp [← e, Finsupp.sum, sum_attach _ x]]
    exact sum_mem fun μ _ => Submodule.subset_span ⟨_, μ.1.ne_zero, Subtype.ext (Module.End.mem_eigenspace_iff.1 (a μ))⟩

theorem map_smul' (b : MvPolynomial σ ℂ) (m) : g.θ (b • m) = dilate g.q b • g.θ m := by
  induction b using MvPolynomial.induction_on generalizing m with
  | C c => simpa using g.map_smul (isHomogeneous_C σ c) m
  | add _ _ a b => simp [add_smul, a, b]
  | mul_X p i h => rw [mul_smul, h, map_mul, mul_smul, g.map_smul (isHomogeneous_X ℂ i)]; simp

theorem mem_span {s : Set M} (h : ∀ m ∈ s, ∃ μ : ℂ, g.θ m = μ • m) : ∀ m ∈ Submodule.span (MvPolynomial σ ℂ) s, g.θ m ∈ Submodule.span (MvPolynomial σ ℂ) s := by
  intro m k
  induction k using Submodule.span_induction with
  | mem m k => obtain ⟨μ, e⟩ := h m k; exact e ▸ Submodule.smul_of_tower_mem _ _ (Submodule.subset_span k)
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul b m _ k =>
    rw [← sum_homogeneousComponent b, sum_smul, map_sum]
    exact sum_mem fun n _ => g.map_smul (homogeneousComponent_isHomogeneous n b) m ▸ Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ k)

theorem exists_kills [Module.Finite (MvPolynomial σ ℂ) M] {s : Set M} (top : Submodule.span (MvPolynomial σ ℂ) s = ⊤)
    (h : ∀ m ∈ s, (∃ μ ≠ (0 : ℂ), g.θ m = μ • m) ∧ ∃ b ≠ (0 : MvPolynomial σ ℂ), b • m = 0) :
    ∃ δ : MvPolynomial σ ℂ, (δ ≠ 0 ∧ ∃ k, δ.IsHomogeneous k) ∧ ∀ m : M, δ • m = 0 := by
  refine Analysis.exists_kills ⟨⟨{δ : MvPolynomial σ ℂ | δ ≠ 0 ∧ ∃ k, δ.IsHomogeneous k}, fun ⟨a, _, h⟩ ⟨b, _, k⟩ => ⟨mul_ne_zero a b, _, h.mul k⟩⟩,
    one_ne_zero, _, isHomogeneous_one ..⟩ top fun m i => ?_
  obtain ⟨⟨μ, n, e⟩, b, b0, z⟩ := h m i
  rw [← sum_homogeneousComponent b] at b0 z
  obtain ⟨k, i, ne⟩ := exists_ne_zero_of_sum_ne_zero b0
  have := g.θ.eigenspaces_iSupIndep.comp (f := fun k : ℕ => g.q ^ k * μ) fun _ _ e => Nat.pow_right_injective g.one_lt (Nat.cast_injective (R := ℂ) (by simpa [n] using e))
  exact ⟨_, ⟨ne, k, homogeneousComponent_isHomogeneous ..⟩, (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 this _ (homogeneousComponent · b • m)
    (fun k _ => by simp [g.map_smul (homogeneousComponent_isHomogeneous k b), e, mul_smul, smul_comm _ μ m]) (by rwa [← sum_smul]) k i⟩

end Grading

theorem exists_quotient (F : Submodule (MvPolynomial σ ℂ) M) {p : Seminorm ℂ M} (pos : 0 < r) (h : Bounded σ p r) :
    ∃ q, Bounded σ q r ∧ ∀ m, ∀ ε > 0, ∃ x, x - m ∈ F ∧ p x < q (F.mkQ m) + ε := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℂ M := ⟨fun c m => (map_smul_eq_mul p c m).le⟩
  refine ⟨normSeminorm ℂ _, fun i x => le_of_forall_pos_le_add fun ε e => ?_, fun m ε e => ?_⟩
  · obtain ⟨m, rfl, l⟩ := Submodule.Quotient.norm_mk_lt x (div_pos e pos)
    exact ((Submodule.Quotient.norm_mk_le F _).trans (h i m)).trans (by change r * ‖m‖ ≤ r * ‖Submodule.Quotient.mk (p := F) m‖ + ε; grw [l]; field_simp; rfl)
  · exact (Submodule.Quotient.norm_mk_lt (F.mkQ m) e).imp fun _ h => ⟨(Submodule.Quotient.eq _).1 h.1, h.2⟩
end

theorem Step.exists_acts {n} {δ : MvPolynomial (Fin (n + 1)) ℂ} (s : Step δ r r') (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin (n + 1)) ℂ) M] :
    ∃ _ : Module (MvPolynomial (Fin n) ℂ) M, s.Acts M := ⟨.compHom M (aeval s.t).toRingHom, fun _ _ => rfl⟩

def Step.Acts.grading {n} {δ : MvPolynomial (Fin (n + 1)) ℂ} {s : Step δ r r'} [Module (MvPolynomial (Fin (n + 1)) ℂ) M] [Module (MvPolynomial (Fin n) ℂ) M] (h : s.Acts M)
    (g : Grading (Fin (n + 1)) M) : Grading (Fin n) M :=
  ⟨g.q ^ s.m, Nat.one_lt_pow s.m_pos.ne' g.one_lt, g.θ, fun k m => by rw [h, h, g.map_smul (k.aeval _ s.homogeneous), pow_mul, Nat.cast_pow], g.span⟩

theorem eq_zero_of_smul [Module (MvPolynomial (Fin 0) ℂ) M] {δ : MvPolynomial (Fin 0) ℂ} (n : δ ≠ 0) {m : M} (z : δ • m = 0) : m = 0 := by
  obtain ⟨c, rfl⟩ := C_surjective _ δ
  exact ((Ne.isUnit (by simpa using n)).map C).smul_eq_zero.1 z

theorem strict {n} [Module (MvPolynomial (Fin n) ℂ) M] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) M] [Module (MvPolynomial (Fin n) ℂ) N]
    [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) N] [Module.Finite (MvPolynomial (Fin n) ℂ) M] (g : Grading (Fin n) N) {i : N →ₗ[MvPolynomial (Fin n) ℂ] M}
    (inj : Injective i) : Strict i := by
  classical
  induction n using Nat.strong_induction_on generalizing M N with | _ n ih =>
  have := Module.Finite.of_injective i inj
  wlog tors : ∃ δ : MvPolynomial (Fin n) ℂ, δ ≠ 0 ∧ (∃ k, δ.IsHomogeneous k) ∧ ∀ m : M, δ • m = 0 generalizing M N with H
  swap
  · intro r r' p pos l bd
    obtain ⟨δ, ne, ⟨k, hom⟩, z⟩ := tors
    obtain _ | n := n
    · exact ⟨0, nofun, fun m => by simp [(map_eq_zero_iff i inj).1 (eq_zero_of_smul ne (z (i m)))]⟩
    obtain ⟨s⟩ := exists_step ne hom pos l
    obtain ⟨_, a⟩ := s.exists_acts M
    obtain ⟨_, b⟩ := s.exists_acts N
    have := a.tower; have := b.tower; have := a.finite z
    obtain ⟨q, h, le⟩ := ih n n.lt_succ_self (b.grading g) (i := ⟨i.toAddHom, fun _ _ => by simp [a _, b _]⟩) inj s.pos s.lt (b.bd pos bd)
    obtain ⟨q', k, h⟩ := a.exists_seminorm_ge_bounded_succ z (pos.trans l) h
    exact ⟨q', h, fun m => (le m).trans (k _)⟩
  intro r r' p pos l bd
  obtain ⟨ρ, l, l'⟩ := exists_between l
  have ρ0 := pos.trans l
  obtain ⟨s, ind, max⟩ := exists_maximal_linearIndepOn (MvPolynomial (Fin n) ℂ) (Subtype.val : {m // ∃ μ ≠ (0 : ℂ), g.θ m = μ • m} → N)
  have := @Fintype.ofFinite _ (LinearIndependent.finite ind)
  let f := Fintype.linearCombination (MvPolynomial (Fin n) ℂ) fun k : s => k.1.1
  set F := Submodule.span (MvPolynomial (Fin n) ℂ) (Subtype.val '' s)
  have range : f.range = F := by rw [Fintype.range_linearCombination, ← Set.image_eq_range]
  let g' := g.quot F (g.mem_span (Set.forall_mem_image.2 fun m _ => m.2.imp fun _ => And.right))
  obtain ⟨δ, ⟨ne, k, hom⟩, z⟩ := g'.exists_kills (s := F.mkQ '' {m | ∃ μ ≠ (0 : ℂ), g.θ m = μ • m})
    (by rw [← Submodule.map_span, Submodule.span_eq_top_of_span_eq_top ℂ _ _ g.span]; simp) <| Set.forall_mem_image.2 fun m h =>
      ⟨h.imp fun _ h => ⟨h.1, g.quot_apply h.2⟩, by
        simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact (em (⟨m, h⟩ ∈ s)).elim (fun k => ⟨1, one_ne_zero, F.smul_mem _ (Submodule.subset_span ⟨_, k, rfl⟩)⟩) (max _)⟩
  let G := F.map i
  let j := F.mapQ G i (F.le_comap_map i)
  obtain ⟨e, he, e0⟩ := ((Module.End.eventually_disjoint_ker_pow_range_pow (LinearMap.lsmul _ (M ⧸ G) δ)).and (Filter.eventually_ne_atTop 0)).exists
  set Q := (LinearMap.lsmul _ (M ⧸ G) δ ^ e).range
  have pow m : (LinearMap.lsmul _ (M ⧸ G) δ ^ e) m = δ ^ e • m := by rw [Module.End.pow_apply]; exact smul_iterate_apply ..
  have st := H g' (i := Q.mkQ ∘ₗ j) ((injective_iff_map_eq_zero _).2 fun x h => by
      have := Submodule.disjoint_def.1 he (j x) (by rw [LinearMap.mem_ker, pow, ← map_smul, ← mul_pow_sub_one e0, mul_smul, z, map_zero]) (by simpa using h)
      obtain ⟨x, rfl⟩ := F.mkQ_surjective x
      simpa [j, G, inj.eq_iff] using this) inferInstance
    ⟨δ ^ e, pow_ne_zero _ ne, ⟨_, hom.pow e⟩, Q.mkQ_surjective.forall.2 fun m => (Submodule.Quotient.mk_eq_zero _).2 ⟨m, pow m⟩⟩
  obtain ⟨d, π, d0, hπ : ∀ x, π (i (f x)) = _⟩ := exists_retraction (f := i ∘ₗ f) (inj.comp (LinearIndependent.fintypeLinearCombination_injective ind))
  obtain ⟨C, C0, hC⟩ := exists_total_le_mul d0 pos l
  let q := ∑ k : s, (total ρ).comp (((((C * p k.1.1 : ℝ) : ℂ) • LinearMap.proj k) ∘ₗ π).restrictScalars ℂ)
  have hq : Bounded (Fin n) q ρ := fun i => .sum (fun _ => (total_bd ρ0.le i).comp _) _
  have free x : p (f x) ≤ q (i (f x)) := by
    simp only [q, seminorm_sum_apply, Seminorm.comp_apply, LinearMap.restrictScalars_apply, LinearMap.comp_apply, hπ]
    refine (map_sum_le ..).trans (sum_le_sum fun k _ => ?_)
    grw [bd_total pos.le bd _ _, hC]; simp [map_smul_eq_mul, abs_of_nonneg, C0, mul_right_comm]
  obtain ⟨u, hu, near⟩ := exists_quotient F ρ0 fun k => ((bd k).mono l.le).add ((hq k).comp i)
  obtain ⟨w, hw, le⟩ := st ρ0 l' hu
  refine ⟨_, fun k => ((hw k).comp (Q.mkQ ∘ₗ G.mkQ)).add ((hq k).mono l'.le), fun m => le_of_forall_pos_le_add fun ε e => ?_⟩
  obtain ⟨x, k, h : p x + q (i x) < _⟩ := near m ε e
  obtain ⟨y, e⟩ := range.ge k
  have a := e ▸ free y
  have b := map_sub_le_add p x (x - m)
  rw [sub_sub_cancel] at b; rw [map_sub i] at a
  change _ ≤ w ((Q.mkQ ∘ₗ j) (F.mkQ m)) + q (i m) + ε
  linarith [le (F.mkQ m), map_sub_le_add q (i x) (i m)]

end Arakelov.Analysis
