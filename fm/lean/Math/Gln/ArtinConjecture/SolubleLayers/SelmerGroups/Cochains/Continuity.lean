import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

open Topology Filter Matrix IsLocalRing

namespace ArtinSoluble

variable {A B R R' T X Y Z : Type} [CommRing A] [CommRing B] [TopologicalSpace T]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z] {h h' : T → X}

namespace IsCont

theorem artinRees [IsNoetherianRing A] (I : Ideal A) {N : Submodule A X} (hN : N.FG) (P : Submodule A X) (n : ℕ) :
    ∃ m : ℕ, ∀ x ∈ I ^ m • N, x ∈ P → x ∈ I ^ n • P := by
  have : Module.Finite A N := Module.Finite.iff_fg.2 hN
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (P.comap N.subtype)
  refine ⟨n + k, fun x hx hP => ?_⟩
  have h1 : (⟨x, Submodule.smul_le_right hx⟩ : N) ∈ I ^ (n + k) • (⊤ : Submodule A N) ⊓ P.comap N.subtype :=
    ⟨(Submodule.mem_smul_top_iff _ _ _).2 hx, hP⟩
  rw [hk _ (by omega), Nat.add_sub_cancel] at h1
  exact Submodule.smul_comap_le_comap_smul N.subtype P _ (Submodule.smul_mono le_rfl inf_le_right h1)

theorem krull [IsNoetherianRing A] {N : Submodule A X} (hN : N.FG) {x : X} (hx : ∀ n : ℕ, x ∈ Ring.jacobson A ^ n • N) :
    x = 0 := by
  have : Module.Finite A N := Module.Finite.iff_fg.2 hN
  have h1 : (⟨x, Submodule.smul_le_right (hx 0)⟩ : N) ∈ ⨅ n : ℕ, Ring.jacobson A ^ n • (⊤ : Submodule A N) :=
    (Submodule.mem_iInf _).2 fun n => (Submodule.mem_smul_top_iff _ _ _).2 (hx n)
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ Ideal.jacobson_bot.ge] at h1
  simpa using h1

theorem map_mem_smul (f : X →ₗ[A] Y) {I : Ideal A} {N : Submodule A X} {P : Submodule A Y} (hf : ∀ x ∈ N, f x ∈ P)
    {x : X} (hx : x ∈ I • N) : f x ∈ I • P :=
  Submodule.smul_comap_le_comap_smul f P I (Submodule.smul_mono le_rfl hf hx)

theorem map₂_sub_mem (f : X →ₗ[A] Y →ₗ[A] Z) {I : Ideal A} {N : Submodule A X} {P : Submodule A Y} {x x' : X} {y y' : Y}
    (hx : x ∈ N) (hy : y' ∈ P) (a : x' - x ∈ I • N) (b : y' - y ∈ I • P) :
    f x' y' - f x y ∈ I • Submodule.map₂ f N P := by
  rw [show f x' y' - f x y = f.flip y' (x' - x) + f x (y' - y) by simp]
  exact add_mem (map_mem_smul (f.flip y') (fun _ h => Submodule.apply_mem_map₂ f h hy) a)
    (map_mem_smul _ (fun _ h => Submodule.apply_mem_map₂ f hx h) b)

theorem congr (a : IsCont A h) (e : ∀ t, h t = h' t) : IsCont A h' := funext e ▸ a

theorem neg (a : IsCont A h) : IsCont A fun t => -h t := a.map (-LinearMap.id : X →ₗ[A] X)

theorem sub (a : IsCont A h) (b : IsCont A h') : IsCont A fun t => h t - h' t := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem sum {κ : Type*} (s : Finset κ) {h : κ → T → X} (a : ∀ k ∈ s, IsCont A (h k)) :
    IsCont A fun t => ∑ k ∈ s, h k t := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (IsCont A) (fun _ _ => add) (const 0) a

theorem map₂ {k : T → Y} (a : IsCont A h) (b : IsCont A k) (f : X →ₗ[A] Y →ₗ[A] Z) : IsCont A fun t => f (h t) (k t) := by
  obtain ⟨N, g, m, c⟩ := a
  obtain ⟨N', g', m', c'⟩ := b
  refine ⟨Submodule.map₂ f N N', g.map₂ f g', fun t => Submodule.apply_mem_map₂ f (m t) (m' t), fun n t => ?_⟩
  filter_upwards [c n t, c' n t] with s a b using map₂_sub_mem f (m t) (m' s) a b

theorem smul [Ring R] [Algebra A R] [Module R X] [IsScalarTower A R X] {f : T → R} (a : IsCont A f) (b : IsCont A h) :
    IsCont A fun t => f t • h t := a.map₂ b (Algebra.lsmul A A X).toLinearMap

theorem mul [Ring R] [Algebra A R] {f g : T → R} (a : IsCont A f) (b : IsCont A g) : IsCont A fun t => f t * g t :=
  a.smul b

theorem prod [CommRing R] [Algebra A R] {κ : Type*} (s : Finset κ) {f : κ → T → R} (a : ∀ k ∈ s, IsCont A (f k)) :
    IsCont A fun t => ∏ k ∈ s, f k t := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ (IsCont A) (fun _ _ => mul) (const 1) a

theorem pow [CommRing R] [Algebra A R] {f : T → R} (a : IsCont A f) (n : ℕ) : IsCont A fun t => f t ^ n := by
  simpa using prod (Finset.range n) fun _ _ => a

theorem det [CommRing R] [Algebra A R] {ι : Type} [Fintype ι] [DecidableEq ι] {f : T → Matrix ι ι R}
    (a : ∀ i j, IsCont A fun t => f t i j) : IsCont A fun t => (f t).det := by
  simp only [Matrix.det_apply']
  exact sum _ fun _ _ => (const _).mul (prod _ fun _ _ => a _ _)

theorem mvPolynomial [CommRing R] [Algebra A R] {σ : Type} {f : T → σ → R} (a : ∀ i, IsCont A fun t => f t i)
    (P : MvPolynomial σ R) : IsCont A fun t => MvPolynomial.eval (f t) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using const r
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP => simpa using hP.mul (a i)

theorem apply {ι : Type} {h : T → ι → X} (a : IsCont A h) (i : ι) : IsCont A fun t => h t i := a.map (LinearMap.proj i)

theorem pi {ι : Type} [Finite ι] {h : T → ι → X} (a : ∀ i, IsCont A fun t => h t i) : IsCont A h := by
  classical
  have := Fintype.ofFinite ι
  exact (sum Finset.univ fun i _ => (a i).map (LinearMap.single A (fun _ => X) i)).congr fun t => by ext; simp

theorem eventually_mem [IsNoetherianRing A] (a : IsCont A h) {P : Submodule A X} (hP : ∀ t, h t ∈ P) (n : ℕ) (t : T) :
    ∀ᶠ t' in 𝓝 t, h t' - h t ∈ Ring.jacobson A ^ n • P := by
  obtain ⟨N, g, -, c⟩ := a
  obtain ⟨m, hm⟩ := artinRees (Ring.jacobson A) g P n
  filter_upwards [c m t] with s a using hm _ a (sub_mem (hP _) (hP _))

theorem eventually_mem_top (a : IsCont A h) (n : ℕ) (t : T) :
    ∀ᶠ t' in 𝓝 t, h t' - h t ∈ Ring.jacobson A ^ n • (⊤ : Submodule A X) := by
  obtain ⟨N, -, -, c⟩ := a
  filter_upwards [c n t] with s a using Submodule.smul_mono le_rfl le_top a

theorem fg_span [IsNoetherianRing A] (a : IsCont A h) : (Submodule.span A (Set.range h)).FG := by
  obtain ⟨N, g, m, -⟩ := a
  exact g.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 m))

theorem of_injective [IsNoetherianRing A] (f : X →ₗ[A] Y) (hf : Function.Injective f) (a : IsCont A fun t => f (h t)) :
    IsCont A h := by
  have m : ∀ t, h t ∈ Submodule.span A (Set.range h) := fun t => Submodule.subset_span ⟨t, rfl⟩
  refine ⟨_, Submodule.fg_of_fg_map_injective f hf ?_, m, fun n t => ?_⟩
  · rw [Submodule.map_span, ← Set.range_comp]; exact a.fg_span
  · filter_upwards [a.eventually_mem (fun t => Submodule.mem_map_of_mem (m t)) n t] with s b
    rw [← map_sub, ← Submodule.map_smul''] at b
    obtain ⟨y, hy, e⟩ := b
    exact hf e ▸ hy

theorem isClosed_zero [IsNoetherianRing A] (a : IsCont A h) : IsClosed {t | h t = 0} := by
  obtain ⟨N, g, -, c⟩ := a
  refine isClosed_iff_frequently.2 fun t ht => krull g fun n => ?_
  obtain ⟨s, hs, b⟩ := (ht.and_eventually (c n t)).exists
  rwa [show h s = 0 from hs, zero_sub, neg_mem_iff] at b

theorem isClosed_eq [IsNoetherianRing A] (a : IsCont A h) (b : IsCont A h') : IsClosed {t | h t = h' t} := by
  simpa only [sub_eq_zero] using (a.sub b).isClosed_zero

theorem isOpen_ne [IsNoetherianRing A] (a : IsCont A h) (x : X) : IsOpen {t | h t ≠ x} :=
  (a.isClosed_eq (const x)).isOpen_compl

theorem isClosed_mem [IsNoetherianRing A] (a : IsCont A h) (P : Submodule A X) : IsClosed {t | h t ∈ P} := by
  simpa using (a.map P.mkQ).isClosed_zero

theorem of_isLocallyConstant [CompactSpace T] (a : IsLocallyConstant h) : IsCont A h :=
  ⟨Submodule.span A (Set.range h), Submodule.fg_span a.range_finite, fun t => Submodule.subset_span ⟨t, rfl⟩,
    fun n t => by filter_upwards [a.eventually_eq t] with s e; simp [e]⟩

theorem isLocallyConstant (a : IsCont A h) {n : ℕ} (hn : ∀ r ∈ Ring.jacobson A ^ n, ∀ x : X, r • x = 0) :
    IsLocallyConstant h := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  filter_upwards [a.eventually_mem_top n t] with s b
  exact sub_eq_zero.1 ((Submodule.smul_le (P := ⊥)).2 (fun r hr x _ => hn r hr x) b)

theorem mem_smul_span [Algebra A B] [Module B X] [IsScalarTower A B X]
    (hAB : Ring.jacobson A ≤ (Ring.jacobson B).comap (algebraMap A B)) {N : Submodule A X} {n : ℕ} {x : X}
    (hx : x ∈ Ring.jacobson A ^ n • N) : x ∈ Ring.jacobson B ^ n • Submodule.span B (N : Set X) := by
  refine Submodule.smul_induction_on hx (fun r hr y hy => ?_) fun _ _ => add_mem
  rw [← algebraMap_smul B r y]
  exact Submodule.smul_mem_smul (Ideal.mem_comap.1 (Ideal.le_comap_pow _ n (Ideal.pow_right_mono hAB n hr)))
    (Submodule.subset_span hy)

theorem jacobson_le [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    Ring.jacobson A ≤ (Ring.jacobson B).comap f := by
  rw [ringJacobson_eq_maximalIdeal, ringJacobson_eq_maximalIdeal, maximalIdeal_comap]

theorem extend [Algebra A B] [Module B X] [IsScalarTower A B X] (a : IsCont A h)
    (hAB : Ring.jacobson A ≤ (Ring.jacobson B).comap (algebraMap A B)) : IsCont B h := by
  obtain ⟨N, g, m, c⟩ := a
  exact ⟨Submodule.span B N, g.span, fun t => Submodule.subset_span (m t),
    fun n t => (c n t).mono fun _ => mem_smul_span hAB⟩

theorem _root_.ArtinSoluble.isCont_iff_of_finite [Module.Finite A X] :
    IsCont A h ↔ ∀ (n : ℕ) t, ∀ᶠ t' in 𝓝 t, h t' - h t ∈ Ring.jacobson A ^ n • (⊤ : Submodule A X) :=
  ⟨eventually_mem_top, fun a => ⟨⊤, Module.Finite.fg_top, fun _ => trivial, a⟩⟩

theorem _root_.ArtinSoluble.isCont_self_iff [IsLocalRing A] {f : T → A} :
    IsCont A f ↔ ∀ (n : ℕ) t, ∀ᶠ t' in 𝓝 t, f t' - f t ∈ maximalIdeal A ^ n := by
  simp [isCont_iff_of_finite, ringJacobson_eq_maximalIdeal]

theorem _root_.ArtinSoluble.isCont_int_iff [CompactSpace T] : IsCont ℤ h ↔ IsLocallyConstant h := by
  refine ⟨fun a => a.isLocallyConstant (n := 1) fun r hr x => ?_, of_isLocallyConstant⟩
  rw [pow_one, ← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hr
  obtain rfl : r = 0 := by have := Int.isUnit_iff.1 (hr 3); omega
  simp

theorem padic {p : ℕ} [Fact p.Prime] [IsLocalRing A] (hp : (p : A) ∈ maximalIdeal A) (φ : ℤ_[p] →+* A) {f : T → ℤ_[p]}
    (hf : Continuous f) : IsCont A fun t => φ (f t) := by
  refine isCont_self_iff.2 fun n t => ?_
  have h0 : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.tendsto_nhds.1 (hf.tendsto t) _ h0] with s b
  rw [dist_eq_norm] at b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 b.le)
  rw [← map_sub, hc, _root_.map_mul, _root_.map_pow, _root_.map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)

theorem algebraMap [CommRing R] [Algebra A R] (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R']
    [IsScalarTower A R R'] {f : T → R} (a : IsCont A f) : IsCont A fun t => algebraMap R R' (f t) :=
  a.map (IsScalarTower.toAlgHom A R R').toLinearMap

theorem localHom [IsLocalRing A] [IsLocalRing B] {f : T → A} (a : IsCont A f) (φ : A →+* B) [IsLocalHom φ] :
    IsCont B fun t => φ (f t) :=
  let _ := φ.toAlgebra
  (a.algebraMap B).extend (jacobson_le φ)

end IsCont

namespace MatRep

variable {G H ι : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [Fintype ι] [DecidableEq ι]
  [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R'] {ρ : MatRep G ι R}

theorem cont_iff [IsTopologicalGroup G] [IsLocalRing A] {ρ : MatRep G ι A} :
    ρ.Cont A ↔ ∀ n : ℕ, ∀ᶠ g in 𝓝 (1 : G), ∀ i j, (ρ g - 1) i j ∈ maximalIdeal A ^ n := by
  simp only [Cont, isCont_self_iff]
  refine ⟨fun a n => by simpa using fun i j => a i j n 1, fun a i j n t => ?_⟩
  have ht : Tendsto (fun s => t⁻¹ * s) (𝓝 t) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [ht.eventually (a n)] with s b
  rw [← Matrix.sub_apply, show ρ s - ρ t = ρ t * (ρ (t⁻¹ * s) - 1) by rw [mul_sub, ← _root_.map_mul]; simp]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (b k j)

theorem _root_.ArtinSoluble.isCont_char_iff [IsTopologicalGroup G] [IsLocalRing A] {χ : G →* Aˣ} :
    (IsCont A fun g => (χ g : A)) ↔ ∀ n : ℕ, ∀ᶠ g in 𝓝 (1 : G), (χ g : A) - 1 ∈ maximalIdeal A ^ n := by
  simpa [Cont] using cont_iff (ρ := ofChar χ)

theorem Cont.map (a : ρ.Cont A) (f : R →ₐ[A] R') : (ρ.map f.toRingHom).Cont A := fun i j => (a i j).map f.toLinearMap

theorem Cont.base (a : ρ.Cont A) (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] :
    (ρ.base R').Cont A := fun i j => (a i j).algebraMap R'

theorem Cont.extend [IsLocalRing A] (a : ρ.Cont A) (B : Type) [CommRing B] [IsLocalRing B] [Algebra A B] [Algebra B R]
    [IsScalarTower A B R] [IsLocalHom (algebraMap A B)] : ρ.Cont B := fun i j => (a i j).extend (IsCont.jacobson_le _)

theorem Cont.localHom [IsLocalRing A] [IsLocalRing B] {ρ : MatRep G ι A} (a : ρ.Cont A) (φ : A →+* B) [IsLocalHom φ] :
    (ρ.map φ).Cont B := fun i j => (a i j).localHom φ

theorem Cont.pull (a : ρ.Cont A) {f : H →* G} (hf : Continuous f) : (ρ.pull f).Cont A := fun i j => (a i j).comp hf

theorem Cont.twist (a : ρ.Cont A) {χ : G →* Rˣ} (b : IsCont A fun g => (χ g : R)) : (ρ.twist χ).Cont A :=
  fun i j => b.mul (a i j)

theorem Cont.dual [IsTopologicalGroup G] (a : ρ.Cont A) : ρ.dual.Cont A := fun i j => (a j i).comp continuous_inv

theorem Cont.one : (1 : MatRep G ι R).Cont A := fun i j => .const ((1 : Matrix ι ι R) i j)

theorem Cont.ofChar {χ : G →* Rˣ} (b : IsCont A fun g => (χ g : R)) : (ofChar χ).Cont A := Cont.one.twist b

theorem Cont.of_isLocallyConstant [CompactSpace G] (a : IsLocallyConstant ρ) : ρ.Cont A :=
  fun i j => .of_isLocallyConstant (a.comp fun m => m i j)

theorem Cont.isCont (a : ρ.Cont A) : IsCont A ρ := IsCont.pi (X := ι → R) fun i => .pi fun j => a i j

theorem Cont.tensor (a : ρ.Cont A) {M : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    {f : T → G} (hf : Continuous f) {x : T → ι → M} (hx : IsCont A x) : IsCont A fun t => ρ.tensor M (f t) (x t) :=
  .pi fun i => .sum _ fun j _ => ((a i j).comp hf).smul (hx.apply j)

theorem Cont.orbit (a : ρ.Cont A) {M : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    (x : ι → M) : IsCont A fun g => ρ.tensor M g x := a.tensor continuous_id (.const x)

end MatRep

end ArtinSoluble
