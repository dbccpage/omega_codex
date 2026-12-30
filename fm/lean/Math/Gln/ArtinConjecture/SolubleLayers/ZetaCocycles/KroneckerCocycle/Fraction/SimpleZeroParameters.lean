import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
noncomputable section
open NumberField IsDedekindDomain Filter Topology Set
open scoped Matrix
namespace ArtinSoluble.Z.K.FrCM

theorem exists_semilinear {K K' V : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] (ι : K →+* K') (R : V → K' → Prop)
    (h : ∀ (c : K) a v a' v', R a v → R a' v' → R (c • a + a') (ι c * v + v')) (h0 : ∀ v, R 0 v → v = 0) :
    ∃ t : V →ₛₗ[ι] K', ∀ a v, R a v → v = t a := by
  by_cases z : R 0 0
  swap; · exact ⟨0, fun a v k => (z (by simpa using h (-1) _ _ _ _ k k)).elim⟩
  let := ι.toAlgebra
  let G : Submodule K (V × K') := ⟨⟨⟨{x | R x.1 x.2}, fun a b => by simpa using h 1 _ _ _ _ a b⟩, z⟩, fun c x a => by
    have := h c _ _ _ _ a z; rwa [add_zero, add_zero] at this⟩
  obtain ⟨s, hs⟩ := (LinearMap.fst K V K' ∘ₗ G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun x (e : x.1.1 = 0) => Subtype.ext (Prod.ext e (h0 _ (by rw [← e]; exact x.2))))
  exact ⟨⟨⟨fun a => (s a).1.2, by simp⟩, fun c a => by simp only [_root_.map_smul]; rfl⟩,
    fun a v k => (congrArg (·.1.2) (LinearMap.congr_fun hs ⟨(a, v), k⟩)).symm⟩

section
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {o : Fin d ≃ J} {M Z U : Set (J → ℂ)} {α : Frac J}
  {F : (J → ℂ) → ℂ} {a b : Fin d → (J → ℂ) → ℂ} {x : J → ℂ}

theorem den_mem (h : IsPres o M Z α U F a) (i) : a i ∈ natAlg M U := let ⟨_, e, _, r⟩ := h.reg; (r i).mem_natAlg e

theorem analytic (h : F ∈ natAlg M U) (hx : U ∈ 𝓝 x) : AnalyticAt ℂ F x := by
  induction h using Algebra.adjoin_induction with
  | mem F h =>
    obtain ⟨L, -, h | ⟨H, -, θ, m, v, e⟩⟩ := h
    · exact h.analyticAt hx
    · exact ((((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (m.1 x).fderiv).div (m.1 x)
        (e x (mem_of_mem_nhds hx)).1).congr (mem_of_superset hx fun z hz => (e z hz).2.symm)
  | algebraMap c => exact analyticAt_const (v := c)
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

theorem polar_zero (hF : AnalyticAt ℂ F x) {l} (ha : AnalyticAt ℂ (a l) x) (h : a l x ≠ 0) : Polar o F a x 0 := by
  let w i (z : J → ℂ) := (z - x) (o i) / a l z
  have hw i : AnalyticAt ℂ (w i) x :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) (o i)).analyticAt x).sub analyticAt_const).div ha h
  let E : Matrix (Fin d) (Fin d) ℂ := .of fun _ j => if j = l then 1 else 0
  refine ⟨0, 0, fun i j z => w i z * E i j,
    fun j z => (if j = o l then E.det else 0) * (F z / a l z * ∏ i ∈ Finset.univ.erase l, w i z),
    fun i j => (hw i).mul analyticAt_const,
    fun j => analyticAt_const.mul ((hF.div ha h).mul (Finset.analyticAt_fun_prod _ fun i _ => hw i)), by simp,
    (ha.continuousAt.eventually_ne h).mono fun z hz => ⟨by simp [E, w, hz], ?_⟩⟩
  rw [Matrix.det_mul_column, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  simp [show w l z = (z - x) (o l) / a l z from rfl]; ring

theorem eventually_pow (ha : ∃ L, tors L = M ∧ IsAff L U ∧ ∀ i, IsReg L U (a i))
    (hb : ∃ L, tors L = M ∧ IsAff L U ∧ ∀ i, IsReg L U (b i)) (h : ∀ z ∈ U, (∀ i, a i z = 0) → ∀ i, b i z = 0) :
    ∀ᶠ r : ℕ in atTop, ∃ C : Matrix (Fin d) (Fin d) ((J → ℂ) → ℂ), (∀ i j, C i j ∈ natAlg M U) ∧
      ∀ i, EqOn (b i ^ (r + 1)) ((C *ᵥ a) i) U := by
  obtain ⟨L, hL, hU, ha, hb⟩ : ∃ L, tors L = M ∧ IsAff L U ∧ (∀ i, IsReg L U (a i)) ∧ ∀ i, IsReg L U (b i) := by
    obtain ⟨L, e, hU, ha⟩ := ha
    obtain ⟨L', e', -, hb⟩ := hb
    have l := hU.choose_spec.1.lat.inf (e.trans e'.symm)
    exact ⟨L ⊓ L', by rw [tors_inf, e, e', inter_self], hU.mono l inf_le_left, fun i => (ha i).mono l inf_le_left,
      fun i => (hb i).mono l inf_le_right⟩
  let el {G} (h : IsReg L U G) : regRing L U := ⟨_, Algebra.subset_adjoin ⟨G, h, rfl⟩⟩
  have := hU.finiteType
  have : IsJacobsonRing (regRing L U) := isJacobsonRing_of_finiteType (A := ℂ)
  have key i : ∀ᶠ r : ℕ in atTop, el (hb i) ^ (r + 1) ∈ Ideal.span (range fun j => el (ha j)) := by
    obtain ⟨r, hr⟩ : el (hb i) ∈ (Ideal.span (range fun j => el (ha j))).radical := by
      rw [Ideal.radical_eq_jacobson]
      refine Ideal.mem_sInf.2 fun P ⟨le, _⟩ => ?_
      obtain ⟨φ, e⟩ := Model.exists_hom_aux (O := ℂ) (K := ℂ) Function.surjective_id P (by simp)
      obtain ⟨z, hz⟩ := hU.points φ
      simp only [hz] at e
      exact (e _).2 (h z z.2 (fun j => (e _).1 (le (Ideal.subset_span ⟨j, rfl⟩))) i)
    exact (eventually_ge_atTop r).mono fun s hs => Ideal.pow_mem_of_pow_mem _ hr (by omega)
  refine (eventually_all.2 key).mono fun r hr => ?_
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 (hr i)
  choose C hC e using fun i j => hU.mem_regRing.1 (c i j).2
  refine ⟨.of C, fun i j => (hC i j).mem_natAlg hL, fun i z hz => ?_⟩
  simpa [el, ← e, Matrix.mulVec, dotProduct] using (congrArg (·.1 ⟨z, hz⟩) (hc i)).symm
end

variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  (Z : Set (n → Af k)) (μ : ((n → Af k) → ℂ_[p]) → (Fin (dim k n) → (n → Af k) → ℂ_[p]) → ℂ_[p])

def IsChartGenericFibre (U : Set (n × X.Φ → ℂ)) : Prop := ∃ L, tors L = X.M n ∧ ∃ c : Chart X.ι L, Z ⊆ X.tube c ∧ U = c.gen
abbrev Par (a : Fin (dim k n) → (n × X.Φ → ℂ) → ℂ) : Prop := X.IsParam Z fun i => X.padicAvatar₂ (a i)
abbrev val (F : (n × X.Φ → ℂ) → ℂ) (a : Fin (dim k n) → (n × X.Φ → ℂ) → ℂ) : ℂ_[p] := μ (X.padicAvatar₂ F) fun i => X.padicAvatar₂ (a i)

structure IsStd (L : Submodule ℤ (n × X.Φ → ℂ)) (S : Set (n → Af k)) (U : Set (n × X.Φ → ℂ))
    (a : Fin (dim k n) → (n × X.Φ → ℂ) → ℂ) : Prop where
  subset : S ⊆ Z
  compact : IsCompact S
  isOpen : IsOpen S
  tors : tors L = X.M n
  nb : IsChartGenericFibre X Z U
  aff : IsAff L U
  reg : ∀ i, IsReg L U (a i)
  param : Par X Z a
  zeros : emb X.Φ '' (X.co ⁻¹' S) = {z | z ∈ U ∧ ∀ i, a i z = 0}
  simple : ∃ s : Finset _, emb X.Φ '' (X.co ⁻¹' S) = {z | ∃ x ∈ s, z - x ∈ L} ∧
    ∀ x ∈ s, LinearIndependent ℂ fun i => fderiv ℂ (a i) x

variable {X Z μ} {L : Submodule ℤ (n × X.Φ → ℂ)} {U U' : Set (n × X.Φ → ℂ)} {S S' : Set (n → Af k)}
  {F F' : (n × X.Φ → ℂ) → ℂ} {a b G : Fin (dim k n) → (n × X.Φ → ℂ) → ℂ} {φ : (n → Af k) → ℂ}

theorem tsupport_subset (h : IsSchwartz Z φ) : tsupport φ ⊆ Z :=
  (h.const.isOpen_fiber 0).isClosed_compl.closure_subset.trans fun x => not_imp_comm.1 (h.zero x)

theorem periodic (h : IsSchwartz Z φ) : {t | ∀ x, φ (x + t) = φ x} ∈ 𝓝 0 := by
  have : ∀ᶠ t in 𝓝 0, ∀ x ∈ tsupport φ, φ (x + t) = φ x := IsCompact.eventually_forall_of_forall_eventually h.compact fun x _ =>
    ((h.const.comp_continuous (continuous_snd.add continuous_fst)).prodMk (h.const.comp_continuous continuous_snd)
      {v | v.1 = v.2}).mem_nhds (by simp)
  filter_upwards [this, (continuous_neg.tendsto' _ _ neg_zero).eventually this] with t h1 h2 x
  by_cases e : φ (x + t) = 0
  · by_contra ne; exact ne (h1 x (subset_tsupport _ fun e' => ne (e.trans e'.symm)))
  · simpa using (h2 _ (subset_tsupport _ e)).symm

variable (X) in
theorem dense_co : DenseRange (X.co (n := n)) :=
  DenseRange.piMap (f := fun (_ : n) (x : k) => X.b⁻¹.val * algebraMap k (Af k) x) fun _ =>
    X.b⁻¹.mulLeft.surjective.denseRange.comp denseRange_algebraMap (continuous_const_mul _)

theorem isOpen_fin (h : X.IsFin Z) : IsOpen Z := by
  obtain ⟨Z, -, o, rfl⟩ := h
  exact isOpen_iff_forall_mem_open.2 fun x ⟨z, hz, e⟩ =>
    ⟨(· - (x - z)) ⁻¹' Z, fun y hy => ⟨_, hy, by simpa⟩, o.preimage (continuous_sub_right _), by simpa⟩

theorem subset_tube (h : X.IsFin Z) {c : Chart X.ι L} (hc : ∀ x, X.co x ∈ Z → emb X.Φ x ∈ c.tube) : Z ⊆ X.tube c :=
  ((dense_co X).subset_closure_image_preimage_of_isOpen (isOpen_fin h)).trans (closure_mono (image_mono hc))

theorem IsChartGenericFibre.inter (hZ : X.IsFin Z) : IsChartGenericFibre X Z U → IsChartGenericFibre X Z U' → IsChartGenericFibre X Z (U ∩ U') := by
  rintro ⟨L, e, c, h, rfl⟩ ⟨L', e', c', h', rfl⟩
  have l := c.pol.lat.inf (e.trans e'.symm)
  have t : tors (L ⊓ L') = X.M n := by rw [tors_inf, e, e', inter_self]
  refine ⟨_, t, (c.down l inf_le_left).mul (c'.down l inf_le_right), subset_tube hZ fun x hx => ?_, by simp⟩
  rw [Chart.tube_mul, c.tube_down _ _ (t.trans e.symm), c'.tube_down _ _ (t.trans e'.symm)]
  exact ⟨(CMTypeData.co_mem_tube e c x).1 (h hx), (CMTypeData.co_mem_tube e' c' x).1 (h' hx)⟩

theorem IsChartGenericFibre.move [DecidableEq n] (N : IsChartGenericFibre X Z U') {α} (h : IsPres (X.ord n) (X.M n) (emb X.Φ '' (X.co ⁻¹' S)) α U F a)
    (lU : U' ⊆ U) (lS : S ⊆ S') (lZ : S' ⊆ Z) : IsPres (X.ord n) (X.M n) (emb X.Φ '' (X.co ⁻¹' S')) α U' F a := by
  obtain ⟨L, e, c, hc, rfl⟩ := N
  obtain ⟨L', e', hU, r⟩ := h.reg
  have l := c.pol.lat.inf (e.trans e'.symm)
  have le := image_mono (f := emb X.Φ) (preimage_mono (f := X.co) lS)
  have sub : emb X.Φ '' (X.co ⁻¹' S') ⊆ c.gen :=
    image_subset_iff.2 fun x hx => c.tube_subset_gen ((CMTypeData.co_mem_tube e c x).1 (hc (lZ hx)))
  refine ⟨⟨L ⊓ L', by rw [tors_inf, e, e', inter_self], c.isAff.mono l inf_le_left, fun i => ((r i).subset lU).mono l inf_le_right⟩,
    natAlg_anti lU h.mem, sub, fun z hz e => le (h.zeros z (lU hz) e), fun x hx => ?_, fun x hx => h.support x fun m => hx (le m)⟩
  refine (em _).elim (h.polar x) fun m => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (h.zeros x (lU (sub hx))) m)
  have nb := hU.isOpen.mem_nhds (lU (sub hx))
  rw [h.support x m]
  exact polar_zero (analytic h.mem nb) ((r i).analyticAt nb) hi

section
variable (hL : tors L = X.M n) {c : Chart X.ι L} (hc : Z ⊆ X.tube c) (hF : F ∈ natAlg (X.M n) c.gen) {f : (n → Af k) → ℂ_[p]}
include hL hc hF

theorem mem_stalk' (e : EqOn f (X.padicAvatar₂ F) (X.tube c)) : f ∈ X.stalk ⊤ Z := by
  refine ⟨_, ⟨L, hL, c, rfl⟩, hc, fun ε hε => ?_, fun _ _ => trivial⟩
  obtain ⟨L', hL', c', G, hG, le, h⟩ := CMTypeData.isLimit_tube_avatar hL c hF ε hε
  exact ⟨L', hL', c', G, hG, fun x hx => le hx.1, fun x hx => by rw [e hx.1]; exact h x hx.1⟩

theorem mem_stalk : X.padicAvatar₂ F ∈ X.stalk ⊤ Z := mem_stalk' hL hc hF fun _ _ => rfl

theorem val_eq (hμ : X.IsResidue Z μ) (P : Par X Z a) (e : EqOn f (X.padicAvatar₂ F) (X.tube c)) :
    val X μ F a = μ f fun i => X.padicAvatar₂ (a i) := by
  have z (x) (hx : x ∈ X.tube c) : ((-1 : ℂ_[p]) • X.padicAvatar₂ F + f) x = 0 := by simp [e hx]
  have := hμ.bound _ P _ (mem_stalk' hL hc (zero_mem _) fun x hx => (z x hx).trans (by
    obtain ⟨v, h, -⟩ := CMTypeData.exists_hom_eq_avatar hL c hx
    exact v.map_zero.symm.trans (h 0))) 0 le_rfl ⟨_, ⟨L, hL, c, rfl⟩, hc, fun x hx => norm_le_zero_iff.2 (z x hx.1)⟩
  rwa [hμ.linear _ P _ (mem_stalk hL hc hF) _ (mem_stalk' hL hc hF e), norm_le_zero_iff, neg_one_mul, neg_add_eq_zero] at this
end

theorem IsChartGenericFibre.param_pow (N : IsChartGenericFibre X Z U) (ha : ∀ i, a i ∈ natAlg (X.M n) U) (P : Par X Z a) (r : ℕ) :
    Par X Z fun i => a i ^ (r + 1) := by
  obtain ⟨L, hL, c, hc, rfl⟩ := N
  obtain ⟨-, T, hT, le, P⟩ := P
  refine ⟨fun i => mem_stalk hL hc (pow_mem (ha i) _), _, hT.inter ⟨L, hL, c, rfl⟩, subset_inter le hc, fun x hx => ?_⟩
  obtain ⟨v, h, -⟩ := CMTypeData.exists_hom_eq_avatar hL c hx.1.2
  have e i : X.padicAvatar₂ (a i ^ (r + 1)) x = X.padicAvatar₂ (a i) x ^ (r + 1) := by
    have := v.map_pow ⟨_, ha i⟩ (r + 1); rwa [h, h] at this
  simpa only [e, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) r.add_one_ne_zero,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) r.add_one_ne_zero] using P x ⟨hx.1.1, hx.2⟩

theorem IsChartGenericFibre.linear (N : IsChartGenericFibre X Z U) (hμ : X.IsResidue Z μ) (P : Par X Z a) (hF : F ∈ natAlg (X.M n) U)
    (hF' : F' ∈ natAlg (X.M n) U) (r : ℂ) : val X μ (r • F + F') a = X.ι r * val X μ F a + val X μ F' a := by
  obtain ⟨L, hL, c, hc, rfl⟩ := N
  refine (val_eq hL hc (add_mem (Subalgebra.smul_mem _ hF r) hF') hμ P fun x hx => ?_).trans
    (hμ.linear _ P _ (mem_stalk hL hc hF) _ (mem_stalk hL hc hF') _)
  obtain ⟨v, h, e, -⟩ := CMTypeData.exists_hom_eq_avatar hL c hx
  have := h (algebraMap ℂ _ r * ⟨F, hF⟩ + ⟨F', hF'⟩)
  rwa [v.map_add, v.map_mul, e, h, h] at this

theorem avatar_sum_mul_eqOn (hL : tors L = X.M n) {c : Chart X.ι L} (hF : F ∈ natAlg (X.M n) c.gen)
    (hG : ∀ i, G i ∈ natAlg (X.M n) c.gen) (ha : ∀ i, a i ∈ natAlg (X.M n) c.gen) (s : Finset _)
    (e : EqOn F (∑ i ∈ s, G i * a i) c.gen) : EqOn (∑ i ∈ s, X.padicAvatar₂ (G i) * X.padicAvatar₂ (a i)) (X.padicAvatar₂ F) (X.tube c) := by
  intro x hx
  obtain ⟨v, h, -, z⟩ := CMTypeData.exists_hom_eq_avatar hL c hx
  have := z (∑ i ∈ s, ⟨_, hG i⟩ * ⟨_, ha i⟩ - ⟨F, hF⟩) fun y hy => by simp [e hy]
  rw [v.map_sub, map_sum, sub_eq_zero] at this
  simp only [v.map_mul] at this
  simpa [h] using this

theorem det_sub {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] (S : Subalgebra ℂ A) {F : A} (hF : F ∈ S) {d : ℕ}
    (C : Matrix (Fin d) (Fin d) A) (hC : ∀ i j, C i j ∈ S) : F * C.det ∈ S ∧
    ∀ (T : Type) (f : A → T → B) (x : T) (v : S →+* B), (∀ G, v G = f G.1 x) → (f F * (C.map f).det) x = f (F * C.det) x := by
  let D : Matrix (Fin d) (Fin d) S := .of fun i j => ⟨_, hC i j⟩
  rw [show C.det = D.det.1 from (S.val.map_det D).symm]
  refine ⟨mul_mem hF D.det.2, fun T f x v h => Eq.trans ?_ (h (⟨F, hF⟩ * D.det))⟩
  rw [v.map_mul, v.map_det, h]
  exact congrArg (f F x * ·) (((Pi.evalRingHom (fun _ => B) x).map_det _).trans
    (congrArg Matrix.det (Matrix.ext fun i j => (h (D i j)).symm)))

theorem IsChartGenericFibre.transform (N : IsChartGenericFibre X Z U) (hμ : X.IsResidue Z μ) (P : Par X Z a) (Q : Par X Z b) (ha : ∀ i, a i ∈ natAlg (X.M n) U)
    (hb : ∀ i, b i ∈ natAlg (X.M n) U) (hF : F ∈ natAlg (X.M n) U) (C : Matrix _ _ ((n × X.Φ → ℂ) → ℂ))
    (hC : ∀ i j, C i j ∈ natAlg (X.M n) U) (e : ∀ i, EqOn (b i) ((C *ᵥ a) i) U) : val X μ (F * C.det) b = val X μ F a := by
  obtain ⟨L, hL, c, hc, rfl⟩ := N
  obtain ⟨m, H⟩ := det_sub (B := ℂ_[p]) _ hF C hC
  rw [val_eq (f := X.padicAvatar₂ F * (C.map X.padicAvatar₂).det) hL hc m hμ Q]
  · refine hμ.transform _ _ P Q _ (mem_stalk hL hc hF) (C.map X.padicAvatar₂) (fun i j => mem_stalk hL hc (hC i j))
      ⟨_, ⟨L, hL, c, rfl⟩, hc, fun x hx i => ?_⟩
    rw [← avatar_sum_mul_eqOn hL (hb i) (hC i) ha .univ (e i) hx.1]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  intro x hx
  obtain ⟨v, h, -⟩ := CMTypeData.exists_hom_eq_avatar hL c hx
  exact H _ X.padicAvatar₂ x v h

theorem IsChartGenericFibre.ideal (N : IsChartGenericFibre X Z U) (hμ : X.IsResidue Z μ) (P : Par X Z a) (ha : ∀ i, a i ∈ natAlg (X.M n) U)
    (hF : F ∈ natAlg (X.M n) U) (hG : ∀ i, G i ∈ natAlg (X.M n) U) (e : EqOn F (∑ i, G i * a i) U) : val X μ F a = 0 := by
  let l : natAlg (X.M n) U →+ ℂ_[p] := .mk' (fun F => val X μ F.1 a) fun F F' => by simpa using N.linear hμ P F.2 F'.2 1
  have m i := mul_mem (hG i) (ha i)
  have := map_sum l (fun i => ⟨_, m i⟩) .univ
  simp only [l, AddMonoidHom.mk'_apply, AddSubmonoidClass.coe_finset_sum] at this
  clear l
  obtain ⟨L, hL, c, hc, rfl⟩ := N
  have s := sum_mem (t := .univ) fun i _ => m i
  rw [val_eq hL hc hF hμ P (avatar_sum_mul_eqOn hL hF hG ha _ e), ← val_eq hL hc s hμ P (avatar_sum_mul_eqOn hL s hG ha _ fun _ _ => rfl), this]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [val_eq hL hc (m i) hμ P (avatar_sum_mul_eqOn hL (m i) hG ha {i} fun _ _ => by simp), Finset.sum_singleton, mul_comm]
  exact hμ.ideal _ P _ (mem_stalk hL hc (hG i)) i

theorem IsChartGenericFibre.vanish (N : IsChartGenericFibre X Z U) (hμ : X.IsResidue Z μ) (P : Par X Z a) (ha : ∀ i, a i ∈ natAlg (X.M n) U)
    (hF : F ∈ natAlg (X.M n) U) (hG : ∀ i, G i ∈ natAlg (X.M n) U) {r : ℕ}
    (e : EqOn (F * ∏ i, a i ^ r) (∑ i, G i * a i ^ (r + 1)) U) : val X μ F a = 0 := by
  have Q := N.param_pow ha P r
  have m (r : ℕ) i := pow_mem (ha i) r
  rw [← N.transform hμ P Q ha (m _) hF (.diagonal fun i => a i ^ r)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [m r i, zero_mem _])
    (fun i z _ => by rw [Matrix.mulVec_diagonal, pow_succ]), Matrix.det_diagonal]
  exact N.ideal hμ Q (m _) (mul_mem hF (prod_mem fun i _ => m r i)) hG e

theorem params (hL : X.IsLevel L) : ∃ (c : Chart X.ι L) (t : n × X.Φ → (n × X.Φ → ℂ) → ℂ), 0 ∈ c.tube ∧ (∀ i, c.IsFn (t i)) ∧
    (∀ z ∈ c.gen, (∀ i, t i z = 0) ↔ z ∈ L) ∧ (∀ z ∈ L, LinearIndependent ℂ fun i => fderiv ℂ (t i) z) ∧
    ∀ x, emb X.Φ x ∈ c.tube → (∀ i, ‖X.ι (t i (emb X.Φ x))‖ < 1) → X.IsConn L x := by
  obtain ⟨c, t, h0, ht, li, sp⟩ := X.exists_params hL.lat hL.tors (x := 0) ⟨0, _root_.map_zero _⟩
  have g0 := c.tube_subset_gen h0
  have per (i) {l} (hl : l ∈ L) (z) (hz : z ∈ c.gen) : t i (z + l) = t i z :=
    (ht i).1.isReg.periodic hl hz ((c.isAff.add_mem_iff hl).2 hz)
  have key w (d : Chart X.ι L) (hc : w ∈ Model.pts c) (hd : w ∈ Model.pts d) (ne : 0 ∉ d.gen) : ∃ G, w ∈ Model.nz X.ι G ∧
      ∃ g : n × X.Φ → _, (∀ i, c.IsFn (g i)) ∧ ∀ z ∈ c.gen, G z = ∑ i, g i z * t i z := by
    obtain ⟨G, hG, hw, le⟩ := (Model.isGood X hL.tors).principal hc hd
    have : G 0 = 0 := by_contra fun h => ne (@le (.inl 0) ⟨g0, h⟩)
    exact ⟨G, hw, by simpa only [this, zero_add] using sp c subset_rfl subset_rfl h0 G hG⟩
  refine ⟨c, t, h0, fun i => (ht i).1, fun z hz => ⟨fun e => by_contra fun ne => ?_, fun hl i => ?_⟩, fun z hl => ?_,
    fun x hx e => by_contra fun ne => ?_⟩
  · obtain ⟨d, -, h1, h2⟩ := X.exists_chart hL ∅ {0} {z} (by simp) (by simpa)
    obtain ⟨G, h, g, -, eg⟩ := key (.inl z) d hz (h1 z (by simp)) (by simpa using h2)
    exact h (by simp [eg z hz, e])
  · simpa [(ht i).2] using per i hl 0 g0
  · have e i : fderiv ℂ (t i) z = fderiv ℂ (t i) 0 := by
      have : (fun y => t i (y + z)) =ᶠ[𝓝 0] t i := mem_of_superset (c.isAff.isOpen.mem_nhds g0) (per i hl)
      rw [← this.fderiv_eq, fderiv_comp_add_right, zero_add]
    simpa only [e] using li
  · obtain ⟨d, h1, -, h2⟩ := X.exists_chart hL {x} {0} ∅ (by simpa) (by simp)
    obtain ⟨G, h, g, hg, eg⟩ := key (.inr _) d hx (h1 x (by simp)) (by simpa using h2)
    refine LT.lt.ne ?_ (h : ‖X.ι (G _)‖ = 1)
    rw [eg _ (c.tube_subset_gen hx), map_sum]
    refine Finset.sum_induction _ (‖·‖ < 1) (fun _ _ a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b))
      (by simp) fun i _ => ?_
    rw [X.ι.map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((hg i).norm_le hx) (norm_nonneg _) (e i)

theorem exists_sub {m : k} (hm : m ≠ 0) : ∃ Λ : Submodule (𝓞 k) (n → Af k),
    IsCompact (Λ : Set (n → Af k)) ∧ IsOpen (Λ : Set (n → Af k)) ∧ box univ 0 m = (Λ : Set (n → Af k)) := by
  have e (x : n → Af k) : x ∈ box univ 0 m ↔ ∀ i w, Valued.v (x i w) ≤ w.valuation k m :=
    forall₂_congr fun i w => by rw [show (0 : n → Af k) i w = 0 from rfl]; simp
  refine ⟨⟨⟨⟨box univ 0 m, fun {x y} a b => (e _).2 fun i w => ?_⟩, by simp [box]⟩, fun c x a => (e _).2 fun i w => ?_⟩,
    isCompact_box _ _, (isClopen_box _ _ hm).2, rfl⟩
  · exact Valued.v.map_add_le ((e x).1 a i w) ((e y).1 b i w)
  · rw [Pi.smul_apply, Algebra.smul_def]
    refine (Valued.v.map_mul (algebraMap (𝓞 k) (Af k) c w) (x i w)).trans_le (mul_le_of_le_one_of_le ?_ ((e x).1 a i w))
    exact w.coe_mem_adicCompletionIntegers (K := k) c

theorem exists_std (hZ : X.IsFin Z) (hS : IsCompact S') (le : S' ⊆ Z) {N : Set (n → Af k)} (hN : N ∈ 𝓝 0) :
    ∃ L S U a, IsStd X Z L S U a ∧ S' ⊆ S ∧ ∀ x, emb X.Φ x ∈ L → X.co x ∈ N := by
  classical
  have ⟨Z₀, c₀, o₀, eZ⟩ := hZ
  obtain ⟨m, hm, big⟩ := exists_subset_box (c₀.union hS)
  obtain ⟨Λ₁, c₁, o₁, e⟩ := exists_sub (n := n) (m := (m : k)⁻¹) (by simpa)
  rw [e] at big
  obtain ⟨V, hV, add⟩ := compact_open_separated_add_right c₀ o₀ subset_rfl
  obtain ⟨m, hm, small⟩ := (hasBasis_box 0).mem_iff.1 (inter_mem hV (inter_mem hN (o₁.mem_nhds Λ₁.zero_mem)))
  obtain ⟨Λ₂, c₂, o₂, e⟩ := exists_sub (n := n) (m := (m : k)) (by simpa)
  rw [e] at small
  have st {x y} (h : y - x ∈ Λ₂) (hx : x ∈ Z) : y ∈ Z := by
    obtain ⟨z, hz, e⟩ := eZ.le hx
    exact eZ.ge ⟨_, add (add_mem_add hz (small h).1), by rwa [show y - (z + (y - x)) = x - z by abel]⟩
  have st' {x y} (h : y - x ∈ Λ₂) : y ∈ Z → x ∈ Z := st (sub_mem_comm_iff.1 h)
  have cl : IsClosed Z := ⟨isOpen_iff_forall_mem_open.2 fun x hx =>
    ⟨(· - x) ⁻¹' Λ₂, fun y h hy => hx (st' h hy), o₂.preimage (continuous_sub_right x), by simp⟩⟩
  obtain ⟨L₁, l₁, m₁, k₁⟩ := X.exists_level Λ₁ c₁ o₁
  obtain ⟨L, l, m₂, k₂⟩ := X.exists_level Λ₂ c₂ o₂
  have rat {L : Submodule ℤ (n × X.Φ → ℂ)} (l : X.IsLevel L) {z} (h : z ∈ L) : z ∈ X.M n := l.tors ▸ mem_tors h
  have lL : L ≤ L₁ := fun z h => by obtain ⟨x, rfl⟩ := rat l h; exact (m₁ x).2 (small ((m₂ x).1 h)).2.2
  have sub {x y} : emb X.Φ x - emb X.Φ y ∈ L ↔ X.co x - X.co y ∈ Λ₂ := by simpa using m₂ (x - y)
  obtain ⟨R, hR, rep⟩ : ∃ R : Finset (n → k), (∀ r ∈ R, X.co r ∈ Λ₁) ∧ ∀ z ∈ Λ₁, ∃ r ∈ R, z - X.co r ∈ Λ₂ := by
    obtain ⟨R, h1, h2, h3⟩ := c₁.elim_finite_subcover_image (b := X.co ⁻¹' Λ₁) (c := fun r => (· - X.co r) ⁻¹' Λ₂)
      (fun r _ => o₂.preimage (continuous_sub_right _)) fun z hz => by
        obtain ⟨r, hr⟩ := (dense_co X).exists_mem_open (o₂.preimage (continuous_sub_left z)) ⟨z, by simp⟩
        exact mem_iUnion₂.2 ⟨r, by simpa using Λ₁.sub_mem hz (small hr).2.2, hr⟩
    exact ⟨h2.toFinset, fun r hr => h1 (by simpa using hr), fun z hz => by simpa using h3 hz⟩
  have conn {x y} (h : X.IsConn L (x - y)) (hx : X.co x ∈ Z) : X.co y ∈ Z := by
    obtain ⟨t, ht, e⟩ := (k₂ _).1 h
    obtain ⟨z, hz, e'⟩ := eZ.le hx
    refine st' (y := X.co y + t) (by simpa) (eZ.ge ⟨z, hz, ?_⟩)
    rw [show X.co y + t - z = X.co x - z - (X.co (x - y) - t) by rw [_root_.map_sub]; abel]
    exact fun i w hw => (congrArg₂ (· - ·) (e' i w hw) (e i w hw)).trans (sub_self _)
  have rep' {x} (h : X.IsConn L₁ x) : ∃ r ∈ R, X.IsConn L (x - r) ∧ X.IsConn L (r - x) := by
    obtain ⟨z, hz, e⟩ := (k₁ x).1 h
    obtain ⟨r, hr, m⟩ := rep z hz
    have := (k₂ (x - r)).2 ⟨_, m, by simpa⟩
    exact ⟨r, hr, this, fun w hw => (this w hw).imp fun a h =>
      ⟨h.1, by rw [← neg_sub, smul_neg, _root_.map_neg]; exact neg_mem h.2⟩⟩
  obtain ⟨d₁, t, h0, ht, zero, li, disc⟩ := params l₁
  obtain ⟨d, hA, -, hB⟩ := X.exists_chart l (R.filter (X.co · ∈ Z)) (R.filter (X.co · ∉ Z)) ∅
    (fun a ha b hb h => (Finset.mem_filter.1 hb).2 (conn h (Finset.mem_filter.1 ha).2)) (by simp)
  simp only [Finset.mem_filter, and_imp, not_imp_not] at hA hB
  obtain ⟨c, eg, et⟩ : ∃ c : Chart X.ι L, c.gen = d₁.gen ∩ d.gen ∧ c.tube = d₁.tube ∩ d.tube :=
    ⟨(d₁.down l.lat lL).mul d, by simp, by rw [Chart.tube_mul, d₁.tube_down _ _ (l.tors.trans l₁.tors.symm)]⟩
  have tb (x) (hx : X.co x ∈ Z) : emb X.Φ x ∈ c.tube := by
    have h := (k₁ x).2 (let ⟨z, hz, e⟩ := eZ.le hx; ⟨z, big (.inl hz), e⟩)
    obtain ⟨r, hr, e, -⟩ := rep' h
    exact et.ge ⟨(CMTypeData.IsConn.congr X l₁ d₁ (x := 0) (by simpa) (by simpa)).1, (e.congr X l d (hA r hr (conn e hx))).1⟩
  have hc := subset_tube hZ tb
  have reg i : IsReg L c.gen (t i) := ((ht i).isReg.subset (eg ▸ inter_subset_left)).mono l.lat lL
  have nat i := (reg i).mem_natAlg l.tors
  refine ⟨L, Z ∩ Λ₁, c.gen, fun i => t (X.ord n i), ⟨inter_subset_left, c₁.inter_left cl, (isOpen_fin hZ).inter o₁, l.tors,
    ⟨L, l.tors, c, hc, rfl⟩, c.isAff, fun i => reg _, ⟨fun i => mem_stalk l.tors hc (nat _), _, ⟨L, l.tors, c, rfl⟩, hc, ?_⟩,
    Set.ext fun z => ⟨?_, ?_⟩, (R.filter (X.co · ∈ Z)).image (emb X.Φ), Set.ext fun z => ⟨?_, ?_⟩, ?_⟩,
    fun x hx => ⟨le hx, big (.inr hx)⟩, fun x h => (small ((m₂ x).1 h)).2.1⟩
  · have C i {B : Set ℝ} (h : IsClosed B) :=
      (CMTypeData.isLimit_tube_avatar l.tors c (nat i)).continuousOn.norm.preimage_isClosed_of_isClosed isClosed_closure h
    have av i {y} (hy : emb X.Φ y ∈ c.tube) := congrArg norm (CMTypeData.avatar_co_eq_of_isReg l.tors c l.tors (reg i) hy)
    have mem y := (CMTypeData.co_mem_tube l.tors c y).2
    refine fun x hx => ⟨fun i => (closure_minimal (image_subset_iff.2 fun y hy => ?_) (C (X.ord n i) (isClosed_Iic (a := 1))) hx.1).2,
      fun ne => ?_⟩
    · exact ⟨mem y hy, (av _ hy).trans_le ((ht _).norm_le (et.le hy).1)⟩
    refine (mem_iUnion.1 ((closure_minimal (image_subset_iff.2 fun y hy => ?_) (cl.union (isClosed_iUnion_of_finite fun i =>
      C (X.ord n i) (isClosed_singleton (x := 1)))) hx.1).resolve_left ne)).imp fun i h => h.2
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨r, hr, -, e⟩ := rep' (disc y (et.le hy).1 ((X.ord n).surjective.forall.2 fun i =>
      ((ht _).norm_le (et.le hy).1).lt_of_ne fun e => h (mem_iUnion.2 ⟨i, mem y hy, (av _ hy).trans e⟩)))
    exact conn e (hB r hr (d.tube_subset_gen (e.congr X l d (et.le hy).2).1))
  · rintro ⟨x, hx, rfl⟩
    have := c.tube_subset_gen (tb x hx.1)
    exact ⟨this, fun i => (zero _ (eg.le this).1).2 ((m₁ x).2 hx.2) _⟩
  · rintro ⟨hz, e⟩
    have h := (zero z (eg.le hz).1).1 ((X.ord n).surjective.forall.2 e)
    obtain ⟨x, rfl⟩ := rat l₁ h
    obtain ⟨r, hr, m⟩ := rep _ ((m₁ x).1 h)
    exact ⟨x, ⟨st m (hB r hr ((d.isAff.add_mem_iff (sub.2 m)).1 (by simpa using (eg.le hz).2))), (m₁ x).1 h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr, m⟩ := rep _ hx.2
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hr, st' m hx.1⟩), sub.2 m⟩
  · simp only [Finset.mem_image, Finset.mem_filter]
    rintro ⟨_, ⟨r, hr, rfl⟩, m⟩
    have h : z ∈ L₁ := by simpa using add_mem (lL m) ((m₁ r).2 (hR r hr.1))
    obtain ⟨x, rfl⟩ := rat l₁ h
    exact ⟨x, ⟨st (sub.1 m) hr.2, (m₁ x).1 h⟩, rfl⟩
  · exact Finset.forall_mem_image.2 fun r hr => (li _ ((m₁ r).2 (hR r (Finset.mem_filter.1 hr).1))).comp _ (X.ord n).injective

end ArtinSoluble.Z.K.FrCM
