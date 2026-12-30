import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Depth.RegularSequences
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.IntegralThetaNorm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Jets
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.Heisenberg
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.Z.K.Depth
variable {J I : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {U U' : Set (J → ℂ)} {H : Matrix J J ℂ} {θ θ' f G : (J → ℂ) → ℂ} {x : J → ℂ}

theorem wronski (h : θ ∈ theta L H) (h' : θ' ∈ theta L H) (v) :
    (fun z => fderiv ℂ θ' z v) * θ - (fun z => fderiv ℂ θ z v) * θ' ∈ theta L (H + H) := by
  have an {θ} (h : θ ∈ theta L H) (z) : AnalyticAt ℂ (fun z => fderiv ℂ θ z v) z :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (h.1 z).fderiv
  refine ⟨fun z => ((an h' z).mul (h.1 z)).sub ((an h z).mul (h'.1 z)), fun a ha => ?_⟩
  obtain ⟨E, dE, e⟩ : ∃ E : (J → ℂ) → ℂ, Differentiable ℂ E ∧ ∀ θ, shift H a θ = E * fun z => θ (z + a) :=
    ⟨shift H a fun _ => 1, fun z => (Model.analytic_shift (fun _ => analyticAt_const) z).differentiableAt, fun θ => by ext; simp [shift_apply]⟩
  have key {θ} (h : θ ∈ theta L H) (z) : θ z = E z * θ (z + a) ∧
      fderiv ℂ θ z v = E z * fderiv ℂ θ (z + a) v + θ (z + a) * fderiv ℂ E z v := by
    have k := (h.2 a ha).symm.trans (e θ)
    refine ⟨congrFun k z, ?_⟩
    conv_lhs => rw [k, fderiv_mul (dE z) ((differentiableAt_comp_add_right a).2 (h.1 _).differentiableAt), fderiv_comp_add_right]
    rfl
  ext z
  simp only [map_sub, shift_mul, e, Pi.sub_apply, Pi.mul_apply]
  rw [(key h z).1, (key h z).2, (key h' z).1, (key h' z).2]; ring

theorem isReg_fderiv (hU : IsOpen U) (h : IsReg L U G) (v) : IsReg L U fun z => fderiv ℂ G z v := by
  obtain ⟨H, pol, a, ha, b, hb, e⟩ := id h
  refine ⟨_, pol.add pol, _, mul_mem_theta ha ha, _, wronski ha hb v, fun z m => ⟨mul_ne_zero (e z m).1 (e z m).1, ?_⟩⟩
  have k : b =ᶠ[𝓝 z] G * a := (hU.eventually_mem m).mono fun z m => by simp [e z m]
  have := (e z m).1
  simp only [Pi.sub_apply, Pi.mul_apply, k.fderiv_eq, k.eq_of_nhds,
    fderiv_mul (h.analyticAt (hU.mem_nhds m)).differentiableAt (ha.1 z).differentiableAt]
  simp; field_simp; ring

theorem frac_eq {f G a b θ : ℂ} {m n : ℕ} (h : θ ≠ 0) (hf : f = a / θ ^ m) (hG : a * θ ≠ 0 → G = b / (a * θ) ^ n) :
    f ^ (n + 1) * G = b * a / θ ^ (n * (m + 1) + m) := by
  by_cases a0 : a = 0
  · simp [hf, a0]
  rw [hf, hG (mul_ne_zero a0 h), div_pow, mul_pow]; field_simp; ring

theorem form_eq (m n : ℕ) : (n * (m + 1) + m) • H = n • (m • H + H) + m • H := by module

theorem principal (hU : IsAff L U) (h : IsReg L U f) : ∃ U', IsAff L U' ∧ (∀ z, z ∈ U' ↔ z ∈ U ∧ f z ≠ 0) ∧
    ∀ G, IsReg L U' G → ∃ n : ℕ, IsReg L U (f ^ n * G) := by
  obtain ⟨H, pol, θ, hθ, rfl⟩ := hU
  obtain ⟨m, a, ha, e⟩ := (pol.isReg_iff hθ).1 h
  have pol' := Model.Params.pol_add pol m
  refine ⟨_, ⟨_, pol', _, mul_mem_theta ha hθ, rfl⟩, fun z => by by_cases k : θ z = 0 <;> simp [k, e], fun G k => ?_⟩
  obtain ⟨n, b, hb, e'⟩ := (pol'.isReg_iff (mul_mem_theta ha hθ)).1 k
  exact ⟨n + 1, (pol.isReg_iff hθ).2 ⟨n * (m + 1) + m, b * a, by rw [form_eq]; exact mul_mem_theta hb ha,
    fun z k => frac_eq k (e z k) (e' z)⟩⟩

theorem exists_sub (hU : IsAff L U) (hU' : IsAff L U') (m : x ∈ U ∩ U') : ∃ f, IsReg L U f ∧ f x ≠ 0 ∧ ∀ z, f z ≠ 0 → z ∈ U' := by
  obtain ⟨H, pol, θ, hθ, rfl⟩ := hU
  obtain ⟨H', pol', θ', hθ', rfl⟩ := hU'
  obtain ⟨n, hn⟩ := Model.Params.exists_pol pol pol'
  obtain ⟨g, hg, g0⟩ := Th.exists_ne_zero hn x
  exact ⟨g * θ' / θ ^ n, (pol.isReg_iff hθ).2 ⟨n, g * θ', by simpa only [sub_add_cancel] using mul_mem_theta hg hθ', fun _ _ => rfl⟩,
    div_ne_zero (mul_ne_zero g0 m.2) (pow_ne_zero n m.1), fun z k e => k (by simp [e])⟩

abbrev regularFunctionRing (hU : IsAff L U) : Subring ((J → ℂ) → ℂ) := (Variety.regAlg hU).toSubring

def res (hU : IsAff L U) : regularFunctionRing hU →+* regRing L U :=
  ((RingHom.pi fun z : U => Pi.evalRingHom _ z.1).comp (regularFunctionRing hU).subtype).codRestrict _ fun G => hU.mem_regRing.2 ⟨G, G.2, rfl⟩

theorem res_surj (hU : IsAff L U) : Function.Surjective (res hU) := fun g =>
  let ⟨G, h, e⟩ := hU.mem_regRing.1 g.2; ⟨⟨G, h⟩, Subtype.ext e⟩

theorem dep_aff (hU : IsAff L U) (x : U) (ε : regRing L U →+* ℂ) (hε : ∀ g, ε g = g.1 x) : Dep (RingHom.ker ε) (Fintype.card J) ⊥ := by
  classical
  have := hU.finiteType
  have := Algebra.FiniteType.isNoetherianRing ℂ (regRing L U)
  obtain ⟨D, hD⟩ : ∃ D : J → regRing L U → regRing L U, ∀ i G z, (D i (res hU G)).1 z = fderiv ℂ G.1 z (Pi.single i 1) := by
    choose s hs using res_surj hU
    exact ⟨fun i g => res hU ⟨_, isReg_fderiv hU.isOpen (s g).2 (Pi.single i 1)⟩, fun i G z => DFunLike.congr_fun
      (EventuallyEq.fderiv_eq ((hU.isOpen.eventually_mem z.2).mono fun z m => congrArg (·.1 ⟨z, m⟩) (hs (res hU G)))) _⟩
  have d (G : regularFunctionRing hU) (z : U) := (IsReg.analyticAt G.2 (hU.isOpen.mem_nhds z.2)).differentiableAt
  choose t ht t0 dt using fun i => Variety.reg_tangent hU x.2 (.proj i)
  refine dep_of_der ε D (fun i => (res_surj hU).forall₂.2 fun a b => ?_) (fun i => (res_surj hU).forall₂.2 fun a b => ?_)
    (fun i => res hU ⟨_, ht i⟩) (fun i => (hε _).trans (t0 i)) fun i j => ?_
  · ext z; rw [← map_add, hD]; simp [hD, fderiv_add (d a z) (d b z)]
  · ext z; rw [← map_mul, hD]; simp [hD, fderiv_mul (d a z) (d b z)]; rfl
  · rw [hε, hD, (dt j).fderiv]; simp [Pi.single_apply, eq_comm]

def regMod (hU : IsAff L U) {A} (le : A ≤ regularFunctionRing hU) : Submodule A ((J → ℂ) → ℂ) :=
  ⟨(regularFunctionRing hU).toAddSubmonoid, fun a _ h => (regularFunctionRing hU).mul_mem (le a.2) h⟩

def zeroMod (U : Set (J → ℂ)) (A : Subring ((J → ℂ) → ℂ)) : Submodule A ((J → ℂ) → ℂ) where
  carrier := {G | EqOn G 0 U}
  zero_mem' _ _ := rfl
  add_mem' h k z m := by simp [h m, k m]
  smul_mem' a _ h z m := by simp [sm, h m]

theorem row_aff {κ : Type} [Finite κ] (hU : IsAff L U) (f : κ → regularFunctionRing hU) (s : Finset (J → ℂ))
    (hc : ∀ z ∈ U, (∀ j, (f j).1 z = 0) → ∃ x ∈ s, z - x ∈ L) {r : ℕ} (hr : s = ∅ ∨ r < Fintype.card J) :
    ExactAt (fun t => (loc f (regMod hU le_rfl) t : Set ((J → ℂ) → ℂ))) (fun t => loc f (zeroMod U _) t) r := by
  refine exactAt_loc f _ _ r (res_surj hU) ⊥ (fun a h v _ z m =>
    mul_eq_zero_of_left (congrArg (·.1 ⟨z, m⟩) (Ideal.mem_bot.1 h)) _) fun P hP _ hf => ?_
  have := hU.finiteType
  have pt (Q) (hQ : Ideal.IsMaximal Q) (le : P ≤ Q) : ∃ x ∈ s, ∃ m : x ∈ U, ∀ g, g ∈ Q ↔ g.1 ⟨x, m⟩ = 0 := by
    obtain ⟨ε, hε⟩ := exists_point Q
    obtain ⟨z, hz⟩ := hU.points ε
    simp only [hz] at hε
    obtain ⟨x, hx, l⟩ := hc z z.2 fun j => (hε _).1 (le (hf j))
    have m : x ∈ U := (hU.add_mem_iff l).1 (by simp)
    refine ⟨x, hx, m, (res_surj hU).forall.2 fun G => (hε _).trans (Eq.congr_left (?_ : G.1 z = G.1 x))⟩
    simpa using IsReg.periodic G.2 l m (by simp)
  have max := isMaximal_of_finite ℂ P ((Ideal.eq_bot_of_prime (P.under ℂ) (h := hP.comap _)) ▸ Ideal.bot_isMaximal) s
    (fun x => {g | ∃ m : x ∈ U, g.1 ⟨x, m⟩ = 0}) fun Q a b =>
    let ⟨x, hx, m, e⟩ := pt Q a b; ⟨x, hx, by ext; simp [e, m]⟩
  obtain ⟨x, hx, m, e⟩ := pt P max le_rfl
  refine ⟨max, ⟨_, hr.resolve_left (Finset.ne_empty_of_mem hx), ?_⟩, 1, one_mem (regularFunctionRing hU), 1, by simpa using P.one_notMem,
    fun v h => ⟨⟨v, h⟩, by simp [sm]⟩, fun g h => ?_⟩
  · rw [show P = RingHom.ker ((Pi.evalRingHom _ ⟨x, m⟩).comp (regRing L U).val.toRingHom) from Ideal.ext e]
    exact dep_aff hU ⟨x, m⟩ _ fun _ => rfl
  · rw [one_mul, Ideal.mem_bot]; ext z; exact (mul_one _).symm.trans (h z.2)

theorem exactAt_aff {U₀} {U : I → Set (J → ℂ)} (h₀ : IsAff L U₀) (h : ∀ i, IsAff L (U i)) (s : Finset (J → ℂ))
    (hc : ∀ z ∈ U₀, (∃ i, z ∈ U i) ∨ ∃ x ∈ s, z - x ∈ L) {r : ℕ} (hr : s = ∅ ∨ r < Fintype.card J) :
    ExactAt (fun s => {G | IsReg L (U₀ ∩ meet U s) G}) (fun s => {G | EqOn G 0 (U₀ ∩ meet U s)}) r := by
  have aff (s) : IsAff L (U₀ ∩ meet U s) := by
    induction s with
    | nil => simpa
    | cons i s ih => rw [meet_cons, inter_left_comm]; exact (h i).inter ih
  have le (s) : regularFunctionRing h₀ ≤ regularFunctionRing (aff s) := fun G k => IsReg.subset k inter_subset_left
  choose f hf f0 sub using fun j : Σ i, ↥(U₀ ∩ U i) => exists_sub h₀ (h j.1) j.2.2
  choose V hV mV _ using fun j => principal h₀ (hf j)
  obtain ⟨T, hT⟩ := IsAff.finite_subcover hV
  have cons {j t z} (m : z ∈ U₀ ∩ meet U t) (n : f j z ≠ 0) : z ∈ U₀ ∩ meet U (j.1 :: t) := by
    rw [meet_cons]; exact ⟨m.1, sub j z n, m.2⟩
  refine exactAt_of_loc (A := regularFunctionRing h₀) (fun j : T => ⟨f j, hf j⟩) (fun s => regMod (aff s) (le s)) (fun s => zeroMod (U₀ ∩ meet U s) _) _
    (fun _ _ k _ m => IsReg.subset m (inter_subset_inter_right _ (meet_anti k)))
    (fun _ _ k _ m => EqOn.mono (inter_subset_inter_right _ (meet_anti k)) m) (fun _ _ _ => .rfl)
    (fun j => ⟨j.1.1, fun t => ⟨fun v k => ?_, fun v k => ⟨1, fun z m => ?_⟩⟩⟩) fun t k hk =>
    row_aff (aff t) (fun j : T => ⟨f j, le t (hf j)⟩) s (fun z m n => (hc z m.1).resolve_left fun ⟨i, hi⟩ => ?_) (hr.imp_right hk.trans_lt)
  · obtain ⟨W, -, e, l⟩ := principal (aff t) (le t (hf j))
    exact l v (IsReg.subset k fun z m => ((e z).1 m).elim cons)
  · rw [pow_one]; exact mul_eq_zero_of_ne_zero_imp_eq_zero fun n => k (cons m n)
  · obtain ⟨j, hj, l⟩ := mem_iUnion₂.1 (hT.ge (mem_iUnion.2 ⟨⟨i, z, m.1, hi⟩, (mV _ z).2 ⟨m.1, f0 ⟨i, z, m.1, hi⟩⟩⟩))
    exact ((mV j z).1 l).2 (n ⟨j, hj⟩)

end ArtinSoluble.Z.K.Depth
