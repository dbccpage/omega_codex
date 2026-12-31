import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.LocalPolarPart
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.ZetaPolynomials
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus

noncomputable section
open Matrix Filter Topology Function

namespace ArtinSoluble.Z.K.Fr
variable {J A B : Type} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B] {L : Submodule ℤ (J → ℂ)} {M U : Set (J → ℂ)} {x l : J → ℂ}
  {d : ℕ} {o : Fin d ≃ J}

theorem krull [IsNoetherianRing A] {I m : Ideal A} {y} (h : ∀ n : ℕ, ∃ z ∈ I, y - z ∈ m ^ n) : ∃ s ∈ m, (s - 1) * y ∈ I := by
  obtain ⟨s, e⟩ := (m.mem_iInf_smul_pow_eq_bot_iff (I.mkQ y)).1 (Submodule.mem_iInf _ |>.2 fun n => by
    obtain ⟨z, a, b⟩ := h n
    rw [show I.mkQ y = (y - z) • I.mkQ 1 from (Submodule.Quotient.eq I (y := (y - z) * 1)).2 (by simpa)]
    exact Submodule.smul_mem_smul b trivial)
  exact ⟨s, s.2, by rw [sub_one_mul]; exact (Submodule.Quotient.eq I (x := s * y)).1 e⟩

theorem sat_iff {f : A →+* B} (h : Surjective f) {a : J → A} {g} :
    f g ∈ sat (f ∘ a) ↔ ∃ (r : ℕ) (G : J → A), f (g * ∏ j, a j ^ r) = f (∑ j, G j * a j ^ (r + 1)) :=
  exists_congr fun r => by rw [mem_spanRange_iff, h.comp_left.exists]; simp [mon, eq_comm]

theorem exists_point [Algebra ℂ A] [Algebra.FiniteType ℂ A] (m : Ideal A) [m.IsMaximal] : ∃ φ : A →ₐ[ℂ] ℂ, RingHom.ker φ = m := by
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ m), by ext; simp [Ideal.Quotient.eq_zero_iff_mem]⟩

theorem dense (f : A →+* B) (a : J → A) (h : ∀ g, ∃ G, g - f G ∈ sp (f ∘ a)) (N : ℕ) (g) : ∃ G, g - f G ∈ sp ((f ∘ a) ^ N) := by
  obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := sp (f ∘ a)) (J := sp ((f ∘ a) ^ N))
    (spanRange_le fun j => ⟨N, mem_spanRange_self ((f ∘ a) ^ N) j⟩) (Submodule.fg_span (Set.finite_range _))
  refine Exists.imp (fun _ m => le m) ?_
  clear le
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    obtain ⟨G, m⟩ := h g
    obtain ⟨c, e⟩ := mem_spanRange_iff.1 m
    choose T hT using ih
    refine ⟨G + ∑ j, T (c j) * a j, ?_⟩
    rw [_root_.map_add, ← sub_sub, ← e, map_sum, ← Finset.sum_sub_distrib, pow_succ]
    exact sum_mem fun j _ => by simpa [sub_mul] using Ideal.mul_mem_mul (hT (c j)) (mem_spanRange_self (f ∘ a) j)

variable (h : IsAff L U)

def toAnalyticGerm (hx : x ∈ U) : natAlg M U →ₐ[ℂ] AnalyticAtSubalgebra x := Subalgebra.inclusion fun _ => analyticAt_of_mem_natAlg (h.isOpen.mem_nhds hx)

@[simp] theorem coe_toAnalyticGerm (hx : x ∈ U) (F : natAlg M U) : (toAnalyticGerm h hx F).1 = F := rfl

def gr (hx : x ∈ U) : natAlg M U →ₐ[ℂ] Og x := gm.comp (toAnalyticGerm h hx)

theorem polar_gr (hx : x ∈ U) (F : natAlg M U) (a : J → natAlg M U) {Q} :
    Polar o F (fun i => a (o i)) x Q ↔ Pol (gr h hx F) (gr h hx ∘ a) Q := polar_iff (toAnalyticGerm h hx F) (toAnalyticGerm h hx ∘ a)

variable (M o) in
theorem exists_tr (hx : x ∈ U) (hl : l ∈ L) : ∃ t : natAlg M U →ₐ[ℂ] Og x, (∀ G, IsReg L U G.1 → t G = gr h hx G) ∧
    (∀ G c, (∀ z ∈ U, G.1 (z + l) = G.1 z + c) → t G = gr h hx G + algebraMap ℂ _ c) ∧
    ∀ (F : natAlg M U) (a : J → natAlg M U) Q, (∀ j, IsReg L U (a j)) → (Polar o F (fun i => a (o i)) (x + l) Q ↔ Pol (t F) (gr h hx ∘ a) Q) := by
  have u := h.isOpen.eventually_mem hx
  let t : natAlg M U →ₐ[ℂ] AnalyticAtSubalgebra x := ⟨⟨⟨⟨fun F => ⟨fun z => F.1 (z + l),
    (an (toAnalyticGerm h ((h.add_mem_iff hl).2 hx) F)).comp_of_eq (f := (· + l)) (by fun_prop) rfl⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  have per : ∀ {G}, IsReg L U G → ∀ z ∈ U, G (z + l) = G z := fun r z a => r.periodic hl a ((h.add_mem_iff hl).2 a)
  exact ⟨gm.comp t, fun G r => gm_eq.2 (u.mono (per r)),
    fun G c e => by rw [← (gr (M := M) h hx).commutes, ← _root_.map_add]; exact gm_eq.2 (u.mono e),
    fun F a Q r => .trans (by exact translate_iff (u.mono fun z hz => ⟨rfl, fun _ => per (r _) z hz⟩)) (polar_iff (o := o) (t F) (toAnalyticGerm h hx ∘ a))⟩

variable (M) in
def RegularSubalgebra : Subalgebra ℂ (natAlg M U) where
  carrier := {G | IsReg L U G}
  add_mem' := IsReg.add
  mul_mem' := IsReg.mul
  algebraMap_mem' := h.isReg_const

theorem reg_zero (e : tors L = M) (g : RegularSubalgebra M h) (a : J → RegularSubalgebra M h) (z : ∀ x (hx : x ∈ U), gr h hx g.1 ∈ sat fun j => gr h hx (a j).1) :
    ∃ (r : ℕ) (G : J → RegularSubalgebra M h), ∀ z : U, (g * ∏ j, a j ^ r).1.1 z = (∑ j, G j * a j ^ (r + 1)).1.1 z := by
  obtain ⟨f, hf⟩ : ∃ f : RegularSubalgebra M h →+* regRing L U, ∀ G z, (f G).1 z = G.1.1 z :=
    ⟨⟨⟨⟨fun G => ⟨_, h.mem_regRing.2 ⟨_, G.2, rfl⟩⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have sf : Surjective f := fun g => let ⟨G, r, k⟩ := h.mem_regRing.1 g.2; ⟨⟨⟨G, r.mem_natAlg e⟩, r⟩, Subtype.ext ((funext (hf _)).trans k)⟩
  suffices f g ∈ sat (f ∘ a) from let ⟨r, G, k⟩ := (sat_iff sf).1 this; ⟨r, G, fun z => by rw [← hf, k, hf]⟩
  have := h.finiteType
  have := Algebra.FiniteType.isNoetherianRing ℂ (regRing L U)
  by_contra n
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal (Submodule.comap (LinearMap.mulRight _ (f g)) (sat (f ∘ a)))
    ((Ideal.ne_top_iff_one _).2 (by simpa))
  obtain ⟨φ, hφ⟩ := exists_point m
  obtain ⟨x, hx⟩ := h.points φ
  obtain rfl : φ = (Pi.evalAlgHom ℂ _ x).comp (regRing L U).val := AlgHom.ext hx
  obtain ⟨r, k⟩ := z x x.2
  obtain ⟨c, k⟩ := gm_surj.comp_left.exists.1 (mem_spanRange_iff.1 k)
  replace k := gm_eq.1 (show gm (∑ j, c j * toAnalyticGerm h x.2 (a j).1 ^ (r + 1)) = gm (toAnalyticGerm h x.2 g.1 * ∏ j, toAnalyticGerm h x.2 (a j).1 ^ r) by
    simpa [gr, mon] using k)
  obtain ⟨s, s1, s2⟩ := krull (I := sp ((f ∘ a) ^ (r + 1))) (m := m) (y := f (g * ∏ j, a j ^ r)) fun n => by
    choose G rG hG using fun j => h.jets {x.1} (by simp) (by simp) (fun _ => c j) (by simpa using an _) n
    refine ⟨f (∑ j, ⟨⟨G j, (rG j).mem_natAlg e⟩, rG j⟩ * a j ^ (r + 1)), by
      simp only [map_sum, _root_.map_mul, _root_.map_pow]; exact mem_spanRange_iff.2 ⟨_, rfl⟩, ?_⟩
    rw [← _root_.map_sub, ← hφ]
    refine h.mem_pow x n _ (hf _) (Asymptotics.IsBigO.congr' (f₁ := fun z => -∑ j, (G j z - (c j).1 z) * (a j).1.1 z ^ (r + 1))
      (Asymptotics.IsBigO.fun_sum fun j _ => ?_).neg_left (k.mono fun z k => by simpa [sub_mul] using k) .rfl)
    simpa using (hG j x (by simp)).mul (((analyticAt_of_mem_natAlg (h.isOpen.mem_nhds x.2) (a j).1.2).continuousAt.tendsto.pow (r + 1)).isBigO_one ℝ)
  exact m.one_notMem (by simpa using sub_mem s1 (@le (s - 1) ⟨r, by simpa [mon, mul_assoc] using s2⟩))

include h in
theorem nat_zero (F : natAlg (tors L) U) (a : J → natAlg (tors L) U) (ra : ∀ j, IsReg L U (a j))
    (z : ∀ x ∈ U, (∀ j, (a j).1 x = 0) → Polar o F (fun i => a (o i)) x 0) :
    ∃ (r : ℕ) (G : J → natAlg (tors L) U), ∀ z : U, (F * ∏ j, a j ^ r).1 z = (∑ j, G j * a j ^ (r + 1)).1 z := by
  obtain ⟨B, _, f, sf, hf⟩ : ∃ (B : Type) (_ : CommRing B) (f : natAlg (tors L) U →+* B), Surjective f ∧ ∀ F G, f F = f G ↔ ∀ z : U, F.1 z = G.1 z :=
    ⟨_, inferInstance, _, ((RingHom.pi fun z : U => Pi.evalRingHom _ z.1).comp (natAlg (tors L) U).val.toRingHom).rangeRestrict_surjective,
      fun _ _ => Subtype.ext_iff.trans funext_iff⟩
  simp only [← hf, ← sat_iff sf]
  obtain ⟨ζ, hζ, gen⟩ := exists_zeta h
  obtain ⟨L', le, e, P, rfl, rP⟩ := gen F
  have lat := (rP 0).choose_spec.1.lat
  have h' := h.mono lat le
  replace ra := fun j => (ra j).mono lat le
  rw [MvPolynomial.eval_eq', ← Ideal.mem_comap]
  refine sum_mem fun m _ => Ideal.mul_mem_right _ _ ((sat_iff sf).2 ?_)
  refine (reg_zero h' e ⟨_, rP m⟩ (fun j => ⟨_, ra j⟩) fun x hx => ?_).imp fun r ⟨G, k⟩ => ⟨(G ·), (hf _ _).2 (by simpa using k)⟩
  by_cases! n : ∃ j, (a j).1 x ≠ 0
  · exact sat_of_unit (j := n.choose) (by exact isUnit_gm (F := toAnalyticGerm h' hx (a _)) n.choose_spec) _
  let q := Ideal.Quotient.mk (sat (gr h' hx ∘ a))
  have := poly_zero lat (fun j => q (gr h' hx (ζ j))) (P := P.map (q.comp (gr h' hx).toRingHom)) fun l hl => by
    obtain ⟨t, t1, t2, t3⟩ := exists_tr (tors L) o h' hx hl
    have hx' := (h'.add_mem_iff hl).2 hx
    have := Ideal.Quotient.eq_zero_iff_mem.2 ((t3 _ a _ ra).1 (z _ hx' fun j => ((ra j).periodic hl hx hx').trans (n j))).mem_sat
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    simpa [q, MvPolynomial.eval_eq', t1 _ (rP _), fun j => t2 (ζ j) _ fun z hz => hζ j z hz l (le hl)] using this
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((MvPolynomial.coeff_map ..).symm.trans (congrArg (MvPolynomial.coeff m) this) :)

include h in
theorem exists_polar (a : J → natAlg (tors L) U) (ra : ∀ j, IsReg L U (a j)) (s : Finset (J → ℂ)) (hs : ∀ x ∈ s, x ∈ U)
    (ds : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ L → x = y) (z : ∀ x ∈ s, ∀ j, (a j).1 x = 0)
    (li : ∀ x ∈ s, LinearIndependent ℂ fun j => fderiv ℂ (a j).1 x) (φ : (J → ℂ) → ℂ) (e e' : J → ℕ) :
    ∃ F : natAlg (tors L) U, ∀ x ∈ s, ∀ l ∈ L, Polar o F (fun i => (a (o i)).1 ^ (∑ j, e j + 1)) (x + l)
      fun u => (φ x * ∏ j, star ((x + l) j) ^ e' j) * ∏ j, u j ^ e j := by
  classical
  have eq : ∀ x : s, sp (gr h (hs x x.2) ∘ a) = sp (co x.1).w := fun x => sp_eq (a := toAnalyticGerm h (hs x x.2) ∘ a) (z x x.2) (li x x.2)
  choose g hg using fun x => exists_pol (eq x) e
  generalize ∑ j, e j + 1 = N at *
  let f : RegularSubalgebra (tors L) h →+* ∀ x : s, Og x.1 := RingHom.pi fun x => ((gr h (hs x x.2)).comp (RegularSubalgebra _ h).val).toRingHom
  have := dense f (fun j => ⟨a j, ra j⟩) (fun g => by
    choose c hc using fun x => (co _).had (g x)
    obtain ⟨G, r, hG⟩ := h.jets s hs ds (fun x _ => if m : x ∈ s then c ⟨x, m⟩ else 0) (fun _ _ => analyticAt_const) 1
    have : ∀ x : s, g x - gr h (hs x x.2) ⟨G, r.mem_natAlg rfl⟩ ∈ sp (gr h (hs x x.2) ∘ a) := fun x => by
      have k : G x = c x := by simpa [sub_eq_zero] using (hG x x.2).eq_zero_imp.self_of_nhds
      rw [eq, ← sub_sub_sub_cancel_right _ _ (G x • 1)]
      exact sub_mem (k ▸ hc x) (mem_spanRange_iff.2 ⟨_, (hadamard (toAnalyticGerm h (hs x x.2) ⟨G, r.mem_natAlg rfl⟩)).choose_spec.2⟩)
    choose c hc using fun x => mem_spanRange_iff.1 (this x)
    exact ⟨⟨⟨G, r.mem_natAlg rfl⟩, r⟩, mem_spanRange_iff.2 ⟨fun j x => c x j, funext fun x => (Finset.sum_apply ..).trans (hc x)⟩⟩) N
  replace this : ∀ g : ∀ x : s, Og x.1, ∃ G : natAlg (tors L) U, IsReg L U G ∧
      ∀ x : s, Ideal.Quotient.mk (sp (gr h (hs x x.2) ∘ (a ^ N))) (gr h (hs x x.2) G) = Ideal.Quotient.mk _ (g x) := fun g =>
    let ⟨G, m⟩ := this g
    ⟨G, G.2, fun x => (Ideal.Quotient.eq.2 (map_mem_of_mem_spanRange (I := sp (gr h (hs x x.2) ∘ (a ^ N))) (F := g - f G) (Pi.evalAlgHom ℂ _ x)
      (fun j => Ideal.subset_span ⟨j, by simp [f]⟩) m)).symm⟩
  choose T rT hT using this
  obtain ⟨ζ, hζ, -⟩ := exists_zeta h
  refine ⟨T (fun x => φ x • g x) * ∏ j, (T (fun x => algebraMap ℂ _ (star (x.1 j)) - gr h (hs x x.2) (ζ j)) + ζ j) ^ e' j, fun x hx l hl => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := exists_tr (tors L) o h (hs x hx) hl
  refine (t3 _ (a ^ N) _ fun j => (RegularSubalgebra _ h).pow_mem (ra j) N).2 
    (Pol.congr (F := g ⟨x, hx⟩) (by simpa only [comp_def, Pi.pow_def, _root_.map_pow] using hg ⟨x, hx⟩) _ (Ideal.Quotient.eq.1 ?_))
  simp only [_root_.map_mul, map_prod, _root_.map_pow, _root_.map_add, t1 _ (rT _), fun j => t2 (ζ j) _ fun z hz => hζ j z hz l hl,
    fun g => hT g ⟨x, hx⟩, Algebra.smul_def, _root_.map_sub, ← add_assoc, sub_add_cancel, Pi.add_apply, star_add]
  exact mul_right_comm ..

end ArtinSoluble.Z.K.Fr
