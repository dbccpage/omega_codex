import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part29

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q}
theorem mv_in (o : IsOpen (O : Set Q)) : ∃ K : Q → Q ⧸ O → O, (∀ g h x, K (g * h) x = K g x * K h (g⁻¹ • x)) ∧ (∀ x, Continuous (K · x)) ∧ ∀ a : O, K a ((1 : Q) : Q ⧸ O) = a := by
  have := QuotientGroup.discreteTopology o
  have : ∀ x : Q ⧸ O, ∃ s : Q, (s : Q ⧸ O) = x ∧ (x = ((1 : Q) : Q ⧸ O) → s = 1) := fun x => by
    by_cases e : x = ((1 : Q) : Q ⧸ O)
    exacts [⟨1, e.symm, fun _ => rfl⟩, ⟨x.out, x.out_eq', (absurd · e)⟩]
  choose σ s1 s2 using this
  have k : ∀ g x, (σ x)⁻¹ * g * σ (g⁻¹ • x) ∈ O := fun g x => by
    have : ((g⁻¹ * σ x : Q) : Q ⧸ O) = σ (g⁻¹ • x) := by rw [s1]; exact congrArg (g⁻¹ • ·) (s1 x)
    simpa [mul_assoc] using QuotientGroup.eq.1 this
  refine ⟨fun g x => ⟨_, k g x⟩, fun g h x => Subtype.ext (by simp [mul_assoc, mul_smul]), fun x => ?_, fun a => Subtype.ext ?_⟩
  · exact ((continuous_const.mul continuous_id).mul ((continuous_of_discreteTopology (f := σ)).comp (continuous_inv.smul continuous_const))).subtype_mk _
  · have : a.1⁻¹ • ((1 : Q) : Q ⧸ O) = ((1 : Q) : Q ⧸ O) := QuotientGroup.eq.2 (by simp)
    simp [this, s2 _ rfl]
variable {p : ℕ} [Fact p.Prime] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {k : ℕ} {G : CuspidalGraphOfGroups Q k 0} {y : Fin 0 → Q}
theorem mv_one (d1 : ProP p Q) (st : G.Str p y) (d6 : G.IsProPPresentation p) (o : IsOpen (O : Set Q)) {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [TotallyDisconnectedSpace R] (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (χ : O →* R) (cχ : Continuous χ) (n : ℕ) (hn : ∀ q g : Q, g * q ^ n * g⁻¹ ∈ O) (d : R)
    (hd : ∀ e g (z : O), z.1 = g * G.c e ^ n * g⁻¹ → χ z - 1 ∣ d) {D : Subgroup Q} (hD : D ∈ LayerVertexGroups G O) : ∀ c ∈ IR.ContinuousTwistedCocycles χ, ∃ a ∈ MemberwiseBoundingCocycles χ {D}, d • c - a ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D) := by
  intro c hc
  obtain ⟨cc, ca⟩ := IR.continuous_and_cocycle_of_mem_Zc₂ hc
  by_cases d0 : d = 0
  · exact ⟨0, ⟨zero_mem _, by simp⟩, by rw [d0, zero_smul, sub_zero]; exact ⟨zero_mem _, by simp⟩⟩
  obtain ⟨v1, g1, rfl⟩ := hD
  have := QuotientGroup.discreteTopology o
  obtain ⟨K, K1, K2, K3⟩ := mv_in o
  have K0 : ∀ x, K 1 x = 1 := fun x => by simpa using K1 1 1 x
  let C : AutomorphyFactorData Q (Q ⧸ O) R := ⟨fun g x => χ (K g x), fun x => by rw [K0, map_one], fun g h x => by rw [K1, map_mul]⟩
  generalize hx : ((1 : Q) : Q ⧸ O) = x0 at K3
  have J0 : ∀ a : O, C.J a x0 = χ a := fun a => congrArg χ (K3 a)
  have st0 : ∀ q s : Q, s⁻¹ * q * s ∈ O → q⁻¹ • s • x0 = s • x0 := fun q s m => hx ▸ QuotientGroup.eq.2 (by simpa [mul_assoc] using m)
  have o0 : ∀ a : O, a.1⁻¹ • x0 = x0 := fun a => by simpa using st0 a 1 (by simp)
  have cj : ∀ (q s : Q) (z : O), z.1 = s⁻¹ * q * s → C.J q (s • x0) = χ z := fun q s z hz => by
    have a := K1 s z (s • x0)
    have b := K1 q s (s • x0)
    rw [inv_smul_smul, K3, show s * z.1 = q * s by rw [hz]; group] at a
    rw [st0 q s (hz ▸ z.2)] at b
    exact (congrArg χ (eq_mul_inv_of_mul_eq (b.symm.trans a))).trans (commMonoid_hom_conj_eq χ _ z)
  have cb : ∀ Hh : Q → Q ⧸ O → R, (∀ g h x, Hh (g * h) x = Hh g x + C.J g x * Hh h (g⁻¹ • x)) → ∀ g (D' : Subgroup Q) (μ : R),
      (∀ s ∈ D', g * s * g⁻¹ ∈ O → Hh s (g⁻¹ • x0) = (1 - C.J s (g⁻¹ • x0)) * μ) → ∀ y z : O, g⁻¹ * y * g ∈ D' → g⁻¹ * z * g ∈ D' → Hh y x0 * (χ z - 1) = Hh z x0 * (χ y - 1) := by
    intro Hh hH g D' μ hy y z my mz
    have f : ∀ y : O, g⁻¹ * y * g ∈ D' → Hh y x0 = (1 - χ y) * (Hh g x0 + C.J g x0 * μ) := fun y my => by
      have a := hH y g x0
      have b := hH g (g⁻¹ * y * g) x0
      have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
      rw [hy _ my (by rw [e]; exact y.2), cj _ g⁻¹ y (by group), show g * (g⁻¹ * y * g) = y * g by group, a, J0, o0] at b
      linear_combination b
    rw [f y my, f z mz]
    ring
  let ĉ (g : Q) (x : Q ⧸ O) : R := c (K g x)
  have ĉ0 : ∀ a : O, ĉ a x0 = c a := fun a => congrArg c (K3 a)
  have ĉ1 : ∀ g h x, ĉ (g * h) x = ĉ g x + C.J g x * ĉ h (g⁻¹ • x) := fun g h x => (congrArg c (K1 g h x)).trans (ca _ _)
  have fx : ∀ (q : Q) (x : Q ⧸ O), (q ^ n)⁻¹ • x = x := fun q x => x.inductionOn' fun s => QuotientGroup.eq.2 (by simpa [mul_assoc] using hn q s⁻¹)
  have dv : ∀ e x, C.J (G.c e ^ n) x - 1 ∣ d := fun e x => x.inductionOn' fun s => by
    have := cj (G.c e ^ n) s ⟨_, hn (G.c e) s⁻¹⟩ (by simp)
    rw [← hx] at this
    exact (show C.J (G.c e ^ n) (s • ((1 : Q) : Q ⧸ O)) = C.J (G.c e ^ n) (s : Q ⧸ O) by simp) ▸ this ▸ hd e s⁻¹ _ rfl
  classical
  let T (w) (x : Q ⧸ O) : Prop := w = v1 ∧ ∃ s ∈ G.D v1, x = s • g1⁻¹ • x0
  have T1 : ∀ w, ∀ s ∈ G.D w, ∀ x, T w (s⁻¹ • x) ↔ T w x := fun w s m x => and_congr_right fun e =>
    have m' : s ∈ G.D v1 := e ▸ m
    ⟨fun ⟨r, a, b⟩ => ⟨s * r, mul_mem m' a, by rw [mul_smul, ← b, smul_inv_smul]⟩, fun ⟨r, a, b⟩ => ⟨s⁻¹ * r, mul_mem (inv_mem m') a, by rw [b, mul_smul]⟩⟩
  have : ∀ e x, ∃ β, (C.J (G.c e ^ n) x - 1) * β = -(d * ĉ (G.c e ^ n) x) := fun e x => (dv e x).elim fun δ h => ⟨-(δ * ĉ (G.c e ^ n) x), by linear_combination ĉ (G.c e ^ n) x * h⟩
  choose B hB using this
  have B3 : ∀ e x, B e x - C.J (G.c e) x * B e ((G.c e)⁻¹ • x) = d * ĉ (G.c e) x := fun e x => by
    have nz : C.J (G.c e ^ n) x - 1 ≠ 0 := fun h => d0 (zero_dvd_iff.1 (h ▸ dv e x))
    have u0 : C.J (G.c e) x ≠ 0 := left_ne_zero_of_mul_eq_one (b := C.J (G.c e)⁻¹ ((G.c e)⁻¹ • x)) (by rw [← C.m, mul_inv_cancel, C.o])
    have cm : G.c e * G.c e ^ n = G.c e ^ n * G.c e := (pow_mul_comm' _ _).symm
    have j1 : C.J (G.c e ^ n) ((G.c e)⁻¹ • x) = C.J (G.c e ^ n) x := mul_left_cancel₀ u0 (by rw [← C.m, cm, C.m, fx, mul_comm])
    have c1 := ĉ1 (G.c e) (G.c e ^ n) x
    rw [cm, ĉ1, fx] at c1
    have h2 := hB e ((G.c e)⁻¹ • x)
    rw [j1] at h2
    refine mul_left_cancel₀ nz ?_
    linear_combination hB e x - C.J (G.c e) x * h2 - d * c1
  have E4 : ∀ e x, ĉ (G.c e) x + C.J (G.c e) x * ĉ (G.t e) ((G.c e)⁻¹ • x) = ĉ (G.t e) x + C.J (G.t e) x * ĉ ((G.t e)⁻¹ * G.c e * G.t e) ((G.t e)⁻¹ • x) := fun e x => by
    rw [← ĉ1, ← ĉ1]
    exact congrArg (ĉ · x) (by group)
  let u (w) (g : Q) (x : Q ⧸ O) : R := if T w x then d * ĉ g x else 0
  let b (e) (x : Q ⧸ O) : R := (if T (G.vt e) x then B e x else 0) - if T (G.vo e) ((G.t e)⁻¹ • x) then B e x - d * ĉ (G.t e) x else 0
  have ed := fun e => (SO.FiniteOrbits₃.edge_generator_eq_and_zpowers_mem st e).2 _ (Subgroup.mem_zpowers (G.c e))
  obtain ⟨H, κ, cH, H1, H2⟩ := mv_up C d1 st d6 hp (fun x => cχ.comp (K2 x)) u b
    (fun w => Continuous.continuousOn (continuous_pi fun x => (continuous_const.mul (cc.comp (K2 x))).if_const _ continuous_const))
    (fun w g a h _ x => by
      simp only [u, T1 w g a x, ĉ1 g h x]
      split_ifs <;> ring) fun e x => by
      have i1 := T1 _ _ (ed e).1 x
      have i2 := T1 _ _ (ed e).2 ((G.t e)⁻¹ • x)
      rw [show ((G.t e)⁻¹ * G.c e * G.t e)⁻¹ • (G.t e)⁻¹ • x = (G.t e)⁻¹ • (G.c e)⁻¹ • x by simp [smul_smul, mul_assoc]] at i2
      simp only [u, b, i1, i2]
      split_ifs <;> first | linear_combination (-d) * E4 e x | linear_combination B3 e x | linear_combination -B3 e x - d * E4 e x | ring
  have ha : (fun a : O => H a x0) ∈ IR.ContinuousTwistedCocycles χ := Submodule.subset_span ⟨(continuous_apply x0).comp (cH.comp continuous_subtype_val), fun a a' => by
    have := H1 a a' x0
    rwa [o0, J0] at this⟩
  have hV : (fun a : O => H a x0) ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O (O ⊓ (G.D v1).map (MulAut.conj g1).toMonoidHom)) := by
    refine ⟨ha, ?_⟩
    rintro _ ⟨⟨w, g, rfl⟩, nA⟩ y z my mz
    have nT : ¬ T w (g⁻¹ • x0) := by
      rintro ⟨rfl, s, ms, hs⟩
      have q : g * s * g1⁻¹ ∈ O := by
        rw [← hx] at hs
        simpa [mul_assoc] using QuotientGroup.eq.1 hs
      refine nA _ q (Subgroup.ext fun a => ?_)
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mv_mem, mv_mem, show g1⁻¹ * ((g * s * g1⁻¹)⁻¹ * a * (g * s * g1⁻¹)) * g1 = s⁻¹ * (g⁻¹ * a * g) * s by group]
      exact and_congr ⟨fun i => mul_mem (mul_mem (inv_mem q) i) q, fun i => by simpa [mul_assoc] using mul_mem (mul_mem q i) (inv_mem q)⟩
        ⟨fun i => mul_mem (mul_mem (inv_mem ms) i) ms, fun i => by simpa [mul_assoc] using mul_mem (mul_mem ms i) (inv_mem ms)⟩
    exact cb H H1 g (G.D w) (κ w (g⁻¹ • x0)) (fun s m i => by
      have h2 := H2 w s m (g⁻¹ • x0)
      rw [st0 s g⁻¹ (by simpa using i), show u w s (g⁻¹ • x0) = 0 from if_neg nT] at h2
      linear_combination h2) y z (mv_mem.1 my).2 (mv_mem.1 mz).2
  refine ⟨d • c - fun a : O => H a x0, ⟨sub_mem (Submodule.smul_mem _ _ hc) ha, ?_⟩, by rw [sub_sub_cancel]; exact hV⟩
  rintro _ rfl y z my mz
  have := cb (fun g x => d * ĉ g x - H g x) (fun g h x => by simp only [ĉ1 g h x, H1 g h x]; ring) g1 (G.D v1) (-κ v1 (g1⁻¹ • x0)) (fun s m i => by
    have h2 := H2 v1 s m (g1⁻¹ • x0)
    rw [st0 s g1⁻¹ (by simpa using i), show u v1 s (g1⁻¹ • x0) = d * ĉ s (g1⁻¹ • x0) from if_pos ⟨rfl, 1, one_mem _, (one_smul _ _).symm⟩] at h2
    linear_combination -h2) y z (mv_mem.1 my).2 (mv_mem.1 mz).2
  simpa only [ĉ0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
