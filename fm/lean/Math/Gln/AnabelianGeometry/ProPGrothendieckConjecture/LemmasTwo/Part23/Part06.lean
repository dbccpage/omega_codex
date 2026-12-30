import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part07
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.EdgelessGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.InvariantBilinearForms

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Function MulAction AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicInt_eq_one_of_pow_prime_eq_one (p2 : p ≠ 2) {a : ℤ_[p]} (h : a ^ p = 1) : a = 1 := by
  have d : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := fun x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have e : PadicInt.toZMod a = 1 := by rw [← ZMod.pow_card (PadicInt.toZMod a), ← map_pow, h, map_one]
  have m := emultiplicity_geom_sum₂_eq_one (x := a) (y := 1) PadicInt.prime_p (hp.out.odd_of_ne_two p2) ((d _).2 (by simp [e])) (by rw [d, e]; exact one_ne_zero)
  have g := geom_sum₂_mul a 1 p
  rw [h, one_pow p, sub_self] at g
  rcases mul_eq_zero.1 g with g | g
  · rw [g] at m
    simp at m
  · exact sub_eq_zero.1 g

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} {G : CuspidalGraphOfGroups F k 0}

theorem order_p_automorphism_fixes_edge_generator (p2 : p ≠ 2) (hP : ProP p F) (hS : G.Str p Fin.elim0) {φ : MulAut F} (c : Continuous φ) (h : φ ^ p = 1) (e : Fin k) (n : G.c e ≠ 1) (g : F)
    (m : g⁻¹ * φ (g * G.c e * g⁻¹) * g ∈ Cyc (G.c e)) : φ (g * G.c e * g⁻¹) = g * G.c e * g⁻¹ := by
  obtain ⟨a, ha⟩ := exists_padicPower_of_mem_cyc hP m
  have h1 : MarkedGraphOfGroups.IsPadicPower₄ p (g * G.c e * g⁻¹) a (φ (g * G.c e * g⁻¹)) := by
    convert padicPower_conj g ha using 1
    group
  have h2 : ∀ i : ℕ, MarkedGraphOfGroups.IsPadicPower₄ p (g * G.c e * g⁻¹) (a ^ i) ((φ ^ i) (g * G.c e * g⁻¹)) := fun i => by
    induction i with
    | zero => simpa using padicPower_one_self h1
    | succ i ih => rw [pow_succ', pow_succ']; exact padicPower_trans h1 (padicPower_map φ.toMonoidHom c ih)
  have h3 : MarkedGraphOfGroups.IsPadicPower₄ p (G.c e) (a ^ p) (G.c e) := by
    have := padicPower_conj g⁻¹ (h2 p)
    rw [h] at this
    simpa [mul_assoc] using this
  obtain ⟨cl, hM, -⟩ := hS.1 (G.vt e)
  have : CompactSpace (G.D (G.vt e)) := isCompact_iff_compactSpace.1 cl.isCompact
  have hD : ProP p (G.D (G.vt e)) := ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP _
  let y : G.D (G.vt e) := ⟨G.c e, G.hy _⟩
  obtain ⟨w, hw⟩ := exists_padicPower hD y (a ^ p)
  obtain rfl : w = y := Subtype.ext (padicPower_unique (padicPower_map (G.D _).subtype continuous_subtype_val hw) h3)
  obtain rfl := padicInt_eq_one_of_pow_prime_eq_one p2 (padicPower_exponent_injective hD hM (fun z => n (congrArg Subtype.val z)) hw (padicPower_one_self hw))
  exact eq_of_padicPower_one h1

omit [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem NatBy_edge_group_conj_mem (hS : G.Str p Fin.elim0) {φ : MulAut F} {u : ℤ_[p]} {I} (N : G.NatBy p G φ u I) (e : Fin k) : ∃ e' h, h⁻¹ * φ (G.c e) * h ∈ Cyc (G.c e') := by
  obtain ⟨f, -, hb⟩ := N
  obtain ⟨d, -, w⟩ := hb (.inl (e, true))
  generalize f (G.vx (.inl (e, true))) * d = h at w
  rcases hτ : I.τ (.inl (e, true)) with ⟨e', _ | _⟩ | j
  · rw [hτ] at w
    have v := padicPower_inv_inv (padicPower_conj (G.t e') w)
    rw [inv_eq_of_mul_eq_one_right (hS.2.1 e')] at v
    refine ⟨e', h * (G.t e')⁻¹, ?_⟩
    convert inv_mem (power_mem_aux v) using 1
    · rfl
    · rw [CuspidalGraphOfGroups.c]; group
  · rw [hτ] at w
    exact ⟨e', h, power_mem_aux w⟩
  · exact j.elim0

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem smul_vertex_eq_iff_conj_mem_procyclic (c : Fin k → F) (e : Fin k) (g d : F) : d • g • baseEdge c e = g • baseEdge c e ↔ g⁻¹ * d * g ∈ Cyc (c e) := by
  rw [eq_comm, mul_assoc, ← QuotientGroup.eq, ← mul_smul]
  simp [baseEdge, Sigma.smul_mk]

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem exists_eq_smul_kr_e (c : Fin k → F) (ε : procyclicCosetSpace c) : ∃ (e : Fin k) (g : F), ε = g • baseEdge c e := by
  obtain ⟨e, q⟩ := ε
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨e, g, by simp [baseEdge, Sigma.smul_mk]⟩

theorem exists_fixed_vertex : FV := by
  intro p _ Y k G φ u I gd rg cφ hφ fx N
  have hP : ProP p Y.Q := fun N hN _ => Y.pro ⟨N, hN⟩
  obtain ⟨V, _, _, _, _, _, _, o, t, w, ⟨co, ct, eo, et, -, h1, h2⟩, hs, su, -, en⟩ := Pt.pt_tree hP gd.1 gd.2.2.1 gd.2.2.2.2.1 0
  have := ProcyclicUniformWeights.InvariantBilinearForms.bi_cpE G.c
  have := ProcyclicUniformWeights.InvariantBilinearForms.bi_t2E G.c
  have := ProcyclicUniformWeights.InvariantBilinearForms.bi_tdE G.c
  have ms : ∀ (d f : Y.Q) v, d • f • w v = f • w v ↔ f⁻¹ * d * f ∈ G.D v := fun d f v => by
    rw [← hs v, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  have mw : ∀ (f f' : Y.Q) v, f⁻¹ * f' ∈ G.D v → f' • w v = f • w v := fun f f' v m => by
    rwa [← hs v, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at m
  have inj : ∀ a b : V, (∀ d : Y.Q, d • a = a → d • b = b) → a = b := fun a b h => by
    obtain ⟨v, f, rfl⟩ := su a
    obtain ⟨v', f', rfl⟩ := su b
    obtain ⟨rfl, m⟩ := rg.1 v v' (f⁻¹ * f') fun d hd => by
      convert (ms _ _ _).1 (h (f * d * f⁻¹) ((ms _ _ _).2 (by simpa [mul_assoc] using hd))) using 1
      group
    exact (mw _ _ _ m).symm
  obtain ⟨s, hv, -⟩ := id N
  have ex : ∀ v (f d : Y.Q), φ d • (φ f * s v) • w (I.σ v) = (φ f * s v) • w (I.σ v) ↔ d • f • w v = f • w v := fun v f d => by
    rw [ms, ms, hv v]
    simp [mul_assoc]
  choose Φ hΦ using fun a : V => show ∃ b : V, ∀ d : Y.Q, φ d • b = b ↔ d • a = a from let ⟨v, f, e⟩ := su a; ⟨_, e ▸ ex v f⟩
  have uq : ∀ a b : V, (∀ d : Y.Q, d • a = a → φ d • b = b) → Φ a = b := fun a b h => inj _ _ fun d m => by
    obtain ⟨d, rfl⟩ := φ.surjective d
    exact h d ((hΦ a d).1 m)
  have cΦ : Continuous Φ := by
    have cq : Continuous fun z : Fin (G.r + 1) × Y.Q => z.2 • w z.1 := continuous_snd.smul (continuous_of_discreteTopology.comp continuous_fst)
    rw [(cq.isClosedMap.isQuotientMap cq fun a => let ⟨v, f, e⟩ := su a; ⟨(v, f), e⟩).continuous_iff]
    refine (((cφ.comp continuous_snd).mul ((continuous_of_discreteTopology (f := s)).comp continuous_fst)).smul
      ((continuous_of_discreteTopology (f := fun v => w (I.σ v))).comp continuous_fst)).congr fun z => ?_
    exact (uq _ _ fun d => (ex z.1 z.2 d).2).symm
  have it : ∀ (i : ℕ) a (d : Y.Q), d • a = a → (φ ^ i) d • Φ^[i] a = Φ^[i] a := fun i a d m => by
    induction i with
    | zero => exact m
    | succ i ih => rw [pow_succ', iterate_succ_apply']; exact (hΦ _ _).2 ih
  have g2 : ∀ h : procyclicCosetSpace G.c → ZMod p, Continuous h → ∃ f : V → ZMod p, Continuous f ∧ ∀ e, f (t e) - f (o e) = h e := fun h c =>
    let ⟨f, e⟩ := h2 ⟨h, (IsLocallyConstant.iff_continuous h).2 c⟩; ⟨f, f.continuous, e⟩
  have cf : ∀ e (g : Y.Q), (g * G.c e * g⁻¹) • o (g • baseEdge G.c e) = o (g • baseEdge G.c e) ∧ (g * G.c e * g⁻¹) • t (g • baseEdge G.c e) = t (g • baseEdge G.c e) := fun e g => by
    rw [← eo, ← et, (smul_vertex_eq_iff_conj_mem_procyclic G.c e g _).2 (by simpa [mul_assoc] using CuspedSurfaceGroupWeights.CuspGroups₂.grp_self (G.c e))]
    exact ⟨rfl, rfl⟩
  have n1 : ∀ e (g : Y.Q), g * G.c e * g⁻¹ ≠ 1 := fun e g h => (gd.2.1.1 e).1.1 (conj_eq_one_iff.1 h)
  obtain ⟨a, ha, ua⟩ := existsUnique_fixed_vertex_of_order_p (p := p) (T := Φ) Y.odd co ct (fun f c h => h1 ⟨f, (IsLocallyConstant.iff_continuous f).2 c⟩ h) g2 cΦ
    (fun a => (inj _ _ fun d m => by simpa [hφ] using it p a d m).symm) (fun ε => by
      obtain ⟨e, g, rfl⟩ := exists_eq_smul_kr_e G.c ε
      obtain ⟨e', h, m⟩ := NatBy_edge_group_conj_mem gd.1 N e
      have two : ∀ b : V, φ (g * G.c e * g⁻¹) • b = b → o ((φ g * h) • baseEdge G.c e') = b ∨ t ((φ g * h) • baseEdge G.c e') = b := fun b hb => by
        obtain ⟨v, f, rfl⟩ := su b
        rw [eo, et, (en e').1, (en e').2, ← mul_smul]
        rcases rg.2.1 e' v ((φ g * h)⁻¹ * f) _ (fun z => (gd.2.1.1 e).1.1 (by simpa [mul_assoc, inv_mul_eq_one] using z)) m
          (by simpa [mul_assoc] using (ms _ _ _).1 hb) with ⟨rfl, z⟩ | ⟨rfl, z⟩
        · exact .inr (mw _ _ _ z).symm
        · exact .inl (mw _ _ _ (by simpa [mul_assoc] using z)).symm
      have ne : Φ (o (g • baseEdge G.c e)) ≠ Φ (t (g • baseEdge G.c e)) := fun z => by
        obtain ⟨f, -, hf⟩ := g2 (fun _ => 1) continuous_const
        have q := hf (g • baseEdge G.c e)
        rw [inj _ (t (g • baseEdge G.c e)) fun d y => (hΦ _ d).1 (z ▸ (hΦ _ d).2 y), sub_self] at q
        exact zero_ne_one q
      refine ⟨(φ g * h) • baseEdge G.c e', ?_⟩
      rcases two _ ((hΦ _ _).2 (cf e g).1) with x | x <;> rcases two _ ((hΦ _ _).2 (cf e g).2) with y | y
      exacts [absurd (x.symm.trans y) ne, .inl ⟨x, y⟩, .inr ⟨y, x⟩, absurd (x.symm.trans y) ne]) (fun ε x y => by
      obtain ⟨e, g, rfl⟩ := exists_eq_smul_kr_e G.c ε
      refine n1 e g (fx _ (order_p_automorphism_fixes_edge_generator Y.odd hP gd.1 cφ hφ e (gd.2.1.1 e).1.1 g ((smul_vertex_eq_iff_conj_mem_procyclic G.c e g _).1 (by_contra fun z => ?_))))
      obtain ⟨β, cβ, b1, b0⟩ := exists_continuous_zmod_separating_finite p (Set.finite_singleton _) (show _ ∉ ({g • baseEdge G.c e} : Set _) from z)
      obtain ⟨f, -, hf⟩ := g2 β cβ
      have q1 := (hΦ _ _).2 (cf e g).1
      have q2 := (hΦ _ _).2 (cf e g).2
      rw [x] at q1
      rw [y] at q2
      rw [← hf, eo, et, q1, q2, hf, b0 _ rfl] at b1
      exact zero_ne_one b1) (w 0)
  have sb : ∀ v (f : Y.Q), (G.D v).map (MulAut.conj f).toMonoidHom = stabilizer Y.Q (f • w v) := fun v f => by
    rw [stabilizer_smul_eq_stabilizer_map_conj, hs]
  obtain ⟨v, f, rfl⟩ := su a
  refine ⟨stabilizer Y.Q (f • w v), ⟨?_, v, f, (sb v f).symm⟩, ?_⟩
  · ext d
    obtain ⟨d, rfl⟩ := φ.surjective d
    refine (Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective).trans ?_
    have q := hΦ (f • w v) d
    rw [ha] at q
    exact q.symm
  · rintro D ⟨h, v', f', rfl⟩
    rw [sb] at h ⊢
    rw [ua (f' • w v') (uq _ _ fun d m => h.le ⟨d, m, rfl⟩)]
end ProPGrothendieck.MotivicMarkedExtensions.W
