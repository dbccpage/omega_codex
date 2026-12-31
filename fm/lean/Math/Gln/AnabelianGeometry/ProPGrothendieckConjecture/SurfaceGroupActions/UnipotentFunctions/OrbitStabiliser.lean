import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.TraceRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Orbits

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (dl_comp_mulAut₂ norm_ncard_mul_norm_sub_le_key norm_natCast_le_of_pow_dvd pow_div_pow_mul_pow_le)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem action_apply_mem_level {c m : ℕ} (e : X.E) {q : X.Q} (h : q ∈ PolynomialFunctionStabiliser X c m) : X.κ e q ∈ PolynomialFunctionStabiliser X c m := fun f hf hl y => by
  simpa using h (f ∘ X.κ e) (hf.comp_continuous (X.con.2.2.comp (Continuous.prodMk_right e))) (fun l h => by rw [dl_comp_mulAut₂, hl _ (by simpa using h)]; rfl) ((X.κ e).symm y)
theorem trace_invariant_translate_and_action (ha : LayerCohomologyBasis) {i} (fu : IsFibreMap X i) {Θ : Fam p X.E} (r : IsRigidFamily₃ Θ) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O} (h1 : TransformsBy₂ ρ φ) (h2 : IsHomomorphismBasis O φ) (j : ℕ) (t : X.Q → ℂ_[p])
    (ht : t = fun q => (bc (ρ (X.j (i q))) * Θ ι ρ ^ j).trace) : (∀ x, ∀ n ∈ O, t (x * n) = t x) ∧ ∀ (u : X.G) x, t ((X.κ.comp X.G.subtype) u x) = t x := by
  obtain ⟨-, a2, a3, -⟩ := (ha.2 p X ι ρ φ O h1 h2).2.2.2 i fu
  subst ht
  refine ⟨fun x n hn => by simp only [map_mul, a3 n hn, mul_one], fun u x => ?_⟩
  have := trace_conj_aeval_eq r a2 (Polynomial.X ^ j) _ (.inl ⟨i x, rfl⟩) (X.G.inv_mem u.2)
  rw [map_pow, Polynomial.aeval_X, inv_inv] at this
  refine Eq.trans ?_ this
  show (bc (ρ (X.j (i (X.κ u x)))) * _).trace = _
  rw [(fu.2.2 _ _).1, map_mul, map_mul, bc, Matrix.map_mul, Matrix.map_mul, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]
theorem avoidsConjugacyClasses_of_inv_mul_mem {S} {O : Subgroup X.Q} (n : O.Normal) {q x} (h : AvoidsConjugacyClasses S O q) (k : q⁻¹ * x ∈ O) : AvoidsConjugacyClasses S O x := fun y c m w => h y c m <| by
  have := O.mul_mem w (O.inv_mem (n.conj_mem _ k y))
  simpa [mul_assoc] using this
theorem mem_comap_conj_stabilizer_iff {Q G : Type} [Group Q] [Group G] (κ : G →* MulAut Q) {N : Subgroup Q} (hN : ∀ u, ∀ q ∈ N, κ u q ∈ N) {x} {R : Subgroup G}
    (h : ∀ u, u ∈ R ↔ ∃ y, (y * x * y⁻¹)⁻¹ * κ u x ∈ N) (v u : G) : u ∈ R.comap (MulAut.conj v⁻¹).toMonoidHom ↔ ∃ y, (y * κ v x * y⁻¹)⁻¹ * κ u (κ v x) ∈ N := by
  rw [Subgroup.mem_comap, h]
  exact ⟨fun ⟨y, k⟩ => ⟨κ v y, by simpa using hN v _ k⟩, fun ⟨y, k⟩ => ⟨κ v⁻¹ y, by simpa using hN v⁻¹ _ k⟩⟩
theorem orbitStabiliser_of_freeModuleTraces : O1 → O2 → LayerCohomologyBasis → AV → FreeLayerTraceBound → TraceVanishingOfRigid := by
  intro o1 o2 ha av uz p _ X H s Θ pt i S fu r go ι _ _ ρ φ O h1 h2 q hq j hj
  obtain ⟨st, -, -, a⟩ := ha.2 p X ι ρ φ O h1 h2
  have no := (a i fu).1
  obtain ⟨C, A, hz⟩ := uz p X H s Θ pt i fu
  obtain ⟨c, u, v⟩ := (((o1 p X).1 ⟨⟨O, st.1⟩, no⟩).and (o2 p X S go ⟨⟨O, st.1⟩, no⟩ (A * j + 1))).exists
  obtain ⟨c', w, z⟩ := (((o1 p X).2 c).and v).exists
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := Subgroup.quotient_finite_of_isOpen O st.1
  obtain ⟨t, ht⟩ : ∃ t : X.Q → ℂ_[p], t = fun q => (bc (ρ (X.j (i q))) * Θ ι ρ ^ j).trace := ⟨_, rfl⟩
  have iv := trace_invariant_translate_and_action ha fu r h1 h2 j _ ht
  obtain ⟨Y, hY⟩ : ∃ Y : Set X.Q, ∀ x, x ∈ Y ↔ ∃ g : X.G, q⁻¹ * X.κ g x ∈ O := ⟨_, fun _ => Iff.rfl⟩
  have y1 : ∀ x, ∀ o ∈ O, x * o ∈ Y ↔ x ∈ Y := fun x o ho => by
    rw [hY, hY]
    exact exists_congr fun g => by rw [map_mul, ← mul_assoc, O.mul_mem_cancel_right (st.2 g o ho)]
  have k : ∀ m ≥ 1, ‖({y : X.Q ⧸ O | y.out ∈ Y}.ncard : ℂ_[p])‖ * ‖t q - 0‖ ≤ p ^ c' * (|C| * (c' + 1) ^ A) ^ j * (p : ℝ)⁻¹ ^ m := fun m hm => by
    obtain ⟨N, n1, n3⟩ := w m hm
    have n2 : N.toSubgroup ≤ O := fun q k => u m hm (n1.subset k)
    have sN : IsOpenStableSubgroup₂ N.toSubgroup := ⟨N.isOpen', fun e q hq => n1.ge (action_apply_mem_level e (n1.le hq))⟩
    obtain ⟨d, ρ', φ', g1, g2⟩ := ha.1 p X _ sN
    refine le_trans ?_ (pow_div_pow_mul_pow_le p1.le (abs_nonneg C) A c' m le_rfl)
    have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup)
    obtain ⟨v1, v2⟩ := trace_invariant_translate_and_action ha fu r g1 g2 j _ rfl
    refine norm_ncard_mul_norm_sub_le_key (X.κ.comp X.G.subtype) (fun y => ⟨⟨_, X.inn.2 ⟨i y, rfl⟩⟩, (fu.2.2 1 y).2⟩) N.toSubgroup O n2 (fun u => sN.2 u)
      (fun x => (bc (ρ' (X.j (i x))) * Θ _ ρ' ^ j).trace) _ _ Y y1 (fun g x => ?_) v1 v2
      (fun x hx => ?_) (by positivity) (by positivity) (fun x => ?_) fun x hx R hR => ?_
    · rw [hY, hY]
      exact ⟨fun ⟨e, k⟩ => ⟨e * g, by simpa using k⟩, fun ⟨e, k⟩ => ⟨e * g⁻¹, by simpa using k⟩⟩
    · obtain ⟨g, k⟩ := (hY x).1 hx
      rw [← iv.1 q _ k, mul_inv_cancel_left, show t (X.κ g x) = t x from iv.2 g x, ht]
      exact av p X i fu _ ι ρ' φ' _ ρ φ O 1 Θ g1 g2 h1 h2 n2 pt.2.2.2.1 x j
    · rw [sub_zero]
      refine (hz _ ρ' φ' N.toSubgroup _ g1 g2 n3 x j hj).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq ?_) (norm_nonneg _))
      rw [abs_pow, abs_mul, abs_of_nonneg (a := _ ^ A) (by positivity)]; push_cast; rfl
    · obtain ⟨g, k⟩ := (hY x).1 hx
      have := z m hm N n1 _ (avoidsConjugacyClasses_of_inv_mul_mem no hq k) _ (mem_comap_conj_stabilizer_iff (X.κ.comp X.G.subtype) (fun u => sN.2 u) hR g)
      rw [Subgroup.index_comap_of_surjective _ (MulAut.conj g⁻¹).surjective] at this
      exact norm_natCast_le_of_pow_dvd this
  have n0 : 0 < ‖({y : X.Q ⧸ O | y.out ∈ Y}.ncard : ℂ_[p])‖ := by
    refine norm_pos_iff.2 (Nat.cast_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := (q : X.Q ⧸ O)) ?_))
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul O q
    rw [Set.mem_ofPred_eq, hn]; exact (y1 q n n.2).2 ((hY q).2 ⟨1, by simp⟩)
  have := ge_of_tendsto ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).const_mul _) ((eventually_ge_atTop 1).mono k)
  rw [mul_zero, sub_zero, ht] at this
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this n0)
end ProPGrothendieck.SurfaceGroupOuterActions.K
