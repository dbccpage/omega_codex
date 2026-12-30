import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc
namespace Lt
theorem hecke_ex (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (s : ρ.Sph) :
    ∃ z : Fin n → ℂ, HeckeM ρ (fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a)) ∧ rec' x _ ρ = ∑ a, {un x (z a)} ∧
      sat (rec' x _ ρ) = ms fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a) := by
  have u := sup_unr ((P.cas x _ ρ g).1 s)
  obtain ⟨w, h⟩ := exists_hasBorelExponent W P g (u.symm ▸ (P.cas x _ ρ g).1 s)
  have e := u.symm.trans (support_eq_sum_of_hasBorelExponent W P g h)
  refine ⟨_, ⟨s, _, (h.emb g rho_borel).subquotient_of_embedding, fun _ => rfl⟩, e, ?_⟩
  rw [e, sat_sum]
  have : (SymplecticTransfer.qv x.v : ℂ) = x.q := by exact_mod_cast q_eq x
  rw [this]
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem unitaryIso_refl (π : Cusp K (Fin n)) : LocalHarmonicAnalysis.CuspIsometricEquivalent π π :=
  ⟨π.1, LinearMap.id, π.ne, le_rfl, π.rinv, fun _ h => ⟨h, fun _ => rfl⟩, fun _ _ _ _ _ _ => rfl⟩
theorem tw_tw (π : Cusp K (Fin n)) (z z' : ℂ) : (π.twAbs z).twAbs z' = π.twAbs (z + z') := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.twAbs_val, Cusp.twAbs_val, ← Submodule.map_comp]
  congr 1; ext f g
  simp [mulFn, Complex.cpow_add _ _ (idelicNorm_ne_zero _)]; ring)
theorem tw_zero (π : Cusp K (Fin n)) : π.twAbs 0 = π := Subtype.ext (by
  rw [Cusp.twAbs_val]
  convert Submodule.map_id π.1
  ext f g; simp [mulFn])
theorem unitaryCusp_pair_eq_of_twAbs_eq {a b : UC K × ℝ} (h : b.1.1.1 = a.1.1.1) (e : a.1.1.2.twAbs a.2 = h ▸ b.1.1.2.twAbs b.2) : a = b := by
  obtain ⟨⟨⟨n, π⟩, hn, s, s0, hs⟩, x⟩ := a
  obtain ⟨⟨⟨n', π'⟩, hn', s', s0', hs'⟩, x'⟩ := b
  obtain rfl : n' = n := h
  replace e : π.twAbs x = π'.twAbs x' := e
  have c := congrArg Complex.re ((π.twAbs x).cen_unique (π.cen_twAbs x hs) (e ▸ π'.cen_twAbs x' hs'))
  have d := dK_pos (K := K)
  obtain rfl : x = x' := by
    simp [s0, s0'] at c
    rcases c with (c | c) | c
    · exact c
    · omega
    · exact absurd c hn.ne'
  have := congrArg (·.twAbs (-x)) e
  simp only [tw_tw, add_neg_cancel, tw_zero] at this
  subst this; rfl
end
theorem ex_fin {α : Type} (S : Multiset α) : ∃ (r : ℕ) (a : Fin r → α), S = Finset.univ.val.map a := by
  induction S using Quotient.inductionOn with
  | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
end Lt
open Lt CharactersWithLocalConditions
theorem isobaricStrongMultiplicityOne_of_flath (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (M : LocalHarmonicAnalysis.MultiplicityOne₃) (J : JacquetShalikaIsobaricClassification) : JacquetShalikaStrongMultiplicityOne := by
  intro k _ S S' h
  have key : ∀ (r : ℕ) (a : Fin r → UC k × ℝ), ∀ᶠ v in cofinite, ∃ t : ∀ i, Fin (a i).1.1.1 → ℂ,
      (∀ i, HeckeM (((a i).1.1.2.twAbs (a i).2).loc v) (t i)) ∧
      sat (isobaricSumParameter (Finset.univ.val.map a) v) = ∑ i, ms (t i) := fun r a => by
    filter_upwards [eventually_all.2 fun i => (F k _ ((a i).1.1.2.twAbs (a i).2)).unr] with v hv
    have l := fun i => B k _ ((a i).1.1.2.twAbs (a i).2) v
    choose z h1 _ h3 using fun i => hecke_ex W P (x := ptV k v) (l i).1.1 (hv i _ (l i).1)
    refine ⟨_, h1, ?_⟩
    simp only [← h3]
    rw [isobaricSumParameter, Multiset.bind_map, sat, Multiset.map_bind]
    refine Finset.sum_congr rfl fun i _ => ?_
    have l' := B k _ (a i).1.1.2 v
    rw [← rec_iso (x := ptV k v) P (l'.2.2.2.2.1 _).1 ((l i).2.2.1 _ (l'.2.2.2.2.1 _)), rec_tw W P l'.1.1,
      ← add_zero ((a i).2 : ℂ), twistParameter_real_add]
    congr 2
    refine ((Multiset.map_congr rfl fun c _ => ?_).trans (Multiset.map_id _)).symm
    simp [tw1, twistIrr_zero]
  obtain ⟨r, a, rfl⟩ := ex_fin S
  obtain ⟨r', a', rfl⟩ := ex_fin S'
  have H := (h.and (key r a)).and (key r' a')
  obtain ⟨e, he⟩ := J k r r' _ _ (fun i => (a i).1.1.2.twAbs (a i).2) (fun i => (a' i).1.1.2.twAbs (a' i).2)
    (fun i => (a i).1.2.1) (fun i => (a' i).1.2.1) (by
      have : Infinite (AdelicSymplecticBasics.Pl k) := inferInstance
      obtain ⟨v, ⟨e, t, -, e1⟩, t', -, e2⟩ := H.exists
      simpa [Multiset.card_sum] using congrArg Multiset.card (e1.symm.trans (e.trans e2)))
    (H.mono fun v ⟨⟨e, t, h1, e1⟩, t', h2, e2⟩ => ⟨t, t', h1, h2, e1.symm.trans (e.trans e2)⟩)
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => let ⟨h, u⟩ := he i; unitaryCusp_pair_eq_of_twAbs_eq h (M _ _ _ _ u)
theorem Lt.nz (C3 : CogdellRankinSelbergNonvanishing) {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ} {π : Cusp K.K (Fin n)} {π' : Cusp K.K (Fin m)} {P Pd ε}
    (m0 : 0 < m) (mn : m ≤ n) (u : π.Unitary) (u' : π'.Unitary)
    (h : ∀ v, HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)) {Q f} (F : RankinSelbergFunctionalEquation₅ π π' P Pd ε Q f)
    (dQ : Differentiable ℂ Q) (Q1 : ∀ s : ℂ, 1 < s.re → Q s ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) (q : Q s ≠ 0) : f s ≠ 0 := by
  obtain ⟨g, df, -, ⟨x, c⟩, -⟩ := F
  have me : ∀ s, MeromorphicAt (fun s => f s / Q s) s := fun s =>
    (df.analyticAt s).meromorphicAt.div (dQ.analyticAt s).meromorphicAt
  have := C3 K n m π π' P Pd ε _ m0 mn u u' h (fun s _ => me s) ⟨max x 1, fun s hs => by
    obtain ⟨a, a1, a2⟩ := c s ((le_max_left _ _).trans_lt hs)
    have := Q1 s ((le_max_right _ _).trans_lt hs)
    exact ⟨a, a1, by rw [div_mul_eq_mul_div, a2]; field_simp; simp⟩⟩ s hs
  intro e
  refine absurd ((tendsto_zero_iff_meromorphicOrderAt_pos (me s)).1 ?_) this.not_gt
  have := (df.continuous.continuousAt.div dQ.continuous.continuousAt q).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {s}ᶜ))
  simp only [Pi.div_apply, e, zero_div] at this
  exact this
theorem Lt.functionalEquation_swap₂ {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ} {π : Cusp K.K (Fin n)} {π' : Cusp K.K (Fin m)} {P Pd ε Q f}
    (F : RankinSelbergFunctionalEquation₅ π π' P Pd ε Q f) : RankinSelbergFunctionalEquation₅ π' π P Pd ε Q f := by
  have : tR π' π = tR π π' := funext fun w => laws_real.tensorComm₂ _ _
  unfold RankinSelbergFunctionalEquation₅; rw [this]; exact F
theorem rs (M : LocalHarmonicAnalysis.MultiplicityOne₃) (C1 : CogdellRankinSelbergNiceUnequalRank) (C2 : CogdellRankinSelbergNiceEqualRank) (C3 : CogdellRankinSelbergNonvanishing) : RS := by
  intro K π π' P Pd ε h
  suffices H : ∃ f Q, RankinSelbergFunctionalEquation₅ π.1.2 π'.1.2 P Pd ε Q f ∧ (((∀ t : ℝ, π.dual ≠ π'.abs t) ∧ Q = 1 ∧ Strip f) ∨
      ∃ t : ℝ, π.dual = π'.abs t ∧ f (t * Complex.I) ≠ 0 ∧
        Q = fun s => (s - t * Complex.I) * (s - 1 - t * Complex.I)) ∧ ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0 by
    obtain ⟨f, Q, ⟨g, df, dg, ⟨x, c⟩, ⟨x', c'⟩, e⟩, k, z⟩ := H
    refine ⟨f, g, Q, max x x', df, dg, k, fun s hs => ?_, e, z⟩
    obtain ⟨a, a1, a2⟩ := c s ((le_max_left _ _).trans_lt hs)
    obtain ⟨b, b1, b2⟩ := c' s ((le_max_right _ _).trans_lt hs)
    exact ⟨a, b, a1, b1, a2, b2⟩
  have iff : ∀ t : ℝ, π.dual = π'.abs t ↔ (⟨_, π.1.2.dual⟩ : Σ n, Cusp K.K (Fin n)) =
      ⟨_, π'.1.2.twAbs (t * Complex.I)⟩ := fun t => by
    rw [← π.dual_val, ← π'.abs_val]; exact Subtype.ext_iff
  simp only [Ne, iff]
  clear iff
  obtain ⟨⟨n, π⟩, hn, u⟩ := π
  obtain ⟨⟨m, π'⟩, hm, u'⟩ := π'
  dsimp only at *
  have o : ∀ s : ℂ, (1 : ℂ → ℂ) s ≠ 0 := fun _ => one_ne_zero
  rcases lt_trichotomy m n with l | rfl | l
  · obtain ⟨f, F, b⟩ := C1 K n m π π' P Pd ε hm l u u' fun v => by
      rcases h v with h | h | ⟨h, -⟩
      exacts [h.2, by omega, by omega]
    exact ⟨f, 1, F, .inl ⟨fun t e => l.ne' (Sigma.mk.inj e).1, rfl, b⟩, fun s hs =>
      nz C3 hm l.le u u' h F (differentiable_const _) (fun s _ => o s) hs (o s)⟩
  · obtain ⟨c1, c2⟩ := C2 K m π π' P Pd ε hm u u' fun v => by
      rcases h v with h | h | ⟨_, h⟩
      exacts [by omega, by omega, h]
    by_cases e : ∃ t : ℝ, π.dual = π'.twAbs (t * Complex.I)
    · obtain ⟨t, e⟩ := e
      obtain ⟨f, F, z0, z1⟩ := c2 t (e ▸ unitaryIso_refl _)
      have k : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 + t * Complex.I →
          (s - t * Complex.I) * (s - 1 - t * Complex.I) ≠ 0 := fun s hs e => mul_ne_zero
        (fun e => by have := congrArg Complex.re e; simp at this; linarith) fun e' => e (by linear_combination e')
      refine ⟨f, _, F, .inr ⟨t, by rw [e], z0, rfl⟩, fun s hs => ?_⟩
      by_cases e1 : s = 1 + t * Complex.I
      · exact e1 ▸ z1
      · exact nz C3 hm le_rfl u u' h F (by fun_prop) (fun s hs => k s hs.le fun e => by simp [e] at hs) hs (k s hs e1)
    · obtain ⟨f, F, b⟩ := c1 fun t i => e ⟨t, M _ _ _ _ i⟩
      exact ⟨f, 1, F, .inl ⟨fun t e' => e ⟨t, eq_of_heq (Sigma.mk.inj e').2⟩, rfl, b⟩, fun s hs =>
        nz C3 hm le_rfl u u' h F (differentiable_const _) (fun s _ => o s) hs (o s)⟩
  · have h' : ∀ v, LEpsilonFactorsOfLt (π'.loc v) (π.loc v) (psi (pt K v)) (P v) (Pd v) (ε v) := fun v => by
      rcases h v with h | h | ⟨h, -⟩
      exacts [by omega, h.2, by omega]
    obtain ⟨f, F, b⟩ := C1 K m n π' π P Pd ε hn l u' u h'
    exact ⟨f, 1, functionalEquation_swap₂ F, .inl ⟨fun t e => l.ne (Sigma.mk.inj e).1, rfl, b⟩, fun s hs =>
      nz C3 hn l.le u' u (fun v => .inl ⟨l, h' v⟩) F (differentiable_const _) (fun s _ => o s) hs (o s)⟩
end AutomorphicRepresentationsGL
