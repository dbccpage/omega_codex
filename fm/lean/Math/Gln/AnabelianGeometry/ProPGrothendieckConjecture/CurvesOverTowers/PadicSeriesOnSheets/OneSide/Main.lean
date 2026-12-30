import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OneSide.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {d : SheetWithZero 2 X} {e : X.Au → ℤ_[p]}
theorem integralClass_sum_smul {k : ℕ} {b : Fin k → X.Au → ℤ_[p]} (h : ∀ i, A.IsPadicClass p (b i)) (a : Fin k → ℤ_[p]) : A.IsPadicClass p (∑ i, a i • b i) :=
  Finset.cons_induction (l2_h0 (pure_le_nhds 0)) (fun i s _ k => by rw [Finset.sum_cons, add_comm]; exact class_add_smul k (h i) _) Finset.univ
theorem t3_sd (p2 : p ≠ 2) (ly : ValuesAtPointsOverPoint₂) (h : IsSimpleZeroOffCusps A e d) {k : ℕ} {b : Fin k → X.Au → ℤ_[p]} (hb : ∀ i, A.IsPadicClass p (b i)) (sp : ∀ x, A.IsPadicClass p x → ∃ a : Fin k → ℤ_[p], ∑ i, a i • b i = x) {B} (io : Io' A d B) :
    ∃ (G : Fin k → ℂ_[p]⟦X⟧) (w : ℂ_[p]) (i : Fin k), w ≠ 0 ∧ w ^ 2 = dv d.φ d.z 1 ∧ (∀ i, G i ∈ convergentSeries₂ p) ∧ coeff 0 (G i) ≠ 0 ∧ (∀ (a : Fin k → ℤ_[p]) x, HasValueAtPoint₂ A (∑ i, a i • b i) d x → x = w * ∑ i, zC p (a i) * coeff 0 (G i)) ∧
      (∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, ∀ j, σ • (coeff 0 (G j) / coeff 0 (G i)) = coeff 0 (G j) / coeff 0 (G i)) → H.relIndex B = 0) ∧
      ∀ U e₁ d₁ (m : ℕ) (ϖ : ℂ_[p]), A.IsCoveringWithSameCusps U → IsSimpleZeroOffCusps U e₁ d₁ → LiesOverPoint₃ A d d₁ → Set.indicator U.J e = p ^ m • e₁ → ϖ ≠ 0 → ∃ φ : Fin k → _, (∀ i, IsFormSeriesOnSheet U (Set.indicator U.J (b i)) d₁ (φ i)) ∧ ∀ ε j (ι : Fin (j + 1) → Fin k),
        rs d₁.φ d₁.z (Fin.cons ε (φ ∘ ι)) = coeff j ((∏ t, C ((p : ℂ_[p]) ^ m / ϖ) * rescale (ϖ / w) (G (ι t))) * (C (ϖ / w) * rescale (ϖ / w) (mk (dv ε d₁.z)))) := by
  obtain ⟨o, n, z0, γ, ex⟩ := t3_z p2 h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (dv d.φ d.z 1) two_pos
  have w0 : w ≠ 0 := fun q => γ (by simp [← hw, q])
  choose φ l using fun i => ex _ (hb i)
  let G i := C w * mk (dv (φ i) d.z) * (mk fun i => dv d.φ d.z (i + 1))⁻¹
  have az (a : Fin k → ℤ_[p]) x (q : HasValueAtPoint₂ A (∑ i, a i • b i) d x) : x = w * ∑ i, zC p (a i) * coeff 0 (G i) := by
    obtain ⟨ψ, m, rfl⟩ := q
    rw [derivCoeff_formSeries_sum_smul p2 h l a m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [G, ← hw]; field_simp
  have rz {σ : padicAbsGaloisGroup p} {u v : ℂ_[p]} (v0 : v ≠ 0) (q : ∀ i, σ • coeff 0 (G i) * v = u * coeff 0 (G i)) : FixesValueRatiosAtPoint A d σ := fun f f' x x' r r' => by
    obtain ⟨a, rfl⟩ := sp f (r.elim fun _ m => m.1.2.2.1)
    obtain ⟨a', rfl⟩ := sp f' (r'.elim fun _ m => m.1.2.2.1)
    have s (a : Fin k → ℤ_[p]) : σ • (∑ i, zC p (a i) * coeff 0 (G i)) * v = u * ∑ i, zC p (a i) * coeff 0 (G i) := by
      rw [padicAbsGalois_smul_def, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← padicAbsGalois_smul_def, padicComplex_galois_smul_mul₂, mul_assoc, q, show σ • zC p (a i) = zC p (a i) from padicAbsGalois_smul_algebraMap σ _]; ring
    rw [az a x r, az a' x' r', padicComplex_galois_smul_mul₂, padicComplex_galois_smul_mul₂]
    exact mul_right_cancel₀ v0 (by linear_combination σ • w * w * ((∑ i, zC p (a' i) * coeff 0 (G i)) * s a - (∑ i, zC p (a i) * coeff 0 (G i)) * s a'))
  obtain ⟨i, i0⟩ : ∃ i, coeff 0 (G i) ≠ 0 := not_forall.1 fun q => by
    simpa using io ⊤ fun σ _ => rz (u := 0) one_ne_zero fun i => by rw [q i, padicAbsGalois_smul_def]; simp
  refine ⟨G, w, i, w0, hw, fun i => mul_mem (mul_mem (.of_forall fun _ => rescale_C_mem_tateAlgebra _ _) (derivCoeff_shift_mem_convergentSeries (l i).1 n z0 0)) (t3_inv (derivCoeff_shift_mem_convergentSeries o.1 n z0 1) (by simpa using γ)), i0, az,
    fun H q => io H fun σ s => rz (u := σ • coeff 0 (G i)) i0 fun j => ?_, fun U e₁ d₁ m ϖ le z y q ϖ0 => ?_⟩
  · have := q σ s j
    rw [padicAbsGalois_smul_def, map_div₀, div_eq_div_iff ((_root_.map_ne_zero _).2 i0) i0] at this
    exact this.trans (mul_comm _ _)
  · obtain ⟨o₁, -, -, -, ex₁⟩ := t3_z p2 z
    have L := (ly p X p2 A e d U e₁ d₁ h le z y).1
    choose φ₁ l₁ using fun i => ex₁ _ (hom_indicator_of_le (hb i) le)
    obtain ⟨ψ, c⟩ := ex₁ _ (hom_indicator_of_le o.2.2.1 le)
    have e : (p : ℂ_[p]) ^ m / ϖ * w * (ϖ / w) = p ^ m := by field_simp
    refine ⟨φ₁, l₁, fun ε j ι => coeff_eq_coeff_prod_rescale_mul (e.trans_ne (pow_ne_zero _ (NeZero.ne _))) (fun j => ?_) fun t => L _ _ _ (l _) (l₁ _)⟩
    rw [e, ← L _ _ _ o c, derivCoeff_formSeries_sum_smul p2 z (k := 1) (fun _ => o₁) (fun _ => p ^ m) (ψ := ψ) (by rwa [Fin.sum_univ_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← q])]; simp
theorem oneSide_aux_of_smallGraphTransport {X' : ClosedCurveField p} (sv : SmallGraphTransport) (p2 : p ≠ 2) {A A' n R} (pv : CurveWithCusps.IsSmallIsomorphismGraph (X := X) (X' := X') A A' n R) : (∀ b, A.IsPadicClass p b → ∃! b', A'.IsPadicClass p b' ∧ MatchAlongGraph A R b b') ∧ (∀ b', A'.IsPadicClass p b' → ∃ b, A.IsPadicClass p b ∧ MatchAlongGraph A R b b') ∧ ∀ g ∈ R, g.1 ∈ A.J ↔ g.2 ∈ A'.J := by
    have j g (m : g ∈ R) : g.1 ∈ A.J ↔ g.2 ∈ A'.J := ⟨fun a => ((pv.1.nm g m).2 (res_eq_one_of_mem_J a)).2, fun a => ((pv.2.1.nm _ ⟨g, m, rfl⟩).2 (res_eq_one_of_mem_J a)).2⟩
    exact ⟨fun b h => (sv p X p2 A X' A' n R pv).2.2.1 _ _ b h (t3_k h), fun b h => ((sv p X' p2 A' X A n _ (sv p X p2 A X' A' n R pv).1).2.2.1 _ _ b h (t3_k h)).exists.imp fun _ q => ⟨q.1, fun g m a => (q.2 _ ⟨g, m, rfl⟩ ((j g m).1 a)).symm⟩, j⟩
theorem oneSide_level_of_smallGraphTransport {X' : ClosedCurveField p} (sv : SmallGraphTransport) (lf : LF) (p2 : p ≠ 2) {A' n R e' k} {d : Fin k → _} {d' : Fin k → _} (pv : A.IsSmallIsomorphismGraph (X' := X') A' n R) (zf : IsZeroFamilyOffCusps A e d) (zf' : IsZeroFamilyOffCusps A' e' d') (mt : MatchAlongGraph A R e e') (on : e.Surjective) (k0 : k ≠ 0) (m : ℕ) :
    ∃ U U' R₁ e₁ e₁' s s', A.IsCoveringWithSameCusps U ∧ A'.IsCoveringWithSameCusps U' ∧ U.IsSmallIsomorphismGraph U' (n + 1) R₁ ∧ (∀ u, u ∈ U.J ↔ u ∈ A.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e u) ∧ (∀ u, u ∈ U'.J ↔ u ∈ A'.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e' u) ∧ U.IsPadicClass p e₁ ∧ U'.IsPadicClass p e₁' ∧ e₁.Surjective ∧ MatchAlongGraph U R₁ e₁ e₁' ∧
      Set.indicator U.J e = p ^ (m + 1) • e₁ ∧ Set.indicator U'.J e' = p ^ (m + 1) • e₁' ∧ s ∈ A.J ∧ s' ∈ A'.J ∧ e s = p ^ m ∧ e' s' = p ^ m ∧ (∀ {x x'}, MatchAlongGraph A R (M := ℤ_[p]) x x' → MatchAlongGraph U R₁ (Set.indicator U.J x) (Set.indicator U'.J x')) ∧
      ∀ {x x'}, U.IsPadicClass p x → U'.IsPadicClass p x' → MatchAlongGraph U R₁ x x' → (∑ i ∈ Finset.range p, cj ℤ_[p] (s ^ i) x = 0 ↔ ∑ i ∈ Finset.range p, cj ℤ_[p] (s' ^ i) x' = 0) := by
  have mr := @oneSide_aux_of_smallGraphTransport p _ X X' sv p2
  have he := (t3_z p2 (zf ⟨0, k0.bot_lt⟩).1).1.2.2.1
  have os (x) (x0 : x ≠ 0) : ∃ s ∈ A.J, e s = x := (on x).imp fun s q => ⟨by_contra fun u => x0 (q ▸ he.2.1 s u), q⟩
  obtain ⟨K, oK, zK⟩ := l1_op he (m + 1)
  obtain ⟨U, le, eU⟩ := (levelsRanksParameters_holds p X p2 A).1 ⟨⟨⟨{u ∈ A.J | (p : ℤ_[p]) ^ (m + 1) ∣ e u}, fun a c => ⟨mul_mem a.1 c.1, he.1 _ a.1 _ c.1 ▸ a.2.add c.2⟩⟩, one_mem _, map_one_eq_zero_of_hom he ▸ dvd_zero _⟩, fun a => ⟨inv_mem a.1, vertexHom_map_inv he a.1 ▸ a.2.neg_right⟩⟩
    (l1_up oK (fun s j => ⟨oK.1 j, Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow _).le (zK s j))⟩) fun _ j => j.1)
  replace eU u : u ∈ U.J ↔ u ∈ A.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e u := eU ▸ Iff.rfl
  obtain ⟨U', R₁, le', pv₁, lR, -⟩ := (sv p X p2 A X' A' n R pv).2.2.2.1 U le
  have r1 g (u : g ∈ R) (j : g.1 ∈ U.J ∨ g.2 ∈ U'.J) : g ∈ R₁ := by
    rcases j with j | j
    · obtain ⟨s, q⟩ := pv₁.1.su _ j
      obtain ⟨y, y1, y2⟩ := (pv₁.2.1.k (g.2 * s⁻¹)).2 (((levelsRanksParameters_holds p X' p2 A').2.1 U' le').1.ge ((pv.2.1.k _).1 ⟨_, mul_mem u (inv_mem (lR q)), by ext1 <;> simp⟩))
      convert mul_mem y1 q; ext1 <;> simp [show y.1 = 1 from congrArg Prod.snd y2, show y.2 = _ from congrArg Prod.fst y2]
    · obtain ⟨s, ⟨a, c⟩, q, ⟨⟩⟩ := pv₁.2.1.su _ j
      convert mul_mem ((pv₁.1.k (g.1 * a⁻¹)).2 (((levelsRanksParameters_holds p X p2 A).2.1 U le).1.ge ((pv.1.k _).1 (by convert mul_mem u (inv_mem (lR q)) using 1; ext1 <;> simp)))) q; ext1 <;> simp
  have ju g (u : g ∈ R) : g.1 ∈ U.J ↔ g.2 ∈ U'.J := ⟨fun j => ((mr pv₁).2.2 g (r1 g u (.inl j))).1 j, fun j => ((mr pv₁).2.2 g (r1 g u (.inr j))).2 j⟩
  have su' u (j : u ∈ A'.J) : ∃ s ∈ A.J, (s, u) ∈ R := by obtain ⟨_, ⟨a, c⟩, q, ⟨⟩⟩ := pv.2.1.su _ j; exact ⟨a, ((mr pv).2.2 _ q).2 j, q⟩
  have eU' u : u ∈ U'.J ↔ u ∈ A'.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e' u := (and_iff_right_of_imp fun j => le'.1.1 j).symm.trans (and_congr_right fun j => (su' u j).elim fun s q => by rw [← ju _ q.2, eU, mt _ q.2 q.1, and_iff_right q.1])
  obtain ⟨j, e₁, h₁, o₁, q₁⟩ := (lf p X p2 A e k d U zf le).1 k0
  obtain rfl : j = m + 1 := by
    have v s (u : s ∈ U.J) : e s = p ^ j * e₁ s := (Set.indicator_of_mem u e).symm.trans ((congrFun q₁ s).trans (by simp))
    have D {a b} := pow_dvd_pow_iff (a := (p : ℤ_[p])) (m := a) (n := b) (NeZero.ne _) PadicInt.prime_p.not_unit
    obtain ⟨s, a, c⟩ := os _ (pow_ne_zero (m + 1) (NeZero.ne (p : ℤ_[p])))
    obtain ⟨u, z⟩ := o₁ 1
    have uj : u ∈ U.J := by_contra fun q => one_ne_zero (z ▸ h₁.2.1 u q)
    exact le_antisymm (D.1 ⟨_, c ▸ v s ((eU s).2 ⟨a, c ▸ dvd_rfl⟩)⟩) (D.1 (by simpa [v u uj, z] using ((eU u).1 uj).2))
  have mi {x x'} (q : MatchAlongGraph A R (M := ℤ_[p]) x x') : MatchAlongGraph U R₁ (Set.indicator U.J x) (Set.indicator U'.J x') := fun g u j => by rw [Set.indicator_of_mem j, Set.indicator_of_mem ((ju g (lR u)).1 j), q g (lR u) (le.1.1 j)]
  obtain ⟨e₁', h₁', m₁⟩ := ((mr pv₁).1 _ h₁).exists
  have q₁' : Set.indicator U'.J e' = p ^ (m + 1) • e₁' := ((mr pv₁).1 _ (hom_indicator_of_le he le)).unique ⟨hom_indicator_of_le (t3_z p2 (zf' ⟨0, k0.bot_lt⟩).1).1.2.2.1 le', mi mt⟩
    ⟨by simpa only [Fin.sum_univ_one, Nat.cast_smul_eq_nsmul] using integralClass_sum_smul (k := 1) (fun _ => h₁') fun _ => (p ^ (m + 1) : ℕ), fun g u j => by rw [q₁]; exact congrArg (p ^ (m + 1) • ·) (m₁ g u j)⟩
  obtain ⟨s, sj, es⟩ := os _ (pow_ne_zero m (NeZero.ne (p : ℤ_[p])))
  obtain ⟨s', ss⟩ := pv.1.su s sj
  have sj' : s' ∈ A'.J := ((mr pv).2.2 _ ss).1 sj
  have ft {x x'} (h : U.IsPadicClass p x) (h' : U'.IsPadicClass p x') (q : MatchAlongGraph U R₁ x x') : ∑ i ∈ Finset.range p, cj ℤ_[p] (s ^ i) x = 0 ↔ ∑ i ∈ Finset.range p, cj ℤ_[p] (s' ^ i) x' = 0 := by
    have v g (u : g ∈ R) : x g.1 = x' g.2 := (em (g.1 ∈ U.J)).elim (fun j => q g (r1 g u (.inl j)) j) fun j => (h.2.1 _ j).trans (h'.2.1 _ fun a => j ((ju g u).2 a)).symm
    have v' g (u : g ∈ R) : (∑ i ∈ Finset.range p, cj ℤ_[p] (s ^ i) x) g.1 = (∑ i ∈ Finset.range p, cj ℤ_[p] (s' ^ i) x') g.2 := by
      simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => v _ (mul_mem (mul_mem (inv_mem (pow_mem ss i)) u) (pow_mem ss i))
    have o {X : ClosedCurveField p} {A U : CurveWithCusps X} (le : A.IsCoveringWithSameCusps U) {x s u} (h : U.IsPadicClass p x) (j : s ∈ A.J) (n : u ∉ A.J) : (∑ i ∈ Finset.range p, cj ℤ_[p] (s ^ i) x) u = 0 := by
      rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => h.2.1 _ fun a => n (((normalizes_inv (normalizes_of_mem_group (pow_mem j i))).1 u).1 (le.1.1 a))
    exact ⟨fun a => funext fun u => (em _).elim (fun j => (su' u j).elim fun t c => (v' _ c.2).symm.trans (congrFun a t)) (o le' h' sj'), fun a => funext fun u => (em _).elim (fun j => (pv.1.su u j).elim fun t c => (v' _ c).trans (congrFun a t)) (o le h sj)⟩
  exact ⟨U, U', R₁, e₁, e₁', s, s', le, le', pv₁, eU, eU', h₁, h₁', o₁, m₁, q₁, q₁', sj, sj', es, (mt _ ss sj).symm.trans es, mi, ft⟩
theorem t3_of (sv : SmallGraphTransport) (bv : SmallTowerSecondLemma) (ev : CuspOrbitProperty) (ly : ValuesAtPointsOverPoint₂) (lf : LF) (ne : ExponentNonzeroOnLine) (nt : WildIndexProperty) (fw : FaithfulClassesNearZero) (hr : ResiduesMatched) : T3 := by
  intro p _ X p2 A X' A' n R pv e e' k c d d' ek zf zf' mt on B k0 wl io
  have mr := @oneSide_aux_of_smallGraphTransport p _ X X' sv p2
  obtain ⟨⟨κ, b, -, sp⟩, -⟩ := bv p X p2 A
  have hb i := (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  replace sp x h := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp x).1 h)
  choose b' hb' mb using fun i => ((mr pv).1 _ (hb i)).exists
  have ms (a : Fin κ → ℤ_[p]) {x} (h : A'.IsPadicClass p x) (m : MatchAlongGraph A R (∑ i, a i • b i) x) : ∑ i, a i • b' i = x := ((mr pv).1 _ (integralClass_sum_smul hb a)).unique ⟨integralClass_sum_smul hb' a, fun g u j => by simp [mb _ g u j]⟩ ⟨h, m⟩
  choose G w i0 w0 w2 cG g0 az iG rG using fun i => t3_sd p2 ly (zf i).1 hb sp (io i).1
  choose G' w' i0' w0' w2' cG' g0' az' iG' rG' using fun i => t3_sd p2 ly (zf' i).1 hb' (fun x h => by
    obtain ⟨y, u, m⟩ := (mr pv).2.1 x h
    obtain ⟨a, rfl⟩ := sp y u
    exact ⟨a, ms a h m⟩) (io i).2
  by_contra no
  have this i j : ∃ N P, MvPolynomial.IsHomogeneous (R := ℚ_[p]) P N ∧ ‖MvPolynomial.aeval (coeff 0 ∘ G i) P‖ ≠ ‖MvPolynomial.aeval (coeff 0 ∘ G' j) P‖ := by
    by_contra! q
    obtain ⟨τ, u, u0, t⟩ := nt p p2 κ _ _ q
    have := (_root_.map_ne_zero (galoisExtendCompletion τ)).2 (w0 i)
    refine no ⟨i, j, τ, w' j * u / galoisExtendCompletion τ (w i), div_ne_zero (mul_ne_zero (w0' j) u0) this, fun x x' y y' m r r' => ?_⟩
    obtain ⟨a, rfl⟩ := sp x (r.elim fun _ m => m.1.2.2.1)
    obtain rfl := ms a (r'.elim fun _ m => m.1.2.2.1) m
    rw [az i a y r, az' j a y' r', padicAbsGalois_smul_def, map_mul, map_sum, ← mul_assoc, div_mul_cancel₀ _ this, mul_assoc, Finset.mul_sum _ _ u]
    exact congrArg _ (Finset.sum_congr rfl fun s _ => by rw [map_mul, show galoisExtendCompletion τ (zC p (a s)) = zC p (a s) from padicAbsGalois_smul_algebraMap τ _, mul_left_comm]; exact congrArg _ (t s))
  choose N P ho nP using this
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-p : ℂ_[p]) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  choose ϖ hϖ using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (2 * p ^ (m + 1) * π) two_pos
  have T (u) : Tendsto (fun m => ϖ m / u) atTop (𝓝 0) := zero_div u ▸ (tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa [← hϖ, -norm_mul] using ((((tendsto_add_atTop_iff_nat 1).2 tendsto_prime_pow_zero).const_mul 2).mul_const π).norm.sqrt)).div_const u
  obtain ⟨m, ⟨f1, f2⟩, t⟩ := (((eventually_all.2 fun i => fw p X p2 A e _ pv.1.hy (zf i).1).and (eventually_all.2 fun i => fw p X' p2 A' e' _ pv.2.1.hy (zf' i).1)).and (eventually_all.2 fun i => eventually_all.2 fun j => (nP i j).lt_or_gt.elim
    (fun l => (t3_no ne p2 X'.ep X.ep (cG' j) (cG i) (ho i j) l (g0' j) wl (iG' j) (T (w' j)) (T (w i))).mono fun _ => Or.inl) fun l => (t3_no ne p2 X.ep X'.ep (cG i) (cG' j) (ho i j) l (g0 i) wl (iG i) (T (w i)) (T (w' j))).mono fun _ => Or.inr)).exists
  have ϖ0 : ϖ m ≠ 0 := fun q => by simpa [q, NeZero.ne p, show π ≠ 0 from fun z => by simp [z, Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt, NeZero.ne p] at hπ] using hϖ m
  obtain ⟨U, U', R₁, e₁, e₁', s, s', le, le', pv₁, eU, eU', h₁, h₁', o₁, m₁, q₁, q₁', sj, sj', es, es', mi, ft⟩ := oneSide_level_of_smallGraphTransport sv lf p2 pv zf zf' mt on k0 m
  have E := (ev p X p2 A).2 k c U ek le
  have l1 := (lf p X p2 A e k d U zf le).2 _ _ h₁ q₁
  have l2 := (lf p X' p2 A' e' k d' U' zf' le').2 _ _ h₁' q₁'
  rw [show k * U'.J.relIndex A'.J = k * U.J.relIndex A.J by simpa [-mul_eq_mul_left_iff] using ((ev p X' p2 A').2 k c U' ((sv p X p2 A X' A' n R pv).2.1 k c ek) le' 2 Nat.prime_two 1 U' (curveWithCusps_le_self _)).symm.trans ((sv p X p2 U X' U' _ R₁ pv₁).2.1 _ c E 2 Nat.prime_two 1 U' (curveWithCusps_le_self _))] at l2
  obtain ⟨D, z, y⟩ := l1
  obtain ⟨D', z', y'⟩ := l2
  obtain ⟨j₁, M, -, s1, s2, H⟩ := hr p X p2 U X' U' _ R₁ pv₁ e₁ e₁' _ c D D' E z z' m₁ o₁ ⟨0, (mul_ne_zero k0 ((levelsRanksParameters_holds p X p2 A).2.1 U le).2.2.2.1).bot_lt⟩
  generalize (⟨0, _⟩ : Fin _) = i₁ at H
  obtain ⟨i, y⟩ := y i₁
  obtain ⟨j, y'⟩ := y' j₁
  obtain ⟨a1, a2⟩ := f1 i U e₁ _ (ϖ m / w i) π s sj le eU (z i₁).1 y es hπ (by rw [← w2, ← hϖ, ← mul_pow, mul_div_cancel₀ _ (w0 i)])
  obtain ⟨a1', a2'⟩ := f2 j U' e₁' _ (ϖ m / w' j) π s' sj' le' eU' (z' j₁).1 y' es' hπ (by rw [← w2', ← hϖ, ← mul_pow, mul_div_cancel₀ _ (w0' j)])
  obtain ⟨φ, l, r⟩ := rG i U e₁ _ _ _ le (z i₁).1 y q₁ ϖ0
  obtain ⟨φ', l', r'⟩ := rG' j U' e₁' _ _ _ le' (z' j₁).1 y' q₁' ϖ0
  have K {x x' ε ε'} (q : MatchAlongGraph U R₁ x x') (a : IsFormSeriesOnSheet U x (D i₁) ε) (a' : IsFormSeriesOnSheet U' x' (D' j₁) ε') g u t (ι : Fin (t + 1) → Fin κ) := (congrArg₂ (KummerExponentsMatch X.ζ X'.ζ _) (r ε t ι) (r' ε' t ι)).mp <| H g u t (Fin.cons x fun t => Set.indicator U.J (b (ι t))) (Fin.cons x' fun t => Set.indicator U'.J (b' (ι t))) _ _ (Fin.cases ⟨q, a, a'⟩ fun t => ⟨mi (mb (ι t)), l _, l' _⟩)
  have nz {ρ : ℂ_[p]} (h : ρ ≠ 0) {f : ℕ → ℂ_[p]} (n : f ≠ 0) : C ρ * rescale ρ (mk f) ≠ 0 := fun q => n (funext fun i => by simpa [h] using congrArg (coeff i) q)
  have c0 := div_ne_zero (pow_ne_zero (m + 1) (NeZero.ne (p : ℂ_[p]))) ϖ0
  rcases t i j with t | t
  · obtain ⟨x', ε', a', f', n'⟩ := a2'
    obtain ⟨x, h, q⟩ := (mr pv₁).2.1 x' a'.2.2.1
    obtain ⟨ε, a⟩ := (t3_z p2 (z i₁).1).2.2.2.2 x h
    exact t _ π _ _ _ c0 hπ (isSumOfExpSquareSeries_C_mul (a1' _ _ a' f') _) (isSumOfExpSquareSeries_C_mul (a1 _ _ a ((ft h a'.2.2.1 q).2 f')) _) (nz (div_ne_zero ϖ0 (w0' j)) n') s2 (by
      rintro _ ⟨g, u, rfl⟩; exact ⟨_, fun t ι => (K q a a' g u t ι).mono fun _ => Exists.imp fun _ => And.symm⟩)
  · obtain ⟨x, ε, a, f, n⟩ := a2
    obtain ⟨x', h, q⟩ := ((mr pv₁).1 x a.2.2.1).exists
    obtain ⟨ε', a'⟩ := (t3_z p2 (z' j₁).1).2.2.2.2 x' h
    exact t _ π _ _ _ c0 hπ (isSumOfExpSquareSeries_C_mul (a1 _ _ a f) _) (isSumOfExpSquareSeries_C_mul (a1' _ _ a' ((ft a.2.2.1 h q).1 f)) _) (nz (div_ne_zero ϖ0 (w0 i)) n) s1 (by rintro _ ⟨g, u, rfl⟩; exact ⟨_, K q a a' g u⟩)
end ProPGrothendieck.CurvesOverTowers
