import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.ActionOnHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem r1_res {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) (c : Continuous fun z : E × Q => κ z.1 z.2) {O : Subgroup Q} (cr : IsOpenCharacteristicSubgroup O) :
    ∃ g : E →* Monoid.End O, (Continuous fun z : E × O => g z.1 z.2) ∧ ∀ e y, (g e y : Q) = κ e y :=
  ⟨⟨⟨fun e => ((κ e).toMonoidHom.comp O.subtype).codRestrict O fun y => cr.2 _ (c.comp (Continuous.prodMk_right e)) y y.2, MonoidHom.ext fun y => Subtype.ext (show κ 1 y = y by simp)⟩,
    fun e f => MonoidHom.ext fun y => Subtype.ext (show κ (e * f) y = κ e (κ f y) by simp)⟩, (c.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _, fun _ _ => rfl⟩
theorem r1_of (rl : ProPGrothendieck.IR.NormalSubgroupsSpanEqually) (b1 : ProPGrothendieck.IR.B1) (rk : ProPGrothendieck.IR.SurfaceRankInPowerSeriesRing) : ProPGrothendieck.IR.R1 := by
  intro p _ Q _ _ _ _ _ _ g₀ a₀ b₀ G hp pp sf inn hG E _ _ _ _ κ M O O' h x χ cκ eG cr cr' _ u hM ir
  classical
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨kk, tt, g1, g2, g3⟩ := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u).1 ir
  replace rk := rk p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨h', x', χ', u'⟩ := universalStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O' cr'.1
  obtain ⟨g, cg, eg⟩ := r1_res κ cκ cr
  obtain ⟨g', cg', eg'⟩ := r1_res κ cκ cr'
  obtain ⟨τ, cτ, hτ⟩ := r1_tau (foxVectorStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O' h' x' χ' cr' u').1 u' g' cg'
  have kG e : κ e ∈ G := eG ▸ ⟨e, rfl⟩
  replace hτ e (o : τ e = 1) : κ e ∈ M := (hM _).2 ⟨kG e, fun l ho => funext fun y => by
    by_cases m : y ∈ O'
    · exact (congrArg l (eg' e ⟨y, m⟩).symm).trans (hτ e o (fun v => l v) (ho.1.comp continuous_subtype_val) (fun v w => ho.2.2 _ v.2 _ w.2) ⟨y, m⟩)
    · rw [Function.comp_apply, ho.2.1 y m, ho.2.1 _ fun n => m (by simpa [eg'] using (eg' e⁻¹ ⟨_, n⟩ ▸ (g' e⁻¹ ⟨_, n⟩).2 : κ e⁻¹ (κ e y) ∈ O'))]⟩
  let N : Subgroup E :=
    { carrier := {e | ∀ y, χ (g e y) = χ y}
      one_mem' y := by rw [map_one]; rfl
      mul_mem' a b y := by rw [map_mul]; exact (a _).trans (b y)
      inv_mem' {e} a y := (a _).symm.trans (congrArg χ (Subtype.ext (by simp [eg]))) }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {e | ∀ y, χ (g e y) = χ y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (u.2.2.1.comp (cg.comp (Continuous.prodMk_left y))) continuous_const))
  have tI (n : N) (G' : Subgroup (MulAut Q)) (m : κ n ∈ G') : ⇑(g n) ∈ HomologyTrivialStabilizer₂ p (cs G') O := ⟨⟨_, ⟨_, m, rfl⟩, eg n⟩, fun l o y => by
    have := (k1 (g n y * y⁻¹)).2.1.1 (by rw [map_mul, n.2, ← map_mul, mul_inv_cancel, map_one]) l o
    rwa [map_mul, map_inv, mul_inv_eq_one] at this⟩
  have tO k (m : k ∈ HomologyTrivialStabilizer₂ p (cs G) O) : ∃ n : N, k = g n := by
    obtain ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ := m
    obtain ⟨e, rfl⟩ := eG.le c1
    obtain rfl : k = g e := funext fun y => Subtype.ext ((c2 y).trans (eg e y).symm)
    refine ⟨⟨e, fun v => ?_⟩, rfl⟩
    rw [← inv_mul_cancel_right (g e v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  let R := MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let φ : SurfacePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  have cφ : Continuous φ := continuous_pi fun d => continuous_subtype_val.comp (continuous_coeff ℤ_[p] d)
  let ev := (algebraMap R K).comp φ
  have inj : Function.Injective ev := (IsFractionRing.injective R K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  choose J t δ j using fun n : N => (jm _ (tI n G (kG n))).1
  obtain ⟨ρ, d, a, d0, ha, ca, tr⟩ := r1_rep K u (.inl ⟨0, by omega⟩) cφ rfl (f2 R φ cφ) (g.comp N.subtype) (cg.comp (continuous_subtype_val.prodMap continuous_id)) (fun n => n.2)
    fun n => ⟨_, _, _, j n⟩
  replace tr : ∀ (n : N) J t δ, IsSurfaceCohomologyMatrix x χ (g n) J t δ → (ρ n).trace = ev t ∧ (ρ n).det = ev δ := tr
  have gm (n m : N) : ⇑(g n) ∘ g m = g (n * m : N) := by rw [Subgroup.coe_mul, map_mul]; rfl
  have gr {k : Fin ((2 * h - 2) ^ 2) → N} {t : Matrix _ _ (SurfacePowerSeriesRing p h)} (j : ∀ i l, ∃ J δ, IsSurfaceCohomologyMatrix x χ (g (k i) ∘ g (k l)) J (t i l) δ) : (of fun i l => (ρ (k i) * ρ (k l)).trace).det = ev t.det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    obtain ⟨_, _, c⟩ := j i l
    rw [of_apply, ← map_mul]
    exact (tr _ _ _ _ (gm _ _ ▸ c)).1
  choose k hk using fun i => tO _ (g1 i)
  obtain rfl : kk = fun i => ⇑(g (k i)) := funext hk
  have g4 := (gr g2).trans_ne ((map_ne_zero_iff _ inj).2 g3)
  have gs (S : Subgroup N) (G' : Subgroup (MulAut Q)) (m : ∀ n ∈ S, κ n ∈ G') (sp : Submodule.span K (ρ '' S) = ⊤) : SurfaceGramDetNeZero (cs G') x χ := by
    obtain ⟨B, c, e⟩ := exists_gram_det_ne_zero_of_mem_span ((LinearMap.mul K _).compr₂ (traceLinearMap _ K K)) (ρ '' S) ⟨_, 1, S.one_mem, rfl⟩ (by simp [Module.finrank_matrix, sq]) (fun i => ρ (k i)) (fun _ => sp.ge trivial) g4
    choose k' c c' using c
    obtain rfl : B = fun i => ρ (k' i) := (funext c').symm
    have j' i l : ∃ J δ, IsSurfaceCohomologyMatrix x χ (g (k' i) ∘ g (k' l)) J ((of fun i l => t (k' i * k' l)) i l) δ := ⟨_, _, gm _ _ ▸ j _⟩
    exact ⟨fun i => g (k' i), _, fun i => tI _ _ (m _ (c i)), j', fun z => e ((gr j').trans ((congrArg ev z).trans (map_zero _)))⟩
  let S := (τ.comp N.subtype).ker
  have sM n (m : n ∈ S) : κ n ∈ M := hτ _ m
  have s1 := rl p _ K N _ ρ d a S hp d0 ha (span_eq_top_of_trace_gram_det_ne_zero ρ k g4) (.inr ⟨_, inferInstance, inferInstance, _, _, cτ.comp continuous_subtype_val, rfl, ca⟩)
  have s2 := rl p _ K S _ (ρ.comp S.subtype) d (fun n => a n) _ hp d0 (fun n => ha n) (by rw [← s1, Set.image_eq_range]; rfl) (.inl rfl)
  refine ⟨gs S M sM s1, gs ((commutator S).map S.subtype) _ (fun n m => ?_) (by rw [← s2, Subgroup.coe_map, Set.image_image]; rfl), fun r2 => ?_⟩
  · rw [Subgroup.map_subtype_commutator] at m
    have := Subgroup.mem_map_of_mem (κ.comp N.subtype) m
    rw [Subgroup.map_commutator] at this
    have le : S.map (κ.comp N.subtype) ≤ M := Subgroup.map_le_iff_le_comap.2 sM
    exact Subgroup.commutator_mono le le this
  obtain ⟨k₀, γ₀, i, c1, c2⟩ := (rk _ le_rfl).1 r2
  have r0 : 2 * h - 2 ≠ 0 := by omega
  have ct n : constantCoeff (t n) = (2 * h - 2 : ℕ) ∧ constantCoeff (δ n) = 1 := by
    obtain ⟨-, j1, w, w1, -, w2, w3⟩ := j n
    constructor
    · rw [w2, map_sub, map_sub, AddMonoidHom.map_trace, j1, w1, Nat.cast_sub (by omega)]
      simp; ring
    · have := congrArg constantCoeff w3
      rwa [map_mul, w1, one_mul, RingHom.map_det, RingHom.mapMatrix_apply, j1, det_one] at this
  choose γ hγ using fun n => exists_eq_mul_left_of_dvd ((isUnit_iff_constantCoeff.2 ((ct n).2 ▸ isUnit_one)).dvd (a := t n ^ (2 * h - 2)))
  refine (rk _ (Set.image_mono fun k m => ((hM k).1 m).1)).2 (by_contra fun hc => c2 ?_)
  obtain ⟨v, v0, hv⟩ := r1_vec (fun (n : S) a => pderiv (R := ℤ_[p]) (i a) (γ n)) fun n m => by_contra fun o => hc ⟨fun b => g (![n, m] b).1, fun b => γ (![n, m] b).1, i,
    fun b => ⟨tI _ _ (sM _ (Subtype.prop _)), _, _, _, j _, (hγ _).symm⟩, by rw [det_fin_two]; exact sub_ne_zero.2 o⟩
  obtain ⟨Φ, p1, p2⟩ := r1_lift K (φ (v 0) • pderiv (R := ℚ_[p]) (i 0) + φ (v 1) • pderiv (R := ℚ_[p]) (i 1))
  have pd a f : pderiv (R := ℚ_[p]) a (φ f) = φ (pderiv (R := ℤ_[p]) a f) := MvPowerSeries.ext fun d => by
    rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]
  replace p2 f : (Φ (ev f)).snd = ev (v 0 * pderiv (R := ℤ_[p]) (i 0) f + v 1 * pderiv (R := ℤ_[p]) (i 1) f) := by
    have := p2 (φ f)
    rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, pd, pd, smul_eq_mul, smul_eq_mul, ← map_mul φ, ← map_mul φ, ← map_add φ] at this
    exact this
  have : CharZero R := algebraRat.charZero R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have ge {n : N} {J t δ γ} (j : IsSurfaceCohomologyMatrix x χ (g n) J t δ) (e : γ * δ = t ^ (2 * h - 2)) : ev γ * (ρ n).det = (ρ n).trace ^ (2 * h - 2) := by
    rw [(tr _ _ _ _ j).1, (tr _ _ _ _ j).2, ← map_mul, e, map_pow]
  refine exists_vecMul_eq_zero_iff.1 ⟨v, v0, funext fun b => ?_⟩
  obtain ⟨m, _, _, _, j', e⟩ := c1 b
  obtain ⟨n, hn⟩ := tO _ m
  have := r1_der p1 b1 r0 ρ S s1 (fun n m => ⟨(tr _ _ _ _ (j n)).1 ▸ (map_ne_zero_iff _ inj).2 fun o => r0 (by simpa [o] using (ct n).1.symm), _, ge (j n) (hγ n).symm,
    by rw [p2, hv ⟨n, m⟩, map_zero]⟩) n _ (ge (hn ▸ j') e)
  rw [p2, map_eq_zero_iff _ inj] at this
  simpa [vecMul, dotProduct] using this
end ProPGrothendieck.IR
