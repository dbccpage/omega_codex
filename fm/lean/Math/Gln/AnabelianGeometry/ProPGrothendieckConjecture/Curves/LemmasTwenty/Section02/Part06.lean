import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
theorem Fe_of_forall_character_mod_p_eq_one {O : Subgroup P} {n : ℕ} {x y : Fin (n + 2) → O} (h : A.IsFreeProPOn₂ p x) (k : ∀ t : O →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ j, t (y j) = 1) → t = 1) : A.IsFreeProPOn₂ p y := by
  have e : ∀ {D : Type} [Group D] (z : Fin (n + 2) → O) (t : O →* D) v, (∀ i (w : O), w = (z i).1 → t w = v i) ↔ t ∘ z = v := fun z t v =>
    ⟨fun a => funext fun i => a i _ rfl, fun a i w b => by rw [show w = z i from Subtype.ext b]; exact congrFun a i⟩
  have := AbsoluteGenusZero.freeBasisChange_holds p P _ _ O (fun i => (x i).1) (fun i => (y i).1) ⟨fun i => (x i).2, fun D _ _ d v => by simpa only [e] using h.2 D d v⟩ le_rfl (fun i => (y i).2)
    fun t l a => k t l fun j => a j _ rfl
  exact ⟨h.1, fun D _ _ d v => by simpa only [e] using this.2 D d v⟩
theorem character_eq_combination_genus_one {n : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p 1 n P) (y : P) : ∃ a b : ZMod p, ∀ t : P →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ i, t (T.c i (ofAdd 1)) = 1) →
    (t y).toAdd = a * (t (T.a 0)).toAdd + b * (t (T.b 0)).toAdd := by
  have H := fun u v : Multiplicative (ZMod p) => T.univ _ (.of_card (n := 1) (by simp)) (fun _ => u) (fun _ => v) 1 ((map_rel_eq_prod_of_commGroup (.id _) _ _ _).trans (by simp))
  obtain ⟨f, f1, f2, f3, f4⟩ := (H (ofAdd 1) 1).exists
  obtain ⟨g, g1, g2, g3, g4⟩ := (H 1 (ofAdd 1)).exists
  refine ⟨(f y).toAdd, (g y).toAdd, fun t l k => ?_⟩
  let m (c : ZMod p) : Multiplicative (ZMod p) →* Multiplicative (ZMod p) := (AddMonoidHom.mulRight c).toMultiplicative
  have hm : ∀ c z, m c z = ofAdd (z.toAdd * c) := fun _ _ => rfl
  have := (H (t (T.a 0)) (t (T.b 0))).unique (y₁ := t) (y₂ := (m (t (T.a 0)).toAdd).comp f * (m (t (T.b 0)).toAdd).comp g) ⟨l, Fin.forall_fin_one.2 rfl, Fin.forall_fin_one.2 rfl, k⟩
    ⟨(f1.comp (m _)).mul (g1.comp (m _)), fun i => by simp [hm, f2, g2], fun i => by simp [hm, f3, g3], fun i => by simp [f4, g4]⟩
  exact congrArg (fun φ : P →* _ => (φ y).toAdd) this
omit [TopologicalSpace P] in
theorem exists_locallyConstant_character_toZMod [TopologicalSpace P] (τ : P →* Multiplicative ℤ_[p]) (c : Continuous τ) : ∃ t : P →* Multiplicative (ZMod p), IsLocallyConstant t ∧ ∀ y, (t y).toAdd = PadicInt.toZMod (τ y).toAdd := by
  refine ⟨(PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp τ, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, fun _ => rfl⟩
  have := (continuous_toAdd.comp c).continuousAt (x := y) |>.eventually (Metric.ball_mem_nhds _ one_pos)
  refine this.mono fun z h => ?_
  change ofAdd (PadicInt.toZMod (τ z).toAdd) = ofAdd (PadicInt.toZMod (τ y).toAdd)
  rw [ofAdd.injective.eq_iff, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  simpa [dist_eq_norm] using h
theorem isFreeProPOn_dual_elements_and_cusps {O : Subgroup P} [Pf O] {n : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p 1 (n + 1) O) (d : Fin (n + 1) → O) (hd : ∀ b, ∃ (u : ℤ_[p]ˣ) (v : O), v * T.c b (ofAdd (u : ℤ_[p])) * v⁻¹ = d b)
    (τ s : O →* Multiplicative ℤ_[p]) (x : Fin (n + 2) → O) (cτ : Continuous τ) (cs : Continuous s) (t0 : τ (x 0) = ofAdd 1) (s0 : s (x 0) = 1) (s1 : s (x 1) = ofAdd 1)
    (k : ∀ b, τ (d b) = 1 ∧ s (d b) = 1) (hx : ∀ m : Fin n, x m.succ.succ = d m.succ) : A.IsFreeProPOn₂ p x := by
  have kl : ∀ t : O →* Multiplicative (ZMod p), IsLocallyConstant t → ∀ b, t (d b) = 1 → t (T.c b (ofAdd 1)) = 1 := fun t l b h => by
    obtain ⟨u, v, e⟩ := hd b
    have := padicHom_mem_of_isClosed_of_one_mem ((T.c b).comp (padicScalingHom u)) t.ker (t.ker.isClosed_of_isOpen (l.isOpen_fiber 1)) (by
      change t (T.c b (ofAdd (u * 1))) = 1
      simpa [← e] using h) (u⁻¹ : ℤ_[p]ˣ)
    change t (T.c b (ofAdd ((u : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ)))) = 1 at this
    simpa using this
  refine Fe_of_forall_character_mod_p_eq_one (A.P.isFreeProPOn_of_surfaceGroup_with_cusp T (Fintype.equivOfCardEq (by simp))) fun t l h => ?_
  have c1 : ∀ m : Fin n, t (T.c m.succ (ofAdd 1)) = 1 := fun m => kl t l _ (hx m ▸ h _)
  have c2 : ∀ b, t (T.c b (ofAdd 1)) = 1 := Fin.cases (by simpa [T.one, Fin.prod_univ_succ, c1] using (map_rel_eq_prod_of_commGroup t T.a T.b fun i => T.c i (ofAdd 1)).symm) c1
  obtain ⟨f, f1, f2⟩ := exists_locallyConstant_character_toZMod τ cτ
  obtain ⟨g, g1, g2⟩ := exists_locallyConstant_character_toZMod s cs
  have f3 := fun b => kl f f1 b (toAdd.injective (by simp [f2, k]))
  have g3 := fun b => kl g g1 b (toAdd.injective (by simp [g2, k]))
  obtain ⟨a, b, H⟩ := character_eq_combination_genus_one T (x 0)
  obtain ⟨a', b', H'⟩ := character_eq_combination_genus_one T (x 1)
  have e1 := H f f1 f3
  have e2 := H g g1 g3
  have e3 := H t l c2
  have e5 := H' g g1 g3
  have e6 := H' t l c2
  rw [f2 (x _)] at e1
  rw [g2 (x _)] at e2 e5
  simp only [t0, s0, s1, h, toAdd_ofAdd, toAdd_one, map_one, map_zero] at e1 e2 e3 e5 e6
  have dt : (a * b' - b * a') * ((f (T.a 0)).toAdd * (g (T.b 0)).toAdd - (f (T.b 0)).toAdd * (g (T.a 0)).toAdd) = 1 := by
    linear_combination (-(a' * (g (T.a 0)).toAdd + b' * (g (T.b 0)).toAdd)) * e1 - e5 + (a' * (f (T.a 0)).toAdd + b' * (f (T.b 0)).toAdd) * e2
  have n0 := left_ne_zero_of_mul_eq_one dt
  have za : (t (T.a 0)).toAdd = 0 := (mul_eq_zero.1 (by linear_combination b * e6 - b' * e3)).resolve_left n0
  have zb : (t (T.b 0)).toAdd = 0 := (mul_eq_zero.1 (by linear_combination a' * e3 - a * e6)).resolve_left n0
  refine MonoidHom.ext fun y => toAdd.injective ?_
  obtain ⟨u, v, K⟩ := character_eq_combination_genus_one T y
  simp [K t l c2, za, zb]
theorem exists_Sf_genus_one_of_unramified [Pf P] {r n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) P) (U : Subgroup P) (o : IsOpen (U : Set P)) (G : Fin n → Fin (r + 1) × P) (c : ∀ i q, q * S.c i (ofAdd 1) * q⁻¹ ∈ U)
    (hG : ∀ y : Fin (r + 1) × P, ∃! m, y.1 = (G m).1 ∧ y.2 * (G m).2⁻¹ ∈ U) : ∃ T : CuspidalExtension.ProPSurfaceGroup p 1 n U, ∀ b, ∃ (u : ℤ_[p]ˣ) (v : U), (v * T.c b (ofAdd (u : ℤ_[p])) * v⁻¹ : U) = (G b).2 * S.c (G b).1 (ofAdd 1) * (G b).2⁻¹ := by
  classical
  have c' : ∀ i q t, q * S.c i (ofAdd t) * q⁻¹ ∈ U := fun i q t =>
    padicHom_mem_of_isClosed_of_one_mem (S.c i) (U.comap (MulAut.conj q).toMonoidHom) ((U.isClosed_of_isOpen o).preimage (f := fun y => q * y * q⁻¹) (by fun_prop)) (c i q) t
  have cs : OrbifoldSurfaceGroup.IsOpenSubgroupCusps S U (fun b => (G b).1) (fun b => (G b).2) fun _ => 0 := ⟨fun b t => by simp [c'], fun i y => (existsUnique_congr fun m => ⟨fun ⟨a, b⟩ => ⟨a.symm, _, b, 1, by simp⟩, by
    rintro ⟨a, v, b, t, rfl⟩
    exact ⟨a.symm, by simpa only [mul_assoc, ofAdd_toAdd] using mul_mem b (c' i (G m).2 t.toAdd)⟩⟩).1 (hG (i, y))⟩
  obtain ⟨h, T, e, hT⟩ := ((wt_SH p 1 (r + 1) P S U (by omega) (by omega) o).2 _ _ _ _ cs).1
  have : n = U.index * (r + 1) := by
    have := fun i => A.P.sum_cusp_degrees_eq_index cs i
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    rw [← Fintype.card_fin n, ← Fintype.card_congr (Equiv.sigmaFiberEquiv fun b => (G b).1), Fintype.card_sigma]
    simp [this, mul_comm]
  obtain rfl : h = 1 := by
    rw [show 2 * 1 + (r + 1) - 2 = r + 1 by omega] at e
    omega
  exact ⟨T, by simpa only [pow_zero] using hT⟩
theorem genusOneAuxiliaryLemma_holds : GenusOneAuxiliaryLemma := by
  intro p _ Y r S l
  have : Pf Y.Q := {}
  have := profinite_of_isOpen_subgroup_torsion l.U.toSubgroup l.U.isOpen
  obtain ⟨c1, c2, c3, -, c5, c6, c7⟩ := l.cl
  choose d d1 d2 using c7
  obtain ⟨T, hT⟩ := exists_Sf_genus_one_of_unramified S l.U.toSubgroup l.U.isOpen l.G (fun i q => by have := (d i q).2; rwa [d1] at this) l.cs.2.1
  exact isFreeProPOn_dual_elements_and_cusps T (fun b => d (l.G b).1 (l.G b).2) (fun b => let ⟨u, v, e⟩ := hT b; ⟨u, v, Subtype.ext (e.trans (d1 _ _).symm)⟩) l.τ l.s l.x c1 c2 c3 c5 c6 (fun b => d2 _ _)
    fun m => Subtype.ext ((l.cs.1 m).trans (d1 _ _).symm)
end ProPGrothendieck.CurveTowers.T.B
