import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.RigidityTwoZeros

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
open PadicInt
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c : Cusp₂ S} {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]}
  (K : LayerProperties S O) (s : IsCuspCharacter O e ψ) {T : Finset (Cusp₂ S)} (t : IsCuspTransversal O T) {m : ℕ} {θ : ℂ_[p]} (pr : IsPrimitiveRoot θ (p ^ m))
include K s t pr
theorem lm_hs {f : P → ℂ_[p]} (fc : ContinuousOn f O) (fm : ∀ y ∈ O, ∀ z ∈ O, f (y * z) = f y + θ ^ (ψ y).appr m * f z) (f0 : ∀ a ∈ T, (p : ℤ_[p]) ^ m ∣ e a → f (gn O a) = 0) :
    CappedCoveringEigenspace O S ψ m θ f ∧ ∀ y ∈ O, ∀ z ∈ O, f (y * z * y⁻¹) = (1 - θ ^ (ψ z).appr m) * f y + θ ^ (ψ y).appr m * f z := by
  have w1 := primitiveRoot_pow_appr_eq_one_iff₃ pr
  have cj : ∀ y ∈ O, ∀ z ∈ O, f (y * z * y⁻¹) = (1 - θ ^ (ψ z).appr m) * f y + θ ^ (ψ y).appr m * f z := fun y u z v => by
    have := fm _ (mul_mem (mul_mem u v) (inv_mem u)) y u
    rw [inv_mul_cancel_right, s.cj u v, fm y u z v] at this
    linear_combination -this
  have f1 : f 1 = 0 := by simpa [(w1 _).2 (s.one ▸ dvd_zero _)] using fm 1 O.one_mem 1 O.one_mem
  refine ⟨?_, cj⟩
  rintro _ rfl
  have q : ∀ y ∈ O, ∀ z ∈ {z | z ∈ O ∧ (p : ℤ_[p]) ^ m ∣ ψ z}, f (y * z * y⁻¹) = θ ^ (ψ y).appr m * f z := fun y u z v => by rw [cj y u z v.1, (w1 _).2 v.2, sub_self, zero_mul, zero_add]
  refine ⟨fc.mono fun _ => And.left, fun y u z v => by rw [fm y u.1 z v.1, (w1 _).2 u.2, one_mul], fun a τ v => ?_, q⟩
  obtain ⟨a, ⟨u, y, n, rfl⟩, -⟩ := t a
  have o : a.1 τ ∈ O := ((O.mul_mem_cancel_right (inv_mem n)).trans (O.mul_mem_cancel_left n)).1 v.1
  have o' : (p : ℤ_[p]) ^ m ∣ ψ (a.1 τ) := s.cj n o ▸ v.2
  refine (q y n _ ⟨o, o'⟩).trans (mul_eq_zero_of_right _ ?_)
  obtain ⟨k, g, cm, -⟩ := K.cusp a
  by_cases l : (p : ℤ_[p]) ^ m ∣ e a
  · obtain ⟨τ, rfl⟩ := (cm _).1 o
    have z := fun τ => (cm _).2 (dvd_mul_right _ τ)
    refine congrFun (denseRange_natCast.equalizer (fc.comp_continuous ((cusp_continuous a).comp (continuous_const_mul _)) z) (continuous_const (y := 0)) (funext fun n => ?_)) τ
    show f (a.1 (p ^ k * n)) = 0
    induction n with
    | zero => rwa [Nat.cast_zero, mul_zero, left_eq_mul.1 ((congrArg a.1 (add_zero 0).symm).trans (cusp_map_add a 0 0))]
    | succ n ih => rw [Nat.cast_succ, mul_add_one, cusp_map_add, ← g, fm _ (z _) _ (K.gm a), ih, f0 a u l, mul_zero, add_zero]
  · have := q _ (K.gm a) _ ⟨o, o'⟩
    rw [s.2.2, g, ← cusp_map_add, add_comm, cusp_map_add, mul_inv_cancel_right] at this
    exact (mul_left_eq_self₀.1 this.symm).resolve_left (mt (w1 _).1 l)
theorem lm_nz (tp : ThreeDistinctCuspClasses O a b c) (n : ∀ z ∈ ({a, b, c} : Finset (Cusp₂ S)), ¬ (p : ℤ_[p]) ^ m ∣ e z) : ∃ l, CappedCoveringEigenspace O S ψ m θ l ∧ ∃ z ∈ O, (p : ℤ_[p]) ^ m ∣ ψ z ∧ l z ≠ 0 := by
  obtain ⟨a', ⟨ma, ca⟩, -⟩ := t a
  obtain ⟨b', ⟨mb, cb⟩, -⟩ := t b
  obtain ⟨c', ⟨mc, cc⟩, -⟩ := t c
  obtain ⟨Φ, fc, fm, f0⟩ := exists_shift_cocycle_with_values (K.free T t a' ma) s.1 s.2.1 m fun z => if z.1 = b' then 1 else 0
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp Coe.ringHom
  have ic : Continuous ι := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  obtain ⟨f, hf⟩ : ∃ f : P → ℂ_[p], f = fun z => ∑ i, ι (Φ z i) * θ ^ i.val := ⟨_, rfl⟩
  have z : ∀ z ∈ T.erase a', f (gn O z) = if z = b' then 1 else 0 := fun z v => by simp [hf, f0 ⟨z, v⟩, apply_ite ι]
  have g : ∀ y ∈ O, ∀ z ∈ O, f (y * z) = f y + θ ^ (ψ y).appr m * f z := fun y u z v => by
    simp only [hf, fm y u z v, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← pow_toZModPow_val_eq_pow_appr pr.pow_eq_one le_rfl]
    refine congrArg _ (Fintype.sum_equiv (Equiv.addRight (toZModPow _ (ψ y))) _ _ fun i => ?_).symm
    rw [Equiv.coe_addRight, add_sub_cancel_right, ZMod.val_add, ← pow_eq_pow_mod _ pr.pow_eq_one, pow_add θ]; ring
  obtain ⟨h, cj⟩ := lm_hs K s t pr (hf ▸ continuousOn_finsetSum _ fun i _ => (ic.comp_continuousOn (fc i)).mul continuousOn_const) g fun w u v =>
    (z w (Finset.mem_erase.2 ⟨fun f => n a (by simp) (K.cls s ca ▸ f ▸ v), u⟩)).trans (if_neg fun f : w = b' => n b (by simp) (K.cls s cb ▸ f ▸ v))
  have u := mul_mem (mul_mem (K.gm b') (K.gm c')) (inv_mem (K.gm b'))
  have v := mul_mem u (inv_mem (K.gm c'))
  have c0 : f (gn O c') = 0 := (z c' (Finset.mem_erase.2 ⟨fun f => tp.2.1 (ca.iff.2 (f ▸ cc)), mc⟩)).trans (if_neg fun f : c' = b' => tp.2.2 (cb.iff.2 (f ▸ cc)))
  refine ⟨f, h, _, v, by rw [s.2.1 _ u _ (inv_mem (K.gm c')), s.cj (K.gm _) (K.gm _), s.inv (K.gm _), add_neg_cancel]; exact dvd_zero _, fun x => ?_⟩
  have := g _ v _ (K.gm c')
  rw [inv_mul_cancel_right, x, cj _ (K.gm _) _ (K.gm _), c0, z b' (Finset.mem_erase.2 ⟨fun f => tp.1 (cb.iff.2 (f ▸ ca)), mb⟩), if_pos rfl, s.2.2] at this
  exact n c (by simp) (K.cls s cc ▸ (primitiveRoot_pow_appr_eq_one_iff₃ pr _).1 (by linear_combination -this))
end
theorem lm_good {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c : Cusp₂ S} {u : _ → Cusp₂ S → PadicAlgCl p} {ζ} (H : AllLayersGenusZero S) (A : At u ζ) (p2 : p ≠ 2)
    (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) : ∃ O a b c d, IsLayer₂ S O ∧ ThreeDistinctCuspClasses O a b c ∧ ThreeDistinctCuspClasses O a b d ∧ ‖cr u O a b c d - (-1 : ℤ)‖ < 1 := by
  have hp : p.Prime := Fact.out
  have k := (H O l).2.1
  have l' := l.step 1 s.1
  have ym := k.gm a
  have y1 : ps O a b (gn O a) = 1 := by simp [(k.ps a b).2.2, dv, s.1, SameCuspClass.rfl]
  generalize gn O a = y at ym y1
  have s1 : ThreeDistinctCuspClasses O a b (y • c) := s.cl ⟨y, ym, rfl⟩
  have s2 : ThreeDistinctCuspClasses O a b (y • y • c) := s1.cl ⟨y, ym, rfl⟩
  have z := fun {x y} (h : ¬ SameCuspClass O x y) => sub_ne_zero.2 (mt (A.sep _ x y l').1 (mt (.mono (coveringSubgroup_le 1)) h))
  have e0 : cr u (sb O a b 1) a b c c = 1 := (div_eq_one_iff_eq (mul_ne_zero (z s.2.2) (z s.2.1))).2 (mul_comm _ _)
  have e1 := A.deck O a b c c 1 l s s y ym
  have e2 := A.deck O a b c _ 1 l s s1 y ym
  have hη : (ζ 1 ^ (ps O a b y).appr 1) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, show ζ 1 ^ p = 1 by simpa using (A.prim 1).pow_eq_one, one_pow]
  have h1 : ζ 1 ^ (ps O a b y).appr 1 ≠ 1 := fun x => by
    have i := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (ps O a b y))
    have j := (Nat.cast_dvd_cast (α := ℤ_[p]) ((A.prim 1).dvd_of_pow_eq_one _ x))
    rw [Nat.cast_pow] at j
    have := dvd_add i j
    rw [sub_add_cancel, y1, pow_one] at this
    exact PadicInt.prime_p.not_dvd_one this
  rw [e0, mul_one] at e1
  rw [e1] at e2
  generalize ζ 1 ^ (ps O a b y).appr 1 = η at hη h1 e1 e2
  have h0 : η ≠ 0 := fun x => by simp [x, hp.ne_zero] at hη
  have h2 : η * η ≠ 1 := fun x => by
    obtain ⟨j, rfl⟩ := hp.odd_of_ne_two p2
    rw [pow_succ, pow_mul, sq, x, one_pow, one_mul] at hη
    exact h1 hη
  obtain ⟨o2, nr⟩ := norm_crossRatio_add_one_lt_one (o := 0) hη h1 (by simp)
  have e3 : cr u (sb O a b 1) a b c a = 0 := by simp [cr, xr]
  have w : ∀ {x y}, cr u (sb O a b 1) a b c x ≠ cr u (sb O a b 1) a b c y → ¬ SameCuspClass (sb O a b 1) x y := fun f g => f (by simp only [cr, (A.sep _ _ _ l').2 g])
  have t1 : ThreeDistinctCuspClasses (sb O a b 1) c (y • y • c) (y • c) := ⟨w (by rw [e0, e2]; exact h2.symm), w (by rwa [e0, e1]), w (by rw [e1, e2]; simpa [h0] using h1)⟩
  have t2 : ThreeDistinctCuspClasses (sb O a b 1) c (y • y • c) a := ⟨t1.1, w (by rw [e0, e3]; exact zero_ne_one), w (by rwa [e2, e3])⟩
  refine ⟨_, _, _, _, _, l', t1, t2, ?_⟩
  replace nr : ‖xr (cr u (sb O a b 1) a b c c) (cr u (sb O a b 1) a b c (y • y • c)) (cr u (sb O a b 1) a b c (y • c)) (cr u (sb O a b 1) a b c a) - (-1 : ℤ)‖ < 1 := by rwa [e0, e1, e2, e3]
  rwa [cr, crossRatio_eq_crossRatio_crossRatio (z s.1) (z s.2.1) (z s.2.2) (z s.2.2) (z s2.2.2) (z s1.2.2) (z s.1) (sub_ne_zero.2 (mt (A.sep _ _ _ l').1 t2.2.2)) (sub_ne_zero.2 (mt (A.sep _ _ _ l').1 t1.2.1))]
theorem false_of_eventually_nonzero_eigen_hom : ForAllCoordinateSystems fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι h u w => RigidityHypothesesFailForTwoZeros p → NonzeroPartsCutOutOfCurves X → ∀ O a b c (L : IntermediateField ℚ_[p] (PadicAlgCl p)) D e Z ψ, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → FiniteDimensional ℚ_[p] L → Lo X κ ι h L {wn u w O a b c} → IsAdmissibleWildDivisor L D e Z →
    (∀ v ∈ D, ∃ d, ¬ SameCuspClass O d b ∧ cr u O a b c d = v) → IsCuspCharacter O (fun d => if SameCuspClass O d b then -∑ v ∈ D, (e v : ℤ_[p]) else if cr u O a b c d ∈ D then (e (cr u O a b c d) : ℤ_[p]) else 0) ψ → 2 ≤ Z.card →
    (∀ᶠ m in Filter.atTop, ∀ θ, IsPrimitiveRoot θ (p ^ m) → ∃ l, CappedCoveringEigenspace O X.S ψ m θ l ∧ ∃ z ∈ O, (p : ℤ_[p]) ^ m ∣ ψ z ∧ l z ≠ 0) → False := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka ta F _ _ _ M C h w mc fm ln mt O a b c L D e Z ψ l tp fd lo wd hD hψ z2 nz
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨le, st, hr⟩ := rigidityRoot_of_layersGenusZero layersGenusZero_holds p n P X.S F M C h p2 mc u w ζ O a b c D e ψ _ fm l tp hD hψ rfl
  obtain ⟨c₁, c₂⟩ := rigidityPreservedData_of_layersGenusZero layersGenusZero_holds (xa_of layersGenusZero_holds metabelianQuotients_holds₄) p n P X.S F M C h p2 mc u w ζ O a b c fm l tp
  obtain ⟨c₀, c₁⟩ := c₁ _ ψ hψ
  obtain ⟨q₀, qO, hq⟩ : ∃ q ∈ O, ψ q = -1 := by
    obtain ⟨v, i, j⟩ := wd.2.1
    obtain ⟨d, k, rfl⟩ := hD v i
    refine c₀ d ?_
    simp only [k, i, if_true, if_false]
    exact PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun v => j ((PadicInt.norm_int_lt_one_iff_dvd _).1 v)))
  obtain ⟨s₀, rfl⟩ := mc.2.2.1 q₀
  clear c₀ c₂
  generalize wn u w O a b c = t at *
  obtain ⟨m, hm, nz⟩ := ((lm_a L D e Z ln fd wd z2).and_eventually nz).exists
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ_[p], IsPrimitiveRoot θ (p ^ m) := ⟨_, (ta.prim m).map_of_injective (algebraMap _ ℂ_[p]).injective⟩
  have n0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have pz := ta.prim m
  obtain ⟨k, ζ', Lk, e₁, Dk, T⟩ := hm _ pz
  obtain ⟨y, y0, hy, ku⟩ := hr m
  obtain ⟨e1, e2, e3, e4⟩ := rigidityFixedPart_holds p n P X.S F M C h p2 mc O t y _ (ζ m) (fun q => (ψ q).appr m) D e n0 pz y0 hy st ku
  obtain ⟨O', rfl⟩ : ∃ O' : OpenSubgroup P, O'.toSubgroup = O := ⟨⟨O, (layersGenusZero_holds p n P X.S O l).1.1⟩, rfl⟩
  obtain ⟨χ, lc, hχ, kχ⟩ := exists_locallyConstant_character_pow_appr O' hψ.1 hψ.2.1 hθ
  have tr : ∀ a b, θ ^ a = θ ^ b ↔ ζ m ^ a = ζ m ^ b := fun a b => (primitiveRoot_pow_eq_pow_iff_zmod_eq hθ n0).trans (primitiveRoot_pow_eq_pow_iff_zmod_eq pz n0).symm
  have m1 : (((ψ (h s₀)).appr m + 1 : ℕ) : ZMod (p ^ m)) = (0 : ℕ) := by rw [Nat.cast_add, cast_appr_eq_toZModPow, hq]; simp
  have t1 : θ * χ ⟨h s₀, qO⟩ = 1 := by rw [hχ, ← pow_succ', (primitiveRoot_pow_eq_pow_iff_zmod_eq hθ n0).2 m1, pow_zero]
  obtain ⟨cv, Δ, H, η, τ, Φ, hΔ, hH, hη, inj, eq, rg, sy⟩ := rigidityCharacterPart_of_cappedLevel (cappedLevelCompleteCurve_of a0_holds) p n P X.S F M C h p2 mc O' χ (fun _ => (PadicAlgCl p)⟮t, y⟯) θ ⟨h s₀, qO⟩ lc
    (le.trans (adjoin.mono _ _ _ (by simp))) (fun s => Iff.trans ⟨fun ⟨v, i⟩ => i ▸ ⟨v.1.2, by rw [← pow_zero (ζ m), ← tr, ← hχ, pow_zero]; exact v.2⟩,
      fun ⟨i, j⟩ => ⟨⟨⟨_, i⟩, by rw [MonoidHom.mem_ker, hχ, ← pow_zero θ, tr, pow_zero]; exact j⟩, rfl⟩⟩ (e1 s)) t1 fun d => ⟨_, hχ d⟩
  have H0 : H ≠ ⊥ := fun H0 => by
    obtain ⟨l, i, z, zO, zd, z0⟩ := nz θ hθ
    obtain ⟨i₁, i₂, i₃, i₄⟩ := i _ rfl
    have N : ∀ v : χ.ker, v.1.1 ∈ {z | z ∈ O'.toSubgroup ∧ (p : ℤ_[p]) ^ m ∣ ψ z} := fun v => ⟨v.1.2, (kχ _).1 v.2⟩
    have lH : (fun v : χ.ker => l v.1.1) ∈ H := (hH _).2 ⟨⟨i₁.comp_continuous (by fun_prop) N, fun v v' => i₂ _ (N v) _ (N v'), fun v ⟨I, j, j'⟩ => by
      rcases j with rfl | ⟨i, q, rfl⟩
      · have := i₂ _ (N 1) _ (N 1)
        exact (congrArg l j').trans (by simpa using this)
      · obtain ⟨s, j'⟩ := j'
        have := i₃ ⟨fun t => q * X.S.c i (ofAdd t) * q⁻¹, i, q, fun _ => rfl⟩ s.toAdd (j'.symm ▸ N v :)
        exact (congrArg l j').symm.trans this⟩, fun d v => hχ d ▸ i₄ _ d.2 _ (N v)⟩
    rw [H0, Submodule.mem_bot] at lH
    exact z0 (congrFun lH ⟨⟨z, zO⟩, (kχ _).2 zd⟩)
  obtain ⟨f, π, cf, op, hf⟩ := localGroupMapsToExtension_of_embedding (em_of layersGenusZero_holds (layerTowerIntersection_of_layersGenusZero layersGenusZero_holds tj_holds₂)) p n K Ω P E X p2 κ ι u ζ ka ta F M C h w mc fm L k t Lk le lo
  obtain ⟨d, hd, dc⟩ := e4 k s₀ qO
  have fk : ∀ (δ : F ≃ₐ[k⟮t⟯] F), ∀ v ∈ k, π δ v = v := fun δ v i => (algebraMap _ F).injective (((hf δ).1 v).symm.trans (δ.commutes ⟨_, k⟮t⟯.algebraMap_mem ⟨v, i⟩⟩))
  have e5 := fun δ : F ≃ₐ[k⟮t⟯] F => e2 _ _ (hf δ).1 (δ.commutes ⟨t, mem_adjoin_simple_self _ _⟩) fun v i => fk δ v (Dk v i)
  have fΔ : ∀ δ, f δ ∈ Δ.comap κ := fun δ => (hΔ _).2 fun q =>
    have := (e5 δ).2 (fk δ _ (e₁ ▸ ζ'.2)) _ (hf δ).2.2 q q.2
    ⟨⟨_, this.1⟩, rfl, by rw [hχ, hχ, tr]; exact this.2⟩
  obtain ⟨r₁, -⟩ := rg ⟨_, fΔ d⟩ (e3 s₀ _ _ hd (hf d).2.2)
  have cl : Subfield.closure (Set.range χ) = Subfield.closure {θ} := le_antisymm
    (Subfield.closure_le.2 (by rintro _ ⟨q, rfl⟩; rw [hχ]; exact pow_mem (Subfield.subset_closure (Set.mem_singleton _)) _))
    (Subfield.closure_le.2 (by rintro _ rfl; rw [eq_inv_of_mul_eq_one_left t1]; exact inv_mem (Subfield.subset_closure ⟨_, rfl⟩)))
  have kj : ∀ (v : E) (q q' : P), X.j q' = v * X.j q * v⁻¹ ↔ q' = (κ v).1.1 q := fun v q q' => by rw [← (ka.1 v).1]; exact X.inj.eq_iff
  exact lm_core p2 (T θ hθ) (X.π.toMonoidHom.comp (Δ.comap κ).subtype) (η.comp (κ.subgroupComap Δ)) ι
    (cl ▸ mt O' χ (Δ.comap κ) H _ lc (fun v => (hΔ _).trans (by simp only [kj])) hH (fun v l q q' j => hη _ l q q' ((kj _ _ _).1 j)) H0)
    (d := d) (f.codRestrict _ fΔ) π (fun δ => τ ⟨_, fΔ δ⟩) Φ rfl cv hy (funext fun v => (algebraMap _ F).injective (((hf d).1 v).symm.trans (dc v)))
    (by
      have := congrArg (ζ m • ·) (ku s₀ qO)
      rwa [smul_smul, ← pow_succ', (primitiveRoot_pow_eq_pow_iff_zmod_eq pz n0).2 m1, pow_zero, one_smul, ← hd, Algebra.smul_def, ← e₁] at this)
    (fun δ => Fin.forall_fin_one.2 ⟨(hf δ).1, (e5 δ).1, sy ⟨_, fΔ δ⟩ _ (hf δ).2.2⟩) (cf.subtype_mk _) op (fun δ => (hf δ).2.1) inj r₁ (fun δ => eq _)
theorem lm_holds : RigidityHypothesesTwoZerosSatisfiable := by
  intro p _ p2 ln
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨P, E, _, _, _, _, _, _, X, gm⟩ := puncturedLineExample_holds p 0 ℚ (AlgebraicClosure ℚ) p2
  obtain ⟨κ, ka⟩ := cuspidalActionExists_of_layersGenusZero layersGenusZero_holds p 0 _ _ P E X p2
  obtain ⟨F, _, _, _, M, C, h, ι, L, B, mc, fL, fB, bM, lo⟩ := f0_holds p 0 _ _ P E X p2 κ ka (curveAtPlaceOfCurve_holds p 0 _ _ P E X p2 gm)
  obtain ⟨u, w, ζ, fm⟩ := at_of layersGenusZero_holds metabelianQuotients_holds₄ g0_holds (a1_of layersGenusZero_holds a0_holds) (a2_of layersGenusZero_holds a0_holds) p 0 P X.S F M C h p2 mc
  have H : AllLayersGenusZero X.S := layersGenusZero_holds p 0 P X.S
  have A := fm.1
  obtain ⟨-, -, b₀, -⟩ := (H ⊤ .top).1
  obtain ⟨a₀, n₀, -⟩ := (H ⊤ .top).1.third b₀ b₀
  obtain ⟨c₀, t₀⟩ := (H ⊤ .top).1.third a₀ b₀
  obtain ⟨O, a, b, c, d, l, s, t, nt⟩ := lm_good H A p2 .top ⟨n₀, t₀⟩
  have d₀ : ¬ (p : ℤ) ∣ -1 * (-1 - 1) := fun x => p2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (Int.natCast_dvd_natCast.1 x))
  have tr := mc.1.2.1
  choose! R fR hR using fun z (m : z ∈ B) => exists_finite_constants_fixing_mem_adjoin ((le_adjoin_normalisedCoordinate_and_mem_iff_fixed fm tr l s).1 (bM m))
  obtain ⟨L', fL', le, mR⟩ : ∃ L' : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L' ∧ L ≤ L' ∧ insert (cr u O a b c d) (insert (ζ 1) (⋃ z ∈ B, R z)) ⊆ L' := by
    have : Finite ↥(insert (cr u O a b c d) (insert (ζ 1) (⋃ z ∈ B, R z))) := ((fB.biUnion fR).insert _).insert _
    have := finiteDimensional_adjoin (K := ℚ_[p]) (S := insert (cr u O a b c d) (insert (ζ 1) (⋃ z ∈ B, R z))) fun x _ => Algebra.IsIntegral.isIntegral x
    exact ⟨L ⊔ adjoin _ _, finiteDimensional_sup _ _, le_sup_left, (subset_adjoin _ _).trans (show adjoin _ _ ≤ _ from le_sup_right)⟩
  obtain ⟨k, D, e, Z, d0, d1, dt, de, W⟩ := wd_holds p L' _ (-1) p2 (mR (.inl rfl)) ⟨ζ 1, mR (.inr (.inl rfl)), by simpa using A.prim 1⟩ nt d₀
  have l' := l.step k s.1
  have s' : ThreeDistinctCuspClasses (sb O a b k) a b c := s.mono (coveringSubgroup_le k)
  have t' : ThreeDistinctCuspClasses (sb O a b k) a b d := t.mono (coveringSubgroup_le k)
  have up : ∀ γ : RingAut F, γ (wn u w (sb O a b k) a b c) = wn u w (sb O a b k) a b c → γ (wn u w O a b c) = wn u w O a b c := fun γ i => by
    rw [← (fm.2 O l).2.2 a b c k s, map_pow, i]
  have c0 : cr u (sb O a b k) a b c a = 0 := by simp [cr, xr]
  have cv : ∀ v ∈ D, ∃ y, ¬ SameCuspClass (sb O a b k) y b ∧ cr u (sb O a b k) a b c y = v := fun v i => by
    obtain rfl | j | j := (de v i).2
    · exact ⟨a, s'.1, c0⟩
    · exact exists_crossRatio_covering_eq_root H l A s t k j
    · exact exists_crossRatio_covering_eq_root H l A s s k (j.trans (crossRatio_self_eq_one A l s).symm)
  obtain ⟨ψ, hψ⟩ := exists_character_with_divisor H l' A s' D (fun v => e v) cv
  have ne := fun y (i : ¬ SameCuspClass (sb O a b k) y b) (j : cr u (sb O a b k) a b c y ∈ D) => show (if SameCuspClass (sb O a b k) y b then -∑ v ∈ D, (e v : ℤ_[p]) else
    if cr u (sb O a b k) a b c y ∈ D then (e (cr u (sb O a b k) a b c y) : ℤ_[p]) else 0) ≠ 0 by rw [if_neg i, if_pos j]; exact_mod_cast (de _ j).1
  obtain ⟨T, -, tv, -⟩ := (H _ l').1.2
  have rt := A.root O a b c d k l s t
  have p0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
  refine false_of_eventually_nonzero_eigen_hom p 0 _ _ P E X p2 κ ι u ζ ka A F M C h w mc fm ln (nonzeroPartsCutOutOfCurves_of_extension p 0 _ _ P E X p2 gm) _ a b c L' D e Z ψ l' s' fL'
    (fun γ g og i j => lo γ g og (fun y o => i y (le o)) fun z o => hR z o (γ : F →+* F)
      (fun y v => (og y).trans (congrArg _ (i y (mR (.inr (.inr (Set.mem_biUnion o v))))))) (up γ (j _ rfl)))
    ⟨fun v i => (de v i).1, W⟩ cv hψ ?_ ?_
  · refine Nat.le_of_succ_le_succ (W.2.2.2.1.ge.trans' (Finset.two_lt_card.2 ⟨0, d0, 1, d1, _, dt _ rt, zero_ne_one, fun x => ?_, fun x => ?_⟩))
    · rw [← rt, ← x, zero_pow p0] at nt
      simp at nt
    · rw [← rt, ← x, one_pow, show (1 : PadicAlgCl p) - (-1 : ℤ) = algebraMap ℚ_[p] _ ((2 : ℤ) : ℚ_[p]) by rw [map_intCast]; norm_num, norm_algebraMap', Padic.norm_intCast_lt_one_iff] at nt
      exact d₀ nt
  generalize hε : (fun d => if SameCuspClass (sb O a b k) d b then -∑ v ∈ D, (e v : ℤ_[p]) else if cr u (sb O a b k) a b c d ∈ D then (e (cr u (sb O a b k) a b c d) : ℤ_[p]) else 0) = ε at hψ
  have n : ∀ z ∈ ({a, b, c} : Finset (Cusp₂ X.S)), ε z ≠ 0 := by
    subst hε
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨ne a s'.1 (c0 ▸ d0), by simp only [if_pos SameCuspClass.rfl, neg_ne_zero]; exact_mod_cast W.2.2.1.ne', ne c s'.2.2 (crossRatio_self_eq_one A l' s' ▸ d1)⟩
  exact ((Filter.eventually_all_finset _).2 fun z u => (Filter.eventually_gt_atTop (ε z).valuation).mono fun m l q =>
    l.not_ge ((PadicInt.mem_span_pow_iff_le_valuation _ (n z u) m).1 (Ideal.mem_span_singleton.2 q))).mono fun m q θ pr => lm_nz (H _ l').2.1 hψ tv pr s' q
end ProPGrothendieck.AbsoluteGenusZero
