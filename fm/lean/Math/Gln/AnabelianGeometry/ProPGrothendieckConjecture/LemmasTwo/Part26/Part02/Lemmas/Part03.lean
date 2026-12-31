import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.MotivicMarkedExtensions.T1.H
open ProPGrothendieck.CurveTowers.T.B (mem_fixedField_iff_forall_action b3_lt b3_cyc exists_continuous_monoidHom_of_additiveOn)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem tails_pass_to_larger_field {F F' : Type} [Field F] [Algebra (Qb p) F] [Field F'] [Algebra (Qb p) F'] (ι : F →ₐ[Qb p] F') {Γ : Set (RingAut F)} {Γ' : Set (RingAut F')} {B C : IntermediateField (Qb p) F}
    {C' : IntermediateField (Qb p) F'} {d : RingAut F} {d' : RingAut F'} {m n j : ℕ} {𝓢 : Set (Fin n → RingAut F)} (hC : ∀ a, a ∈ C' ↔ ∃ b ∈ C, ι b = a) (hB : ∀ b ∈ B, d' (ι b) = ι b)
    (hd : ∀ (k : ℕ) z, ι z ∈ C' → (d' ^ (k * p ^ j)) (ι z) = ι ((d ^ k) z)) (hΓ : ∀ γ : Fin n → Γ, ∃ γ' : Fin n → Γ', ∀ σ ∈ 𝓢, (∀ s, σ s ∈ Γ) → ∃ σ' ∈ Γ', ∀ s z, ι z ∈ C' →
      (γ' s * σ' * (γ' s).1⁻¹) (ι z) = ι ((γ s * σ s * (γ s).1⁻¹) z) ∧ ι ((γ s * σ s * (γ s).1⁻¹) z) ∈ C') (h : L.TailsWithSeparatingTuples Γ 𝓢 B C d m) : M.HasConjugateTails Γ' C' d' (m + j) n := by
  obtain ⟨r, mr, w, mw, U, u1, u2, u3, -, u5, u6, γ, u7⟩ := h
  obtain ⟨U', rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_comap_eq₄ ι.toRingHom U
  have lt : ∀ y, (U'.comap ι.toRingHom).valuation y < 1 → U'.valuation (ι y) < 1 := fun y => (b3_lt _ _ _).1
  have eq : ∀ y, (U'.comap ι.toRingHom).valuation y = 1 → U'.valuation (ι y) = 1 := fun y => (A.P.valuation_comap_eq_one_iff₅ _ _ _).1
  have mC : ∀ b ∈ C, ι b ∈ C' := fun b o => (hC _).2 ⟨b, o, rfl⟩
  obtain ⟨γ', g⟩ := hΓ γ
  refine ⟨ι r, mC _ mr.2, ι w, mC _ mw, U', fun c => ⟨?_, fun o => ?_⟩, u2, ?_, hB _ mr.1, ?_, fun a o o' => ?_, γ', fun i k ne => ?_⟩
  · rw [← ι.commutes]; exact (u1 c).1
  · simpa using eq _ ((u1 c).2 o)
  · simpa using lt _ u3
  · rw [pow_add, hd _ _ (mC _ mw)]
    simpa using lt _ u5
  · obtain ⟨a, ma, rfl⟩ := (hC a).1 o
    obtain ⟨v1, v2⟩ := u6 a ma o'
    obtain ⟨b, mb, b', mb', v3, v4⟩ := v2 _ rfl
    have s : ∀ x ∈ Subring.closure ({r, w} ∪ algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}), ι x ∈ Subring.closure ({ι r, ι w} ∪ algebraMap (Qb p) F' '' {c | ‖c‖ ≤ 1}) := by
      refine fun x o => (Subring.mem_comap (f := ι.toRingHom)).1 (Subring.closure_le.2 ?_ o)
      rintro x ((rfl | rfl) | ⟨c, o, rfl⟩)
      · exact Subring.subset_closure (Or.inl (Or.inl rfl))
      · exact Subring.subset_closure (Or.inl (Or.inr rfl))
      · exact Subring.subset_closure (Or.inr ⟨c, o, (ι.commutes c).symm⟩)
    refine ⟨by rw [pow_add, hd _ _ o]; exact v1, ?_⟩
    rintro _ rfl
    exact ⟨_, s _ mb, _, s _ mb', eq _ v3, by simpa using lt _ v4⟩
  · obtain ⟨σ, s0, s1, a, s2, s3⟩ := u7 i k ne
    obtain ⟨σ', t1, t2⟩ := g σ s0 s1
    refine ⟨σ', t1, fun s => a s * p ^ j, fun q => s2 ?_, fun s z o o' => ?_⟩
    · rw [add_right_comm, pow_add] at q
      exact Nat.ModEq.mul_right_cancel' (pow_ne_zero _ hp.1.ne_zero) q
    obtain ⟨z, mz, rfl⟩ := (hC z).1 o
    have := lt _ (s3 s z mz o')
    rw [map_sub, RingAut.mul_apply, ← hd _ _ (t2 s z o).2, ← (t2 s z o).1] at this
    exact this
variable {X : Fr p}
theorem fixedField_le_of_stabilizer_le (H : OpenSubgroup X.P) (V : Subgroup X.P) (y : X.T.KK) (E : IntermediateField (Qb p) X.T.KK) (l1 : fx _ X.T.af H ≤ E) (m : y ∈ E) (h : ∀ c ∈ H, X.T.af c y = y → c ∈ V) : fx _ X.T.af V ≤ E := fun z hz => by
  have := tower_isGalois_fixedField_top X.T
  have l2 := (tower_fixedField_top_le X.T _).trans l1
  show z ∈ extendScalars l2
  rw [← InfiniteGalois.fixedField_fixingSubgroup (extendScalars l2), mem_fixedField_iff]
  intro τ hτ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
  obtain ⟨c, hc, e1⟩ := ((towerGaloisCorrespondence_holds _ _ X.T).2.1 _ H.isOpen).2.2 τ.toRingEquiv fun z hz => hτ z (l1 hz)
  have e' : ∀ z, X.T.af c z = τ z := fun z => by rw [← e1]; rfl
  rw [← e']
  exact (tower_mem_fixedField_iff X.T V z).1 hz c (h c hc (by rw [e']; exact hτ y m))
theorem inertialCentralizingMap_mem_fixedField {N K B σ} (md : X.IsModelOverPadicField N) (h : σ ∈ InertialCentralizingMaps X N K B) {V : Subgroup X.P} (l : K ≤ V) {a} (m : a ∈ fx (Qb p) X.T.af V) : σ a ∈ fx (Qb p) X.T.af V := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
  obtain ⟨Z, e⟩ := exists_subgroup_eq_inertialCentralizingMaps md K B
  obtain ⟨k, u, f⟩ := (e.le (Z.inv_mem (e.ge h))).2.2 d
  rw [← RingAut.mul_apply, show X.T.af d * σ = σ * X.T.af (d * k) by rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, f, inv_mul_cancel_right], RingAut.mul_apply, (tower_mem_fixedField_iff X.T _ _).1 m _ (mul_mem o (l u))]
set_option maxHeartbeats 800000 in
theorem b3_of (sm : H.InertiaFieldSmooth) (lt : LocalTowerFormsPass) (di : L.CircleAuxiliaryStatement) (tm : L.TM) : B3 := by
  intro p hp X ζ N Φ κ H₀ hζ ph h₀ v D S b n₀ I B₀ mq hI fd nB c X' H O' 𝓛 n φ hX sm' KH n2 hO hφ h𝓛 e₀ m₀ oz
  obtain ⟨-, -, -, -, kv, -⟩ := sm p X v S mq.1
  obtain ⟨il, -, lt⟩ := (lt p X ζ N Φ κ H₀ hζ ph h₀ v D S b n₀ I B₀ mq hI fd nB).2 c
  have nK := proPQuotientKernel_normal (p := p) (C := H₀.toSubgroup.normalCore)
  generalize ProPQuotientKernel p H₀.toSubgroup.normalCore = K at c X' O' 𝓛 φ hX sm' KH hO hφ h𝓛 e₀ m₀ oz il lt nK
  obtain ⟨c1, c2, c3, c4, c5⟩ := c.ok
  replace lt (f : H.toSubgroup →* Multiplicative ℤ_[p]) (cf : Continuous f) := lt H f O' KH cf hO
  have on : ∀ d' : O', ∃ (d : I) (h : H.toSubgroup), d'.1 = c.π d ∧ h.1 = d := fun d' => (hO.le d'.2).elim fun d o => ⟨d, ⟨d, o.1⟩, o.2.symm, rfl⟩
  have cO : ∀ a ∈ H, κ a ∈ H := let ⟨_, a, _⟩ := (h𝓛 e₀).1 m₀; fun x m => (a.2 x m).1
  have lin : ∀ (t : ℤ_[p]) {E G : X.P → ℤ_[p]}, IsFixedClass κ H E → IsFixedClass κ H G → IsFixedClass κ H fun y => E y + t * G y := fun t E G a g =>
    ⟨a.1.add (continuousOn_const.mul g.1), fun x m => ⟨cO x m, by simp only [(a.2 x m).2.1, (g.2 x m).2.1], fun y o => by simp only [(a.2 x m).2.2 y o, (g.2 x m).2.2 y o]; ring⟩⟩
  have z0 : IsFixedClass (p := p) κ H fun _ => 0 := ⟨continuousOn_const, fun x m => ⟨cO x m, rfl, fun _ _ => (add_zero _).symm⟩⟩
  let 𝓖 : Subgroup (O' →* Multiplicative ℤ_[p]) :=
    { carrier := {e | ∃ E, IsFixedClass κ H E ∧ ∀ (d : I) (d' : O'), d' = c.π d → (e d').toAdd = E d}
      mul_mem' := fun ⟨f, a, b⟩ ⟨f', a', b'⟩ => ⟨_, lin 1 a a', fun d d' x => by simp [b d d' x, b' d d' x]⟩
      one_mem' := ⟨_, z0, fun _ _ _ => rfl⟩
      inv_mem' := fun ⟨f, a, b⟩ => ⟨_, lin (-1) z0 a, fun d d' x => by simp [b d d' x]⟩ }
  have hm : ∀ {E : X.P → ℤ_[p]}, IsFixedClass κ H E → ∃ f : H.toSubgroup →* Multiplicative ℤ_[p], Continuous f ∧ ∀ d, (f d).toAdd = E d := fun a => exists_continuous_monoidHom_of_additiveOn ⟨a.1, fun x m => (a.2 x m).2.2⟩
  have sub : ∀ e ∈ 𝓛, e ∈ 𝓖 ∧ Continuous e := fun e m => by
    obtain ⟨E, a, k⟩ := (h𝓛 e).1 m
    obtain ⟨f, cf, hg⟩ := hm a
    obtain ⟨-, -, -, e', ce, he, -⟩ := lt f cf
    exact ⟨⟨E, a, k⟩, ce.congr fun d' => let ⟨d, h, x, y⟩ := on d'; (he d d' h x y).trans (toAdd.injective (by rw [k d d' x, ← y]; exact hg h))⟩
  let O₁ : OpenSubgroup c.Y.Q := ⟨O', (lt 1 continuous_const).1⟩
  have a1 : IsNonarchimedean c.v := fun a b => by rw [(c4 _).2.1, (c4 _).2.1, (c4 _).2.1, map_add]; exact mq.1.1.1 _ _
  have a2 : ∀ x : Qb p, c.v (algebraMap _ _ x) = ‖x‖ := fun x => by rw [(c4 _).2.1, c.ι.commutes, mq.1.1.2]
  have a3 : c.D' X' = 1 := c.ι.injective (((c4 _).2.2.trans (hX ▸ mq.2.1)).trans (map_one c.ι).symm)
  have a4 : ∀ d a, c.v (c.T.af d a) = c.v a := c2.forall.2 fun d a => by
    rw [(c4 _).2.1, (c4 _).2.1, (c4 _).1]
    exact kv (hI.le d.2) _
  let B := (fx (Qb p) X.T.af H).comap c.ι
  have bO : B ≤ fx _ c.T.af O' := fun a m => (mem_fixedField_iff_forall_action c.T.lin _ _).2 fun d' o => c.ι.injective (by
    obtain ⟨d, h, x, y⟩ := on ⟨d', o⟩
    exact (congrArg (fun t => c.ι (c.T.af t a)) x).trans (((c4 a).1 d).trans ((tower_mem_fixedField_iff X.T _ _).1 m _ (y ▸ h.2))))
  have xB : (Qb p)⟮X'⟯ ≤ B := adjoin_simple_le_iff.2 (tower_fixedField_top_le X.T _ (show c.ι X' ∈ _ from hX ▸ (circle_derivation_eq_smul ph.1 mq).1))
  obtain ⟨l', ⟨E, fE, h₁⟩, k, -, h⟩ := di p _ c.T c.v c.D' X' ζ O₁ a1 a2 sm' a3 a4 il hζ c.Γ B n (L.MapConjugates c.Γ φ) 𝓖 e₀ (sub _ m₀).1
    (let ⟨u, W, s, z, k⟩ := oz; ⟨u, W, s, z, fun i => ⟨⟨xB (k i).1.1, (k i).1.2⟩, fun j => ⟨((k i).2 j).1, fun o => let ⟨σ, a, t, d, e, m, f⟩ := ((k i).2 j).2 o; ⟨σ, a, t, d, e, (sub e m).1, (sub e m).2, f⟩⟩⟩⟩)
  refine ⟨E, k, fE, fun G fG => ?_⟩
  obtain ⟨f, cf, hf⟩ := hm (lin (p ^ k) fE fG)
  obtain ⟨-, -, ku, e, ce, he, km, -⟩ := lt f cf
  filter_upwards [tm p _ c.T c.v c.D' X' ζ O₁ a1 a2 sm' a3 a4 il hζ c.Γ B n (L.MapConjugates c.Γ φ) e n2 (by
    rintro _ ⟨s, m, rfl⟩
    exact ⟨s * s, mul_mem m m, funext fun i => by simp [mul_assoc]⟩) bO (h e ce fun d' => by
    obtain ⟨d, g, u, w⟩ := on d'
    rw [he d d' g u w, h₁ d d' u, hf, w, add_sub_cancel_left]
    exact dvd_mul_right _ _)] with m t1
  have pr := (hζ m).1.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨ψ, hψ⟩ : ∃ ψ : H.toSubgroup →* ℂ_[p], ∀ w, ψ w = algebraMap (PadicAlgCl p) ℂ_[p] (ζ m) ^ (f w).toAdd.appr m := ⟨(g2c pr.pow_eq_one).comp f, fun _ => rfl⟩
  refine ⟨_, ψ, pr, fun y => by rw [hψ, hf], ?_⟩
  obtain ⟨y, ky⟩ := ku m
  obtain ⟨y, rfl, ky'⟩ := km m y ky
  obtain ⟨d', j, pd, tb⟩ := t1 y ky'
  obtain ⟨d, g₀, u, w⟩ := on d'
  obtain ⟨g, i, g1, g2, g3⟩ := b3_cyc ψ (m := m) (k := j) (d := g₀) (fun g => by rw [hψ, ← pow_mul, mul_comm, pow_mul, pr.pow_eq_one, one_pow]) (by
    rw [he d d' g₀ u w] at pd
    rw [hψ, ← map_pow]
    exact pd.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective)
  have fy : ∀ a : H.toSubgroup, X.T.af a (c.ι y) = c.ι y ↔ ψ a = 1 := fun a => by
    rw [ky.2, hψ, g2_c1 pr, ← g2_c1 (hζ m).1, Algebra.smul_def, mul_eq_right₀ ky.1, map_eq_one_iff _ (algebraMap (Qb p) X.T.KK).injective]
  have rg : ∀ z, z ∈ fx (Qb p) X.T.af K ↔ ∃ a, c.ι a = z := fun z => by rw [← c3]; rfl
  have mc : ∀ {a}, a ∈ fx (Qb p) X.T.af (ψ.ker.map H.toSubgroup.subtype) ↔ ∀ e : H.toSubgroup, ψ e = 1 → X.T.af e a = a := by
    intro a
    rw [tower_mem_fixedField_iff]
    exact ⟨fun h e o => h _ ⟨e, o, rfl⟩, by rintro h _ ⟨e, o, rfl⟩; exact h e o⟩
  have kψ : K ≤ ψ.ker.map H.toSubgroup.subtype := fun a o => ⟨⟨a, KH o⟩, (fy _).1 ((tower_mem_fixedField_iff X.T _ _).1 ((rg _).2 ⟨y, rfl⟩) a o), rfl⟩
  have st : ∀ a z, X.T.af a (c.ι z) ∈ fx (Qb p) X.T.af K := fun a z => (tower_mem_fixedField_iff X.T _ _).2 fun t o => by
    rw [← RingAut.mul_apply, ← map_mul, show t * a = a * (a⁻¹ * t * a⁻¹⁻¹) by group, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff X.T _ _).1 ((rg _).2 ⟨z, rfl⟩) _ (nK.conj_mem t o _)]
  refine ⟨g, j + i, g1, MonoidHom.ext g2, tails_pass_to_larger_field c.ι (fun a => ⟨fun o => fixedField_le_of_stabilizer_le H (ψ.ker.map H.toSubgroup.subtype) (c.ι y) ((B⟮y⟯.restrictScalars (Qb p)).map c.ι) (fun z o => ?_) ⟨y, mem_adjoin_simple_self _ y, rfl⟩
    (fun z o o' => ⟨⟨z, o⟩, (fy _).1 o', rfl⟩) o, ?_⟩) (fun a o => (tower_mem_fixedField_iff X.T _ _).1 o _ g.2) (fun t z o => ?_) (fun γ => ?_) tb⟩
  · obtain ⟨z, rfl⟩ := (rg z).1 ((tower_mem_fixedField_iff X.T _ _).2 fun a o' => (tower_mem_fixedField_iff X.T _ _).1 o a (KH o'))
    exact ⟨z, IntermediateField.algebraMap_mem _ (⟨z, o⟩ : B), rfl⟩
  · rintro ⟨a, o, rfl⟩
    have hle : B ≤ (fx (Qb p) X.T.af (ψ.ker.map H.toSubgroup.subtype)).comap c.ι := fun z o => mc.2 fun a _ => (tower_mem_fixedField_iff X.T _ _).1 o a a.2
    exact (adjoin_simple_le_iff.2 (mc.2 fun a => (fy a).2) : _ ≤ extendScalars hle) o
  · rw [u, ← map_pow, ← map_pow, ← map_pow, (c4 _).1, Subgroup.coe_pow, ← w]
    have := mc.1 o ((g₀ ^ t)⁻¹ * g ^ (t * p ^ i)) (by rw [map_mul, mul_comm t, pow_mul, map_pow, g3, ← map_pow, ← map_mul]; simp)
    conv_rhs => rw [← this]
    rw [← RingAut.mul_apply, ← map_mul]; simp
  choose γ' q1 q2 using fun s => (c5 _).1 (γ s).2
  choose a J hJ using hφ
  refine ⟨fun s => ⟨γ' s * Φ ^ J s, _, q1 s, _, rfl⟩, ?_⟩
  rintro _ ⟨s₀, m₁, rfl⟩ hs
  obtain ⟨σ, r1, r2⟩ := (c5 _).1 m₁
  refine ⟨σ, ⟨σ, r1, 0, by simp⟩, fun s z o => ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (γ s).1.surjective z
    obtain ⟨t, t1, t2⟩ := (c5 _).1 (hs s)
    obtain ⟨x, hx⟩ := (rg _).1 (st (a s) z)
    obtain ⟨x, rfl⟩ := (φ s).surjective x
    have e1 : (Φ ^ J s) (c.ι x) = c.ι z := (X.T.af (a s)).injective ((hJ s x).symm.trans hx)
    obtain ⟨k', k1, k2⟩ := t1.2.2 (a s)
    have e2 := t2 (φ s x)
    rw [← RingAut.mul_apply _ (φ s), inv_mul_cancel_right, RingAut.mul_apply, hJ, r2, hx, ← RingAut.mul_apply t, k2, map_mul, RingAut.mul_apply, RingAut.mul_apply,
      (tower_mem_fixedField_iff X.T _ _).1 (inertialCentralizingMap_mem_fixedField ph.1 t1 le_rfl ((rg _).2 ⟨z, rfl⟩)) k' k1] at e2
    show (γ' s * Φ ^ J s * σ * (γ' s * Φ ^ J s)⁻¹) _ = _
    rw [← RingAut.mul_apply _ (γ s).1, inv_mul_cancel_right, q2, RingAut.mul_apply (γ s).1, q2, t2, ← (X.T.af (a s)).injective e2, ← e1, ← RingAut.mul_apply (γ' s), ← RingAut.mul_apply _ (γ' s * _), inv_mul_cancel_right]
    rfl
  obtain ⟨t, t1, t2⟩ := (c5 _).1 (mul_mem (mul_mem (γ s).2 (hs s)) (inv_mem (γ s).2))
  exact t2 z ▸ inertialCentralizingMap_mem_fixedField ph.1 t1 kψ o
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
