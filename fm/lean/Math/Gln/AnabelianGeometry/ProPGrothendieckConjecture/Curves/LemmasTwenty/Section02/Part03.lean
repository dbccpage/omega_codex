import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem b3_lt {A B : Type} [Field A] [Field B] (f : A →+* B) (V : ValuationSubring B) (y : A) : (V.comap f).valuation y < 1 ↔ V.valuation (f y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ValuationSubring.mem_comap, map_inv₀]
theorem tail_pass_to_larger_field {F F' : Type} [Field F] [Algebra (Qb p) F] [Field F'] [Algebra (Qb p) F'] (ι : F →ₐ[Qb p] F') {Γ : Set (RingAut F)} {Γ' : Set (RingAut F')} {B C : IntermediateField (Qb p) F}
    {C' : IntermediateField (Qb p) F'} {d : RingAut F} {d' : RingAut F'} {m n j : ℕ} (hC : ∀ a, a ∈ C' ↔ ∃ b ∈ C, ι b = a) (hB : ∀ b ∈ B, d' (ι b) = ι b)
    (hd : ∀ (k : ℕ) z, ι z ∈ C' → (d' ^ (k * p ^ j)) (ι z) = ι ((d ^ k) z)) (hΓ : ∀ γ ∈ Γ, ∃ σ ∈ Γ', ∀ a, ι (γ a) = σ (ι a))
    (hs : ∀ σ ∈ Γ', ∀ τ ∈ Γ', ∀ a ∈ C', (σ * τ * σ⁻¹) a ∈ C') (h : L.TailsWithCoordinateIn Γ B C d m n) : M.HasConjugateTails Γ' C' d' (m + j) n := by
  obtain ⟨r, mr, w, mw, U, u1, u2, u3, -, u5, u6, γ, u7⟩ := h
  obtain ⟨U', rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_comap_eq₄ ι.toRingHom U
  have lt : ∀ y, (U'.comap ι.toRingHom).valuation y < 1 → U'.valuation (ι y) < 1 := fun y => (b3_lt _ _ _).1
  have eq : ∀ y, (U'.comap ι.toRingHom).valuation y = 1 → U'.valuation (ι y) = 1 := fun y => (A.P.valuation_comap_eq_one_iff₅ _ _ _).1
  have mC : ∀ b ∈ C, ι b ∈ C' := fun b o => (hC _).2 ⟨b, o, rfl⟩
  choose γ' g1 g2 using fun s => hΓ _ (γ s).2
  refine ⟨ι r, mC _ mr.2, ι w, mC _ mw, U', fun c => ⟨?_, fun o => ?_⟩, u2, ?_, hB _ mr.1, ?_, fun a o o' => ?_, fun s => ⟨γ' s, g1 s⟩, fun i k ne => ?_⟩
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
  · obtain ⟨σ, s1, a, s2, s3⟩ := u7 i k ne
    obtain ⟨σ', t1, t2⟩ := hΓ σ s1
    refine ⟨σ', t1, fun s => a s * p ^ j, fun q => s2 ?_, fun s z o o' => ?_⟩
    · rw [add_right_comm, pow_add] at q
      exact Nat.ModEq.mul_right_cancel' (pow_ne_zero _ hp.1.ne_zero) q
    obtain ⟨z, mz, rfl⟩ := (hC z).1 o
    have e : (γ' s * σ' * (γ' s)⁻¹) (ι z) = ι (((γ s).1 * σ * (γ s).1⁻¹) z) := by
      obtain ⟨y, rfl⟩ := (γ s).1.surjective z
      rw [← RingAut.mul_apply _ (γ s).1, inv_mul_cancel_right, g2, ← RingAut.mul_apply _ (γ' s), inv_mul_cancel_right, RingAut.mul_apply, RingAut.mul_apply, g2, t2]
    have := lt _ (s3 s z mz o')
    rw [map_sub, RingAut.mul_apply, ← hd _ _ (e ▸ hs _ (g1 s) _ t1 _ o), ← e] at this
    exact this
theorem b3_cyc {G K : Type} [Group G] [Field K] (ψ : G →* K) {m k : ℕ} (h : ∀ g, ψ g ^ p ^ m = 1) {d : G} (hd : IsPrimitiveRoot (ψ d) (p ^ (k + 1))) :
    ∃ g j, IsPrimitiveRoot (ψ g) (p ^ (k + j + 1)) ∧ (∀ x, ψ x ^ p ^ (k + j + 1) = 1) ∧ ψ (g ^ p ^ j) = ψ d := by
  classical
  have ex : ∃ m, ∀ g, ψ g ^ p ^ m = 1 := ⟨m, h⟩
  have a := Nat.find_spec ex
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_lt (show k < _ from (Nat.pow_dvd_pow_iff_le_right hp.1.one_lt).1 (hd.dvd_of_pow_eq_one _ (a d)))
  obtain ⟨g, hg⟩ := not_forall.1 (Nat.find_min ex (show k + j < _ by omega))
  rw [e] at a
  have pr : IsPrimitiveRoot (ψ g) (p ^ (k + j + 1)) := orderOf_eq_prime_pow hg (a g) ▸ IsPrimitiveRoot.orderOf _
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  obtain ⟨i, -, c, f⟩ := (pr.pow (pow_pos hp.1.pos _) (a := p ^ j) (b := p ^ (k + 1)) (by ring)).isPrimitiveRoot_iff.1 hd
  refine ⟨g ^ i, j, ?_, a, by rw [← f, map_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm]⟩
  rw [map_pow]
  exact pr.pow_of_coprime i (((Nat.coprime_pow_right_iff k.succ_pos _ _).1 c).pow_right _)
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
theorem kummer_fx_le_of_stabilizer_le (H : OpenSubgroup Y.Q) (V : Subgroup Y.Q) (y : T.KK) (E : IntermediateField (Qb p) T.KK) (l1 : fx _ T.af H ≤ E) (m : y ∈ E) (h : ∀ c ∈ H, T.af c y = y → c ∈ V) : fx _ T.af V ≤ E := fun z hz => by
  have := tower_isGalois_fixedField_top T
  have l2 := (tower_fixedField_top_le T _).trans l1
  show z ∈ extendScalars l2
  rw [← InfiniteGalois.fixedField_fixingSubgroup (extendScalars l2), mem_fixedField_iff]
  intro τ hτ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
  obtain ⟨c, hc, e1⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 _ H.isOpen).2.2 τ.toRingEquiv fun z hz => hτ z (l1 hz)
  have e' : ∀ z, T.af c z = τ z := fun z => by rw [← e1]; rfl
  rw [← e']
  exact (tower_mem_fixedField_iff T V z).1 hz c (h c hc (by rw [e']; exact hτ y m))
variable {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {l : Lw S} (P : FreeLayerGenusOne l) (O : OpenSubgroup P.P)
theorem b3_op : IsOpen (P.up O.toSubgroup : Set Y.Q) := P.O.isOpen.isOpenMap_subtype_val _ (O.isOpen.preimage P.fe.2.1)
theorem finite_elements_decide_cusps : ∃ c : Finset O.toSubgroup, (∀ a ∈ c, ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ 1) ∧ ∀ ψ : O.toSubgroup →* ℂ_[p], (∀ a ∈ c, ψ a ≠ 1) → ∀ i o,
    (∀ (d : P.O.toSubgroup) t, d.1 = o * S.c i t * o⁻¹ → P.q d = 1) ∨ ∃ (d : P.O.toSubgroup) (w : O.toSubgroup) (t : _), d.1 = o * S.c i t * o⁻¹ ∧ w = P.q d ∧ ψ w ≠ 1 := by
  classical
  have k : ∀ i o, ∃ w : O.toSubgroup, (∀ (d : P.O.toSubgroup) t, d.1 = o * S.c i t * o⁻¹ → P.q d = 1) ∨
      (∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e w ≠ 1) ∧ ∃ (d : P.O.toSubgroup) (t : _), d.1 = o * S.c i t * o⁻¹ ∧ w = P.q d := fun i o => by
    by_cases h : ∀ (d : P.O.toSubgroup) t, d.1 = o * S.c i t * o⁻¹ → P.q d = 1
    · exact ⟨1, Or.inl h⟩
    push Not at h
    obtain ⟨d, t, e, n⟩ := h
    obtain ⟨f, -, fn⟩ := (P.rk ⊤).2 d ⟨P.q d, trivial⟩ i o t e rfl fun x => n (congrArg Subtype.val x)
    obtain ⟨a, ha⟩ := P.fe.1.1 O
    obtain ⟨u, u0, -, um⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero (ha ▸ pow_ne_zero _ hp.1.ne_zero) (P.q d)
    have e' : (d ^ u).1 = o * S.c i (t ^ u) * o⁻¹ := by rw [Subgroup.coe_pow, e, conj_pow, map_pow]
    refine ⟨⟨_, um⟩, Or.inr ⟨(P.rk O).2 (d ^ u) _ i o _ e' (map_pow _ _ _).symm fun x => fn ?_, _, _, e', (map_pow _ _ _).symm⟩⟩
    have : f ⟨P.q d, trivial⟩ ^ u = 1 := by rw [← map_pow, ← f.map_one]; exact congrArg f (Subtype.ext (congrArg Subtype.val x :))
    simpa [u0.ne'] using congrArg toAdd this
  choose w hw using k
  obtain ⟨a, ha⟩ := Y.pro ⟨_, b3_op P O⟩
  have : (P.up O.toSubgroup).FiniteIndex := ⟨ha ▸ pow_ne_zero _ hp.1.ne_zero⟩
  have := Fintype.ofFinite (Y.Q ⧸ P.up O.toSubgroup)
  refine ⟨(Finset.univ.image fun x : Fin (r + 1) × (Y.Q ⧸ P.up O.toSubgroup) => w x.1 x.2.out⁻¹).filter fun a => ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ 1,
    fun a m => (Finset.mem_filter.1 m).2, fun ψ h i o => ?_⟩
  obtain ⟨⟨_, g, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (P.up O.toSubgroup) o⁻¹
  have e : (QuotientGroup.mk o⁻¹ : Y.Q ⧸ P.up O.toSubgroup).out⁻¹ = g.1⁻¹ * o := by rw [e]; simp
  rcases hw i (g.1⁻¹ * o) with k | ⟨k, d, t, a, b⟩
  · refine Or.inl fun d t a => ?_
    have := k (g⁻¹ * d * g) t (by simp [a, mul_assoc])
    simpa [mul_assoc, inv_mul_eq_one] using this
  · refine Or.inr ⟨g * d * g⁻¹, ⟨_, m⟩ * w i (g.1⁻¹ * o) * ⟨_, m⟩⁻¹, t, by simp [a, mul_assoc], by simp [b], ?_⟩
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
    exact h _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(i, _), Finset.mem_univ _, congrArg (w i) e⟩, k⟩)
theorem orbit_condition_mono {Z : L.Su p} {T : L.LocalGaloisTower (Qb p) Z.Q} {v D ζ} {O : Subgroup Z.Q} {e : O →* Multiplicative ℤ_[p]} {N B B'} {R : O → O → Prop} (h : B ⊆ B') (o : L.HasLocalZeroOrbit T v D ζ e N B R) : L.HasLocalZeroOrbit T v D ζ e N B' R :=
  let ⟨c, W, s, z, k⟩ := o
  ⟨c, W, s, z, fun i => ⟨⟨h (k i).1.1, (k i).1.2⟩, (k i).2⟩⟩
theorem b3_of (lu : K.SmoothLayersFormModPower) (lt : GenusOneLocalTowerLemma) (di : L.LocalDiscAuxiliaryLemma) (tm : L.TM) : B3 := by
  intro p hp Y T v D ζ U X na vc hζ sm r S l N I hU md fl hI dx c X' P O O' 𝓛 hX sm' hO cnt h𝓛 e₀ m₀ oz
  obtain rfl : U = l.U := OpenSubgroup.toSubgroup_injective hU
  obtain ⟨⟨I₀, i1, -, kv⟩, -, ly, -⟩ := lu p Y T v D ζ _ X na vc hζ sm
  obtain ⟨il, -, lt⟩ := (lt p Y T v D ζ _ X na vc hζ sm r S l N I rfl md fl hI dx).2 c
  obtain ⟨c1, c2, c3, c4, c5⟩ := c.ok
  let H : OpenSubgroup Y.Q := ⟨_, b3_op P O⟩
  have HP : H.toSubgroup ≤ P.O.toSubgroup := Subgroup.map_subtype_le _
  have HU : H ≤ l.U := HP.trans P.fe.2.2.2.2.2.2
  let q : H.toSubgroup →* O.toSubgroup := (P.q.comp (Subgroup.inclusion HP)).codRestrict _ fun d => ((mem_up_iff₂ P _ _).1 d.2).2
  have cq : Continuous q := (P.fe.2.1.comp (continuous_inclusion HP)).subtype_mk _
  have sq : Function.Surjective q := fun w => (P.fe.2.2.1 w).elim fun d o => ⟨⟨d, d, show P.q d ∈ O.toSubgroup from o ▸ w.2, rfl⟩, Subtype.ext o⟩
  have kq : ∀ d, q d = 1 ↔ d.1 ∈ l.K := fun d => by
    rw [← P.fe.2.2.2.1]
    exact ⟨fun o => ⟨⟨d, HP d.2⟩, (congrArg Subtype.val o :), rfl⟩, fun ⟨x, o, e⟩ => Subtype.ext ((congrArg P.q (Subtype.ext e.symm)).trans o)⟩
  replace lt (f : O.toSubgroup →* Multiplicative ℤ_[p]) (cf : Continuous f) := lt H (f.comp q) O' HU ⟨K_le_up P _, cf.comp cq, fun d o => by rw [MonoidHom.comp_apply, (kq d).2 o, map_one]⟩ hO
  have on : ∀ d' : O', ∃ (d : I) (h : H.toSubgroup), d'.1 = c.π d ∧ h.1 = d := fun d' => (hO.le d'.2).elim fun d o => ⟨d, ⟨d, o.1⟩, o.2.symm, rfl⟩
  let 𝓖 : Subgroup (O' →* Multiplicative ℤ_[p]) :=
    { carrier := {e | ∃ f : O.toSubgroup →* Multiplicative ℤ_[p], Continuous f ∧ ∀ (d : I) (d' : O') (h : H.toSubgroup), d' = c.π d → h.1 = d → e d' = f (q h)}
      mul_mem' := fun ⟨f, a, b⟩ ⟨f', a', b'⟩ => ⟨f * f', a.mul a', fun d d' h x y => congrArg₂ (· * ·) (b d d' h x y) (b' d d' h x y)⟩
      one_mem' := ⟨1, continuous_const, fun _ _ _ _ _ => rfl⟩
      inv_mem' := fun ⟨f, a, b⟩ => ⟨f⁻¹, a.inv, fun d d' h x y => congrArg (·⁻¹) (b d d' h x y)⟩ }
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.1 H.isClosed.isCompact
  have sub : ∀ e ∈ 𝓛, e ∈ 𝓖 ∧ Continuous e := fun e m => by
    obtain ⟨E, ⟨-, a, b⟩, k⟩ := (h𝓛 e).1 m
    obtain ⟨g, cg, hg⟩ := exists_continuous_monoidHom_of_additiveOn a
    obtain ⟨f, cf, hf⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift q g cq sq cg fun d o => toAdd.injective ((hg d).trans (b _ ((kq d).1 o)))
    have u : ∀ (d : I) (d' : O') (h : H.toSubgroup), d' = c.π d → h.1 = d → e d' = f (q h) := fun d d' h x y => toAdd.injective (by rw [k d d' x, hf, ← y]; exact (hg h).symm)
    obtain ⟨-, -, e', ce, he, -⟩ := lt f cf
    exact ⟨⟨f, cf, u⟩, ce.congr fun d' => let ⟨d, h, x, y⟩ := on d'; (he d d' h x y).trans (u d d' h x y).symm⟩
  let O₁ : OpenSubgroup c.Y'.Q := ⟨O', (lt 1 continuous_const).1⟩
  have a1 : IsNonarchimedean c.v' := fun a b => by rw [(c4 _).2.1, (c4 _).2.1, (c4 _).2.1, map_add]; exact na _ _
  have a2 : ∀ x : Qb p, c.v' (algebraMap _ _ x) = ‖x‖ := fun x => by rw [(c4 _).2.1, c.ι.commutes, vc]
  have a3 : c.D' X' = 1 := c.ι.injective (((c4 _).2.2.trans (hX ▸ dx)).trans (map_one c.ι).symm)
  have a4 : ∀ d a, c.v' (c.T'.af d a) = c.v' a := c2.forall.2 fun d a => by
    rw [(c4 _).2.1, (c4 _).2.1, (c4 _).1]
    exact kv _ (i1.ge (hI.le d.2).1) _
  let B := (fx (Qb p) T.af H).comap c.ι
  have bO : B ≤ fx _ c.T'.af O' := fun a m => (mem_fixedField_iff_forall_action c.T'.lin _ _).2 fun d' o => c.ι.injective (by
    obtain ⟨d, h, x, y⟩ := on ⟨d', o⟩
    exact (congrArg (fun t => c.ι (c.T'.af t a)) x).trans (((c4 a).1 d).trans ((tower_mem_fixedField_iff T _ _).1 m _ (y ▸ h.2))))
  have xB : (Qb p)⟮X'⟯ ≤ B := adjoin_simple_le_iff.2 ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 (show c.ι X' ∈ _ from hX ▸ sm.1.1) d (HU o))
  obtain ⟨l', ⟨l₀, c₀, h₀⟩, k, -, h⟩ := di p _ c.T' c.v' c.D' X' ζ O₁ a1 a2 sm' a3 a4 il hζ c.Γ B 𝓖 e₀ (sub _ m₀).1
    (orbit_condition_mono xB (Oz_mono (fun a b ⟨e, m, n⟩ => ⟨e, (sub e m).1, (sub e m).2, n⟩) oz))
  obtain ⟨𝓒, cu1, cu2⟩ := finite_elements_decide_cusps P O
  obtain ⟨l₁, k₁, c₁, b⟩ := A.P.exists_smaller_ball_toAdd_ne_zero 𝓒 cu1 l₀ k c₀
  refine ⟨l₁, k₁, c₁, fun f cf bf => ?_⟩
  obtain ⟨-, -, e, ce, he, km, -⟩ := lt f cf
  obtain ⟨s, hs⟩ := (ly H HU).1
  obtain ⟨-, -, -, ku⟩ := lu p Y T v D ζ H s na vc hζ hs
  obtain ⟨n, x, fe, -, rk⟩ := (P.rk O).1
  have nn : c.Y'.nn O' = n + 1 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.1.pos _) (by rw [cnt, rk, relIndex_up])
  filter_upwards [tm p _ c.T' c.v' c.D' X' ζ O₁ a1 a2 sm' a3 a4 il hζ c.Γ B e bO (h e ce fun d' => by
    obtain ⟨d, g, u, w⟩ := on d'
    rw [he d d' g u w, h₀ d d' g u w]
    exact (b f bf).1 _), (eventually_all_finset 𝓒).2 fun a m => A.P.eventually_not_pow_dvd_of_ne_zero ((b f bf).2 a m)] with m t1 t2
  have pr := (hζ m).1.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O.toSubgroup →* ℂ_[p], ∀ w, ψ w = algebraMap (PadicAlgCl p) ℂ_[p] (ζ m) ^ (f w).toAdd.appr m := ⟨(g2c pr.pow_eq_one).comp f, fun _ => rfl⟩
  refine ⟨_, ψ, pr, hψ, cu2 ψ fun a i o => t2 a i ((g2_c1 pr _).1 (hψ a ▸ o)), ?_⟩
  obtain ⟨y, ky⟩ := (ku (f.comp q) m (cf.comp cq)).1
  obtain ⟨y, rfl, ky'⟩ := km m y ky
  obtain ⟨d', j, pd, tb⟩ := t1 y ky'
  obtain ⟨d, g₀, u, w⟩ := on d'
  obtain ⟨g, i, g1, g2, g3⟩ := b3_cyc (ψ.comp q) (m := m) (k := j) (d := g₀) (fun g => by rw [MonoidHom.comp_apply, hψ, ← pow_mul, mul_comm, pow_mul, pr.pow_eq_one, one_pow]) (by
    rw [he d d' g₀ u w] at pd
    rw [MonoidHom.comp_apply, hψ, ← map_pow]
    exact pd.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective)
  have V : P.up (ψ.ker.map O.toSubgroup.subtype) = (ψ.comp q).ker.map H.toSubgroup.subtype := Subgroup.ext fun z => ⟨by
    rintro ⟨z, ⟨a, o, o'⟩, rfl⟩
    exact ⟨⟨z, z, show P.q z ∈ O.toSubgroup from o' ▸ a.2, rfl⟩, (congrArg ψ (Subtype.ext o'.symm)).trans o, rfl⟩, by
    rintro ⟨z, o, rfl⟩
    exact ⟨⟨z, HP z.2⟩, ⟨q z, o, rfl⟩, rfl⟩⟩
  have fy : ∀ a : H.toSubgroup, T.af a (c.ι y) = c.ι y ↔ ψ.comp q a = 1 := fun a => by
    rw [ky.2, MonoidHom.comp_apply ψ, hψ, g2_c1 pr, ← g2_c1 (hζ m).1, Algebra.smul_def, mul_eq_right₀ ky.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective]
    rfl
  have cm : ∀ σ ∈ InertialCentralizer T N ∅, ∀ a, Commute σ (T.af a) := fun σ o a => (o.1 _ ⟨a, rfl⟩).symm
  refine ⟨⟨g, HP g.2⟩, q g, j + i, n, x, rfl, g1, MonoidHom.ext (sq.forall.2 g2), fe, ?_⟩
  rw [V, ← nn]
  refine tail_pass_to_larger_field c.ι (fun a => ⟨fun o => kummer_fx_le_of_stabilizer_le H ((ψ.comp q).ker.map H.toSubgroup.subtype) (c.ι y) ((B⟮y⟯.restrictScalars (Qb p)).map c.ι) (fun z o => ?_) ⟨y, mem_adjoin_simple_self _ y, rfl⟩ (fun z o o' => ⟨⟨z, o⟩, (fy _).1 o', rfl⟩) o, ?_⟩)
    (fun a o => (tower_mem_fixedField_iff T _ _).1 o _ g.2) (fun t z o => ?_) (fun γ => (c5 γ).1) (fun σ o τ o' a => A.P.map_mem_fixedField_of_commute (cm _ (mul_mem (mul_mem o o') (inv_mem o)))) tb
  · obtain ⟨z, rfl⟩ : z ∈ c.ι.fieldRange := c3 ▸ (tower_mem_fixedField_iff T _ _).2 fun a o' => (tower_mem_fixedField_iff T _ _).1 o a (K_le_up P _ o')
    exact ⟨z, IntermediateField.algebraMap_mem _ (⟨z, o⟩ : B), rfl⟩
  · rintro ⟨a, o, rfl⟩
    have hle : B ≤ (fx (Qb p) T.af ((ψ.comp q).ker.map H.toSubgroup.subtype)).comap c.ι := fun z o => A.P.mem_fx_ker_iff.2 fun a _ => (tower_mem_fixedField_iff T _ _).1 o a a.2
    exact (adjoin_simple_le_iff.2 (A.P.mem_fx_ker_iff.2 fun a => (fy a).2) : _ ≤ extendScalars hle) o
  · rw [u, ← map_pow, ← map_pow, ← map_pow, (c4 _).1, Subgroup.coe_pow, ← w]
    exact A.P.af_eq_of_mem_fx_ker_of_character_eq o (e := g ^ (t * p ^ i)) (e' := g₀ ^ t) (by rw [mul_comm, pow_mul, map_pow, g3, map_pow])
end ProPGrothendieck.CurveTowers.T.B
