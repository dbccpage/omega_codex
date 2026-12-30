import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Domination
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.BaseField
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Sds
open ArtinSoluble Gal IsLocalRing Fld.Lev
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O]
  {n k : ℕ} {S : F.Lev} {z : Sd F O n} {w : Place p} {φ : F.G}

theorem isFrob_of_mem {φ} (h : w.IsFrob F.G φ) (le : F' ≤ F) (m : φ ∈ F'.G) : w.IsFrob F'.G φ := by
  obtain ⟨-, a, ha, e⟩ := h
  refine ⟨m, a, ha, ?_⟩
  rwa [Nat.dvd_antisymm ((Place.Aux.resDeg_dvd_iff ha F'.K _).2 ⟨φ, m, e⟩) (w.resDeg_dvd (K := F.G) le)]

theorem locClass_zero (h : F.F1) : IsLocClass F w 0 := ⟨by simp, by simp, fun t => (h w t).imp fun _ a => ⟨a.1, a.2, rfl⟩⟩

theorem exists_class (hw : w.IsDeep F.G) (h : w.IsFrob F.G φ) :
    ∃ η, IsLocClass F w η ∧ η φ = 0 ∧ ∀ τ : F.G, ↑τ ∈ w.I → η τ = 0 → ∃ x : F.G, ↑x ∈ w.I ∧ x ^ p = τ := by
  obtain ⟨t, ht⟩ := w.exists_isTau F.K hw.1.not_mem_pPlaces
  have le : w.I ⊓ F.G ≤ w.D ⊓ F.G := inf_le_inf_right _ w.I_le_D
  obtain ⟨f, ft, fφ⟩ : ∃ f : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p], f ⟨t, le ht.1⟩ = .ofAdd 1 ∧ f ⟨φ, h.mem_D, φ.2⟩ = 1 := by
    obtain ⟨f, a, b, -⟩ := Marked.IsDeep.exists_coords (K := F.K) (q := ⟨w, t, φ⟩) ⟨⟨hw.1, ht, h⟩, hw⟩
    exact ⟨.comp ⟨(AddMonoidHom.fst ℤ_[p] ℤ_[p]).toMultiplicative, continuous_fst (X := ℤ_[p]) (Y := ℤ_[p])⟩ f,
      congrArg Prod.fst (a _ rfl), congrArg Prod.fst (b _ rfl)⟩
  obtain ⟨η, e⟩ : ∃ η : 𝔾 p → ZMod p, ∀ g : ↥(w.D ⊓ F.G), η g = PadicInt.toZMod (f g).toAdd :=
    ⟨_, Subtype.val_injective.extend_apply (fun g => PadicInt.toZMod (f g).toAdd) 0⟩
  refine ⟨η, ⟨fun a ha b hb => (e (⟨a, ha⟩ * ⟨b, hb⟩)).trans ?_, fun g hg fin => ?_, fun a => (hw.1.not_mem_pPlaces a).elim⟩,
    (e ⟨φ, h.mem_D, φ.2⟩).trans (by rw [fφ]; simp), fun τ hτ z => ?_⟩
  · rw [e ⟨a, ha⟩, e ⟨b, hb⟩, map_mul, toAdd_mul, map_add]
  · obtain ⟨m, pos, o⟩ := fin.exists_pow_eq_one
    rw [cl_of_mem hg, ← map_pow] at o
    have : f (⟨g, hg⟩ ^ m) = 1 := IsFiniteZpModule.eq_one (p := p) fun U => clKer_le_comap_open (S := Set.univ) f U (IsFiniteZpModule.exists_pow_mem U)
      (fun _ a => (a trivial).elim) ((QuotientGroup.eq_one_iff _).1 o)
    rw [map_pow] at this
    rw [e ⟨g, hg⟩, (smul_eq_zero_iff_right pos.ne').1 (show m • (f ⟨g, hg⟩).toAdd = 0 from this), map_zero]
  have mem : (τ : 𝔾 p) ∈ ⋃ r : ZMod p, (fun x => t ^ r.val * x ^ p) '' (w.I ⊓ F.G : Subgroup (𝔾 p)) := by
    refine closure_minimal ?_ (isClosed_iUnion_of_finite fun r => ((w.isClosed_I.inter F.K.isClosed).isCompact.image (by fun_prop)).isClosed)
      (ht.I_le hw.1 (H := (Subgroup.zpowers t).topologicalClosure) isClosed_closure (subset_closure (Subgroup.mem_zpowers t)) ⟨hτ, τ.2⟩)
    rintro _ ⟨m, rfl⟩
    refine Set.mem_iUnion.2 ⟨m, t ^ (m / p), zpow_mem ht.1 _, ?_⟩
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, ZMod.val_intCast, Int.emod_add_ediv_mul]
  obtain ⟨r, x, hx, eq⟩ := Set.mem_iUnion.1 mem
  obtain rfl : r = 0 := by
    have := (e (⟨t, le ht.1⟩ ^ r.val * ⟨x, le hx⟩ ^ p)).symm.trans ((congrArg η eq).trans z)
    rw [map_mul, map_pow, map_pow, ft] at this
    simpa only [toAdd_mul, toAdd_pow, toAdd_ofAdd, map_add, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, mul_one,
      ZMod.natCast_zmod_val] using this
  exact ⟨⟨x, hx.2⟩, hx.1, Subtype.ext (by simpa using eq)⟩

def lk (z : Sd F O n) (j : Fin n) (g : F.G) : z.B := ((z.χ j.castSucc / z.χ j.succ) g : z.B) - 1

theorem lk_conj_eq (j) (g x : F.G) : lk z j (g * x * g⁻¹) = lk z j x := by rw [lk, map_mul, map_mul, map_inv, mul_inv_cancel_comm, lk]

def Chart (z : Sd F O n) (k : ℕ) (w : Place p) (φ : F.G) : Prop :=
  w.IsFrob F.G φ ∧ ∀ j (τ : F.G), ↑τ ∈ w.I → ∃ c ∈ maximalIdeal z.B, lk z j τ ^ p ^ k = c * lk z j φ

theorem chart_of_notMem (h : ∀ i, S.Has (z.χ i)) (hw : w ∉ S) : ∃ φ, Chart z k w φ := by
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  refine ⟨⟨φ, hφ.mem⟩, hφ, fun j τ hτ => ⟨0, zero_mem _, ?_⟩⟩
  rw [lk, has_div h _ _ τ ((QuotientGroup.eq_one_iff _).1 (toCl_inertia (S := S.set) hw hτ))]
  simp [hp.out.ne_zero]

theorem exists_place (hw : w ∈ S) (t : w ∉ pPlaces p) : ∃ v ∈ S.primes, v.place ∉ pPlaces p ∧ ∃ g : F.G, (g : 𝔾 p) • v.place = w :=
  let ⟨g, hg, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w)).symm
  ⟨_, S.prime_mem_primes.2 hw, by rwa [← F.mover_smul, Place.smul_mem_pPlaces], ⟨g, hg⟩, e⟩

variable [IsCoef p O]

theorem exists_frob (a : z.IsAt S) (hw : w ∈ S) : ∃ φ : F.G, w.IsFrob F.G φ ∧ ∀ j, lk z j φ ≠ 0 := by
  classical
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  lift φ to F.G using hφ.mem
  let I := w.I.subgroupOf F.G
  let ℓ (j : Fin n) := z.χ j.castSucc / z.χ j.succ
  have fr (x : I) : w.IsFrob F.G (φ * x : F.G) := hφ.isFrob_iff.2 (by rw [Subgroup.coe_mul, inv_mul_cancel_left]; exact ⟨x.2, x.1.2⟩)
  by_contra! no
  choose x hx using fun j : {j // ∃ x : I, ℓ j (φ * x) = 1} => j.2
  obtain ⟨j, -, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (g := x) (H := fun j => ((ℓ j.1).comp I.subtype).ker) (s := .univ)
    (Set.eq_univ_of_forall fun y => by
      obtain ⟨j, e⟩ := no _ (fr y)
      have e : ℓ j (φ * y) = 1 := Units.ext (sub_eq_zero.1 e)
      refine Set.mem_iUnion₂.2 ⟨⟨j, y, e⟩, Finset.mem_univ _, (mem_leftCoset_iff _).2 ((MonoidHom.eq_iff _).1 ?_)⟩
      have := e.trans (hx ⟨j, y, e⟩).symm
      rwa [map_mul, map_mul, mul_right_inj] at this)
  have cl : IsClosed ((ℓ j).ker : Set F.G) := by
    convert (Fld.Lev.Sd.isClosed_ker (sp z S j.1.castSucc j.1.succ)).preimage (map_continuous S.toCl) using 1
    ext g
    exact div_eq_one.trans (Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.trans (of_sub_one_mem_sp_iff a.has g)).symm
  obtain ⟨g, hg, inj⟩ := a.subset hw
  refine (Fin.castSucc_lt_succ (i := j.1)).ne (inj (div_eq_one.1 ((Subgroup.mem_map_iff_mem F.G.subtype_injective).1
    ((fr (x j)).D_le (H := (ℓ j).ker.map F.G.subtype) (cl.isCompact.image continuous_subtype_val).isClosed
      (fun y hy => ⟨⟨y, hy.2⟩, Units.ext (eq_one_of_pow (div_one_mem z _ _ _) fi.1 ?_), rfl⟩) ⟨_, hx j, rfl⟩ ⟨hg, g.2⟩))))
  rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
  exact (map_pow (ℓ j) _ _).symm.trans (((ℓ j).comp I.subtype).ker.pow_index_mem ⟨⟨y, hy.2⟩, hy.1⟩)

theorem exists_chart {𝔰 : Ideal (S.𝔸 O (n + 1))} (h : IsChainPt 𝔰) :
    ∃ z : Sd F O n, z.IsAt S ∧ z.pt S = 𝔰 ∧ ∃ k, ∀ w ∉ pPlaces p, ∃ φ, Chart z k w φ := by
  obtain ⟨z, a, e, dim⟩ : ∃ z : Sd F O n, z.IsAt S ∧ z.pt S = 𝔰 ∧ ∀ x ≠ 0, ∃ k : ℕ, maximalIdeal z.B ^ k ≤ Ideal.span {x} := by
    obtain ⟨z, -, e, s⟩ := h.exists_sd
    obtain ⟨B, _, _, _, f, inj, l, dim⟩ := exists_dominate z.B
    have := IsLocalHom.of_surjective _ s
    obtain ⟨_, ι, χ, one, a, b, -⟩ := exists_chars (f.comp (Pt.ofChr z.ι (S.sum z.χ))) h ((RingHom.ker_comp_of_injective _ inj).trans e)
      fun a m => l (map_nonunit _ a m)
    exact ⟨_, a, b, dim⟩
  have ev (w) (hw : w ∈ S) : ∀ᶠ k in Filter.atTop, ∃ φ, Chart z k w φ := by
    obtain ⟨φ, hφ, ne⟩ := exists_frob a hw
    choose m hm using fun j => dim _ (ne j)
    filter_upwards [Filter.eventually_all.2 fun j => Filter.eventually_ge_atTop (m j)] with k hk
    refine ⟨φ, hφ, fun j τ _ => ?_⟩
    have mem : lk z j τ ∈ maximalIdeal z.B := div_one_mem z _ _ _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hm j (Ideal.pow_mem_pow mem _))
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt ((hk j).trans_lt (Nat.lt_pow_self hp.out.one_lt))
    exact ⟨_, Ideal.mul_mem_left _ (c * lk z j τ ^ r) mem, by rw [hr, pow_succ, pow_add, hc]; ring⟩
  obtain ⟨k, hk⟩ := (S.primes.eventually_all.2 fun v hv => ev _ (S.mem_primes.1 hv)).exists
  refine ⟨z, a, e, k, fun w t => (em (w ∈ S)).elim (fun hw => ?_) (chart_of_notMem a.has)⟩
  obtain ⟨v, hv, -, g, rfl⟩ := exists_place hw t
  obtain ⟨φ, hφ, c⟩ := hk v hv
  exact ⟨g * φ * g⁻¹, hφ.smul g.2, fun j τ hτ => by simpa only [lk_conj_eq] using c j (g⁻¹ * τ * g⁻¹⁻¹) (by simpa using Place.mem_I_smul.1 hτ)⟩

variable {Q : ∀ {F : Fld E} (S : F.Lev), Ideal (S.𝔸 O (n + 1)) → Prop} (h : Spreads Q)
  (base : ∀ {F : Fld E} {A}, F.IsBase (n + 1) A → ∀ {S : F.Lev} {z : Sd F O n}, z.IsAt S → z.InCharts → Q S (z.pt S))
include h base

theorem of_chart {A} (hF : F.IsBase (n + 1) A) (a : z.IsAt S) (c : ∀ w ∉ pPlaces p, ∃ φ, Chart z k w φ) : Q S (z.pt S) := by
  induction k generalizing F with
  | zero => exact base hF a fun w hw => by simpa only [Chart, lk, pow_zero, pow_one] using c w hw.1.not_mem_pPlaces
  | succ k ih =>
  choose! φ hφ c using c
  have (v : F.Prime) (hv : v ∈ S.primes) : ∃ η, IsLocClass F v.place η ∧ (v.place ∉ pPlaces p → η (φ v.place) = 0 ∧
      ∀ τ : F.G, ↑τ ∈ v.place.I → η τ = 0 → ∃ x : F.G, ↑x ∈ v.place.I ∧ x ^ p = τ) := by
    by_cases t : v.place ∈ pPlaces p
    · exact ⟨0, locClass_zero a.f1, fun a => (a t).elim⟩
    · exact (exists_class ((a.deep _ (S.mem_primes.1 hv)).resolve_left t) (hφ _ t)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose! η hη ηφ ητ using this
  refine h.step z η a hη fun {F'} T T' ψ s => ih (s.has.step.isBase hF) s.above fun w t => ?_
  have st := s.has.step
  refine (em (w ∈ S)).elim (fun hw => ?_) (chart_of_notMem (S := S.above st.le) (has_res a.has st.le le_rfl))
  replace t := exists_place hw t
  obtain ⟨v, hv, t, g, rfl⟩ := t
  have m := (st.ker (g * φ v.place * g⁻¹)).2 ((class_conj s.has.mem _ _).trans ((s.kind v hv _ (hφ _ t).mem_D).trans (ηφ v hv t)))
  refine ⟨⟨_, m⟩, isFrob_of_mem ((hφ _ t).smul g.2) st.le m, fun j τ hτ => ?_⟩
  have i : ((g⁻¹ * Fld.res st.le τ * g⁻¹⁻¹ : F.G) : 𝔾 p) ∈ v.place.I := by rw [inv_inv]; exact Place.mem_I_smul.1 hτ
  obtain ⟨x, hx, e⟩ := ητ v hv t _ i ((s.kind v hv _ (Place.I_le_D _ i)).symm.trans ((class_conj s.has.mem _ _).trans ((st.ker _).1 τ.2)))
  change ∃ c ∈ maximalIdeal z.B, lk z j (Fld.res st.le τ) ^ p ^ k = c * lk z j (g * φ v.place * g⁻¹)
  rw [lk_conj_eq, ← lk_conj_eq j g⁻¹, ← e, show lk z j (x ^ p) = lk z j x ^ p by rw [lk, lk, sub_pow_char, one_pow, map_pow, Units.val_pow_eq_pow_val],
    ← pow_mul, ← pow_succ']
  exact c _ t j x hx

theorem of_split (big : ∀ w ∈ pPlaces p, 100 * (n + 1) ^ 4 ≤ w.locDeg F'.G) (le : F ≤ F') (sp : ∀ w ∈ pPlaces p, w.Split F'.G F.G)
    (hm : 25 ≤ p ^ k * F.G.relIndex F'.G) (a : z.IsAt S) : Q S (z.pt S) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨A, hF⟩ := exists_isBase le a.f1 sp (by simpa using hm) big
    obtain ⟨z', a', e, k, c⟩ := exists_chart a.toIsChainPt
    exact e ▸ of_chart h base hF a' c
  | succ k ih =>
  refine h.step z 0 a (fun _ _ => locClass_zero a.f1) fun {F''} T T' ψ s => ih (s.has.step.le.trans le) (fun w hw g hg => ?_) ?_ s.above
  · exact (s.has.step.ker ⟨g, sp w hw hg⟩).2 (van_of_place s.has.mem (s.kind _ (S.prime_mem_primes.2 (S.isLevel.pPlaces_subset hw))) _ hg.1)
  · rwa [← Subgroup.relIndex_mul_relIndex F''.G F.G F'.G s.has.step.le le, s.has.step.relIndex, ← mul_assoc]

theorem of_deg (big : ∀ w ∈ pPlaces p, 100 * (n + 1) ^ 4 ≤ w.locDeg F.G + k) (a : z.IsAt S) : Q S (z.pt S) := by
  induction k generalizing F with
  | zero =>
    exact of_split (k := 25) h base big le_rfl (fun _ _ => inf_le_right) (by rw [Subgroup.relIndex_self, mul_one]; exact (Nat.lt_pow_self hp.out.one_lt).le) a
  | succ k ih =>
  have (w : Place p) : ∃ η, IsLocClass F w η ∧ (w ∈ pPlaces p → ∃ g ∈ w.D ⊓ F.G, η g ≠ 0) := by
    by_cases t : w ∈ pPlaces p
    · obtain ⟨g, hg, e⟩ := a.f1 w t
      exact (exists_wild_class t hg e).imp fun _ a => ⟨a.1, fun _ => a.2.2⟩
    · exact ⟨0, locClass_zero a.f1, fun a => (t a).elim⟩
  choose η hη ne using this
  refine h.step z (η ·.place) a (fun _ _ => hη _) fun {F'} T T' ψ s => ih (fun w hw => ?_) s.above
  have ns : F'.G.relIndex (w.D ⊓ F.G) ≠ 1 := fun e => by
    obtain ⟨x, hx, ne⟩ := ne (F.prime w).place (by rwa [← F.mover_smul, Place.smul_mem_pPlaces])
    refine ne ((s.kind _ (S.prime_mem_primes.2 (S.isLevel.pPlaces_subset hw)) ⟨x, hx.2⟩ hx.1).symm.trans
      ((class_conj s.has.mem ⟨_, F.mover_mem w⟩⁻¹ _).symm.trans ((s.has.step.ker _).1 (Subgroup.relIndex_eq_one.1 e ⟨?_, Subtype.prop _⟩))))
    rw [inv_inv]
    exact Place.mem_D_smul.1 (show x ∈ (F.mover w • w).D from F.mover_smul w ▸ hx.1)
  have pos := locDeg_pos F' w
  rw [Fld.locDeg_of_le s.has.step.le] at pos ⊢
  have := Nat.mul_le_mul_right (w.locDeg F.G) (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨left_ne_zero_of_mul pos.ne', ns⟩)
  have := big w hw; have := locDeg_pos F w
  omega

theorem of_inCharts {𝔰 : Ideal (S.𝔸 O (n + 1))} (h𝔰 : IsChainPt 𝔰) : Q S 𝔰 := by
  obtain ⟨z, a, rfl, -⟩ := h𝔰.exists_sd
  exact of_deg h base (fun _ _ => Nat.le_add_left _ _) a

end ArtinAllFields.EisensteinLadder.Sds
