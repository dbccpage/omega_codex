import Gln.GaussianModel.Arakelov.Places.GenericPlaces
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PairRanks
import Gln.GaussianModel.QuaternionForms.LocalFactors.ThetaCodeField
import Gln.GaussianModel.QuaternionForms.LocalFactors.Statements.LocalTheorems
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Main

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology GaussianVarieties Setting Ground
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Motives (GalQ IsFrobenius)
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue exists_value exists_proj pol_neutral)
open GaussianVarieties.Pascal (numberFields theta_le translate_theta field_le galOf galOf_flow act_eq tendsto_gal)
open QuaternionForms (CField Translations OpsIn Special)
open QuaternionForms.Cone (Spot)
variable [Ground] {ι : Type} [Finite ι] {v v' : L.Place} {Z' : Flow} {N : Cover Θ Z'} {t : ℝ} {z : Z}

def Agree {E : SubField L} (v v' : L.Place) (σ : PartialFieldEmb E L) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, E X → ∃ C, Neutral C ∧ val v X = val v C ∧ val v' (σ X) = val v' C

@[irreducible] def onConstants (v : L.Place) : PartialFieldEmb (constants L) (Fib v) := ((point v).toPPoint _).toPartialFieldEmb fun _ _ X Y a b => by
  change _ ≤ rk (val v X ⊔ val v Y)
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← val_map v _ (Class.prod _ a b), Spec.rk_eq]

theorem onConstants_apply (v) (X : L.Sub ι) : onConstants v X = val v X := by rw [onConstants]; rfl

theorem val_inj {C D : L.Sub ι} (c : Neutral C) (d : Neutral D) (e : val v C = val v D) : C = D :=
  dist_eq_zero.1 (((onConstants v).dist_eq c d).symm.trans (by simpa [onConstants_apply]))

section
variable {Λ Λ' : Lin} {κ : Type} [Fintype κ] {c : κ × κ → Λ.Map Unit Unit}

def entry (p : Λ.Map κ κ) (k : κ × κ) : Λ.Map Unit Unit := (Lin.Map.ofMat (.pull fun _ => k.1)).comp (p.comp (.ofMat (.extend fun _ => k.2)))
def join (c : κ × κ → Λ.Map Unit Unit) : Λ.Map κ κ := ∑ k, (Lin.Map.ofMat (.extend fun _ => k.1)).comp ((c k).comp (.ofMat (.pull fun _ => k.2)))

theorem join_entry (p : Λ.Map κ κ) : join (entry p) = p := by
  classical
  have one (j : κ) (w : Λ.M) : Function.extend (fun _ : Unit => j) (fun _ => w) 0 = Pi.single j w := by ext; simp [Function.extend_def, Pi.single_apply, eq_comm]
  ext w i; conv_rhs => rw [← Finset.univ_sum_single w, _root_.map_sum]
  simp [join, entry, one, Fintype.sum_prod_type, Pi.single_apply]

theorem onMap_join {P : Class Λ} (φ : PHom P Λ') (h : ∀ k, P.HasMap (c k)) : P.HasMap (join c) ∧ φ.onMap (join c) = join fun k => φ.onMap (c k) := by
  unfold join; induction (.univ : Finset (κ × κ)) using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih => simp (maxDischargeDepth := 4) [-Finset.cons_eq_insert, ih, Class.HasMap.add, Class.HasMap.comp, h]

theorem hasValue_join [Ranked Λ] [Ranked Λ'] {x : Spec Λ Λ'} {c'} (h : ∀ k, HasValue x (c k) (c' k)) : HasValue x (join c) (join c') := by
  unfold join; induction (.univ : Finset (κ × κ)) using Finset.cons_induction with
  | empty => simpa using .zero
  | cons k s _ ih => simpa only [Finset.sum_cons] using (((h k).comp (.ofMat _)).mat_comp _).add ih
end

theorem agree_of_ops {E : SubField L} {σ : PartialFieldEmb E L} (le : constants L ≤ E) (h : ∀ a : L.Map Unit Unit, E.HasMap a → pol (val v) a = 0 →
    ∃ c : L.Map Unit Unit, Neutral.HasMap c ∧ val v a.graph = val v c.graph ∧ val v' (σ a.graph) = val v' c.graph) : Agree v v' σ := fun ι _ X x => by
  have := Fintype.ofFinite ι
  obtain ⟨p, m, proj⟩ := exists_proj v (.of_le le) x
  obtain ⟨p', value⟩ := exists_value proj.pol
  have mem k : E.HasMap (entry p k) := .comp (.ofMat _) (m.comp (.ofMat _))
  choose c n a b using fun k => h (entry p k) (mem k) ((value.comp (.ofMat _)).mat_comp _).pol_eq
  have key {v} {p : L.Map ι ι} {e} (eq : join e = p) (h : ∀ k, val v (e k).graph = val v (c k).graph) (i : p.comp p = p) : val v p.range = val v (join c).range := by
    obtain ⟨const, moved⟩ := onMap_join (onConstants v).toPHom n
    replace h := hasValue_join (x := val v) (c := e) (c' := fun k => (onConstants v).onMap (c k)) fun k => by
      rw [HasValue, h, (onConstants v).graph_onMap (n k), onConstants_apply]
    rw [eq, ← moved] at h
    rw [← onConstants_apply v (join c).range, (onConstants v).map_image const (Class.top _), PHom.map_top]
    exact (eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (h.mem (X := ⊤) (by simp) (by simp))) (by rw [h.rk_eq (DFunLike.congr_fun i), Spec.rk_eq])).symm
  have idem : p.comp p = p := Lin.Map.ext fun _ => proj.fix (proj.mem _)
  refine ⟨_, (onMap_join (onConstants v).toPHom n).1.image (Class.top _), proj.range ▸ key (join_entry p) a idem, .trans ?_
    (key (p := σ.onMap p) ((onMap_join σ.toPHom mem).2.symm.trans (by rw [join_entry])) (fun k => by rw [σ.graph_onMap (mem k), b]) (by rw [← σ.onMap_comp m m, idem]))⟩
  simp [← proj.range, m]

theorem mem_periods (N : Cover Θ Z') : t ∈ periods v ↔ ∃ u ∈ N.act.periods v, Z'.pos u = t := by
  have e u {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) : N.act u X = flow (Z'.pos u) X :=
    (N.apply_eq Θ.cover.toAbove (Flow.line.pos_real _).symm m).trans (by rw [cover_act _ m, Flow.pos_real])
  refine ⟨fun h => ?_, fun ⟨u, h, k⟩ _ _ X m => by rw [← k, ← e u m, h _ X (N.le m)]⟩
  obtain ⟨g, k⟩ := N.galExt.conjugate_point (N.act (Z'.real t)) ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (point v) (point v) fun _ _ X m => by simpa [e _ m] using (h m).symm
  exact ⟨g * Z'.real t, fun _ _ X m => by rw [N.act.mul_apply _ _ m]; exact (k m).symm, by simp [show Z'.pos g = 0 from g.2]⟩

theorem exists_fixes (h : t ∈ periods v) : ∃ z : Z, modulus z = Real.exp t ∧ Fixes z v := by
  obtain ⟨g, k⟩ := galExt.conjugate_point (flow t) ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (point v) (point v) fun _ _ X m => (h m).symm
  exact ⟨(.ofAdd t, g⁻¹), rfl, fun _ _ X m => by simpa [act_apply] using (k m).symm⟩

theorem _root_.GaussianVarieties.Setting.Fixes.period (h : Fixes z v) : z.1.toAdd ∈ periods v := fun _ _ X m => by
  simpa only [act_apply, (galExt.fixed_iff.1 m).2] using h (galExt.le m)

section
variable {K : Type} [CField K] {β : Translations K Z'} {ψ : OpsIn K L} {o o' : β.Place}

variable (ψ o v) in
def Below : Prop := ∀ a, (rk ((val v (ψ a).graph).comap .inr) = 0 → a ∈ o.z.finite) ∧ (a ∈ o.z.finite → val v (ψ a).graph = val v (ψ (o.z a).val).graph)

variable (k : ψ.PresentsCover N β)
include k

theorem Below.agree {σ : Z'} (h : Below v ψ (σ • o)) (h' : Below v' ψ o) : Agree v v' (N.act σ) := agree_of_ops N.act.constants_le fun f m z => by
  obtain ⟨a, e⟩ := (k.mem_range (x := GaussianCohomology.Mirror.of.symm (toMap.symm f))).2 (by simpa [← graph_toMap] using! m)
  replace e : (ψ a).graph = f.graph := by simp [e, ← graph_toMap]
  have fin := (h a).1 (e ▸ z)
  refine ⟨toMap (GaussianCohomology.Mirror.of (ψ (o.z (β σ a)).val)), ?_, ?_, ?_⟩ <;> simp only [Class.HasMap, graph_toMap, ← e, ← k.act]
  exacts [k.mem_consts.1 (o.z _).mem, by simpa using (h a).2 fin, (h' _).2 ((Special.mem_comp _).1 fin)]

theorem exists_below (ne : periods v ≠ ⊥) : ∃ o : β.Place, Below v ψ o ∧ ↑o.D = N.act.periods v ∧ ∀ s : Spot, o.IsOver s ↔ periods v = s.periods := by
  obtain ⟨_, _, _, κ, A, -⟩ := k.arithmetic
  obtain ⟨E, _, z, χ, p, -⟩ := Special.exists_of_point ψ (point v) fun c m => QuaternionForms.HasValue.exists_iff.2 <| by
    change (val v _).comap _ = _
    rw [← val_comap v _ (k.mem_consts.1 m)]; simp
  have sub : N.act.periods v ⊆ β.periods z := fun σ m a => by
    have : (z.comp (β σ) fun c m => z.finite.const_mem ((β.const σ m).symm ▸ m)).IsPoint ψ (point v) χ := .of_entire fun a e => by
      have := p.hasValue (a := β σ a) ((Special.mem_comp _).1 ((z.comp (β σ) fun c m => z.finite.const_mem ((β.const σ m).symm ▸ m)).entire_le e))
      rw [Special.comp_apply]; exact .trans (by rw [k.act]; exact (m _ _ (k.mem_range.1 ⟨a, rfl⟩)).symm) this
    simpa using congrArg (· a) (this.unique p)
  have := A.closed
  obtain ⟨o, e⟩ := A.curve.some.exists_place (z := z) fun h => ne (eq_bot_iff.2 fun t m => by
    obtain ⟨u, n, rfl⟩ := (mem_periods N).1 m
    simp [Subgroup.mem_bot.1 (h.le (sub n))])
  have fin : z.finite = o.z.finite := by rw [← congrArg Special.finite e, Special.finite_map]
  have below : Below v ψ o := fun a => ⟨fun h => fin ▸ z.pol_eq_zero.1 ((p.pol_eq a).trans h), fun m =>
    Eq.trans (p.hasValue (fin ▸ m)) (.symm (.trans (p.hasValue (z.finite.const_mem (o.z a).mem)) (by simp [← congrArg (· a) e])))⟩
  have eq : ↑o.D = N.act.periods v := by
    refine subset_antisymm (fun σ m => ?_) (sub.trans (Translations.periods_congr fin).le)
    intro _ _ X x
    have fix : σ • o = o := Translations.Place.ext fun a => (Translations.Place.smul_apply ..).trans (m a)
    obtain ⟨C, -, a, b⟩ := Below.agree k (fix.symm ▸ below) below x
    rw [a, b]
  refine ⟨o, below, eq, fun s => Iff.trans (Eq.congr_left (Set.ext fun t => ?_)) SetLike.coe_set_eq⟩
  rw [SetLike.mem_coe, mem_periods N, ← eq]; exact Subtype.exists.trans (exists_congr fun u => exists_prop (a := u ∈ o.D) (b := Z'.pos u = t))
end

theorem exists_spot (ne : periods v ≠ ⊥) : ∃ s : Spot, periods v = s.periods := by
  obtain ⟨K, _, β, ψ, k⟩ := QuaternionForms.exists_presentsCover Θ.cover
  obtain ⟨_, _, _, κ, A, -⟩ := k.arithmetic; obtain ⟨o, -, -, h⟩ := exists_below k ne
  simpa only [h] using A.exists_spot o

theorem periods_ne (s : Spot) : s.periods ≠ ⊥ := by
  obtain _ | p := s; exacts [top_ne_bot, AddSubgroup.zmultiples_ne_bot.2 (QuaternionForms.Cone.log_prime_pos p).ne']

theorem exists_point (ne : periods v ≠ ⊥) : ∃ y : Point Kbar.lin L, ∀ {ι : Type} [Finite ι] (X : Kbar.lin.Sub ι), Neutral (y X) ∧ val v (y X) = val v (Kbar.incl X) := by
  have key {ι : Type} [Finite ι] (X : Kbar.lin.Sub ι) : ∃ C, Neutral C ∧ val v C = val v (Kbar.incl X) := by
    obtain ⟨Z', N, -, m⟩ := exists_cover_mem (ι := ι) Θ.cover.toAbove galExt (α := Unit) (X := fun _ => Kbar.incl X) fun _ => Kbar.incl_mem X
    obtain ⟨K, _, β, ψ, k⟩ := QuaternionForms.exists_presentsCover N; obtain ⟨o, h, -⟩ := exists_below k ne
    exact let ⟨C, n, e, _⟩ := Below.agree (σ := 1) k ((one_smul Z' o).symm ▸ h) h (X := Kbar.incl X) (m ()); ⟨C, n, e.symm⟩
  choose y n e using @key
  have le {ι : Type} [Finite ι] {C D : L.Sub ι} (c : Neutral C) (d : Neutral D) (l : val v C ≤ val v D) : C ≤ D :=
    inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by rw [← (val v).rk_eq (C ⊓ D), show val v (C ⊓ D) = val v C ⊓ val v D by simpa only [onConstants_apply] using (onConstants v).map_inf c d,
      inf_eq_left.2 l, Spec.rk_eq]))
  exact ⟨⟨⟨⟨@y, val_inj (v := v) (n _) (Class.top _) (by simp [e]), val_inj (v := v) (n _) (Class.bot _) (by simp [e]), fun {_ _ _ _ f X Y} l => Lin.Sub.map_le_iff.1 (le (Class.map _ (n _)) (n _) (by
    rw [val_map v f (n X), e, e, Lin.Sub.map_le_iff]; exact (val v).le_comap (Kbar.incl.le_comap l)))⟩, fun X => by simpa using congrArg rk (e X)⟩,
    fun g X => val_inj (v := v) (n _) ((constants L).perm_mem g (n X)) (by simp [e, val_perm, SitedFieldEmbedding.map_perm])⟩, fun X => ⟨n X, e X⟩⟩

theorem exists_agree (ne : periods v ≠ ⊥) (same : periods v' = periods v) : ∃ z, Agree v v' (act z) := by
  obtain ⟨K, _, β, ψ, k⟩ := QuaternionForms.exists_presentsCover Θ.cover
  obtain ⟨_, _, _, κ, A, -⟩ := k.arithmetic
  obtain ⟨o, b, -, h⟩ := exists_below k ne; obtain ⟨o', b', -, h'⟩ := exists_below k (same ▸ ne); obtain ⟨s, e⟩ := exists_spot ne
  obtain ⟨σ, rfl⟩ := A.conjugate ((h' s).2 (same.trans e)) ((h s).2 e)
  obtain ⟨y, p⟩ := exists_point ne; obtain ⟨y', p'⟩ := exists_point (same ▸ ne)
  obtain ⟨g, eq⟩ := galExt.action.conjugate ((point v').after (flow (Flow.line.pos σ)).toSitedFieldEmbedding) ((point v').comp y) fun _ _ X m => by
    obtain ⟨C, n, u, w⟩ := b.agree k b' (galExt.fixed_action.le m)
    exact (congrArg (val v' ·) (val_inj (p X).1 n ((p X).2.trans u))).trans (w.symm.trans (congrArg (val v' ·) (cover_act σ (galExt.fixed_action.le m))))
  refine ⟨(.ofAdd (Flow.line.pos σ), g⁻¹), fun _ _ X m => ?_⟩
  obtain ⟨X, rfl⟩ := Kbar.exists_incl m
  exact ⟨_, (p X).1, (p X).2.symm, by simpa [act_apply] using (eq X).symm⟩

theorem translate_eq {X : L.Sub ι} (x : Pascal.field matrices X) (t σ) : Pascal.translate matrices t σ⁻¹ X = flow t (numberFields σ X) := by
  have m := numberFields.mem σ x
  have := act_eq (time t) m
  simp only [act_apply, inv_one, galExt.one_apply (field_le m), galOf_flow, toAdd_ofAdd] at this
  rw [this]; exact (by simpa using Pascal.translate_translate x t 1 0 σ⁻¹ : Pascal.translate matrices t 1 (Pascal.translate matrices 0 σ⁻¹ X) = _).symm

def tower : Cover Θ (.prod GalQ) where
  field := Pascal.field matrices
  act :=
    { toFun u := Pascal.translate matrices (Flow.pos _ u) (Flow.snd GalQ u)⁻¹
      constants_le := Pascal.le_invariants
      mem _ _ x := Pascal.translate_mem x _ _
      one_apply x := by simpa using Pascal.translate_zero x
      mul_apply u u' _ x := by simp [Pascal.translate_translate x]
      continuous {_ _ X} x := by
        simp only [translate_eq x]
        exact (continuous_prod_of_continuous_lipschitzWith (fun p : Kbar.lin.Sub _ × ℝ => (flow p.2).toSitedFieldEmbedding p.1) 1 (fun Y => by exact (flow_spec (Kbar.incl_mem Y)).2.1)
          fun t => (flow t).toSitedFieldEmbedding.isometry.lipschitzWith).comp₂ (Kbar.toLin.continuous (fun _ => field_le (numberFields.mem _ x))
            ((numberFields.continuous x).comp (Flow.snd GalQ).2)) (Flow.continuous_pos _) |>.congr fun u => by simp [field_le (numberFields.mem _ x)]
      const _ _ := Pascal.translate_neutral _ _ }
  le := theta_le
  act_theta _ t := (translate_theta _ _ (Θ.mem t)).trans (flow_theta ..)
  faithful u z h := Prod.ext z (numberFields.faithful _ (by simpa only [z] using! h))
  fixed m h := numberFields.fixed_iff.2 ⟨m, fun g => h (1, g) rfl⟩

theorem _root_.GaussianVarieties.Setting.Fixes.tower (h : Fixes z v) : (z.1, (galOf z)⁻¹) ∈ tower.act.periods v := fun _ _ X m =>
  .trans (by rw [act_eq z m]; exact congrArg (val v <| Pascal.translate matrices _ · X) (inv_inv _)) (h (field_le m))

theorem isFrobenius (large : ∀ᶠ x in likely Θ.primes, periods x.2 = .zmultiples (Real.log x.1)) {p : Nat.Primes} (e : periods v = .zmultiples (Real.log p))
    (fix : Fixes z v) (mod : modulus z = p) : IsFrobenius p (galOf z)⁻¹ := by
  have time {z : Z} {t} (e : modulus z = t) : (Flow.prod GalQ).pos (z.1, (galOf z)⁻¹) = Real.log t := e ▸ (Real.log_exp _).symm
  obtain ⟨K, _, α, φ, h⟩ := QuaternionForms.exists_presentsCover Θ.cover
  obtain ⟨X, ψ, k⟩ := h.exists_extension tower
  obtain ⟨_, _, _, κ, A, -⟩ := k.arithmetic
  have numbers : X.IsNumbers := fun U _ o => by
    obtain ⟨B, m, -, inj⟩ := tower.exists_primitive
    obtain ⟨θ, selects⟩ := matrices.splitting.exists_selects
    have small := tower.asymptotic m inj le_rfl (θ := 1) (by simp [tower.act.one_apply m, tendsto_const_nhds]) ((o.preimage (Flow.snd GalQ).2).mem_nhds U.one_mem)
    simp only [Pi.one_apply, Flow.pos_one, inv_one, one_mul] at small
    have near := eventually_comap.1 (eventually_inf_principal.1 ((tendsto_gal selects).eventually (o.mem_nhds U.one_mem)))
    refine (Nat.cofinite_eq_atTop ▸ (Set.Finite.image Subtype.val (exists_of_likely (large.and (small.and (near.and exists_frobenius))))).eventually_cofinite_notMem).mono fun p n prime => ?_
    obtain ⟨v, e, small, near, z, mod, fix⟩ := by_contra fun k => n ⟨⟨p, prime⟩, k, rfl⟩
    obtain ⟨o, -, D, spots⟩ := exists_below k (e.trans_ne (periods_ne (some ⟨p, prime⟩)))
    exact ⟨o, (spots (some ⟨p, prime⟩)).2 e, fun σ m z => (QuotientGroup.eq_one_iff _).2 (small σ (D.le m) z), _, D.ge fix.tower, time mod, _, selects.isFrobenius (⟨p, prime⟩, v),
      (QuotientGroup.eq.2 (show (galOf z)⁻¹⁻¹ * _ ∈ U by rw [inv_inv]; exact near (_, z) rfl ⟨mod, fix⟩)).symm⟩
  obtain ⟨o, -, stab, spots⟩ := exists_below k (e.trans_ne (periods_ne (some p)))
  obtain ⟨D, μ, splits, eq, -⟩ := A.exists_splits ((spots p).2 e) (A.nonempty_completion o).some
  have := h.integral
  obtain ⟨ι⟩ : Nonempty (Qbar →ₐ[ℚ] PadicAlgCl p) := (fun (E : Type) [Field E] [Algebra ℚ E] [IsAlgClosed E] => (⟨IsAlgClosed.lift⟩ : Nonempty (Qbar →ₐ[ℚ] E))) _
  simpa [IsFrobenius] using (QuaternionForms.Weil.Numbers.mem_frobs _).1 (((numbers.isTower A splits).conjugates_eq (p := p) ι one_pos).le
    (Group.subset_conjugatesOfSet (a := (galOf z)⁻¹) ⟨_, ⟨eq.ge (stab.ge fix.tower), (time mod).trans (by simp)⟩, rfl⟩))

end Arakelov.Places
