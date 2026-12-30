import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FramedElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FrameExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {B : Fr p} (N : FrameMarks B)
def smallFramedPairs : Subgroup (framedElement (N.n + 1) B.κ) where
  carrier := {a | a.2 0 = 1 ∧ ∀ c, isTwistedConjugator B.κ B.χ (N.v c) a.1 (a.2 c) ∧ ∀ l : B.Q →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l (a.2 c)).toAdd}
  mul_mem' {x y} a b := ⟨show B.κ x.1 (y.2 0) * x.2 0 = 1 by simp [a.1, b.1], fun c => ⟨isTwistedConjugator_mul (a.2 c).1 (b.2 c).1, fun l o => by
    convert dvd_add (dvd_add (B.sm x.1 l o (y.2 c)) ((b.2 c).2 l o)) ((a.2 c).2 l o) using 1
    change (l (B.κ x.1 (y.2 c) * x.2 c)).toAdd = _
    simp⟩⟩
  one_mem' := ⟨rfl, fun c => ⟨fun s => show B.κ 1 _ = 1 * N.v c (.ofAdd (B.χ 1 * s)) * 1⁻¹ by simp, fun l _ => show _ ∣ (l 1).toAdd by simp⟩⟩
  inv_mem' {x} a := ⟨show (B.κ x.1⁻¹ (x.2 0))⁻¹ = 1 by simp [a.1], fun c => ⟨isTwistedConjugator_inv (a.2 c).1, fun l o => by
    convert (dvd_add (B.sm x.1⁻¹ l o (x.2 c)) ((a.2 c).2 l o)).neg_right using 1
    change (l (B.κ x.1⁻¹ (x.2 c))⁻¹).toAdd = _
    simp⟩⟩
theorem isClosed_smallFramedPairs : IsClosed (smallFramedPairs N : Set (framedElement (N.n + 1) B.κ)) := by
  refine IsClosed.inter (isClosed_eq (f := fun x : B.E × (Fin (N.n + 1) → B.Q) => x.2 0) (by fun_prop) continuous_const)
    (s₂ := {a : B.E × (Fin (N.n + 1) → B.Q) | ∀ c, isTwistedConjugator B.κ B.χ (N.v c) a.1 (a.2 c) ∧ ∀ l : B.Q →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l (a.2 c)).toAdd}) ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun c => IsClosed.inter ((isClosed_isTwistedConjugator B.con.2.2 (N.con c) B.con.2.1).preimage (f := fun x : B.E × (Fin (N.n + 1) → B.Q) => (x.1, x.2 c)) (by fun_prop))
    (s₂ := {a : B.E × (Fin (N.n + 1) → B.Q) | ∀ l : B.Q →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l (a.2 c)).toAdd}) ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun l => isClosed_iInter fun o => ?_
  convert (IsUltrametricDist.isClosed_ball (0 : ℤ_[p]) 1).preimage (f := fun x : B.E × (Fin (N.n + 1) → B.Q) => (l (x.2 c)).toAdd) (by fun_prop) using 1
  exact Set.ext fun q => (mem_ball_zero_iff.trans (PadicInt.norm_lt_one_iff_dvd _)).symm
theorem character_incl_eq_one (y : B.J) : B.χ (B.j y) = 1 := B.geo.2.2.1 (B.inn.2 ⟨y, rfl⟩)
theorem exists_eq_incl_mul_smallFramedPair (b : B.E) : ∃ y, ∃ a : smallFramedPairs N, b = B.j y * a.1.1 := by
  obtain ⟨q, h⟩ := N.sm b
  choose τ s h using h
  refine ⟨N.i (q * τ 0), ⟨(B.j (N.i (q * τ 0)⁻¹) * b, fun c => (τ 0)⁻¹ * τ c), inv_mul_cancel _, fun c => ⟨fun t => ?_, fun l o => ?_⟩⟩, by simp only [map_inv]; group⟩
  · change B.κ (_ * b) _ = (τ 0)⁻¹ * τ c * N.v c (.ofAdd (B.χ (_ * b) * t)) * ((τ 0)⁻¹ * τ c)⁻¹
    rw [map_mul, map_mul B.χ, character_incl_eq_one, (N.fu.2.2 1 _).2, MulAut.mul_apply, h, one_mul, MulAut.conj_apply]; group
  · simpa using dvd_add (s 0 l o).neg_right (s c l o)
theorem exists_eq_mul_v_of_isTwistedConjugator {c q w} (o : isTwistedConjugator B.κ B.χ (N.v c) (B.j (N.i q)) w) : ∃ m, w = q * N.v c (.ofAdd m) := by
  obtain ⟨h1, -, h3⟩ := CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p B.odd B.Q _ _ _ _ _ B.pro N.ms
  have sf : ∀ y : B.Q, y ∈ ProcyclicUniformWeights.Cyc y := fun y => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
  have k := o 1
  rw [character_incl_eq_one, (N.fu.2.2 1 _).2, MulAut.conj_apply, Units.val_one, one_mul] at k
  obtain ⟨m, d⟩ := Subgroup.topologicalClosure_minimal (t := (N.v c).range) _ (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range (N.con c)).isClosed
    (h3 c c (q⁻¹ * w) _ (h1 c).1 (sf _) (by
      convert sf (N.v c (.ofAdd 1)) using 1
      rw [show q⁻¹ * w * N.v c (.ofAdd 1) * (q⁻¹ * w)⁻¹ = q⁻¹ * (w * N.v c (.ofAdd 1) * w⁻¹) * q by group, ← k]; group)).2
  exact ⟨m.toAdd, by simp [d]⟩
theorem commute_smallFramedPairs (y a : smallFramedPairs N) (h : y.1.1 ∈ B.j.range) (h' : B.χ a.1.1 = 1) : Commute y a := by
  obtain ⟨⟨e, t⟩, r, s⟩ := y
  obtain ⟨⟨e', t'⟩, r', s'⟩ := a
  obtain ⟨y, rfl⟩ := h
  obtain ⟨q, rfl⟩ := N.fu.2.1 y
  dsimp only at r s r' s' h'
  obtain ⟨m, d⟩ := exists_eq_mul_v_of_isTwistedConjugator N (s 0).1
  have d : B.κ e' q = q := by rw [eq_inv_of_mul_eq_one_left (d.symm.trans r)]; simp [(s' 0).1 m, h', r']
  refine Subtype.ext (Prod.ext (show B.j (N.i q) * e' = e' * B.j (N.i q) by rw [mul_inv_eq_iff_eq_mul.1 (N.fu.2.2 e' q).1.symm, d])
    (funext fun c => show B.κ (B.j (N.i q)) (t' c) * t c = B.κ e' (t c) * t' c from ?_))
  obtain ⟨m, o⟩ := exists_eq_mul_v_of_isTwistedConjugator N (s c).1
  simp [o, (N.fu.2.2 1 _).2, d, (s' c).1 m, h', mul_assoc]
theorem exists_freeProPFrame_isFreeProPOn (I : Type) [Fintype I] [Nontrivial I] (hp : p ≠ 2) : ∃ X : Fr p, ∃ z : I → X.Q, IsFreeProPOn₄ p z := by
  obtain ⟨X, h, -⟩ := exists_frame_with_inertia_section p hp (Fintype.card I) Fintype.one_lt_card
  let e := Fintype.equivOfCardEq h
  exact ⟨X, X.z ∘ e.symm, fun P _ _ o α => (existsUnique_congr fun t : X.Q →* P => and_congr_right' (Equiv.comp_symm_eq e α (⇑t ∘ X.z)).symm).1 (X.fr P o (α ∘ e))⟩
theorem framedMarkedGroupExists_holds : FramedMarkedGroupExists := by
  intro p _ B N
  have : Nontrivial (B.I ⊕ Fin N.n) := Sum.inl_injective.nontrivial
  obtain ⟨V, z, fz⟩ := exists_freeProPFrame_isFreeProPOn (B.I ⊕ Fin N.n) B.odd
  have fx : IsFreeProPOn₄ p B.z := B.fr
  have hP := B.pro
  have hV := V.pro
  have ck := B.con.2.2
  obtain ⟨F1, a1, b1⟩ := exists_continuous_family_lift_of_isFreeProPOn fx hV
  obtain ⟨F2, a2, b2⟩ := exists_continuous_family_lift_of_isFreeProPOn fz hP
  obtain ⟨F, a, b⟩ := exists_continuous_family_lift_of_isFreeProPOn fz hV
  obtain ⟨f, cf, hf⟩ : ∃ f : B.Q →* V.Q, Continuous f ∧ ∀ c, f (B.z c) = z (.inl c) := ⟨F1 (z ∘ .inl), a1.comp (Continuous.prodMk_right _), b1 _⟩
  have fi : Function.Injective f := Function.LeftInverse.injective (g := F2 (Sum.elim B.z 1))
    (continuous_hom_ext_free_generators₂ hP fx (a := .comp _ f) (b := .id _) ((a2.comp (Continuous.prodMk_right _)).comp cf) continuous_id fun c => (congrArg _ (hf c)).trans (b2 _ _))
  have ce : ∀ e, Continuous (B.κ e) := fun e => ck.comp (Continuous.prodMk_right e)
  have : IsTopologicalGroup (framedElement (N.n + 1) B.κ) := isTopologicalGroup_framedElement ck
  let H := smallFramedPairs N
  have : CompactSpace (framedElement (N.n + 1) B.κ) := inferInstanceAs (CompactSpace (B.E × (Fin (N.n + 1) → B.Q)))
  have : T2Space (framedElement (N.n + 1) B.κ) := inferInstanceAs (T2Space (B.E × (Fin (N.n + 1) → B.Q)))
  have : TotallyDisconnectedSpace (framedElement (N.n + 1) B.κ) := inferInstanceAs (TotallyDisconnectedSpace (B.E × (Fin (N.n + 1) → B.Q)))
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isClosed_smallFramedPairs N).isCompact
  obtain ⟨k, k1, k2, k3⟩ : ∃ k : B.E × (Fin (N.n + 1) → B.Q) → V.Q →* V.Q, (Continuous fun x : (B.E × (Fin (N.n + 1) → B.Q)) × V.Q => k x.1 x.2) ∧ (∀ x y, k x (f y) = f (B.κ x.1 y)) ∧
      ∀ x c, k x (z (.inr c)) = f (x.2 c.succ) * z (.inr c) := by
    let ξ (x : B.E × (Fin (N.n + 1) → B.Q)) := Sum.elim (fun c => f (B.κ x.1 (B.z c))) fun c : Fin N.n => f (x.2 c.succ) * z (.inr c)
    refine ⟨fun x => F (ξ x), a.comp (.prodMap (f := ξ) (continuous_pi ?_) continuous_id), fun x =>
      continuous_hom_ext_free_generators₂ hP fx (a := .comp _ f) (b := f.comp (B.κ x.1).toMonoidHom) ((a.comp (Continuous.prodMk_right _)).comp cf) (cf.comp (ce _)) fun c => (congrArg _ (hf c)).trans (b _ _), fun x c => b _ _⟩
    rintro (c | c)
    · exact cf.comp ((ck.comp (Continuous.prodMk_left _)).comp continuous_fst)
    · exact (cf.comp ((continuous_apply c.succ).comp continuous_snd)).mul continuous_const
  have k0 : ∀ x, Continuous (k x) := fun x => k1.comp (Continuous.prodMk_right x)
  have km : ∀ x y q, k (x.1 * y.1, fun c => B.κ x.1 (y.2 c) * x.2 c) q = (k x).comp (k y) q := fun x y =>
    continuous_hom_ext_free_generators₂ hV fz (k0 _) ((k0 _).comp (k0 _)) (by rintro (c | c); simp [← hf, k2]; simp [k2, k3, mul_assoc])
  let _ : MulDistribMulAction H V.Q :=
    { smul x := k x.1
      one_smul := continuous_hom_ext_free_generators₂ hV fz (a := k (1, 1)) (b := .id _) (k0 _) continuous_id (by rintro (c | c); simp [← hf, k2]; simp [k3])
      mul_smul x y := km x.1 y.1
      smul_mul x := map_mul (k x.1)
      smul_one x := map_one (k x.1) }
  let K := MulDistribMulAction.toMulAut H V.Q
  have cK : Continuous fun x : H × V.Q => K x.1 x.2 := k1.comp (continuous_subtype_val.prodMap continuous_id)
  let μ : H →* B.E := .mk' (·.1.1) fun _ _ => rfl
  have cm : Continuous μ := continuous_fst.comp continuous_subtype_val
  let ζ : Fin (N.n + 1) → V.Q := Fin.cons 1 (z ∘ .inr)
  have kf : ∀ (x : H) y, K x (f y) = f (B.κ (μ x) y) := fun x => k2 x.1
  have kz : ∀ (x : H) c, K x (ζ c) = f (x.1.2 c) * ζ c := fun x => Fin.cases (by rw [x.2.1]; simp [ζ]) (k3 x.1)
  let J := B.j.range.comap μ
  have : CompactSpace J := isCompact_iff_compactSpace.1 ((isCompact_range B.con.1).isClosed.preimage cm).isCompact
  have := B.inn.1
  have := B.geo.1
  let X : Fr p :=
    { Q := V.Q, E := H, J := J, I := B.I ⊕ Fin N.n, z := z, j := J.subtype, κ := K, G := B.G.comap μ, χ := B.χ.comp μ, odd := B.odd, pro := hV, fr := fz
      con := ⟨continuous_subtype_val, B.con.2.1.comp cm, cK⟩
      inn := by rw [Subgroup.range_subtype]; exact ⟨inferInstance, Subgroup.comap_mono B.inn.2⟩
      geo := ⟨inferInstance, B.geo.2.1.preimage cm, fun _ h => B.geo.2.2.1 h, by
        have := B.geo.2.2.2
        refine .of_injective _ (Subgroup.inclusion_injective (H := B.χ.range) ?_)
        rintro _ ⟨e, rfl⟩
        obtain ⟨y, x, rfl⟩ := exists_eq_incl_mul_smallFramedPair N e
        exact ⟨x, by rw [map_mul, character_incl_eq_one, one_mul]; rfl⟩⟩
      sm := fun x => mem_trivialModPSubgroup_of_prime_dvd hV fz cK fun l o => by
        rintro (c | c)
        · rw [← hf, kf, ← map_div]; exact B.sm _ (l.comp f) (o.comp cf) _
        · rw [show K x (z (.inr c)) = _ from k3 x.1 c, mul_div_cancel_right]; exact (x.2.2 _).2 (l.comp f) (o.comp cf) }
  refine ⟨X,
    { B := B, N := N, e := .refl _, ζ := ζ, f := f, φ := μ
      u := fun c => (MulAut.conj (ζ c)⁻¹).toMonoidHom.comp (f.comp (N.v c))
      q := F fun i => if ∃ j, i = .inl (N.e (.inl j)) then z i else 1
      con := ⟨fun c => (continuous_const.mul (cf.comp (N.con c))).mul continuous_const, cf, cm, a.comp (Continuous.prodMk_right _)⟩
      gen := ⟨funext hf, rfl, fun c s => show ζ c * ((ζ c)⁻¹ * f (N.v c s) * (ζ c)⁻¹⁻¹) = f (N.v c s) * ζ c by group, fun i => by convert b _ i; rfl⟩
      lop := fun x c => ⟨fun s => ?_, x.1.2 c, eq_mul_inv_of_mul_eq (kz x c).symm⟩
      cen := fun y x h => commute_smallFramedPairs N y.1 x y.2 h
      auxiliaryFullCondition := ⟨fun x y => (kf x y).symm, rfl, rfl, Subgroup.range_subtype _, eq_top_iff.2 fun e _ => ?_, eq_bot_iff.2 fun x h => ?_⟩
      sur := fun e τ h s => ⟨⟨(e, τ), h, fun c => ⟨isTwistedConjugator_of_one ck (N.con c) (s c).1, (s c).2⟩⟩, rfl, kz _⟩ }, rfl⟩
  · change K x ((ζ c)⁻¹ * f (N.v c _) * (ζ c)⁻¹⁻¹) = (ζ c)⁻¹ * f (N.v c (.ofAdd (B.χ x.1.1 * s))) * (ζ c)⁻¹⁻¹
    simp only [map_mul, map_inv, kf, kz, show B.κ (μ x) _ = _ from (x.2.2 c).1 s]; group
  · obtain ⟨y, x, rfl⟩ := exists_eq_incl_mul_smallFramedPair N e
    exact mul_mem (Subgroup.mem_sup_right ⟨_, rfl⟩) (Subgroup.mem_sup_left ⟨x, rfl⟩)
  · refine Subtype.ext (Prod.ext h.2 (funext fun c => fi ?_))
    have o := kz x c
    rw [show K x = 1 from h.1, MulAut.one_apply, right_eq_mul] at o
    exact o.trans (map_one f).symm
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
