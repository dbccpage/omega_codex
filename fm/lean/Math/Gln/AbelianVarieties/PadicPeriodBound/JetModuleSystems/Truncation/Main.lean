import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.GradedWords

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gr PeriodBoundConeSystems.GB PeriodBoundConeSystems.Ga
namespace Ct
open Sight Scale
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} (V : LV W W₀ S) (V₀ : LV W W₀ (lo S))
  {ι ι' κ μ ν : ExponentialSizeIndexSets b} {d : ∀ j, ι.ι j → ℕ} {t t₀ : S.Mat κ ι}
def acV (h : Sight.Tame t) : LengthPreservingMonotoneMap (V₀.Λ ι).W (V₀.Λ κ).W := (exists_ac V₀.Λ h).choose
theorem ac_cls (h : Sight.Tame t) (o : Off t t₀) {X} (x : Adm (k := amb V₀.fit ι) X) :
    (acV V₀ h).f ((V₀.Λ ι).cls X) = (V₀.Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (t₀ j)) := (exists_ac V₀.Λ h).choose_spec.2 _ o _ x
def act (t : S.Mat κ ι) (y : V₀.Y ι) : V₀.Y κ := if h : Sight.Tame t then (acV V₀ h).fil y else 0
def gr (d : ∀ j, ι.ι j → ℕ) (y : V.Y ι) : V₀.Y ι := if f : Few S d then (grV V V₀ f).fil y else 0
theorem act_eq (h : Sight.Tame t) : act V₀ t = (acV V₀ h).fil := funext fun _ => dif_pos h
theorem gr_eq (f : Few S d) : gr V V₀ d = (grV V V₀ f).fil := funext fun _ => dif_pos f
theorem cmp (h : Sight.Tame t) : Cmp ι κ := (Ga.tame_iff.1 h).1
def ch {f : ∀ j, κ.ι j → ℕ} {u : S.Mat κ κ} (d : ∀ j, ι.ι j → ℕ) (ht : Sight.Tame t) (hu : Sight.Tame u) (hf : Few S f) (s : ℕ → ℕ → GG Name) :
    LengthPreservingMonotoneMap (W.L.N ι) (V₀.Λ κ).W := (acV V₀ hu).comp ((grV V V₀ hf).comp ((V.ac t ht).comp ((V.rd ι).comp
      (um (W.L.U ι) (W.L.U ι) fun j => W.L.grV ι j (d j) fun a => s j (d j a)))))
theorem gradedObject_class_eq_twist {e f : ∀ j, κ.ι j → ℕ} {u : S.Mat κ κ} (ht : Blk e d t) (hu : Blk e e u) (hf : Few S f) (z) :
    ∃ (P : Seq A (amb V₀.fit κ)) (D : ∀ j, (P j).ι → ℕ), Adm P ∧ (∀ᶠ j in (b.U : Filter ℕ), IsGradedObject (fun k => e j k.1) (P j) (D j)) ∧
      ∀ s, (ch V V₀ d ht.1 hu.1 hf s).f z = (V₀.Λ κ).cls fun j => twO (s j) (P j) (D j) := by
  obtain ⟨z, rfl, w⟩ := rep_w W z
  obtain ⟨K, k⟩ := id hf
  refine ⟨fun j => (cu K f (fun j => (redL (S.σ j) (W.L.e (z j))).map (realMatrixOfComplexFamily (t j))) j).map (realMatrixOfComplexFamily (u j)), fun j p => d j p.1.1,
    adm_map (S := lo S) (.refl κ) (adm_cut V₀ k (adm_map (cmp ht.1) (V.reduction_class₂ ι z (.of_forall w)).1 t)) u, ?_, fun s => ?_⟩
  · filter_upwards [ht.2.2, hu.2.2] with j a c
    exact (((isGradedObject_reduction _ _ (d j)).map (IsDegreeCompatibleMatrix.real a)).cut _ _).map (IsDegreeCompatibleMatrix.real c)
  obtain ⟨a, q⟩ := graded_class_eq (d := d) V s w
  obtain ⟨a', q'⟩ := V.ac_cls t t ht.1 ht.2.1 off_refl _ a
  change (acV V₀ hu.1).f ((grV V V₀ hf).f ((V.ac t ht.1).f ((V.rd ι).f (LengthPreservingMonotoneMap.f _ _)))) = _
  rw [q, q', gr_cls V₀ hf k a', ac_cls V₀ hu.1 off_refl (adm_cut V₀ k a')]
  exact congrArg _ (funext fun j => congrArg (Obj.map _)
    (tw_cut (X := (redL (S.σ j) (W.L.e (z j))).map (realMatrixOfComplexFamily (t j))) (D := fun p => d j p.1) (s := s j) _ _))
theorem val_tw {s : Scale} {k : s.Amb} (Λ : Lim dg k) {P P' : Seq A k} {D : ∀ j, (P j).ι → ℕ} {D' : ∀ j, (P' j).ι → ℕ}
    {e : ∀ j, k.k j → ℕ} (p : Adm P) (p' : Adm P')
    (g : ∀ᶠ j in (s.U : Filter ℕ), IsGradedObject (e j) (P j) (D j)) (g' : ∀ᶠ j in (s.U : Filter ℕ), IsGradedObject (e j) (P' j) (D' j)) (σ : ℕ → ℕ → GG Name) :
    val (Λ.cls (fun j => twO (σ j) (P j) (D j)) ⊔ Λ.cls fun j => twO (σ j) (P' j) (D' j)) =
      val (Λ.cls (fun j => twO 1 (P j) (D j)) ⊔ Λ.cls fun j => twO 1 (P' j) (D' j)) := by
  have M := morLaws formLaws A
  obtain ⟨C, H⟩ := len_tw dg
  have a : ∀ {P : Seq A k} (D : ∀ j, (P j).ι → ℕ) (σ : ℕ → ℕ → GG Name), Adm P → Adm (k := k) fun j => twO (σ j) (P j) (D j) := fun _ _ p =>
    p.on (p.1.mono fun _ o => gr_word _ _ o.word)
  rw [← Λ.cls_add _ _ (a D σ p) (a D' σ p'), ← Λ.cls_add _ _ (a D (fun _ => 1) p) (a D' (fun _ => 1) p')]
  simp only [tw_add]
  refine (Λ.val_cls _ (a _ σ (p.add M p'))).unique ((Λ.val_cls _ (a _ (fun _ => 1) (p.add M p'))).of_near ((p.add M p').sm.mu C) ?_)
  filter_upwards [(p.add M p').1, g, g'] with j o g g'
  exact H _ _ o (g.add g')
theorem gr_prj' {ι : Type} [Fintype ι] (d : ι → ℕ) (S : A.M.Sub ι) (i) :
    (grS (W := A.toLeveledPartitionPartyModel) d 1 S).map (prj (d · = i)) ≤ grS (W := A.toLeveledPartitionPartyModel) d 1 S := by
  refine le_trans (le_of_eq (congrArg (Sub.map · _) ?_)) (gr_prj d S (fun _ _ => id) i)
  ext u v; rw [prj_apply, diagonal_apply]; congr
theorem _root_.JetModuleSystems.cutProperty_holds : TruncationStatement := by
  intro A dg b F W m h W₀ S V c h₀ a hc
  obtain ⟨V₀, a₀⟩ := cones_at_places W W₀ h h₀ (lo S)
  have M := morLaws formLaws A
  have LL := fun s => ((head.2.2.2 A dg).2.2 s).2
  refine ⟨{ Y := V₀.Y, gr := gr V V₀, act := act V₀, ren := V₀.renameLocal, act_iso := fun t h => act_eq V₀ h ▸ LengthPreservingMonotoneMap.iso (exists_ac V₀.Λ h).choose_spec.1
            act_mul := fun {ι κ μ} u t h' h y => ?_, act_off := fun t t' h o => ?_, act_one := fun {ι} y => ?_, rename_iso := a₀.rename_iso
            ren_mul := fun {ι} g g' y => ⟨?_, ?_⟩, rename_action_comm := fun {ι κ} g t y h => ?_, zero := fun ι f => ?_
            lip := fun d f => gr_eq V V₀ f ▸ ⟨LengthPreservingMonotoneMap.lip _, fun x => (Fil.inner_le_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) x x).2, LengthPreservingMonotoneMap.smul _⟩
            grading_rename_compat := fun {ι} d g y f => ?_, gr_act := fun {ι κ} d d' t t₀ y f f' h bd h' k => ?_, gr_red := fun {ι} d x f e => ?_
            grading_copies_compat := fun {ι ν} d ρ y y' f => ?_, tw := fun {ι ι' κ} d d' e f f' t t' u u' s x x' k k' l l' n n' => ?_ }⟩
  · rw [act_eq V₀ h, act_eq V₀ h', act_eq V₀ (tame_mul h' h)]
    refine fil_ext _ ((acV V₀ h').comp (acV V₀ h)) (cls_ind _ fun X x => le_of_eq ?_) y
    obtain ⟨v, x₁, x₂⟩ := V.ac_ex t h
    obtain ⟨v', y₁, y₂⟩ := V.ac_ex u h'
    rw [ac_cls V₀ _ (off_mul h y₁ y₂ x₂) x, ← cls_mul V₀.Λ (cmp h) ((cmp h).trans (cmp h')) v' x₁ x,
      ← ac_cls V₀ h' y₂ (adm_map (cmp h) x _), ← ac_cls V₀ h x₂ x]
    rfl
  · rw [act_eq V₀ h, act_eq V₀ (tame_off h o)]
    exact funext (fil_ext _ _ (cls_ind _ fun X x => ((ac_cls V₀ _ off_refl x).trans (ac_cls V₀ h o x).symm).le))
  · rw [act_eq V₀ Sight.Tame.one]
    exact fil_ext _ (identityValuationMap _) (cls_ind _ fun X x => ((ac_cls V₀ _ off_refl x).trans (cls_one LL V₀.Λ x)).le) y
  · refine fil_ext _ ((V₀.rv ι g).comp (V₀.rv ι g')) (cls_ind _ fun X x => le_of_eq ?_) y
    change _ = (V₀.rv ι g).f ((V₀.rv ι g').f _)
    rw [V₀.renameMap_class _ _ _ x, V₀.renameMap_class _ _ _ x, V₀.renameMap_class _ _ _ (x.admissible_relabel g')]
    exact congrArg _ (funext fun j => congrArg (X j).on (A.act.mul _ _ _ _))
  · exact fil_ext _ (identityValuationMap _) (cls_ind _ fun X x => ((V₀.renameMap_class _ _ _ x).trans
      (congrArg _ (funext fun j => congrArg (X j).on (A.act.one _ _)))).le) y
  · rw [act_eq V₀ h]
    refine fil_ext ((V₀.rv κ g).comp (acV V₀ h)) ((acV V₀ h).comp (V₀.rv ι g)) (cls_ind _ fun X x => le_of_eq ?_) y
    change (V₀.rv κ g).f ((acV V₀ h).f _) = (acV V₀ h).f ((V₀.rv ι g).f _)
    rw [V₀.renameMap_class _ _ _ x, ac_cls V₀ h off_refl x, ac_cls V₀ h off_refl (x.admissible_relabel g), V₀.renameMap_class _ _ _ (adm_map (cmp h) x _)]
    rfl
  · rw [gr_eq V V₀ f]
    refine LengthPreservingMonotoneMap.iso (Ga.inf_of_sup (cls_ind _ fun X x => cls_ind _ fun Y y => ?_))
    rw [← (V.Λ ι).cls_add _ _ x y, gr_zero V₀ f x, gr_zero V₀ f y, gr_zero V₀ f (x.add M y)]
    exact (V₀.Λ ι).cls_add _ _ (adm_lo (S := S) x) (adm_lo (S := S) y)
  · rw [gr_eq V V₀ f]
    obtain ⟨K, k⟩ := id f
    refine fil_ext ((grV V V₀ f).comp (V.rv ι g)) ((V₀.rv ι g).comp (grV V V₀ f)) (cls_ind _ fun X x => le_of_eq ?_) y
    change (grV V V₀ f).f ((V.rv ι g).f _) = (V₀.rv ι g).f ((grV V V₀ f).f _)
    rw [V.renameMap_class _ _ _ x, gr_cls V₀ f k x, gr_cls V₀ f k (x.admissible_relabel g), V₀.renameMap_class _ _ _ (adm_cut V₀ k x)]
    exact congrArg _ (funext fun j => truncatedObject_rename _)
  · rw [gr_eq V V₀ f, gr_eq V V₀ f', act_eq V₀ h', Ga.act_eq h]
    obtain ⟨p, p'⟩ := OkK.max f.choose_spec f'.choose_spec
    obtain ⟨C, C0, bd'⟩ := bd_real bd
    refine (fil_ext ((acV V₀ h').comp (grV V V₀ f)) ((grV V V₀ f').comp (V.ac t h)) (cls_ind _ fun X x => ?_) y).symm
    obtain ⟨x', q⟩ := V.ac_cls t t h bd off_refl _ x
    change (acV V₀ h').f ((grV V V₀ f).f _) ≤ (grV V V₀ f').f ((V.ac t h).f _)
    rw [q, gr_cls V₀ f p x, gr_cls V₀ f' p' x', ac_cls V₀ h' off_refl (adm_cut V₀ p x)]
    refine big_le _ ((lt_et C0 κ).add zero_le_one) (adm_map (cmp h) (adm_cut V₀ p x) _) (adm_cut V₀ p' x') ?_
    filter_upwards [x.1, k, bd'] with j o k n
    exact cut_map o (mul_nonneg C0 (et_pos j).le) (tri_real k) n
  · have f₀ : Few S (ι := ι) 0 := f.imp fun K k => k.mono fun j k => ⟨fun a => Nat.zero_lt_of_lt (k.1 a), k.2⟩
    rw [gr_eq V V₀ f, gr_eq V V₀ f₀, ← e]
    let g := (V.rd ι).comp (um (W.L.U ι) (W.L.U ι) fun j => W.L.grV ι j (d j) fun _ => 1)
    refine fil_ext ((grV V V₀ f).comp g) ((grV V V₀ f₀).comp g) (fun z => le_of_eq ?_) x
    obtain ⟨z, rfl, w⟩ := rep_w W z
    obtain ⟨o, q⟩ := graded_class_eq (d := d) V (fun _ _ => 1) w
    refine (congrArg (grV V V₀ f).f q).trans (Eq.trans ?_ ((congrArg _ q).trans (gr_zero V₀ f₀ o)).symm)
    refine gr_self V₀ f o (fun j p => d j p.1) fun j => ⟨isGradedObject_reduction _ (W.L.e (z j)) (d j), fun i => ?_⟩
    exact gr_prj' (fun p : ι.ι j × B (F.L j) => d j p.1) (W.L.e (z j)) i
  · obtain ⟨K, k⟩ := id f
    have k' : OkK S (ι := ι.mul ν) (fun j a => d j a.1) K := k.mono fun j k => ⟨fun a => k.1 a.1, k.2⟩
    have f' : Few S (ι := ι.mul ν) fun j a => d j a.1 := ⟨K, k'⟩
    have e : ∀ y, (cpY V₀ ρ ι).fil ((grV V V₀ f).fil y) = (grV V V₀ f').fil ((cpY V ρ ι).fil y) :=
      fil_ext ((cpY V₀ ρ ι).comp (grV V V₀ f)) ((grV V V₀ f').comp (cpY V ρ ι)) (cls_ind _ fun X x => by
        change (cpY V₀ ρ ι).f ((grV V V₀ f).f _) ≤ (grV V V₀ f').f ((exists_copy_valuation_map V ρ ι).choose.f _)
        rw [gr_cls V₀ f k x, (exists_copy_valuation_map V ρ ι).choose_spec _ x]
        exact (copy_class_le_of_morphism V₀ ρ (adm_cut V₀ k x) (adm_cut V₀ k' (admissible_copy V ρ x)) fun j => mor_copies_truncatedObject).trans (gr_cls (V := V) V₀ f' k' (admissible_copy V ρ x)).ge)
    rw [hc, gr_eq V V₀ f, gr_eq V V₀ f', ← e, ← e, (LengthPreservingMonotoneMap.iso (copy_inf₂ V₀ ρ)).1.dist_eq]
  · rw [act_eq V₀ l.1, act_eq V₀ l'.1, gr_eq V V₀ n, gr_eq V V₀ n', Ga.act_eq k.1, Ga.act_eq k'.1]
    have q : ∀ z z', val ((ch V V₀ d k.1 l.1 n s).f z ⊔ (ch V V₀ d' k'.1 l'.1 n' s).f z') =
        val ((ch V V₀ d k.1 l.1 n 1).f z ⊔ (ch V V₀ d' k'.1 l'.1 n' 1).f z') := fun z z' => by
      obtain ⟨P, D, p, g, q⟩ := gradedObject_class_eq_twist V V₀ k l n z
      obtain ⟨P', D', p', g', q'⟩ := gradedObject_class_eq_twist V V₀ k' l' n' z'
      rw [q, q, q', q']
      exact val_tw _ p p' g g' s
    have j : ∀ s s', (∀ z z', val ((ch V V₀ d k.1 l.1 n s).f z ⊔ (ch V V₀ d' k'.1 l'.1 n' s).f z') =
        val ((ch V V₀ d k.1 l.1 n s').f z ⊔ (ch V V₀ d' k'.1 l'.1 n' s').f z')) →
        dist ((ch V V₀ d k.1 l.1 n s).fil x) ((ch V V₀ d' k'.1 l'.1 n' s).fil x') ≤
          dist ((ch V V₀ d k.1 l.1 n s').fil x) ((ch V V₀ d' k'.1 l'.1 n' s').fil x') := fun s s' q =>
      PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ rfl (fun _ => (LengthPreservingMonotoneMap.hv _ _).trans (LengthPreservingMonotoneMap.hv _ _).symm) (fun _ => (LengthPreservingMonotoneMap.hv _ _).trans (LengthPreservingMonotoneMap.hv _ _).symm) fun _ _ => (q _ _).le
    exact le_antisymm (j s 1 q) (j 1 s fun _ _ => (q _ _).symm)
end Ct

end JetModuleSystems
