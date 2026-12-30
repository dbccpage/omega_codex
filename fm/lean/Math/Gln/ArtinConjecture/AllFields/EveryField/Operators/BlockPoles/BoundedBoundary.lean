import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.GeneratorsRelations
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.BoundedChains
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.HaarMeasure
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.Op.BlockPoles
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx Sh
open Topology Filter
open scoped Pointwise
open ArtinSoluble.Z.K (prism map_prism cob_prism prism_mem map_cob)
variable {p N : ℕ} [Fact p.Prime] {K R M : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup M] [Module R M] (X : Side p K)
  {V V' : Rep.{0} R (GA K N)} (h : IsAt (wild p K) V) (h' : IsAt (wild p K) V') {C C' : Set (GA K N)} {W W' : Submodule R V} {t : TameModuleData p N K R}

include h in
theorem fixes (fg : W.FG) : ∀ᶠ g in 𝓝 1, ∀ v ∈ W, V.ρ g v = v := by
  obtain ⟨s, rfl⟩ := fg
  exact (s.eventually_all.2 fun v _ => h.1 v).mono fun g e _ m => LinearMap.eqOn_span (g := .id) e m

include h in
theorem orbit (c : IsCompact C) (fg : W.FG) : ∃ W' : Submodule R V, W'.FG ∧ ∀ g, part (wild p K) g ∈ C → ∀ v ∈ W, V.ρ g v ∈ W' := by
  obtain ⟨s, -, cov⟩ := c.elim_nhds_subcover _ fun x _ => (continuous_const_mul x⁻¹).tendsto' x 1 (inv_mul_cancel x) (fixes h fg)
  refine ⟨⨆ x : s, W.map (V.ρ x), Submodule.fg_iSup _ fun _ => fg.map _, fun g m v hv => ?_⟩
  obtain ⟨x, m, e⟩ := Set.mem_iUnion₂.1 (cov m)
  exact Submodule.mem_iSup_of_mem ⟨x, m⟩ ⟨v, hv, by simpa [h.2] using congr(V.ρ x $(e v hv)).symm⟩

variable (t C W) in
def bdd : Submodule R (t.sys X V).Ch :=
  .span R {x | ∃ g s q v w, (∀ j ∈ s, part (wild p K) (g⁻¹ * X.emb j.g) ∈ C) ∧ V.ρ g⁻¹ v ∈ W ∧ t.gn X h s q v w = x}

variable {X h} in
theorem generator_mem_bdd (g) {s q v w} (a : ∀ j ∈ s, part (wild p K) (g⁻¹ * X.emb (Vx.g j)) ∈ C) (b : V.ρ g⁻¹ v ∈ W) : t.gn X h s q v w ∈ bdd X h C W t :=
  Submodule.subset_span ⟨g, s, q, v, w, a, b, rfl⟩

theorem bdd_mono (a : C ⊆ C') (b : W ≤ W') : bdd X h C W t ≤ bdd X h C' W' t :=
  Submodule.span_le.2 fun _ ⟨g, _, _, _, _, x, y, e⟩ => e ▸ generator_mem_bdd g (fun j m => a (x j m)) (b y)

variable {I : Type 1} (τ : I → TameModuleData p N K R)

def born : Born R fun i => ((τ i).sys X V).Ch where
  P x := ∃ C W, IsCompact C ∧ W.FG ∧ ∀ i a, x i a ∈ bdd X h C W (τ i)
  zero := ⟨∅, ⊥, isCompact_empty, Submodule.fg_bot, fun _ _ => zero_mem _⟩
  add := fun ⟨_, _, c, f, m⟩ ⟨_, _, c', f', m'⟩ => ⟨_, _, c.union c', f.sup f', fun i a =>
    add_mem (bdd_mono X h Set.subset_union_left le_sup_left (m i a)) (bdd_mono X h Set.subset_union_right le_sup_right (m' i a))⟩
  span := fun ⟨_, _, c, f, m⟩ s => ⟨_, _, c, f, fun i a => Submodule.span_le.2 (Set.range_subset_iff.2 (m i)) (s i a)⟩

theorem maps (L : ∀ i, ((τ i).sys X V).Ch →ₗ[R] ((τ i).sys X V').Ch) (H : ∀ C (W : Submodule R V), IsCompact C → W.FG → ∃ C' W', IsCompact C' ∧ W'.FG ∧
    ∀ i g s q v w, (∀ j ∈ s, part (wild p K) (g⁻¹ * X.emb j.g) ∈ C) → V.ρ g⁻¹ v ∈ W → L i ((τ i).gn X h s q v w) ∈ bdd X h' C' W' (τ i)) :
    (born X h τ).Maps (born X h' τ) fun i => L i := by
  rintro A x ⟨C, W, c, f, m⟩
  obtain ⟨C', W', c', f', H⟩ := H C W c f
  refine ⟨C', W', c', f', fun i a => Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (m i a))⟩
  rintro _ ⟨g, s, q, v, w, a, b, rfl⟩
  exact H i g s q v w a b

theorem maps_d : (born X h τ).Maps (born X h τ) fun _ => d := maps X h h τ (fun _ => Sys.D _) fun C W c f => ⟨C, W, c, f, fun i g s q v w a b => by
  rw [Sys.D_apply, TameModuleData.d_generator]; exact ArtinSoluble.Z.K.cob_mem fun r l _ => generator_mem_bdd g (fun j m => a j (l m)) b⟩

theorem maps_mp (f : V ⟶ V') : (born X h τ).Maps (born X h' τ) fun i => (τ i).mp X (f ▷ _) :=
  maps X h h' τ _ fun C W c fg => ⟨C, _, c, fg.map f.hom.toLinearMap, fun i g s q v w a b => by
    rw [TameModuleData.map_generator X _ h h' (v' := f.hom v) (w' := w) _ _ _ rfl]; exact generator_mem_bdd g a ⟨_, b, Rep.hom_comm_apply f _ _⟩⟩

theorem exists_ext (f : V →ₗ[R] V') : ∃ L : ∀ i, ((τ i).sys X V).Ch →ₗ[R] ((τ i).sys X V').Ch, ((born X h τ).Maps (born X h' τ) fun i => L i) ∧
    ∀ i s q v w, L i ((τ i).gn X h s q v w) = (τ i).gn X h' s q (V'.ρ (X.emb s.headI.g) (f (V.ρ (X.emb s.headI.g)⁻¹ v))) w := by
  have G (i) := (τ i).isGen X h'
  choose L e using fun i => (τ i).exists_lift X h (η := fun s q => (τ i).gn X h' s q ∘ₗ V'.ρ (X.emb s.headI.g) ∘ₗ f ∘ₗ V.ρ (X.emb s.headI.g)⁻¹)
    ⟨fun _ _ => (G i).nil _ _, fun s n _ _ => (G i).dead s n _ _, fun γ s q v w => .trans (by
      cases s with
      | nil => simp [(G i).nil]
      | cons j s => simp [show (γ • j).g = γ * j.g from rfl]) ((G i).inv γ s q _ w)⟩
  refine ⟨L, maps X h h' τ L fun C W c fg => ?_, e⟩
  obtain ⟨W₁, f₁, m₁⟩ := orbit h c.inv fg
  obtain ⟨W₂, f₂, m₂⟩ := orbit h' c (f₁.map f)
  refine ⟨C, W₂, c, f₂, fun i g s q v w a b => ?_⟩
  rw [e]
  obtain _ | ⟨j, s⟩ := s
  · simp [(G i).nil]
  have m := a j (.head _)
  exact generator_mem_bdd g a (by simpa using m₂ _ m _ ⟨_, m₁ (g⁻¹ * X.emb j.g)⁻¹ (by rwa [map_inv, Set.inv_mem_inv]) _ b, rfl⟩)

def Fill : Prop := ∀ ⦃A : I → Type⦄ (x : ∀ i, A i → ((τ i).sys X V).Ch), ((born X h τ).P fun i a => d (x i a)) →
  ∃ y : ∀ i, A i → ((τ i).sys X V).Ch, (born X h τ).P fun i a => x i a - d (y i a)

theorem exists_emb {J : Subgroup (GA K N)} (co : IsCompactOpenSubgroupAt (wild p K) J) (a) : ∃ γ, part (wild p K) (a⁻¹ * X.emb γ) ∈ J := by
  obtain ⟨γ, m⟩ := ArtinAllFields.Bd.LatticeCount₂.exists_rat ((Ideal.finite_factors (I := .span {(p : NumberField.RingOfIntegers K)}) (by simp [NeZero.ne p])).subset
    fun _ => Ideal.dvd_span_singleton.2 : (wild p K).Finite) (X.nat a) ((co.isOpen.preimage (f := fun x => a⁻¹ * X.nat x) (by fun_prop)).mem_nhds
    (by simp [X.nat_part, X.nat_nat, part_part]))
  exact ⟨γ, by simpa [X.nat_part, part_part, Side.emb] using m⟩

theorem IsInd.fill {J P} (ind : IsInd p V J P) : Fill X h τ := by
  have fin (v) : (Function.support (P · v)).Finite := by_contra fun n => by
    obtain rfl := (finsum_of_infinite_support n).symm.trans (ind.sum v)
    simp at n
  have big (v) : ∀ᶠ s : Finset _ in atTop, ∀ x ∉ s, P x v = 0 := (eventually_ge_atTop (fin v).toFinset).mono fun s l x => not_imp_comm.1 fun n => l (by simpa)
  obtain ⟨r, fl, eqv, mem⟩ : ∃ r : GA K N ⧸ J.comap (part (wild p K)) → SubspaceFlagVertex K N → SubspaceFlagVertex K N, (∀ x j, (r x j).fl = j.fl) ∧
      (∀ (γ : GeneralLinearOver K N) x j, r (X.emb γ • x) (γ • j) = γ • r x j) ∧ ∀ (g : GA K N) j, part (wild p K) (g⁻¹ * X.emb (r g j).g) ∈ J := by
    have : ∀ x : GA K N ⧸ J.comap (part (wild p K)), ∃ γ : GeneralLinearOver K N, x = X.emb γ :=
      QuotientGroup.forall_mk.2 fun a => (exists_emb X ind.co a).imp fun _ m => QuotientGroup.eq.2 m
    choose c hc using this
    refine ⟨fun x j => ⟨j.g * c ((X.emb j.g)⁻¹ • x), j.fl, j.chain⟩, fun _ _ => rfl, fun γ x j => Vx.ext ?_ rfl, fun g j => ?_⟩
    · simp [show ∀ j : SubspaceFlagVertex K N, (γ • j).g = γ * j.g from fun _ => rfl, mul_smul, mul_assoc]
    · rw [X.emb.map_mul]; exact Subgroup.mem_comap.1 (QuotientGroup.eq.1 (inv_smul_eq_iff.1 (hc ((X.emb j.g)⁻¹ • (g : _ ⧸ _)))))
  let π (i x s q) := prism (r x) id ((τ i).gn X h · q) s
  have eπ (i x s q v w) : π i x s q v w = prism (r x) id ((τ i).gn X h · q v w) s := map_prism (LinearMap.applyₗ (R := R) w ∘ₗ LinearMap.applyₗ v) _ _ _ s
  clear_value π
  have sm {v} {T : Finset _} (z : ∀ x ∉ T, P x v = 0) (i s q w) : ∑ᶠ x, π i x s q (P x v) w = ∑ x ∈ T, π i x s q (P x v) w :=
    finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun x n => by simp [z x n])
  have ex (i s q) : ∃ η : V →ₗ[R] (τ i).V →ₗ[R] ((τ i).sys X V).Ch, ∀ v w, η v w = ∑ᶠ x, π i x s q (P x v) w := by
    have f (v w) : (Function.support fun x => π i x s q (P x v) w).Finite := (fin v).subset fun x => mt fun (z : P x v = 0) => by simp [z]
    refine ⟨.mk₂ R (fun v w => ∑ᶠ x, π i x s q (P x v) w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;> intros <;>
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, finsum_add_distrib (f _ _) (f _ _), smul_finsum' _ (f _ _)]
  choose η eη using ex
  choose H eH using fun i => (τ i).exists_lift X h (η := η i) ⟨by simp [eη, eπ, prism], fun s n q v w => by
    refine (eη ..).trans (finsum_eq_zero_of_forall_eq_zero fun x => (eπ ..).trans (AddSubgroup.mem_bot.1 (prism_mem fun l u _ =>
      AddSubgroup.mem_bot.2 (((τ i).isGen X h).dead l (fun a => n fun F sh => a F fun j m => ?_) _ _ _))))
    have := u j m
    unfold Shares at sh
    clear * - this sh fl; grind, fun γ s q v w => by
    have nat (x) (c : _ → ((τ i).sys X V).Ch) : prism (r (X.emb γ • x)) id c (s.map (γ • ·)) = prism (r x) id (fun l => c (l.map (γ • ·))) s := by
      induction s generalizing c with
      | nil => rfl
      | cons j s ih => simp [prism, eqv, ih]
    rw [eη, eη, ← finsum_comp_equiv (MulAction.toPerm (X.emb γ))]
    simp only [MulAction.toPerm_apply, eπ, nat, ind.eqv, ((τ i).isGen X h).inv]⟩
  have bH := maps X h h τ H fun C W c fg => by
    obtain ⟨T, z⟩ : ∃ T : Finset _, ∀ x ∉ T, W ≤ LinearMap.ker (P x) := by
      obtain ⟨s, rfl⟩ := fg
      exact (s.eventually_all.2 fun v _ => big v).exists.imp fun T z x n => Submodule.span_le.2 fun v m => z v m x n
    refine ⟨_, _, c.union (isCompact_iUnion fun x : T => ind.co.compact.image (continuous_const_mul (part (wild p K) x.1.out))),
      Submodule.fg_iSup _ fun x : T => fg.map (P x), fun i g s q v w a b => ?_⟩
    rw [eH, eη]
    refine finsum_induction (· ∈ bdd X h _ _ _) (zero_mem _) (fun _ _ => add_mem) ((MulAction.surjective g).forall.2 fun x => ?_)
    rw [show P (g • x) v = V.ρ g (P x (V.ρ g⁻¹ v)) by simp [← ind.eqv]]
    by_cases m : x ∈ T; swap
    · simp [LinearMap.mem_ker.1 (z x m b)]
    rw [eπ]
    refine prism_mem fun l u _ => generator_mem_bdd g (fun j mj => ?_) (Submodule.mem_iSup_of_mem ⟨x, m⟩ ⟨_, b, by simp⟩)
    obtain mj | ⟨j, rfl⟩ : j ∈ s ∨ ∃ j', r (g • x) j' = j := by have := u j mj; clear * - this; grind
    · exact .inl (a j mj)
    · refine .inr (Set.mem_iUnion.2 ⟨⟨x, m⟩, _, mem (g * x.out) j, ?_⟩)
      rw [show (↑(g * x.out) : _ ⧸ _) = g • x from MulAction.Quotient.coe_smul_out _ g x]; simp [mul_assoc]
  have key (i x) : x - d (H i x) - H i (d x) ∈ bdd X h J (LinearMap.range (P (1 : GA K N))) (τ i) := by
    refine (τ i).generator_induction₂ X h (fun s q v w => ?_) (fun x y a b => by simpa only [map_add, add_sub_add_comm] using add_mem a b) x
    obtain ⟨T, z⟩ := (big v).exists
    have : (τ i).gn X h s q v w = ∑ x ∈ T, (τ i).gn X h s q (P x v) w := by
      rw [← LinearMap.map_sum₂, ← finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 z), ind.sum]
    rw [TameModuleData.d_generator, map_cob, eH, this]
    simp only [eH, eη, sm z, map_sum, ArtinSoluble.Z.K.cob_sum, ← Finset.sum_sub_distrib]
    refine sum_mem (QuotientGroup.forall_mk.2 fun g _ => ?_)
    simp only [eπ, map_prism, TameModuleData.d_generator, cob_prism, List.map_id]
    convert generator_mem_bdd (h := h) (C := J) (W := LinearMap.range (P (1 : GA K N))) (q := q) (v := P g v) (w := w) g
      ((List.forall_mem_map (l := s)).2 fun j _ => mem g j) ⟨V.ρ g⁻¹ v, by simp [← ind.eqv]⟩ using 1
    abel
  exact fun A x b => ⟨fun i a => H i (x i a), ((bH b).add ⟨_, _, ind.co.compact, ind.fg, fun i a => key i (x i a)⟩).of fun _ _ => add_sub_cancel ..⟩

theorem d_mp (φ : V ⊗ t.V ⟶ V' ⊗ t.V) (x) : d (t.mp X φ x) = t.mp X φ (d x) := (isHom_sysOf X _ _ φ le_rfl).comm x

theorem mp_wild (f : V ⟶ V') (s q v w) : t.mp X (f ▷ _) (t.gn X h s q v w) = t.gn X h' s q (f.hom v) w := t.map_generator X h h' _ _ _ rfl

theorem Split.fill {U} {f : U ⟶ V} {g : V ⟶ V'} (S : Split p f g) (fU : Fill X S.left τ) : Fill X S.mid τ ↔ Fill X S.right τ := by
  obtain ⟨r₀, s₀, e₁, e₂, e₃⟩ := S.split
  obtain ⟨r, br, er⟩ := exists_ext X S.mid S.left τ r₀
  obtain ⟨s, bs, es⟩ := exists_ext X S.right S.mid τ s₀
  have bf := maps_mp X S.left S.mid τ f
  have bg := maps_mp X S.mid S.right τ g
  have rf (i x) : r i ((τ i).mp X (f ▷ _) x) = x := (τ i).generator_induction₂ X S.left (fun _ _ _ _ => by
    rw [mp_wild X _ S.mid, er, ← Rep.hom_comm_apply, e₁]; simp) (fun _ _ a b => by simp only [map_add, a, b]) x
  have gs (i x) : (τ i).mp X (g ▷ _) (s i x) = x := (τ i).generator_induction₂ X S.right (fun _ _ _ _ => by
    rw [es, mp_wild X _ S.right, Rep.hom_comm_apply, e₂]; simp) (fun _ _ a b => by simp only [map_add, a, b]) x
  have fr (i x) : (τ i).mp X (f ▷ _) (r i x) = x - s i ((τ i).mp X (g ▷ _) x) := (τ i).generator_induction₂ X S.mid (fun _ _ _ _ => by
    rw [er, mp_wild X _ S.mid, mp_wild X _ S.right, es, Rep.hom_comm_apply, ← Rep.hom_comm_apply g, eq_sub_of_add_eq (e₃ _)]; simp)
    (fun _ _ a b => by simp only [map_add, a, b, add_sub_add_comm]) x
  have gf (i x) : (τ i).mp X (g ▷ _) ((τ i).mp X (f ▷ _) x) = 0 := by rw [← rf i x, fr, map_sub, gs, sub_self]
  have core {A : I → Type} (x : ∀ i, A i → ((τ i).sys X V).Ch) (a : (born X S.mid τ).P fun i a => d (x i a))
      (b : (born X S.right τ).P fun i a => (τ i).mp X (g ▷ _) (x i a)) : ∃ y : ∀ i, A i → _, (born X S.mid τ).P fun i a => x i a - d ((τ i).mp X (f ▷ _) (y i a)) :=
    (fU (fun i a => r i (x i a)) ((br (a.sub (maps_d X _ τ (bs b)))).of fun _ _ => by simp only [← map_sub, ← fr, d_mp, rf])).imp
      fun y c => ((bf c).add (bs b)).of fun _ _ => by simp only [map_sub, fr, d_mp]; abel
  refine ⟨fun F A x b => ?_, fun F A x b => ?_⟩
  · obtain ⟨y, c⟩ := core (fun i a => d (s i (x i a))) ((Born.zero _).of fun _ _ => (X.valid_sys.isDifferentialGraded₂.dd _).symm) (b.of fun _ _ => by rw [← d_mp, gs])
    obtain ⟨z, e⟩ := F (fun i a => s i (x i a) - (τ i).mp X (f ▷ _) (y i a)) (c.of fun _ _ => by rw [map_sub])
    exact ⟨fun i a => (τ i).mp X (g ▷ _) (z i a), (bg e).of fun _ _ => by simp only [map_sub, gs, gf, d_mp, sub_zero]⟩
  · obtain ⟨y, c⟩ := F _ ((bg b).of fun _ _ => (d_mp ..).symm)
    obtain ⟨z, e⟩ := core (fun i a => x i a - d (s i (y i a))) (b.of fun _ _ => by rw [map_sub, X.valid_sys.isDifferentialGraded₂.dd, sub_zero])
      (c.of fun _ _ => by rw [map_sub, ← d_mp, gs])
    exact ⟨fun i a => s i (y i a) + (τ i).mp X (f ▷ _) (z i a), e.of fun _ _ => by rw [map_add, sub_sub]⟩

theorem Thick.fill (T : Thick p V) : ∃ h : IsAt (wild p K) V, Fill X h τ := by
  induction T with
  | ind i => exact ⟨i.at_, i.fill X _ τ⟩
  | ext f g S _ _ a b => exact ⟨S.mid, (S.fill X τ a.2).2 b.2⟩
  | coker f g S _ _ a b => exact ⟨S.right, (S.fill X τ a.2).1 b.2⟩
  | @retract U V f g e _ ih =>
    obtain ⟨h, F⟩ := ih
    have e : Function.LeftInverse g.hom f.hom := fun u => congr($(e).hom u)
    have h' : IsAt (wild p K) U := ⟨fun u => (h.1 (f.hom u)).mono fun x k => e.injective ((Rep.hom_comm_apply f _ _).trans k),
      fun x => LinearMap.ext fun u => e.injective (by rw [Rep.hom_comm_apply, Rep.hom_comm_apply, h.2])⟩
    have gf (i x) : (τ i).mp X (g ▷ _) ((τ i).mp X (f ▷ _) x) = x :=
      (τ i).generator_induction₂ X h' (fun _ _ _ _ => by rw [mp_wild X _ h, mp_wild X _ h', e]) (fun _ _ a b => by simp only [map_add, a, b]) x
    refine ⟨h', fun A x b => ?_⟩
    obtain ⟨y, c⟩ := F _ ((maps_mp X h' h τ f b).of fun _ _ => (d_mp ..).symm)
    exact ⟨fun i a => (τ i).mp X (g ▷ _) (y i a), (maps_mp X h h' τ g c).of fun _ _ => by simp only [map_sub, gf, d_mp]⟩

end ArtinAllFields.EF.Op.BlockPoles
