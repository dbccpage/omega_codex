import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.ClassFieldTheory
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.CharacterComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Shape
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.ModelExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Topology RamanujanSelberg Matrix Function
open GeneralLinearForms.Unique (Gives Alike Cpt Types Hilbert)
open GaussianFoundations.Motives (GalQ)
open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove)

noncomputable section
namespace GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness
open Shape

section
variable {ι G G' Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [Group Γ] [TopologicalSpace Γ]
  {F : ι → G → Prop} {F' : ι → G' → Prop} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {R : G → G' → Prop}
theorem keeps_iff : Keeps F F' R ↔ Unique.Keeps F F' R := ⟨fun h H _ _ _ l => h H l.1, fun h H _ _ _ l => @h H _ _ _ ⟨l⟩⟩
theorem adapted_iff {N : Subgroup G} {N' : Subgroup G'} [N.Normal] [N'.Normal] {e} : Adapted F F' γ γ' N N' e ↔ Unique.Adapted F F' γ γ' N N' e := and_congr .rfl keeps_iff
theorem sameClasses (h : Unique.SameClasses F F') : SameClasses F F' :=
  ⟨⟨⟨h.1.1.1, h.1.1.2, h.1.1.3, h.1.1.4⟩, ⟨h.1.2.1, h.1.2.2, h.1.2.3, h.1.2.4⟩⟩, ⟨h.2.1.1, h.2.1.2, h.2.1.3, h.2.1.4, h.2.1.5⟩, keeps_iff.2 h.2.2⟩
theorem side (h : Unique.OneSidedClosedCorrespondence γ γ' R) : Side γ γ' R := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem same_of (h : Unique.Same F F' γ γ') : Same F F' γ γ' :=
  ⟨sameClasses h.1, let ⟨S, Φ, a, b, c⟩ := h.2; ⟨S, Φ, a, ⟨b.1, b.2.1, side b.2.2.1, side b.2.2.2⟩, c⟩, h.3,
    h.4.imp fun _ h => ⟨adapted_iff.2 h.1, fun e a => h.2 e (adapted_iff.1 a)⟩⟩
theorem isogenous_of (h : Unique.Isogenous F F' γ γ') : Isogenous F F' γ γ' :=
  ⟨h.1, let ⟨n, n', e, a, b⟩ := h.2; ⟨n, n', e, ⟨a.1, fun H _ _ _ l => have : GaussianFoundations.Lie.IsLie H := ⟨l⟩; a.2 H⟩, fun e a => b e ⟨a.1, fun H _ _ _ l => a.2 H l.1⟩⟩⟩
def byBot (N : Subgroup G) [N.Normal] (b : N = ⊥) : G ≃ₜ* G ⧸ N where
  toFun := QuotientGroup.mk
  invFun := Unique.desc N (.id G) (b ▸ bot_le)
  left_inv _ := rfl
  right_inv x := by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x; rfl
  map_mul' _ _ := rfl
  continuous_toFun := QuotientGroup.continuous_mk
  continuous_invFun := map_continuous _
end

variable {L L' : Langlands} (s : Splitting L) (s' : Splitting L')

theorem top (z : L.Z) : z ∈ L.sub (algebraMap ℚ Qbar) := mem_sub.2 (L.gal z).commutes
theorem found [Footing] : Foundations ℚ := (GoodField₂.formProperties_of_good MainStatements₂.goodOf.good.1).sum.foundations

theorem givesQ [Footing] (m : IsModel ℚ L) (m' : IsModel ℚ L') : Gives (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') := by
  obtain ⟨⟨a, b⟩, c⟩ := gives (ε := (algebraMap ℚ Qbar)) (ε' := (algebraMap ℚ Qbar)) s s' found m m'
  refine ⟨⟨a.mono fun v ⟨u, h⟩ => ⟨u, h⟩, fun O o ⟨x, i⟩ => (b _ (o.preimage continuous_subtype_val) ⟨⟨x, top _⟩, i⟩).mono fun v ⟨u, h⟩ => ⟨u, h⟩⟩, fun f h => ?_⟩
  obtain ⟨f', h', t⟩ := c _ (h.isCharacterOn_of_isUnitaryCharacter _)
  exact ⟨_, h'.comp ⟨(MonoidHom.id _).codRestrict _ fun _ => top _, continuous_id.subtype_mk _⟩, t.mono fun v t x x' => t ⟨x, top _⟩ ⟨x', top _⟩⟩

theorem gal_snd (h : Shape L) (z) : gal s (s.snd z) = L.gal z := by
  conv_rhs => rw [← s.real_mul_inc z, map_mul, (h.components _).2 ((isConnected_range s.continuous_real).subset_connectedComponent ⟨0, s.real_zero⟩ ⟨_, rfl⟩), one_mul]
  rfl

theorem isOver (h : Shape L) : Unique.Over (gal s) := by
  refine ⟨fun σ => let ⟨z, e⟩ := L.onto σ; ⟨_, (gal_snd s h z).trans e⟩, ?_⟩
  convert (isConnected_connectedComponent (x := (1 : L.Z))).image _ s.snd.continuous.continuousOn
  ext x
  refine ⟨fun k => ⟨s.inc x, (h.components _).1 k, s.snd_inc x⟩, ?_⟩
  rintro ⟨z, k, rfl⟩
  exact (gal_snd s h z).trans ((h.components z).2 k)

open QuaternionForms.Weil.Numbers in
theorem exists_isFrobenius_conj [Footing] {v u} (f : Frob L (algebraMap ℚ Qbar) v u) : ∃ (p : Nat.Primes) (x : L.Z), v ∈ primesAbove ℚ p ∧ GaussianFoundations.Motives.IsFrobenius p (L.gal x * L.gal u * (L.gal x)⁻¹) := by
  obtain ⟨-, p, _, x, w, pl, d, e⟩ := f
  obtain ⟨W⟩ := GoodField₂.s_stage
  obtain ⟨θ, t⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
  have pl : Local.PlaceOf (p := ⟨p, Fact.out⟩) ((L.padic p).comp (mv L x (algebraMap ℚ Qbar))) v := pl
  have := (((W.liftingCondition.named ℚ).2 _ _).2 v pl).1.1 (θ, 1) ((fin_mem (p := ⟨p, Fact.out⟩) (θ, 1)).1 (by rw [Subsingleton.elim (mv L x (algebraMap ℚ Qbar)) (algebraMap ℚ Qbar)]; exact top _))
  have d := (Places.hasDegree_iff pl (w, 1) 1).1 d
  rw [Int.eq_one_of_dvd_one (Int.natCast_nonneg _) (t ▸ this), one_mul] at d
  let ι := (L.padic p).toRatAlgHom
  have r : L.gal x * L.gal u * (L.gal x)⁻¹ = res ι w := by
    rw [← map_inv, ← map_mul, ← map_mul, ← e]
    exact AlgEquiv.ext fun a => (L.padic p).injective ((L.gal_fin p _ a).trans (res_apply ι w a).symm)
  refine ⟨⟨p, Fact.out⟩, x, mem_primesAbove.2 ((pl _).2 (by simpa using norm_prime_lt (p := p))), place ι, inferInstance, prime_mem ι, fun y => ?_⟩
  rw [r]
  simpa using res_smul ι d y

theorem galois [Footing] (h : Shape L) (h' : Shape L') (f : GalQ → ℂ) (c : Unique.IsUnitaryRepCharacter f) : Unique.SameFrobeniusEigenvalues (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (f ∘ gal s) (f ∘ gal s') := by
  obtain ⟨d, ρ, rfl⟩ := c
  have := eventually_primesAbove.1 ((FiniteCoverTheory.Join.eventually_inertia (Unique.UniquenessHypothesesOverRat.kr_mem_nhds_one ρ)).mono fun p a (w : Pl ℚ) b q (c : w ∈ primesAbove ℚ q) =>
    show (GaussianFoundations.Motives.inertia q : Set GalQ) ⊆ Unique.componentMapKernel ρ from LanglandsGroupTheory.eq_of_primesAbove b c ▸ a)
  filter_upwards [this] with v i x x' ⟨u, f, e⟩ ⟨u', f', e'⟩ k
  obtain ⟨p, y, a, b⟩ := exists_isFrobenius_conj f
  obtain ⟨p', y', a', b'⟩ := exists_isFrobenius_conj f'
  obtain rfl := LanglandsGroupTheory.eq_of_primesAbove a a'
  obtain ⟨z, n⟩ := b.exists_conj p.2 b'
  have : ρ _ = 1 := i p a n.mem
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  have t : Unique.tr ρ (_ ^ k) = Unique.tr ρ (_ ^ k) := congrArg (·.1.trace) ((map_pow ρ _ k).trans ((congrArg (· ^ k) this).trans (map_pow ρ _ k).symm))
  rw [conj_pow, conj_pow, conj_pow, (Unique.isCh_tr_rep ρ).conj, (Unique.isCh_tr_rep ρ).conj, (Unique.isCh_tr_rep ρ).conj] at t
  simp only [Function.comp, map_pow]
  rw [← e, ← e', ← s.snd_apply, ← s'.snd_apply, gal_snd s h, gal_snd s' h']
  exact t

theorem generic : Unique.Generic GalQ := Unique.t_generic ⟨GalQ⟩ Unique.t_kummer

theorem sameQ [Footing] (m : IsModel ℚ L) (m' : IsModel ℚ L') : Unique.Same (Γ := GalQ) (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (gal s) (gal s') :=
  Unique.t_same _ ⟨s.G⟩ ⟨s'.G⟩ ⟨GalQ⟩ _ _ _ _ generic (isOver s m.shape) (isOver s' m'.shape) ⟨givesQ s s' m m', givesQ s' s m' m⟩ (galois s s' m.shape m'.shape)

theorem isModel [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : IsModel K W.L :=
  ⟨shape W, (W.laws K g).bijection, (W.laws K g).finite, (W.laws K g).infinite⟩

theorem abelian [Footing] (m : IsModel ℚ L) : Types ⟨s.G⟩ ∧ Hilbert ⟨s.G⟩ := by
  obtain ⟨W⟩ := world
  obtain ⟨S, -, -, h, -⟩ := (sameQ (splitting W) s (isModel W ℚ MainStatements₂.goodOf.good.1) m).aligned
  obtain ⟨X, _, _, _, _, T, e, -⟩ := W.built
  have := Unique.Free.feed ⟨X, T.Θ, W.M.Z, T.E.toCover, e, T.absolute⟩
  exact ⟨Unique.Free.types' (G := ⟨W.M.Z.ker⟩) (Γ := ⟨GalQ⟩) h this.1, Unique.Free.hilbert' (G := ⟨W.M.Z.ker⟩) (Γ := ⟨GalQ⟩) h this.2⟩

theorem isogenousQ [Footing] (m : IsModel ℚ L) (m' : IsModel ℚ L') : Isogenous (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (gal s) (gal s') := isogenous_of <|
  Unique.t_isog _ ⟨s.G⟩ ⟨s'.G⟩ ⟨GalQ⟩ _ _ _ _ generic ⟨givesQ s s' m m', givesQ s' s m' m⟩ (sameQ s s' m m') (abelian s m).1 (abelian s m).2

theorem lifts (h : TateLifts L.Z) : Flat s.G = ⊥ := Unique.t_lifts ⟨s.G⟩ fun H d f o => by
  let r : pre s.snd H →ₜ* H := ⟨(s.snd.toMonoidHom.comp (Subgroup.subtype _)).codRestrict H fun x => x.2, (s.snd.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let i : H →ₜ* pre s.snd H := ⟨(s.inc.toMonoidHom.comp H.subtype).codRestrict _ fun x => show s.snd (s.inc x.1) ∈ H from (s.snd_inc x.1).symm ▸ x.2,
    (s.inc.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ρ, e⟩ := h (pre s.snd H) d (f.comp r) (o.preimage s.snd.continuous)
  exact ⟨ρ.comp i, fun x => (e (i x)).trans (congrArg f (Subtype.ext (s.snd_inc x.1)))⟩

theorem isomorphic [Footing] (m : IsModel ℚ L) (m' : IsModel ℚ L') (b : Flat s.G = ⊥) : ∃ e : L.Z ≃ₜ* L'.Z,
    (∀ z, (s'.f (e z)).1 = (s.f z).1 ∧ L'.gal (e z) = L.gal z ∧ ∀ P, L'.χ (algebraMap ℚ Qbar) P (e z) = L.χ (algebraMap ℚ Qbar) P z) ∧ Keeps (Frob L (algebraMap ℚ Qbar)) (Frob L' (algebraMap ℚ Qbar)) (e · = ·) := by
  obtain ⟨i, _, _, e, ⟨a, k⟩, -⟩ := isogenousQ s s' m m'
  let c := (byBot _ (i.1 b)).symm
  let e₀ := ((byBot _ b).trans e).trans c
  let e₁ : Multiplicative ℝ × s.G ≃ₜ* Multiplicative ℝ × s'.G := ⟨(MulEquiv.refl _).prodCongr e₀.toMulEquiv, continuous_id.prodMap e₀.continuous, continuous_id.prodMap e₀.symm.continuous⟩
  let E := (s.f.trans e₁).trans s'.f.symm
  have f (z) : s'.f (E z) = ((s.f z).1, e₀ (s.snd z)) := s'.f.apply_symm_apply _
  have f2 (z) : s'.snd (E z) = e₀ (s.snd z) := congrArg Prod.snd (f z)
  have kp : Keeps (Frob L (algebraMap ℚ Qbar)) (Frob L' (algebraMap ℚ Qbar)) (E · = ·) := fun H _ _ _ n π => by
    filter_upwards [k H n (π.comp (s'.inc.comp (c : s'.G ⧸ Flat s'.G →ₜ* s'.G)))] with v h u u' _ fr fr' rfl
    obtain ⟨y, hy⟩ := h (QuotientGroup.mk (s.snd u)) (QuotientGroup.mk (s'.snd u')) _ ⟨_, ⟨u, fr, rfl⟩, rfl⟩ ⟨_, ⟨u', fr', rfl⟩, rfl⟩ rfl
    have hy : π (s'.inc (e₀ (s.snd u))) = π (s'.inc (c y)) * π (s'.inc (s'.snd u')) * (π (s'.inc (c y)))⁻¹ := by
      rw [map_mul, map_mul, map_inv] at hy; exact hy
    have p : s'.pos (E u) = s'.pos u' := (congrArg (·.1.toAdd) (f u)).trans ((s.pos_frob fr).trans (s'.pos_frob fr').symm)
    refine ⟨s'.inc (c y), ?_⟩
    rw [← s'.real_mul_inc (E u), map_mul, f2, hy, p, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, s'.real_comm, mul_assoc (s'.inc _), s'.real_mul_inc]
  refine ⟨E, fun z => ⟨congrArg Prod.fst (f z), ?_, fun P => ?_⟩, kp⟩
  · rw [← gal_snd s' m'.shape, ← gal_snd s m.shape, f2]
    exact (a _ _ (c.symm_apply_apply _).symm).symm
  obtain ⟨ρ, h⟩ := (m.bijection (algebraMap ℚ Qbar)).parameter P
  obtain ⟨ρ', h'⟩ := (m'.bijection (algebraMap ℚ Qbar)).parameter P
  let π : UnitaryRep L'.Z _ := ρ'.comp ⟨(MonoidHom.id _).codRestrict _ top, continuous_id.subtype_mk _⟩
  refine (h' ⟨_, top _⟩).trans (Eq.trans (m.shape.chebotarev ℚ (algebraMap ℚ Qbar) _ _ (π.comp ((E : L.Z →ₜ* L'.Z).comp (Unique.incl _))) ρ ?_ ⟨z, top z⟩) (h _).symm)
  filter_upwards [kp _ GaussianFoundations.Motives.Local.noSmall_unitary π, unr found P] with v k a u fr
  obtain ⟨u', fr'⟩ := frobenius L' (algebraMap ℚ Qbar) v
  obtain ⟨y, hy⟩ := k u u' _ fr fr' rfl
  have := (m'.frob a fr' 1).trans (m.frob a fr 1).symm
  rw [pow_one, pow_one] at this
  exact (congrArg (·.1.trace) hy).trans (((Unique.isCh_tr_rep π).conj y u').trans ((h' ⟨_, top _⟩).symm.trans (this.trans (h u))))

theorem free [Footing] : Free where
  same _ _ s s' m m' := same_of (sameQ s s' m m')
  isogenous _ _ s s' := isogenousQ s s'
  lifts _ := lifts
  isomorphic _ _ s s' := isomorphic s s'
  images _ _ s s' m m' := Unique.Image.t_canon _ ⟨s.G⟩ ⟨s'.G⟩ ⟨GalQ⟩ _ _ _ _ generic (sameQ s s' m m') (abelian s m).1 (abelian s m).2
  lowRank _ h := h.elim Unique.Image.lowRank_of_le Unique.Image.lowRank_of_squarefree
  separating F _ _ := by
    obtain ⟨s, κ, i, -, ⟨θ, h1, h2, h3⟩, -⟩ := Twisted.Weil.sep F F
    obtain ⟨π, h, -⟩ := (s_form F).ex θ (.of_forall fun v => ⟨_, h2 v⟩)
    have m := ((s_form F).max π).2.2 θ h
    obtain ⟨v, -⟩ := (have := (Main.Top.numberFieldPlaces_residueCard_holds F).2.1; h.exists)
    exact ⟨π, s, (m.1 v _ (h2 v)).1.symm, i, fun τ => (Shift.exponents (s_form F) (m.2 τ _ (h3 τ))).symm⟩

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := ⟨fun L L' s s' ε ε' m m' => by
  have k := (GoodField₂.formProperties_of_good g).sum.foundations
  have h := Unique.t_match _ ⟨pre (into s) (L.sub ε)⟩ ⟨pre (into s') (L'.sub ε')⟩ _ _ ⟨gives s s' k m m', gives s' s k m' m⟩
  exact sameClasses ⟨h.1, Unique.t_classes _ _ _ h.1, h.2⟩⟩

end GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness
