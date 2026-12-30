import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

namespace GeneralLinearForms.Unique
namespace QuotP
variable {G G' Γ H H' Δ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop}

theorem lift {K L A : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [Group L] [TopologicalSpace L] [T2Space L] [Group A] [TopologicalSpace A]
    (r : K →ₜ* L) (s : Surjective r) (ρ : K →ₜ* A) (k : componentMapKernel r ≤ componentMapKernel ρ) : ∃ τ : L →ₜ* A, ∀ x, τ (r x) = ρ x :=
  have e (x) : r.toMonoidHom.liftOfSurjective s ⟨ρ.toMonoidHom, k⟩ (r x) = ρ x := r.toMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨ρ.toMonoidHom, k⟩ x
  ⟨⟨r.toMonoidHom.liftOfSurjective s ⟨ρ.toMonoidHom, k⟩,
    (r.continuous.isClosedMap.isQuotientMap r.continuous s).continuous_iff.2 (ρ.continuous.congr fun x => (e x).symm)⟩, e⟩

theorem one (h : OneSidedClosedCorrespondence γ γ' S) : S 1 1 := (h.total 1).elim fun g r => by simpa using h.pow _ _ 0 r

theorem twin (h : OneSidedClosedCorrespondence γ γ' S) {d : ℕ} (ρ : Rep G d) : ∃ ρ' : Rep G' d, ∀ g g', S g g' → (g ∈ componentMapKernel ρ ↔ g' ∈ componentMapKernel ρ') := by
  obtain ⟨f, a, t⟩ := h.twin ⊤ isOpen_univ _ ((isCh_tr_rep ρ).isCharacterOn_of_isUnitaryCharacter _)
  obtain ⟨ρ', rfl⟩ := (a.isChar_of_forall_mem fun _ => trivial).rep (d := d) (by rw [← t 1 1 (one h) trivial, tr_one])
  exact ⟨ρ', fun g g' r => by rw [mem_ker_iff_trace_eq_dim, mem_ker_iff_trace_eq_dim, t g g' r trivial]⟩

def res (q : G →ₜ* H) (A : Subgroup G) (B : Subgroup H) (h : ∀ x ∈ A, q x ∈ B) : A →ₜ* B :=
  ⟨(q.toMonoidHom.comp A.subtype).codRestrict B fun x => h x x.2, (q.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem side {q : G →ₜ* H} {q' : G' →ₜ* H'} {δ : H →ₜ* Δ} {δ' : H' →ₜ* Δ} {p : Γ →ₜ* Δ} (s : Surjective q) (s' : Surjective q')
    (e : ∀ g, δ (q g) = p (γ g)) (e' : ∀ g, δ' (q' g) = p (γ' g)) (kp : ∀ x, p x = 1 → ∃ m, q' m = 1 ∧ γ' m = x) (k : ∀ g g', S g g' → q' g' = 1 → q g = 1)
    (h : OneSidedClosedCorrespondence γ γ' S) (t' : ∀ g', ∃ g, S g g') : OneSidedClosedCorrespondence δ δ' (Relation.Map S q q') where
  closed := by
    convert (h.closed.isCompact.image (q.continuous.prodMap q'.continuous)).isClosed using 1
    exact Set.ext fun x => ⟨fun ⟨g, g', a, b, c⟩ => ⟨(g, g'), a, Prod.ext b c⟩, fun ⟨y, a, b⟩ => ⟨y.1, y.2, a, congrArg Prod.fst b, congrArg Prod.snd b⟩⟩
  same := by rintro _ _ ⟨g, g', a, rfl, rfl⟩; rw [e, e', h.same _ _ a]
  total := s.forall.2 fun g => (h.total g).elim fun g' a => ⟨_, g, g', a, rfl, rfl⟩
  conj := by
    rintro _ _ y y' ⟨g, g', a, rfl, rfl⟩ c
    obtain ⟨y, rfl⟩ := s y
    obtain ⟨y', rfl⟩ := s' y'
    obtain ⟨m, b, n⟩ := kp (γ y * (γ' y')⁻¹) (by rw [map_mul, map_inv, ← e, ← e', c, mul_inv_cancel])
    exact ⟨_, _, h.conj g g' y (m * y') a (by simp [n]), by simp, by simp [b]⟩
  pow := by rintro _ _ n ⟨g, g', a, rfl, rfl⟩; exact ⟨_, _, h.pow g g' n a, map_pow _ _ _, map_pow _ _ _⟩
  twin U o f c := by
    classical
    have o' : IsOpen (pre p U : Set Γ) := o.preimage p.continuous
    obtain ⟨f', ⟨d, ρ, hρ⟩, t⟩ := h.twin (pre p U) o' (f ∘ q) (IsUnitaryRepCharacter.comp c (res q _ _ fun x m => show δ (q x) ∈ U from e x ▸ m))
    have : CompactSpace (pre γ' (pre p U)) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (o'.preimage γ'.continuous)).isCompact
    obtain ⟨τ, hτ⟩ := lift (res q' (pre γ' (pre p U)) (pre δ' U) fun x m => show δ' (q' x) ∈ U from e' x ▸ m)
      (fun y => (s' y).elim fun x b => ⟨⟨x, show p (γ' x) ∈ U from e' x ▸ b ▸ y.2⟩, Subtype.ext b⟩) ρ fun x m => by
        obtain ⟨g, a⟩ := t' x
        rw [mem_ker_iff_trace_eq_dim, ← tr_one ρ, hρ]
        refine (t _ _ a (h.same _ _ a ▸ x.2)).symm.trans (.trans ?_ (t _ _ (one h) (by simp)))
        simp [k _ _ a (congrArg Subtype.val m)]
    refine ⟨fun y => if m : y ∈ pre δ' U then tr τ ⟨y, m⟩ else 0, ⟨d, τ, funext fun y => by simp only [y.2, ↓reduceDIte]⟩, ?_⟩
    rintro _ _ ⟨g, g', a, rfl, rfl⟩ u
    rw [e] at u
    have u' : g' ∈ pre γ' (pre p U) := show p (γ' g') ∈ U from h.same _ _ a ▸ u
    have m : q' g' ∈ pre δ' U := show δ' (q' g') ∈ U from e' g' ▸ u'
    simp only [m, ↓reduceDIte]
    exact (t _ _ a u).trans ((congrFun hρ ⟨g', u'⟩).symm.trans (congrArg (fun x => x.1.trace) (hτ ⟨g', u'⟩)).symm)

theorem onto {q : G →ₜ* H} {δ : H →ₜ* Δ} {p : Γ →ₜ* Δ} (s : Surjective q) (sp : Surjective p) (e : ∀ g, δ (q g) = p (γ g))
    (kp : ∀ x, p x = 1 → ∃ m, q m = 1 ∧ γ m = x) (h : Over γ) : q '' componentMapKernel γ = componentMapKernel δ ∧ Over δ := by
  have : q '' componentMapKernel γ = componentMapKernel δ := Set.ext (s.forall.2 fun g => ⟨fun ⟨x, a, b⟩ => b ▸ show δ (q x) = 1 by rw [e, mem_continuousHomKer_iff.1 a, map_one], fun a => by
    obtain ⟨m, b, c⟩ := kp (γ g) ((e g).symm.trans a)
    exact ⟨m⁻¹ * g, show γ _ = 1 by simp [c], by simp [b]⟩⟩)
  exact ⟨this, sp.forall.2 (h.1.forall.2 fun g => ⟨q g, e g⟩), this ▸ h.2.image _ q.continuous.continuousOn⟩

theorem lie {d : ℕ} (π : Rep G d) : IsLie (G ⧸ componentMapKernel π) :=
  .of_injective (desc (componentMapKernel π) π le_rfl).toMonoidHom (desc (componentMapKernel π) π le_rfl).continuous (QuotientGroup.kerLift_injective π.toMonoidHom)
end QuotP

theorem s_quot (h11 : St_small) : St_quot := fun G G' Γ _ γ γ' S ⟨ov, ov', h, h'⟩ O o => by
  obtain ⟨A, a, B, b, l⟩ := mem_nhds_prod_iff.1 o
  obtain ⟨e, ρ', kb⟩ := exists_small G' b
  obtain ⟨ρ, t⟩ := QuotP.twin h' ρ'
  obtain ⟨W, w, hW⟩ := IsLie.out (G := unitaryGroup (Fin e) ℂ)
  obtain ⟨d, π, ka⟩ := exists_small G (inter_mem a (ρ.continuous.tendsto' 1 1 (map_one ρ) w))
  obtain ⟨π', t'⟩ := QuotP.twin h π
  have z := hW ((componentMapKernel π).map ρ.toMonoidHom) (by rintro _ ⟨x, m, rfl⟩; exact (ka m).2)
  let V : Subgroup Γ := (componentMapKernel π).map γ.toMonoidHom
  have : V.Normal := Subgroup.Normal.map inferInstance _ ov.1
  have oV : IsOpen (V : Set Γ) := (h11 G Γ γ ov.1).1 d π
  have i1 : componentMapKernel π ≤ componentMapKernel ((proj V).comp γ) := fun g m => (QuotientGroup.eq_one_iff _).2 ⟨g, m, rfl⟩
  have i2 : componentMapKernel π' ≤ componentMapKernel ((proj V).comp γ') := fun g m => (h'.total g).elim fun x r => (QuotientGroup.eq_one_iff _).2 ⟨x, (t' _ _ r).2 m, h.same _ _ r⟩
  have k1 (x) (m : proj V x = 1) : ∃ y, proj (componentMapKernel π) y = 1 ∧ γ y = x := ((QuotientGroup.eq_one_iff _).1 m).imp fun y c => ⟨(QuotientGroup.eq_one_iff _).2 c.1, c.2⟩
  have k2 (x) (m : proj V x = 1) : ∃ y, proj (componentMapKernel π') y = 1 ∧ γ' y = x := by
    obtain ⟨y, c, rfl⟩ := (QuotientGroup.eq_one_iff _).1 m
    obtain ⟨y', r⟩ := h.total y
    exact ⟨y', (QuotientGroup.eq_one_iff _).2 ((t' _ _ r).1 c), (h.same _ _ r).symm⟩
  have k g g' (r : S g g') : proj (componentMapKernel π) g = 1 ↔ proj (componentMapKernel π') g' = 1 := (QuotientGroup.eq_one_iff _).trans ((t' _ _ r).trans (QuotientGroup.eq_one_iff _).symm)
  let H := G.quot (componentMapKernel π) (isClosed_continuousHomKer π)
  let H' := G'.quot (componentMapKernel π') (isClosed_continuousHomKer π')
  let Δ := Γ.quot V (V.isClosed_of_isOpen oV)
  have sj {X : Type} [Group X] [TopologicalSpace X] (N : Subgroup X) [N.Normal] : Surjective (proj N) := QuotientGroup.mk_surjective
  have v := QuotP.onto (H := H) (Δ := Δ) (δ := desc _ _ i1) (sj _) (sj _) (fun _ => rfl) k1 ov
  have v' := QuotP.onto (H := H') (Δ := Δ) (δ := desc _ _ i2) (sj _) (sj _) (fun _ => rfl) k2 ov'
  refine ⟨H, H', Δ, proj _, proj _, desc _ _ i1, desc _ _ i2, QuotP.lie π, QuotP.lie π', V.quotient_finite_of_isOpen oV, sj _, sj _, fun x m => l ⟨?_, kb ?_⟩, v.1, v'.1, v.2, v'.2,
    QuotP.side (H := H) (H' := H') (Δ := Δ) (sj _) (sj _) (fun _ => rfl) (fun _ => rfl) k2 (fun g g' r => (k g g' r).2) h h'.total, ?_⟩
  · exact (ka ((QuotientGroup.eq_one_iff _).1 m.1)).1
  · obtain ⟨y, r⟩ := h'.total x.2
    exact (t _ _ r).2 ((Subgroup.eq_bot_iff_forall _).1 z _ ⟨y, (t' _ _ r).2 ((QuotientGroup.eq_one_iff _).1 m.2), rfl⟩)
  · convert QuotP.side (H := H') (H' := H) (Δ := Δ) (δ := desc _ _ i2) (δ' := desc _ _ i1) (sj _) (sj _) (fun _ => rfl) (fun _ => rfl) k1 (fun g g' r => (k g' g r).1) h' h.total using 1
    exact funext fun _ => funext fun _ => propext ⟨fun ⟨g, g', x, y, z⟩ => ⟨g', g, x, z, y⟩, fun ⟨g, g', x, y, z⟩ => ⟨g', g, x, z, y⟩⟩

end GeneralLinearForms.Unique
