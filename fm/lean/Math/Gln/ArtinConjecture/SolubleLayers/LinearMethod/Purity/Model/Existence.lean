import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.DirectLimit
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] {c : Cocycle N B K C}

open Filter
open Blk (Weil weil gal weilToGalois recip H Conj ofChar)

theorem exists_cocycle (β : BlockCharacters N B K C) : ∃ c : Cocycle N B K C, c.IsBlk 1 β := by
  obtain ⟨t, ht⟩ : ∃ t : B.PrimesAboveP K → 𝔾 p ⧸ K.toSubgroup → Weil p, ∀ v (g : 𝔾 p), B.pr K g = v → B.dec₀ (gal (t v g)) • (v.emb : 𝔾 p ⧸ K.toSubgroup) = g := by
    refine ⟨fun v => Function.invFun fun t => B.dec₀ (gal t) • (v.emb : 𝔾 p ⧸ K.toSubgroup), fun v g e =>
      Function.invFun_eq (f := fun t => B.dec₀ (gal t) • (v.emb : 𝔾 p ⧸ K.toSubgroup)) ?_⟩
    obtain ⟨s, x, m, rfl⟩ := B.pr_eq_iff_exists_mul.1 (v.prime_of_embedding_eq.trans e.symm)
    obtain ⟨w, k⟩ := Blk.exists_weil_emb (s.toAlgHom.comp v.K.val)
    exact ⟨w, (B.emb_eq_iff.1 (AlgHom.ext k)).trans (QuotientGroup.mk_mul_of_mem _ m).symm⟩
  have pr (s g) : B.pr K (B.dec₀ s * g) = B.pr K g := (B.pr_eq_iff_exists_mul.2 ⟨s, 1, one_mem _, (mul_one _).symm⟩).symm
  have mem (v : B.PrimesAboveP K) (w) : w ∈ weil v.K ↔ B.dec₀ (gal w) • (v.emb : 𝔾 p ⧸ K.toSubgroup) = v.emb := by
    rw [weil, B.fixingSubgroup_fld, eq_comm, MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, ← mul_assoc]; rfl
  have m (s v g) (e : B.pr K g = v) : (t v (B.dec₀ (gal s) * g : 𝔾 p))⁻¹ * s * t v g ∈ weil v.K := by
    simp only [mem, map_mul, map_inv, mul_smul, ht v g e, inv_smul_eq_iff, ht v _ ((pr (gal s) g).trans e)]; rfl
  let f (v : B.PrimesAboveP K) (s : Weil p) (q : 𝔾 p ⧸ K.toSubgroup) (i) := weilCharacter (β v i) ((t v (B.dec₀ (gal s) • q))⁻¹ * s * t v q)
  refine ⟨⟨fun s g => f (B.pr K g) s g, fun s s' g i => ?_, fun s g i k h => ?_⟩, le_rfl, .one, continuousOn_const, fun v i w => ?_⟩
  · rw [pr]
    exact .trans (congrArg (weilCharacter _) (by simp [mul_assoc])) (isChar_weilCharacter (β (B.pr K g) i) _ (m s _ _ (pr (gal s') g)) _ (m s' _ g rfl))
  · rw [QuotientGroup.mk_mul_of_mem g h, show B.pr K g = B.pr K (g * k) from B.pr_eq_iff_exists_mul.2 ⟨1, k, h, by simp⟩]
  · simp only [v.prime_of_embedding_eq, Pi.one_apply, mul_one]
    simpa only [f, (mem v w).1 w.2, apply_recip_eq_weilCharacter, inv_inv] using ((isChar_weilCharacter (β v i)).conj (inv_mem ((mem v _).2 (ht v _ v.prime_of_embedding_eq))) w.2).symm

namespace CocycleExistence
variable {g g' : 𝔾 p} {i : Fin N} {F : PField p} {δ : Fˣ →ₜ* Cˣ} {χ : PadicAbsoluteGaloisGroup₂ p → Cˣ} {s : Weil p}

theorem c_eq (h : g'⁻¹ * g ∈ K) : c.c s g i = c.c s g' i := by simpa using c.inv s g' i _ h
theorem fix (h : c.Fits g i δ χ) (m : s ∈ weil F) : g⁻¹ * (B.dec₀ (gal s) * g) ∈ K := mul_assoc g⁻¹ _ g ▸ h.le _ m

theorem exists_fits (h : c.Fits g i δ χ) (s : Weil p) : ∃ (F' : PField p) (δ' : F'ˣ →ₜ* Cˣ) (χ' : _),
    c.Fits (B.dec₀ (gal s) * g) i δ' χ' ∧ Conj s (ofChar δ) (ofChar δ') := by
  have := h.fin
  obtain ⟨M, l, n⟩ := ((FiniteGaloisPadicField.small F.fixingSubgroup_isOpen).and (FiniteGaloisPadicField.conj F)).exists
  obtain ⟨η, k⟩ := exists_conj δ (n s)
  have m (u) (a : u ∈ M.1.fixingSubgroup) := l (M.normal.conj_mem' u a (gal s))
  refine ⟨M.1, η, fun u => χ ((gal s)⁻¹ * u * gal s), ⟨inferInstance, fun u a => by simpa [B.dec_apply, mul_assoc] using h.le _ (m u a),
    fun a ha b hb => (congrArg χ (by group)).trans (h.isChar _ (m a ha) _ (m b hb)), h.cont.comp (by fun_prop) m, fun w => ?_⟩, k⟩
  obtain ⟨a, e⟩ := conj_iff.1 k w w.2
  have q := c.mul s (s⁻¹ * w * s) g i
  rw [c_eq (fix h a), show s * (s⁻¹ * w * s) = w * s by group, c.mul w, mul_comm (c.c s g i), mul_left_inj] at q
  rw [apply_recip_eq_weilCharacter, ← e, ← apply_recip_eq_weilCharacter δ ⟨_, a⟩, h.eq, q]; simp only [map_mul, map_inv]

variable (c) (U : Univ p C)

def act : Representation C (Weil p) (𝔾 p → Fin N → U.V) where
  toFun s := ⟨⟨fun f g i => (c.c s ((B.dec₀ (gal s))⁻¹ * g) i : C) • U.ρ s (f ((B.dec₀ (gal s))⁻¹ * g) i), fun _ _ => by ext; simp⟩,
    fun t _ => by ext; simp [smul_comm t]⟩
  map_one' := LinearMap.ext fun f => funext₂ fun g i => by
    have : c.c 1 g i = 1 := by simpa using c.mul 1 1 g i
    simp [this]
  map_mul' a b := LinearMap.ext fun f => funext₂ fun g i => by simp [c.mul, mul_assoc, mul_smul]

theorem act_apply (f) : act c U s f (B.dec₀ (gal s) * g) i = (c.c s g i : C) • U.ρ s (f g i) := by simp [act]

open Classical in
variable (K g i) in
def one : U.V →ₗ[C] 𝔾 p → Fin N → U.V := .pi fun a => .pi fun j => if g⁻¹ * a ∈ K ∧ j = i then .id else 0

theorem act_one (h : g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K) (v) : act c U s (one K g i U v) = (c.c s g i : C) • one K g' i U (U.ρ s v) := by
  ext a j
  obtain ⟨a, rfl⟩ := mul_left_surjective (B.dec₀ (gal s)) a
  have : g'⁻¹ * (B.dec₀ (gal s) * a) ∈ K ↔ g⁻¹ * a ∈ K := by simpa [mul_assoc] using mul_mem_cancel_left (y := g⁻¹ * a) h
  rw [act_apply]
  by_cases m : g⁻¹ * a ∈ K ∧ j = i
  · simp [one, this, m, c_eq m.1]
  · simp [one, this, m]

structure Pre where
  V : Type
  [add : AddCommGroup V]
  [mod : Module C V]
  ρ : Representation C (Weil p) V
  ev : V →ₗ[C] 𝔾 p → Fin N → U.V
  inc : 𝔾 p → Fin N → ∀ {F : PField p} (δ : Fˣ →ₜ* Cˣ), H δ →ₗ[C] V
  inj : Function.Injective ev
  ev_ρ : ∀ s v, ev (ρ s v) = act c U s (ev v)
  ev_inc : ∀ {g i} {F : PField p} [FiniteDimensional ℚ_[p] F] {δ χ}, c.Fits g i (F := F) δ χ → ∀ x, ev (inc g i δ x) = one K g i U (U.inc δ x)
  span : ∀ v, v ∈ Submodule.span C {v | ∃ (g i F δ χ x : _), c.Fits g i (F := F) δ χ ∧ inc g i δ x = v}

attribute [instance] Pre.add Pre.mod

theorem nonempty_pre : Nonempty (Pre c U) := by
  let R := Submodule.span C {v | ∃ (F : PField p) (_ : FiniteDimensional ℚ_[p] F) (g i δ χ x : _), c.Fits g i (F := F) δ χ ∧ one K g i U (U.inc δ x) = v}
  have (g i F) (δ : (F : PField p)ˣ →ₜ* Cˣ) : ∃ f : H δ →ₗ[C] R,
      ∀ [FiniteDimensional ℚ_[p] F] {χ}, c.Fits g i δ χ → ∀ x, (f x).1 = one K g i U (U.inc δ x) := by
    obtain ⟨χ, h⟩ | n := em (∃ χ, c.Fits g i δ χ)
    · have := h.fin
      exact ⟨(one K g i U ∘ₗ U.inc δ).codRestrict R fun x => Submodule.subset_span ⟨F, this, g, i, δ, χ, x, h, rfl⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h => (n ⟨_, h⟩).elim⟩
  choose f hf using this
  refine ⟨⟨R, (act c U).subrepresentation R fun s => Submodule.span_le.2 ?_, R.subtype, @f, R.injective_subtype, fun _ _ => rfl, fun h => hf _ _ _ _ h,
    fun v => Submodule.span_mono ?_ (Submodule.span_span_coe_preimage.ge (Submodule.mem_top (x := v)))⟩⟩
  · rintro _ ⟨F, _, g, i, δ, χ, x, h, rfl⟩
    obtain ⟨F', δ', χ', h', k⟩ := exists_fits h s
    have := h'.fin
    rw [SetLike.mem_coe, Submodule.mem_comap, act_one c U (g' := B.dec₀ (gal s) * g) (by rw [inv_mul_cancel]; exact one_mem _), U.pull k]
    exact R.smul_mem _ (Submodule.subset_span ⟨F', this, _, i, δ', χ', _, h', rfl⟩)
  · rintro v ⟨F, _, g, i, δ, χ, x, h, e⟩
    exact ⟨g, i, F, δ, χ, x, h, Subtype.ext ((hf _ _ _ _ h x).trans e)⟩

namespace Pre
variable {c U} (E : Pre c U)

theorem ev_eq (h : g'⁻¹ * g ∈ K) (v) : E.ev v g = E.ev v g' := by
  refine LinearMap.eqOn_span (f := .proj g ∘ₗ E.ev) (g := .proj g' ∘ₗ E.ev) ?_ (E.span v)
  rintro _ ⟨a, i, F, δ, χ, x, k, rfl⟩
  have := k.fin
  have : a⁻¹ * g ∈ K ↔ a⁻¹ * g' ∈ K := by simpa [mul_assoc] using mul_mem_cancel_right (y := a⁻¹ * g') h
  classical
  simp [E.ev_inc k, one, this]

theorem ev_act (h : g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K) (v) : E.ev (E.ρ s v) g' i = (c.c s g i : C) • U.ρ s (E.ev v g i) := by
  rw [← E.ev_eq h, E.ev_ρ, act_apply]

theorem inc_mem (h : c.Fits g i δ χ) (w : weil F) (x) : (χ (gal w.1) : C) • E.ρ w (E.inc g i δ x) = E.inc g i δ x := E.inj <| by
  have := h.fin
  rw [map_smul, E.ev_ρ, E.ev_inc h, act_one c U (fix h w.2), smul_smul, mul_comm, ← Units.val_mul, ← h.eq, ← map_smul, apply_recip_eq_weilCharacter, U.inc_mem x w w.2]

theorem bound [B.Over K.toSubgroup] {σ : Representation C (PadicAbsoluteGaloisGroup₂ p) E.V} (w : ∀ v, Weak C (σ · v)) (e : ∀ s v, σ (gal s) v = E.ρ s v)
    (A : Subgroup (PadicAbsoluteGaloisGroup₂ p)) (_ : A.FiniteIndex) : ∃ n : ℕ, ∀ χ, Module.rank C (eig σ A χ) ≤ n := by
  have := Subgroup.finiteIndex_of_le A.le_topologicalClosure
  obtain ⟨M, l, k⟩ := ((FiniteGaloisPadicField.small (Subgroup.isOpen_of_isClosed_of_finiteIndex _ A.isClosed_topologicalClosure)).and
    (eventually_all.2 fun q : 𝔾 p ⧸ K.toSubgroup => FiniteGaloisPadicField.small (U := K.toSubgroup.comap (B.dec q.out).toMonoidHom) (K.isOpen.preimage (B.dec _).continuous))).exists
  have : HasQuad M.1 := ⟨fun x h => (InfiniteGalois.fixedField_fixingSubgroup M.1).le
    (IntermediateField.fixedField_le (k default) (HasQuad.mem (K := B.fld K _) x h))⟩
  let _ := Fintype.ofFinite ((𝔾 p ⧸ K.toSubgroup) × Fin N)
  refine ⟨Fintype.card ((𝔾 p ⧸ K.toSubgroup) × Fin N) * (Module.finrank ℚ_[p] M.1 + 1), fun χ => ?_⟩
  obtain z | n := eq_or_ne (eig σ A χ) ⊥
  · rw [z, rank_bot]; exact zero_le
  obtain ⟨v₀, m, n⟩ := (Submodule.ne_bot_iff _).1 n
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one C n
  let π (q : (𝔾 p ⧸ K.toSubgroup) × Fin N) : eig σ A χ →ₗ[C] U.V := .proj q.2 ∘ₗ .proj q.1.out ∘ₗ E.ev ∘ₗ Submodule.subtype _
  have rk (q) := U.rank_le (F := M.1) (by have := B.seven_le; omega) (LinearMap.range (π q)) (fun s => (c.c s q.1.out q.2 : C)⁻¹ * f (σ (gal s) v₀)) <| by
    rintro _ ⟨v, rfl⟩ s hs
    have a : σ (gal s) v = f (σ (gal s) v₀) • v.1 := (w v).closure ((Weak.const v.1).smul (w v₀ f)) (s := A)
      (fun u h => by simp [eig_apply v.2 h, eig_apply m h, hf]) (l hs)
    have b := E.ev_act (i := q.2) (g := q.1.out) (g' := q.1.out) (s := s) (by rw [← mul_assoc]; exact k q.1 hs) v
    rw [← e, a, map_smul] at b
    rw [mul_smul, eq_inv_smul_iff₀ (Units.ne_zero _)]; exact b.symm
  refine ((LinearMap.pi fun q => (π q).rangeRestrict).rank_le_of_injective fun a b h => Subtype.ext (E.inj (funext₂ fun g i => ?_))).trans ?_
  · simp only [E.ev_eq (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : 𝔾 p ⧸ K.toSubgroup)))]
    exact congrArg Subtype.val (congrFun h (g, i))
  · rw [rank_pi, Nat.cast_mul, ← Cardinal.mk_fintype, ← Cardinal.sum_const']; exact Cardinal.sum_le_sum _ _ rk

end Pre
end CocycleExistence

variable (c) in
theorem nonempty_space [B.Over K.toSubgroup] : Nonempty (Space c) := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  obtain ⟨U⟩ : Nonempty (Univ p C) := inferInstance
  obtain ⟨E⟩ := CocycleExistence.nonempty_pre c U
  have d : DenseRange (gal (p := p)).toMonoidHom := .of_comp (g := (weil ⊥).subtype) <|
    (Function.Surjective.denseRange (f := (⊥ : PField p).fixingSubgroup.subtype) fun s => ⟨⟨s, by simp⟩, rfl⟩).comp Blk.denseRange_weilToGalois continuous_subtype_val
  obtain ⟨σ, w, e : ∀ s v, σ (gal s) v = _⟩ := exists_extension d E.ρ fun v => Submodule.span_mono (by
    rintro _ ⟨g, i, F, δ, χ, x, h, rfl⟩
    have := h.fin
    exact ⟨_, χ, F.fixingSubgroup_isOpen, h.cont, fun s m => E.inc_mem h ⟨s, m⟩ x⟩) (E.span v)
  have spread {g i F δ χ} (h : c.Fits g i (F := F) δ χ) {M : Type} [AddCommGroup M] [Module C M] (f : E.V →ₗ[C] M) (v)
      (k : ∀ s : weil F, (χ (gal s.1) : C) • f (E.ρ s v) = f v) (u) (m : u ∈ F.fixingSubgroup) : (χ u : C) • f (σ u v) = f v := by
    have := h.fin
    simp only [← e] at k
    exact ((((w v).comp (Y := F.fixingSubgroup) continuous_subtype_val).map f).smul (Units.continuous_val.comp h.cont.restrict)).ext
      (.const (f v)) Blk.denseRange_weilToGalois k ⟨u, m⟩
  have mem {g i F δ χ} (h : c.Fits g i (F := F) δ χ) (x) : E.inc g i δ x ∈ eig σ F.fixingSubgroup χ := spread h .id _ fun s => E.inc_mem h s x
  have (F : PField p) (δ : Fˣ →ₜ* Cˣ) : ∃ π : U.V →ₗ[C] H δ, ∀ _ : FiniteDimensional ℚ_[p] F,
      (∀ x, π (U.inc δ x) = x) ∧ ∀ v, π v = 0 ↔ v ∈ aug U.ρ (weil F) (weilCharacter δ) := by
    by_cases h : FiniteDimensional ℚ_[p] F
    exacts [(U.exists_proj δ).imp fun _ k _ => k, ⟨0, fun k => (h k).elim⟩]
  choose π inv ker using this
  refine ⟨⟨E.V, σ, E.inc, fun g i F δ => π F δ ∘ₗ .proj i ∘ₗ .proj g ∘ₗ E.ev, Submodule.eq_top_iff'.2 E.span,
    fun A χ _ => isCompl_eig fun v => Submodule.span_mono ?_ (E.span v), E.bound w e, mem,
    fun {g i F δ χ} h u m v => spread h _ v (fun s => ?_) u m, fun h x => ?_, fun h h' k m x => E.inj ?_, fun {g g' i F F' δ δ' χ χ' s} h h' k m v z => ?_⟩⟩
  · rintro _ ⟨g, i, F, δ, χ, x, h, rfl⟩
    have := h.fin
    have := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
    exact ⟨F.fixingSubgroup, χ, Subgroup.finiteIndex_of_finite_quotient, mem h x⟩
  all_goals have := h.fin
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [E.ev_act (CocycleExistence.fix h s.2), ← map_smul, smul_smul, mul_comm, ← Units.val_mul, ← h.eq, apply_recip_eq_weilCharacter, ← sub_eq_zero, ← map_sub, ker F δ h.fin]
    exact mem_aug s.2 _
  · simp [E.ev_inc h, CocycleExistence.one, inv]
  · have := h'.fin
    rw [e, E.ev_ρ, map_smul, E.ev_inc h, E.ev_inc h', CocycleExistence.act_one c U m, U.pull k]
  · have := h'.fin
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at z ⊢
    rw [e, E.ev_act m, ker _ _ h'.fin, Submodule.smul_mem_iff _ (Units.ne_zero _)] at z
    rw [ker _ _ h.fin, ← U.ρ.inv_self_apply s (E.ev v g i)]
    refine (Submodule.span_le.2 ?_ : _ ≤ (aug U.ρ (weil F) (weilCharacter δ)).comap (U.ρ s⁻¹)) z
    rintro _ ⟨u, m, x, rfl⟩
    obtain ⟨a, b⟩ := conj_iff.1 k u m
    exact Submodule.subset_span ⟨_, a, U.ρ s⁻¹ x, by simp [b]⟩

end ArtinSoluble.L.Purity₂.Mod
