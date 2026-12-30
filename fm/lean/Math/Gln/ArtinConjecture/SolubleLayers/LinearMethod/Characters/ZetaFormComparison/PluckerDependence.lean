import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.WedgeDagger
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.Frame
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Zeta
noncomputable section
namespace ArtinSoluble.L.CharacterCase.ZetaFormComparison
open C C.Mix C.Zeta.Flip Filter Function
open PadicHodge (Qp)

section
variable {R M H κ : Type} [Field R] [AddCommGroup M] [Module R M] [Fintype κ] [DecidableEq κ] (Z : H → M →ₗ[R] R)

theorem exists_comb (x : κ → M) : ∃ (n : ℕ) (h : Fin n → H) (b : Fin n → M), ∀ j k, Z k (x j) = ∑ l, Z (h l) (x j) * Z k (b l) := by
  obtain ⟨f, m, sp, li⟩ := Submodule.exists_fun_fin_finrank_span_eq R (Set.range fun k j => Z k (x j))
  choose h e using m
  obtain ⟨g, hg⟩ := (Fintype.linearCombination R f).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 li.fintypeLinearCombination_injective)
  refine ⟨_, h, fun l => ∑ j, g (fun i => if j = i then 1 else 0) l • x j, fun j k => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (sp.ge (Submodule.subset_span ⟨k, rfl⟩))
  have : g (∑ i, c i • f i) = c := LinearMap.congr_fun hg c
  rw [hc, LinearMap.pi_apply_eq_sum_univ] at this
  refine (congrFun hc j).symm.trans ?_
  simp [← this, ← e, mul_comm]

theorem alt_eq (Y : M [⋀^κ]→ₗ[R] R) (null : ∀ c i, (∀ h, Z h (c i) = 0) → Y c = 0) {x y : κ → M} {α β : R}
    (e : ∀ h : κ → H, α * (Matrix.of fun i j => Z (h j) (x i)).det = β * (Matrix.of fun i j => Z (h j) (y i)).det) : α * Y x = β * Y y := by
  obtain ⟨n, h, b, k⟩ := exists_comb Z (Sum.elim x y)
  obtain ⟨m, l, cb⟩ := Rec.exists_minors R κ (Fin n)
  have : ∀ x : κ → M, (∀ j k, Z k (x j) = ∑ l, Z (h l) (x j) * Z k (b l)) → Y x = Y fun i => ∑ l, Z (h l) (x i) • b l := fun x k =>
    Join.multi_congr Y.toMultilinearMap (S := fun _ => ⨅ h, LinearMap.ker (Z h)) (fun c i m => null c i (by simpa using m)) (by simpa [sub_eq_zero] using k)
  rw [this x fun j => k (.inl j), this y fun j => k (.inr j), ← cb, ← cb]
  simp only [Finset.mul_sum, smul_eq_mul, ← mul_assoc, e]

theorem multi_eq {V : Type} [Fintype V] [DecidableEq V] {a : V → ℕ} {N H : V → Type} [∀ v, AddCommGroup (N v)] [∀ v, Module R (N v)]
    (Z : ∀ v, H v → N v →ₗ[R] R) (f : MultilinearMap R (fun i : Σ v, Fin (a v) => N i.1) R) (Φ : (∀ v, Fin (a v) → N v) → R) (hΦ : ∀ c, Φ c = f fun i => c i.1 i.2)
    (null : ∀ c v i, (∀ h, Z v h (c v i) = 0) → Φ c = 0) (alt : ∀ (c : ∀ v, Fin (a v) → N v) v i j, c v i = c v j → i ≠ j → Φ c = 0) {x y : ∀ v, Fin (a v) → N v} {α β : V → R}
    (e : ∀ v (h : Fin (a v) → H v), α v * (Matrix.of fun i j => Z v (h j) (x v i)).det = β v * (Matrix.of fun i j => Z v (h j) (y v i)).det) :
    (∏ v, α v) * Φ x = (∏ v, β v) * Φ y := by
  have step : ∀ c v, α v * Φ (update c v (x v)) = β v * Φ (update c v (y v)) := fun c v => by
    have up : ∀ [DecidableEq (Fin (a v))] m i w, Φ (update c v (update m i w)) = f.toLinearMap (fun i => update c v m i.1 i.2) ⟨v, i⟩ w := fun m i w => by
      refine (hΦ _).trans (congrArg f (funext fun ⟨u, j⟩ => ?_))
      obtain rfl | n := eq_or_ne u v
      · obtain rfl | n := eq_or_ne j i <;> simp [*]
      · simp [n]
    exact alt_eq (Z v) ⟨⟨fun m => Φ (update c v m), by intros; simp only [up, map_add], by intros; simp only [up, map_smul]⟩,
      fun m i j q => alt _ v i j (by simpa)⟩ (fun m i q => null _ v i (by simpa)) (e v)
  suffices ∀ s : Finset V, (∏ v ∈ s, α v) * Φ (s.piecewise x y) = (∏ v ∈ s, β v) * Φ y by simpa using this .univ
  refine Finset.induction (by simp) fun v s n ih => ?_
  rw [Finset.prod_insert n, Finset.prod_insert n, Finset.piecewise_insert, mul_right_comm, step, update_eq_self_iff.2 (by simp [n])]
  linear_combination β v * ih
end

variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {χ : Z.Twist K}

variable (P χ) in
def mu (v : P.V) (s : PadicAbsoluteGaloisGroup₂ p) : (Qp p)ˣ := χ (Lines.inK _ (B.dec (P.g v) s))

theorem mu_eq {v} (s : P.G v) : mu P χ v s = χ (P.loc v s) := congrArg χ (Lines.inK_of_mem _)

theorem decAt_eq (g) : decAt B.toZ g = B.dec g := funext fun s => by rw [decAt, B.dec_apply, B.dec₀_eq]

variable {fr : Frame (halfSystemType B t) K} {e : P.EmbeddingIndex ≃ Fin fr.n} (h : P.IsFrame t fr e)
include h

theorem H_eq (i) : fr.H (e i) = (P.F i.1).fixingSubgroup := by
  rw [Frame.H, h.base, decAt_eq, ← Subgroup.closure_eq (P.F i.1).fixingSubgroup]
  exact congrArg _ (Set.ext fun s => (P.fld _ s).symm)

theorem loc_eq (i) : fr.loc χ (e i) = mu P χ i.1 := funext fun s => by rw [Frame.loc, h.base, decAt_eq, mu]

theorem mem_D (i g) : g ∈ (fr.place (e i)).D ⊓ K.toSubgroup ↔ ∃ s : P.G i.1, B.dec (P.g i.1) s = g := by
  rw [Frame.place, h.base, ← B.place_eq, Subgroup.mem_inf, B.mem_D]
  exact ⟨fun ⟨⟨s, e⟩, m⟩ => ⟨⟨s, (P.fld _ s).2 (e ▸ m)⟩, e⟩, fun ⟨s, e⟩ => ⟨⟨s, e⟩, e ▸ (P.loc _ s).2⟩⟩

theorem val_glue (c : P.Cond (𝕌 p)) (i) (y : PadicAbsoluteGaloisGroup₂ p → Qp p) :
    Gal.val (P.glue c i) (Mix.emb ∘ y ∘ Mix.Loc.inv fr (e i)) = Gal.val (c i.1 i.2) fun g => Mix.emb (y g) := by
  refine (Finsupp.linearCombination_mapDomain ..).trans (congrArg (Gal.val _) (funext fun s => ?_))
  simp only [comp_apply, ← h.base, ← decAt_eq, Mix.Loc.inv_dec]

theorem exists_cond {c} (st : fr.IsStar z χ c) : ∃ x : P.Cond (𝕌 p), c ∘ e = P.glue x ∧ ∀ v i, ∀ y ∈ ArtinSoluble.P.Z1 (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (mu P χ v)),
    Gal.val (x v i) (fun g => Mix.emb (y g)) = algebraMap ℂ_[p] _ (expStar z (mu P χ v) (P.s v (!t) i) y) := by
  have : ∀ v i, ∃ x : P.G v →₀ 𝕌 p, x.mapDomain (fun s => B.dec (P.g v) s.1) = c (e ⟨v, i⟩) := fun v i =>
    ⟨_, Finsupp.mapDomain_comapDomain _ ((B.dec_injective _).comp Subtype.val_injective) _ fun g m => (mem_D h ⟨v, i⟩ g).1 (st.mem _ g m)⟩
  choose x hx using this
  refine ⟨x, funext fun i => (hx ..).symm, fun v i y m => ?_⟩
  have := st.val (e ⟨v, i⟩) (y ∘ Mix.Loc.inv fr (e ⟨v, i⟩))
  rw [Mix.Loc.inv_comp, H_eq h, loc_eq h, h.s, ← hx] at this
  exact (val_glue h x ⟨v, i⟩ y).symm.trans (this m)

theorem app_eq (hT : IsLevel K T) (pt : IsPt T χ) (ne : ∀ v, ¬ Set.EqOn (mu P χ v) PadicHodge.epsL (P.F v).fixingSubgroup) {F : P.Form W T} (hF : P.IsForm F)
    (x y : P.Cond (𝕌 p)) (α β : P.V → 𝕌 p) (H : ∀ v (c : Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → Qp p), (∀ j, c j ∈ ArtinSoluble.P.Z1 (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (mu P χ v))) →
      α v * (Matrix.of fun i j => Gal.val (x v i) fun g => Mix.emb (c j g)).det = β v * (Matrix.of fun i j => Gal.val (y v i) fun g => Mix.emb (c j g)).det) :
    (∏ v, α v) * Gal.app (Mix.ev T W χ ∘ F) (P.glue x) = (∏ v, β v) * Gal.app (Mix.ev T W χ ∘ F) (P.glue y) := by
  classical
  have := System.zpFinite hT
  replace hF := h.isForm_iff.2 hF
  have good : Mix.Loc.Good fr.base (fun g => (g⁻¹ • B.toZ.place 1).D ⊓ K.toSubgroup)
      (fun i => {c | ∀ y ∈ Mix.Loc.Z1 fr χ i, Gal.val c (Mix.emb ∘ y ∘ Mix.Loc.inv fr i) = 0}) fun g => (Mix.ev T W χ ∘ F) (g ∘ e) :=
    ⟨fun x hx i c m z => Mix.Loc.val_family (by obtain ⟨i, rfl⟩ := e.surjective i; rw [H_eq h, loc_eq h]; exact ne _)
      ((algebraMap W _).comp (algebraMap ℤ_[p] W)) (Mix.ev T W χ).toRingHom Mix.emb (PComplete.mem_maximalIdeal p _)
      (fun a => ((Mix.ev T W χ).commutes _).trans (Mix.Coef.zp a)) (θ := universalChar W K.toSubgroup T) (pt.ev_of hT) (fun _ k => m k) z (fun g => F (update x i g ∘ e)) (hF.cocycleInEachVariable x hx i),
      fun x hx i j n e => (congrArg (Mix.ev T W χ) (hF.alt x hx i j n e)).trans (map_neg ..)⟩
  have sp : ∀ c : P.Cond (𝕌 p), Mix.Loc.Supp fr.base (fun g => (g⁻¹ • B.toZ.place 1).D ⊓ K.toSubgroup) (P.glue c ∘ e.symm) := fun c => e.surjective.forall.2 fun i g m => by
    rw [comp_apply, e.symm_apply_apply] at m
    exact (mem_D h i g).2 ((Finset.mem_image.1 (Finsupp.mapDomain_support m)).imp fun _ => And.right)
  generalize Mix.ev T W χ ∘ F = Δ at good
  have re : ∀ c, Gal.app Δ c = Gal.app (fun g => Δ (g ∘ e)) (c ∘ e.symm) := fun c => by rw [WedgeDagger.app_reindex, comp_assoc, e.symm_comp_self, comp_id]
  obtain ⟨f, ef, -⟩ := Gal.exists_multilinear Δ
  refine multi_eq (N := fun v => P.G v →₀ 𝕌 p) (fun v (c : ArtinSoluble.P.Z1 (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (mu P χ v))) => Finsupp.linearCombination _ fun g => Mix.emb (c.1 g))
    (f.compLinearMap fun i => Finsupp.lmapDomain _ _ fun s => B.dec (P.g i.1) s.1) (fun c => Gal.app Δ (P.glue c)) (fun c => congrFun ef _)
    (fun c v i z => ?_) (fun c v i j q n => ?_) fun v c => H v (c ·) fun j => (c j).2
  · refine (re _).trans (good.app_null (sp c) (e ⟨v, i⟩) fun y m => ?_)
    rw [Mix.Loc.Z1, H_eq h, loc_eq h] at m
    rw [comp_apply, e.symm_apply_apply, val_glue h]; exact z ⟨y, m⟩
  · have := good.app_swap (sp c) (i := e ⟨v, i⟩) (j := e ⟨v, j⟩) (by simpa) (by rw [h.base, h.base])
    rw [show (P.glue c ∘ e.symm) ∘ Equiv.swap (e ⟨v, i⟩) (e ⟨v, j⟩) = P.glue c ∘ e.symm from funext (Equiv.apply_swap_eq_self (by
      rw [comp_apply, comp_apply, e.symm_apply_apply, e.symm_apply_apply]; simp only [Places.glue, q])), ← re] at this
    exact add_self_eq_zero.1 this

theorem qplace_primeOf_iUnion_eq (hK : Ground B K) : (∀ v w, B.toZ.inducedPlace (toAbsoluteGalois p (P.g w)) ∈ Z.primeOf (fixedGrp K) (B.toZ.inducedPlace (toAbsoluteGalois p (P.g v))) → v = w) ∧
    ⋃ v, Z.primeOf (fixedGrp K) (B.toZ.inducedPlace (toAbsoluteGalois p (P.g v))) = (halfSystemType B t).conn := by
  let ι (v) : Join.MixedPrime fr := ⟨P.g v, let ⟨i, _⟩ := (P.list v).bij.2 (P.F v).val; ⟨_, h.base ⟨v, i.2⟩⟩⟩
  have onto : Surjective ι := ((Join.frameIndex_surjective fr).comp e.surjective).forall.2 fun i => ⟨i.1, Subtype.ext (h.base i).symm⟩
  refine ⟨fun v w m => P.reps.inj v w 1 (one_mem _) ?_, ?_⟩
  · simp [show P.g v = P.g w from congrArg Subtype.val (Join.MixedPrime.inj hK.fixed (ι v) (ι w) m)]
  rw [conn_eq, ← mixed_eq (B := B) (t := t), ← (Join.frame_spec (fr := fr) (star := true) hK.fixed (good B t) fun g m => by simpa using hK.isOver t _ m).2.1, ← onto.iUnion_comp]
  rfl

end ArtinSoluble.L.CharacterCase.ZetaFormComparison
