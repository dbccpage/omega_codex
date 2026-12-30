import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Sys
open ArtinSoluble.Z.K hiding ExactAt cob
variable {R G Y I J A B W M : Type} [CommRing R] [Group G] [Group Y] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]

namespace Shapiro

theorem of_act {Φ : Sys R G I A} (v : Φ.Valid) (γ s a) : Φ.of (s.map (Φ.act γ)) (Φ.ρ γ a) = Φ.of s a := by
  by_cases m : a ∈ Φ.sub s
  · exact v.of_act γ m
  rw [of_eq_zero (.inr (.inl m)), of_eq_zero (.inr (.inl fun k => m ?_))]
  simpa only [v.list_inv, ← v.ρ_mul, inv_mul_cancel, v.ρ_one] using v.sub_act γ⁻¹ _ _ k

theorem exists_section {Φ Ψ : Sys R G I A} (v : Φ.Valid) (w : Ψ.Valid) (h : Φ.IsMap Ψ id id id) (le : ∀ s, Ψ.sub s ≤ Φ.sub s ⊔ Ψ.null s)
    (nu : ∀ s, Ψ.null s ≤ Φ.null s) : ∃ g : Ψ.Ch →ₗ[R] Φ.Ch, IsHom 0 g ∧ ∀ x, Φ.map Ψ id id (g x) = x := by
  have inj : Injective (Φ.map Ψ id id) := by
    rw [← LinearMap.ker_eq_bot, h.ker v w, Submodule.span_eq_bot]
    rintro _ ⟨s, a, -, n, rfl⟩
    exact of_null (nu s n)
  have su : Surjective (Φ.map Ψ id id) := fun x => by
    induction x using Ch.ind' with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ a b => obtain ⟨x, rfl⟩ := a; obtain ⟨y, rfl⟩ := b; exact ⟨_, map_add _ _ _⟩
    | of s ne a m =>
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 (le s m)
      have k : a ∈ Ψ.sub s := by simpa using h.sub s ne a ha
      exact ⟨Φ.of s a, by rw [h.map_of ha, (Ψ.isCo_of.lin s).add a k z ((add_mem_cancel_left k).1 m), of_null hz]; simp⟩
  let E := LinearEquiv.ofBijective _ ⟨inj, su⟩
  have e (x) : Φ.map Ψ id id (E.symm x) = x := E.apply_symm_apply x
  have k := h.isHom v w
  refine ⟨E.symm, ⟨fun n x m => ?_, fun x => inj (by simp only [LinearEquiv.coe_coe, ← k.comm, e])⟩, e⟩
  have : v.isDifferentialGraded₂.part n (E.symm x) = E.symm x := inj (by rw [k.deg.map_part v.isDifferentialGraded₂ w.isDifferentialGraded₂, e, add_zero, w.isDifferentialGraded₂.part_self m])
  rw [add_zero, LinearEquiv.coe_coe, ← this]
  exact v.isDifferentialGraded₂.part_mem _ _

variable (Ψ : Sys R G I (Y → W)) (e : G →* Y) (L : Subgroup Y)

def cut (y : Y ⧸ L) (f : Y → W) (x : Y) : W := if y = x then f x else 0

def cosetStabilizer₂ (y : Y ⧸ L) : Subgroup G := (MulAction.stabilizer Y y).comap e

theorem mem_fixer {a : Y} {γ} : γ ∈ cosetStabilizer₂ e L a ↔ a⁻¹ * e γ * a ∈ L := by
  rw [mul_assoc, ← QuotientGroup.eq, eq_comm]; rfl

def moved (a : Y ⧸ L) (η : List I → (Y → W) → M) (y : Y ⧸ L) (s : List I) (f : Y → W) : M :=
  if h : ∃ γ, e γ • y = a then η (s.map (Ψ.act h.choose)) (Ψ.ρ h.choose f) else 0

structure IsInd : Prop where
  valid : Ψ.Valid
  ρ : ∀ γ f x, Ψ.ρ γ f x = f ((e γ)⁻¹ * x)
  fin : ∀ s, ∀ f ∈ Ψ.sub s, ∃ T : Finset (Y ⧸ L), ∀ x, f x ≠ 0 → (x : Y ⧸ L) ∈ T

variable {Ψ e L} (h : IsInd Ψ e L) {a : Y ⧸ L} {η : List I → (Y → W) → M}
include h

theorem IsInd.cut_act (γ y f) : cut L (e γ • y) (Ψ.ρ γ f) = Ψ.ρ γ (cut L y f) := by
  ext x
  simp only [cut, h.ρ, smul_eq_iff_eq_inv_smul]
  rfl

theorem IsInd.exists_sum {s f} (m : f ∈ Ψ.sub s) : ∃ T : Finset (Y ⧸ L), (∀ y ∉ T, cut L y f = 0) ∧ ∑ y ∈ T, cut L y f = f := by
  obtain ⟨T, k⟩ := h.fin s f m
  refine ⟨T, fun y n => ?_, ?_⟩ <;> ext x
  · exact ite_eq_right_iff.2 fun q => not_not.1 fun z => n (q ▸ k x z)
  · simpa [cut, eq_comm (b := f x)] using not_imp_comm.1 (k x)

theorem IsInd.moved_eq (k : (Ψ.res (cosetStabilizer₂ e L a).subtype).IsCo η) {γ y s f} (q : e γ • y = a) (m : f ∈ Ψ.sub s) :
    moved Ψ e L a η y s f = η (s.map (Ψ.act γ)) (Ψ.ρ γ f) := by
  have v := h.valid
  have x : ∃ γ, e γ • y = a := ⟨γ, q⟩
  have := k.inv ⟨x.choose * γ⁻¹, show e _ • a = a by rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff.2 q.symm, x.choose_spec]⟩ _ _ (v.sub_act γ s f m)
  simp only [res, Subgroup.subtype_apply, v.list_mul, ← v.ρ_mul, inv_mul_cancel_right] at this
  rw [moved, dif_pos x, ← this (v.sub_act _ s f m)]

theorem IsInd.exists_cor (k : (Ψ.res (cosetStabilizer₂ e L a).subtype).IsCo η) (z : ∀ s f, cut L a f = 0 → η s f = 0) :
    ∃ c, Ψ.IsCo c ∧ ∀ f (T : Finset _), (∀ y ∉ T, cut L y f = 0) → ∀ s, c s f = ∑ y ∈ T, moved Ψ e L a η y s f := by
  have v := h.valid
  have su (f) (T : Finset _) (t : ∀ y ∉ T, cut L y f = 0) (s) : support (moved Ψ e L a η · s f) ⊆ T := fun y => not_imp_comm.1 fun n =>
    dite_eq_right_iff.2 fun x => z _ _ (by simpa only [x.choose_spec, t y n, (v.lin _).map_zero] using h.cut_act x.choose y f)
  have fi {s f} (m : f ∈ Ψ.sub s) : (support (moved Ψ e L a η · s f)).Finite :=
    let ⟨T, t, _⟩ := h.exists_sum m; T.finite_toSet.subset (su f T t s)
  refine ⟨fun s f => ∑ᶠ y, moved Ψ e L a η y s f, ⟨by simp [moved, k.nil], fun s => ⟨fun f m g n => ?_, fun r f m => ?_⟩, fun s f m n => ?_,
    fun γ s f m n => ?_⟩, fun f T t s => finsum_eq_sum_of_support_subset _ (su f T t s)⟩
  · rw [← finsum_add_distrib (fi m) (fi n)]
    refine finsum_congr fun y => ?_
    unfold moved; split_ifs
    · rw [(v.lin _).map_add]; exact (k.lin _).add _ (v.sub_act _ _ _ m) _ (v.sub_act _ _ _ n)
    · simp
  · rw [smul_finsum' r (fi m)]
    refine finsum_congr fun y => ?_
    unfold moved; split_ifs
    · rw [(v.lin _).map_smul]; exact (k.lin _).smul _ _ (v.sub_act _ _ _ m)
    · simp
  · exact finsum_eq_zero_of_forall_eq_zero fun y => dite_eq_right_iff.2 fun _ => k.null _ _ (v.sub_act _ _ _ m) (v.null_act _ _ _ n)
  · rw [← finsum_comp_equiv (MulAction.toPerm (e γ))]
    refine finsum_congr fun y => ?_
    by_cases x : ∃ δ, e δ • y = a
    · obtain ⟨δ, q⟩ := x
      rw [h.moved_eq k q m, h.moved_eq k (γ := δ * γ⁻¹) (by simpa [mul_smul] using q) n, v.list_mul, ← v.ρ_mul, inv_mul_cancel_right]
    · rw [moved, moved, dif_neg x, dif_neg fun ⟨δ, q⟩ => x ⟨δ * γ, by simpa [mul_smul] using q⟩]

variable {π : J → I} {σ : I → J} (ps : ∀ i, π (σ i) = i)
include ps

theorem IsInd.exists_part {Γ : Type} [Group Γ] {Φ : Sys R Γ J B} {q q' ι k} (w : Φ.Valid) (hι : Φ.IsMap Ψ q π ι)
    (hk : (Ψ.res (cosetStabilizer₂ e L a).subtype).IsMap Φ q' σ k) (z : ∀ f, cut L a f = 0 → k f = 0) (c : ∀ s, ∀ f ∈ Ψ.sub s, ι (k f) = cut L a f) :
    ∃ r : Ψ.Ch →ₗ[R] Φ.Ch, IsHom 0 r ∧ ∀ s, s ≠ [] → ∀ f ∈ Ψ.sub s, ∀ T : Finset _, (∀ y ∉ T, cut L y f = 0) →
      Φ.map Ψ π ι (r (Ψ.of s f)) = ∑ y ∈ T, if ∃ γ, e γ • y = a then Ψ.of s (cut L y f) else 0 := by
  have v := h.valid
  obtain ⟨r, co, eq⟩ := h.exists_cor (hk.isCo Φ.isCo_of) fun s f x => by simp [z f x]
  have me {s f} (ne : s ≠ []) (m : f ∈ Ψ.sub s) (γ) := hk.sub _ (by simpa using ne) _ (v.sub_act γ s f m)
  refine ⟨Ψ.desc r, co.isHom v (fun s f m => ?_) fun s ne f m => ?_, fun s ne f m T t => ?_⟩
  · obtain ⟨T, t, -⟩ := h.exists_sum m
    rw [eq f T t]
    refine sum_mem fun y _ => ?_
    unfold moved; split_ifs
    exacts [of_mem (by simp), zero_mem _]
  · obtain ⟨T, t, -⟩ := h.exists_sum m
    simp only [eq f T t, cob_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold moved; split_ifs
    · rw [w.d_of (me ne m _), cob_map, cob_map]
    · simp
  · rw [co.desc_of m, eq f T t, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold moved; split_ifs with x
    · rw [hι.map_of (me ne m _), c _ _ (v.sub_act _ s f m), ← of_act v x.choose s, ← h.cut_act, x.choose_spec]
      simp [comp_def, ps]
    · simp

theorem IsInd.exists_split {Γ : Y → Type} [∀ a, Group (Γ a)] {Φ : ∀ a, Sys R (Γ a) J B} {ι : Y → B → Y → W} (k : Y → (Y → W) → B)
    (fin : ∃ T : Finset Y, ∀ x, ∃ a ∈ T, ∃ γ, a⁻¹ * (e γ * x) ∈ L) (w : ∀ a, (Φ a).Valid) (hι : ∀ a, ∃ q, (Φ a).IsMap Ψ q π (ι a))
    (hk : ∀ a : Y, ∃ q, (Ψ.res (cosetStabilizer₂ e L a).subtype).IsMap (Φ a) q σ (k a)) (z : ∀ (a : Y) f, cut L a f = 0 → k a f = 0)
    (c : ∀ a s, ∀ f ∈ Ψ.sub s, ι a (k a f) = cut L a f) :
    ∃ (T : Finset Y) (r : ∀ a, Ψ.Ch →ₗ[R] (Φ a).Ch), (∀ a, IsHom 0 (r a)) ∧ ∀ x, ∑ a ∈ T, (Φ a).map Ψ π (ι a) (r a x) = x := by
  choose r ho eq using fun a => h.exists_part ps (w a) (hι a).choose_spec (hk a).choose_spec (z a) (c a)
  obtain ⟨T, hT, mi⟩ := exists_minimal_of_wellFoundedLT (fun T : Finset Y => ∀ y : Y ⧸ L, ∃ a ∈ T, ∃ γ, e γ • y = (a : Y ⧸ L)) <| fin.imp fun T t => by
    rintro ⟨x⟩
    obtain ⟨a, m, γ, q⟩ := t x
    exact ⟨a, m, γ, (QuotientGroup.eq.2 q).symm⟩
  refine ⟨T, r, ho, fun x => ?_⟩
  induction x using Ch.ind' with
  | zero => simp
  | add x y a b => simp [Finset.sum_add_distrib, a, b]
  | of s ne f m =>
    obtain ⟨U, u, su⟩ := h.exists_sum m
    have me (y) : cut L y f ∈ Ψ.sub s := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      simpa [c x s f m, comp_def, ps] using (hι x).choose_spec.sub _ (by simpa using ne) _ ((hk x).choose_spec.sub s ne f m)
    have : Ψ.of s f = ∑ y ∈ U, Ψ.of s (cut L y f) := by
      refine .trans ?_ (map_sum (Ψ.isCo_of.lin s).lm (fun y => (⟨_, me y⟩ : Ψ.sub s)) U)
      exact congrArg (Ψ.of s) (by simp [su])
    simp only [eq _ s ne f m U u]
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨a, ma, γ, q⟩ := hT y
    rw [Finset.sum_eq_single_of_mem a ma, if_pos ⟨γ, q⟩]
    refine fun b mb n => if_neg fun ⟨δ, q'⟩ => T.notMem_erase b (mi (fun y' => ?_) (T.erase_subset b) mb)
    obtain ⟨b', mb', ε, q''⟩ := hT y'
    by_cases x : b' = b
    · exact ⟨a, by simp [ma, n.symm], γ * δ⁻¹ * ε, by simp [mul_smul, q'', x, ← q', q]⟩
    · exact ⟨b', by simp [mb', x], ε, q''⟩

end ArtinAllFields.Ch.Sys.Shapiro
