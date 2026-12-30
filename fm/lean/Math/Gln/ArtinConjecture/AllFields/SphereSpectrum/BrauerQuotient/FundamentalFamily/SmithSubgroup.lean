import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.SmithLabelledCochains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.SmithDuality
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Farrell
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F.SmithCochainDuality
open Ch ArtinAllFields.Cx MulAction SemidirectProduct Function
variable {p N : ℕ} [Fact p.Prime] {K L C P : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Group C] [MulSemiringAction C L]

variable (N L C) in
def aut : C →* MulAut (GeneralLinearOver L N) := .mk' (fun c => Units.mapEquiv (MulSemiringAction.toRingEquiv C L c).mapMatrix.toMulEquiv) fun a b => by
  ext; exact mul_smul a b _
variable (N L C) in
abbrev GaloisSemidirectGL := GeneralLinearOver L N ⋊[aut N L C] C

abbrev action [MulAction (GeneralLinearOver L N) P] (ρ : C → P → P) (r1 : ∀ a, ρ 1 a = a) (rm : ∀ c d a, ρ (c * d) a = ρ c (ρ d a))
    (e : ∀ c (γ : GeneralLinearOver L N) a, ρ c (γ • a) = aut N L C c γ • ρ c a) : MulAction (GaloisSemidirectGL N L C) P where
  smul w a := w.1 • ρ w.2 a
  one_smul a := (one_smul (GeneralLinearOver L N) _).trans (r1 a)
  mul_smul u w a := show (u * w).1 • ρ (u * w).2 a = u.1 • ρ u.2 (w.1 • ρ w.2 a) by simp [e, rm, mul_smul]

instance : MulAction (GaloisSemidirectGL N L C) (SubspaceFlagVertex L N) := action (fun c => vertexEmbeddingMap (gal L c)) (by simp) (by simp [gal_mul, vertexEmbeddingMap_comp]) fun _ => vertexEmbeddingMap_smul _

theorem bd_smul (w : GaloisSemidirectGL N L C) {t : List (SubspaceFlagVertex L N)} (h : (tits L N).bd t) : (tits L N).bd (w • t) := by
  have := (Fn.bd_mv (γ := w.1) Cut.valid_tits).2 ((bd_vertexEmbeddingMap (gal L w.2) t).2 h)
  rwa [List.map_map] at this
def mv (w : GaloisSemidirectGL N L C) (F : CoordSubspace L N) : CoordSubspace L N := CoordSubspace.move w.1 (subspaceBaseChange (gal L w.2) F)
theorem smul_flag_eq_image (w : GaloisSemidirectGL N L C) (v : SubspaceFlagVertex L N) : (w • v).fl = mv w '' v.fl := Set.image_image ..
theorem smul_g (w : GaloisSemidirectGL N L C) (v : SubspaceFlagVertex L N) : (w • v).g = w.1 * generalLinearEmbeddingMap (gal L w.2) v.g := rfl
def one (F : CoordSubspace L N) : SubspaceFlagVertex L N := ⟨1, {F}, Set.subsingleton_singleton.isChain⟩
theorem mv_inv (w : GaloisSemidirectGL N L C) (F) : mv w (mv w⁻¹ F) = F := by
  have := congrArg Vx.fl (smul_inv_smul w (one F))
  rw [smul_flag_eq_image, smul_flag_eq_image] at this
  simpa [one] using this
def star (F : CoordSubspace L N) : Set (SubspaceFlagVertex L N) := {v | F ∈ v.fl}
theorem star_mv (w : GaloisSemidirectGL N L C) (F) : star (mv w F) = w • star F := Set.ext <| (MulAction.surjective w).forall.2 fun v => by
  rw [Set.smul_mem_smul_set_iff, star, Set.mem_setOf, smul_flag_eq_image]
  exact (LeftInverse.injective (g := mv w⁻¹) fun F => by simpa using mv_inv w⁻¹ F).mem_set_image

theorem finOrder {G : Type} [Group G] {H : Subgroup G} [Finite H] {g} (m : g ∈ H) : IsOfFinOrder g := H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, m⟩ : H))

variable (Γ : Subgroup (GaloisSemidirectGL N L C))
def rt : Γ →* C := rightHom.comp Γ.subtype
theorem rt_injOn_transporter (v w : SubspaceFlagVertex L N) : Set.InjOn (rt Γ) {γ | γ • v = w} := fun a ha b hb (e : a.1.2 = b.1.2) => by
  have : (a.1 • v).g = (b.1 • v).g := congrArg Vx.g (ha.trans hb.symm)
  rw [smul_g, smul_g, e] at this
  exact Subtype.ext (SemidirectProduct.ext (mul_right_cancel this) e)

def lab (v : SubspaceFlagVertex L N) : Set (Set (SubspaceFlagVertex L N)) := {x | v ∈ x ∧ ((∃ F, (F ≠ ⊥ ∧ F ≠ ⊤) ∧ star F = x) ∨ ∃ γ : Γ, γ ≠ 1 ∧ fixedBy _ γ = x)}
theorem smul_mem_label_smul (γ : Γ) {v x} (m : x ∈ lab Γ v) : γ • x ∈ lab Γ (γ • v) := by
  refine ⟨Set.smul_mem_smul_set m.1, m.2.imp ?_ ?_⟩ <;> rintro ⟨F, a, rfl⟩
  · obtain ⟨F', b, c, s⟩ := bd_smul γ.1 (t := [one F]) ⟨F, a.1, a.2, List.forall_mem_singleton.2 rfl⟩
    obtain ⟨F, rfl, rfl⟩ := (smul_flag_eq_image γ.1 (one F)).le (s _ (.head _))
    exact ⟨_, ⟨b, c⟩, star_mv ..⟩
  · exact ⟨γ * F * γ⁻¹, conj_eq_one_iff.not.2 a, (smul_fixedBy ..).symm⟩
theorem bad_iff {s : List (SubspaceFlagVertex L N)} (ne : s ≠ []) : Bad Γ (tits L N) s ↔ (sh (lab Γ) s).Nonempty := by
  refine (or_iff_right ne).trans ⟨?_, fun ⟨x, m⟩ => ?_⟩
  · rintro (⟨F, a, b, e⟩ | ⟨γ, a, e⟩)
    exacts [⟨star F, fun v m => ⟨e v m, .inl ⟨F, ⟨a, b⟩, rfl⟩⟩⟩, ⟨fixedBy _ γ, fun v m => ⟨smul_eq.1 e v m, .inr ⟨γ, a, rfl⟩⟩⟩]
  · obtain ⟨F, a, rfl⟩ | ⟨γ, a, rfl⟩ := (m _ (List.head_mem ne)).2
    exacts [.inl ⟨F, a.1, a.2, fun v k => (m v k).1⟩, .inr ⟨γ, a, smul_eq.2 fun v k => (m v k).1⟩]
theorem encard_lab_le [Finite C] (v) : (lab Γ v).encard ≤ (N + 1 + Nat.card C : ℕ) := by
  have : lab Γ v ⊆ star '' v.fl ∪ fixedBy _ '' {γ : Γ | γ • v = v} := by
    rintro _ ⟨m, ⟨F, -, rfl⟩ | ⟨γ, -, rfl⟩⟩
    exacts [.inl ⟨F, m, rfl⟩, .inr ⟨γ, m, rfl⟩]
  rw [Nat.cast_add]
  refine (Set.encard_le_encard this).trans ((Set.encard_union_le ..).trans (add_le_add ((Set.encard_image_le ..).trans ?_) ((Set.encard_image_le ..).trans ?_)))
  · rw [← Finset.card_range (N + 1), ← Set.encard_coe_eq_coe_finsetCard]
    refine Set.encard_le_encard_of_injOn (f := fun F : CoordSubspace L N => Module.finrank L F) (fun F _ => by simpa [Nat.lt_succ_iff] using F.finrank_le) fun a ha b hb e => ?_
    exact (v.chain.total ha hb).elim (Submodule.eq_of_le_of_finrank_eq · e) fun l => (Submodule.eq_of_le_of_finrank_eq l e.symm).symm
  · rw [← (rt_injOn_transporter Γ v v).encard_image, ← ENat.card_eq_coe_natCard]; exact Set.encard_le_card

theorem eq_one_of_isNeat_of_isOfFinOrder {Δ : Subgroup (GeneralLinearOver L N)} (nt : IsNeat Δ) {γ} (m : γ ∈ Δ) (o : IsOfFinOrder γ) : γ = 1 := by
  obtain ⟨_ | n, l, e⟩ := o.exists_pow_eq_one
  · omega
  exact Units.ext (Matrix.mulVec_injective (funext fun x => (nt.neat γ m n x (by rw [e]; simp)).trans (by simp)))

variable (N L C) in
theorem exists_dim [Finite C] [Countable (GaloisSemidirectGL N L C)] : ∃ b, ∀ Γ : Subgroup (GaloisSemidirectGL N L C), IsNeat (Γ.comap inl) → HasHomologicalDimensionLE Γ b := by
  obtain ⟨b, h⟩ := hDim_arith N (Module.finrank ℚ L) 0
  refine ⟨b, fun Γ nt => ?_⟩
  obtain ⟨J, h, idx⟩ : ∃ J : Subgroup (GeneralLinearOver L N), HasHomologicalDimensionLE J b ∧ J.relIndex (Γ.comap inl) ≠ 0 := by
    refine ⟨_, h L le_rfl ∅ le_rfl _ ⟨1, ?_⟩, nt.arith.2.1⟩
    rintro _ ⟨γ, rfl⟩ v - i j
    rw [Units.val_one, one_mul]; exact v.valuation_le_one (γ.val i j)
  have : ((J.map inl).subgroupOf Γ).FiniteIndex := ⟨Subgroup.relIndex_ne_zero_trans (K := (Γ.comap inl).map inl)
    (by rwa [Subgroup.relIndex_map_map_of_injective _ _ inl_injective])
    (by rw [Subgroup.map_comap_eq, Subgroup.inf_relIndex_right, range_inl_eq_ker_rightHom]; exact Subgroup.FiniteIndex.index_ne_zero)⟩
  have ex (x : (J.map inl).subgroupOf Γ) : ∃ a ∈ J, inl a = x.1.1 := x.2
  choose s m e using ex
  let ι : (J.map inl).subgroupOf Γ →* GeneralLinearOver L N := .mk' s fun x y => inl_injective (φ := aut N L C) (by rw [map_mul, e, e, e]; rfl)
  have hι : Injective ι := fun x y k => Subtype.ext (Subtype.ext ((e x).symm.trans ((congrArg inl k).trans (e y))))
  refine hDim_of_finiteIndex ((J.map inl).subgroupOf Γ) fun M _ ρ =>
    h.of_injective (ι.codRestrict _ m) (fun x y k => hι (congrArg Subtype.val k)) M ρ fun F _ i hi => ?_
  have : Subsingleton F := subsingleton_of_forall_eq 1 fun x => Subtype.ext
    ((map_eq_one_iff ι hι).1 (eq_one_of_isNeat_of_isOfFinOrder nt (show inl (s x) ∈ Γ from e x ▸ x.1.1.2) ((ι.comp F.subtype).isOfFinOrder (isOfFinOrder_of_finite x))))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact isZero_groupHomology_succ_of_subsingleton _ i

variable {Γ} (nt : IsNeat (Γ.comap inl)) {i : K →+* L} (fx : IsFixed i C) (card : Nat.card C = p)
include nt
theorem free {γ : Γ} (o : IsOfFinOrder γ) (e : rt Γ γ = 1) : γ = 1 := by
  obtain ⟨g, e⟩ := range_inl_eq_ker_rightHom.ge (x := γ.1) e
  refine Subtype.ext ?_
  rw [← e, eq_one_of_isNeat_of_isOfFinOrder nt (γ := g) (show inl g ∈ Γ from e ▸ γ.2) ((inl_injective (φ := aut N L C)).isOfFinOrder_iff.1 (e ▸ Γ.subtype.isOfFinOrder o))]; rfl
theorem fin_inj (H : Subgroup Γ) [Finite H] : Injective ((rt Γ).comp H.subtype) :=
  (injective_iff_map_eq_one _).2 fun h e => Subtype.ext (free nt (H.subtype.isOfFinOrder (isOfFinOrder_of_finite h)) e)

include fx card
theorem setup : Setup Γ (ZMod p) (tits L N) where
  sub m := fun ⟨F, a, b, s⟩ => ⟨F, a, b, fun v k => s v (m k)⟩
  mv γ _ := bd_smul γ.1
  fin v w := have := fx.finite; .of_finite_image (Set.toFinite _) (rt_injOn_transporter Γ v w)
  char H ne := by
    cases finite_or_infinite H
    · rw [((Nat.dvd_prime (p := p) Fact.out).1 (card ▸ Subgroup.card_dvd_of_injective _ (fin_inj nt H))).resolve_left (Subgroup.card_eq_one.not.2 ne)]; simp
    · simp

theorem frame (H : Subgroup Γ) [Finite H] : ∃ g, ∀ h : H, h.1.1.1 * generalLinearEmbeddingMap (gal L h.1.1.2) g = g := by
  subst card
  obtain e | e := ((rt Γ).comp H.subtype).range.eq_bot_or_eq_top_of_prime_card
  · refine ⟨1, fun h => ?_⟩
    rw [(map_eq_one_iff _ (fin_inj nt H)).1 (e.le ⟨h, rfl⟩), map_one, mul_one]; rfl
  let u := MulEquiv.ofBijective _ ⟨fin_inj nt H, MonoidHom.range_eq_top.1 e⟩
  have r (c) : (u.symm c).1.1.2 = c := u.apply_symm_apply c
  obtain ⟨g, e⟩ := fx.hilbert90 (fun c => (u.symm c).1.1.1) fun a b => by simp only [map_mul, Subgroup.coe_mul, mul_left, r]; rfl
  exact ⟨g⁻¹, u.symm.surjective.forall.2 fun c => by rw [r, map_inv, e, mul_inv_rev, mul_inv_cancel_left]⟩

theorem apex (H : Subgroup Γ) [Finite H] (A : Set (Set (SubspaceFlagVertex L N))) : ∃ w, (∀ v, A ⊆ lab Γ v → A ⊆ lab Γ w) ∧ ∀ h : H, (∀ x ∈ A, h • x ∈ A ∧ h⁻¹ • x ∈ A) → h • w = w := by
  obtain ⟨g, hg⟩ := frame nt fx card H
  by_cases ex : ∃ v, A ⊆ lab Γ v
  swap
  · exact ⟨.plain g, fun v m => (ex ⟨v, m⟩).elim, fun h _ => Vx.ext (hg h) ((smul_flag_eq_image h.1.1 _).trans (Set.image_empty _))⟩
  obtain ⟨v, m⟩ := ex
  by_cases ex : ∃ γ : Γ, γ ≠ 1 ∧ fixedBy _ γ ∈ A
  · obtain ⟨γ, ne, a⟩ := ex
    refine ⟨v, fun _ _ => m, fun h st => ?_⟩
    have f : γ ∈ stabilizer Γ v := (m a).1
    have : Finite (stabilizer Γ v) := (setup nt fx card).fin v v
    obtain ⟨k, e : rt Γ γ ^ k = rt Γ h⟩ := mem_zpowers_of_prime_card card (g := rt Γ γ) (g' := rt Γ h) fun e => ne (rt_injOn_transporter Γ v v f (one_smul Γ v) e)
    have c : Commute h.1 γ := mul_inv_eq_iff_eq_mul.1 (rt_injOn_transporter Γ v v ((smul_fixedBy _ γ h.1).le (m (st _ a).1).1) f (by simp only [map_mul, map_inv, ← e]; group))
    have o : IsOfFinOrder γ := finOrder f
    change h.1 ∈ stabilizer Γ v
    rw [mul_inv_eq_one.1 (free nt ((c.zpow_right k).inv_right.isOfFinOrder_mul (finOrder h.2) o.zpow.inv) (by simp [e]))]
    exact zpow_mem f k
  refine ⟨⟨g, star ⁻¹' A, v.chain.mono fun F a => (m a).1⟩, fun _ _ x a => ⟨?_, (m a).2⟩, fun h st => Vx.ext (hg h) ((smul_flag_eq_image h.1.1 _).trans ?_)⟩
  · obtain ⟨F, -, rfl⟩ | ⟨γ, ne, rfl⟩ := (m a).2
    exacts [a, (ex ⟨γ, ne, a⟩).elim]
  · exact subset_antisymm (Set.image_subset_iff.2 fun F a => show star _ ∈ A by rw [star_mv]; exact (st _ a).1)
      fun F a => ⟨mv h.1.1⁻¹ F, show star _ ∈ A by rw [star_mv]; exact (st _ a).2, mv_inv ..⟩

open ArtinSoluble.Z.K in
theorem cochains [Countable Γ] {b n} (dim : HasHomologicalDimensionLE Γ b) (hn : N + p + b + 4 ≤ n) (c) (m : c ∈ Inv Γ (ZMod p) (tits L N)) (co : ∀ s, s.length = n + 3 → cob c s = 0) :
    ∃ e ∈ Inv Γ (ZMod p) (tits L N), ∀ s, s.length = n + 2 → c s = cob e s := by
  have su := setup nt fx card
  have := fx.finite
  have fs (v : SubspaceFlagVertex L N) : Finite (stabilizer Γ v) := su.fin v v
  let _ : DistribMulAction Γ (ZMod p) := { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl, smul_zero _ := rfl, smul_add _ _ _ := rfl }
  let S (s) : AddSubgroup (ZMod p) := ⟨⟨⟨{x | Bad Γ (tits L N) s → x = 0}, by simp +contextual⟩, fun _ => rfl⟩, fun h b => neg_eq_zero.2 (h b)⟩
  have hS : SmithTheory.IsFreeSheaf Γ S := ⟨fun t s _ m x h b => h (su.bad_sub m b), fun γ s _ x h b => h ((su.bad_mv γ).1 b), fun s _ H f x h _ => by
    by_cases b : Bad Γ (tits L N) s
    · exact ⟨0, zero_mem _, by simp [h b]⟩
    exact ⟨x, h, finsum_eq_single _ 1 fun γ ne => (b (.inr (.inr ⟨γ, fun e => ne (Subtype.ext e), smul_eq.2 (f γ γ.2)⟩))).elim⟩⟩
  obtain ⟨e, he, q⟩ := SmithTheory.farrell_exact_top (p := p) (m := N + p + 2) (N := fun _ => ⊥) dim (by simp) (fun v => card ▸ Subgroup.card_dvd_of_injective _ (fin_inj nt _)) hS
    ⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ h => h, fun _ _ _ _ x h _ => ⟨0, rfl, by simp [show x = 0 from h]⟩⟩ (fun _ => bot_le) (fun H _ _ n hn c hc co => by
      obtain ⟨e, a, z, q⟩ := exact_label (H := H) (lab := lab Γ) (fun γ v x => ⟨fun m => by simpa only [inv_smul_smul] using smul_mem_label_smul Γ γ.1⁻¹ (x := γ.1 • x) (v := γ.1 • v) m, smul_mem_label_smul Γ γ.1⟩)
        (encard_lab_le Γ) (fun A => (apex nt fx card H A).imp fun w k => ⟨k.1, fun h e => k.2 h fun x a => ⟨e.le ⟨x, a, rfl⟩, Set.mem_smul_set_iff_inv_smul_mem.1 (e.ge a)⟩⟩)
        (n := n) (by omega) (fun s => if s = [] then 0 else c s) (fun γ s => ite_congr (by simp) (fun _ => rfl) (hc.eqv γ γ.2 s))
        (fun s k => ite_eq_left_iff.2 fun ne => hc.mem s ne ((bad_iff Γ ne).2 k)) fun s l => (cob_congr fun t _ k => if_neg (by rintro rfl; simp [l] at k)).trans (co s l)
      refine ⟨fun s => if s.length = n + 1 then e s else 0, ⟨fun s ne b => ite_eq_right_iff.2 fun l => z s l ((bad_iff Γ ne).1 b),
        fun γ m s _ => if_congr (by simp) (a ⟨γ, m⟩ s) rfl⟩, fun s l => ?_⟩
      rw [cob_congr (c' := e) fun t _ k => if_pos (by omega), q s l, if_neg (List.ne_nil_of_length_eq_add_one l)]; exact sub_self _)
    n (by omega) c ⟨fun s _ => m.2 s, fun γ _ s _ => m.1 γ s⟩ co
  exact ⟨fun s => if s = [] then 0 else e s, ⟨fun γ s => ite_congr (by simp [smul_def]) (fun _ => rfl) (he.eqv γ trivial s), fun s b => ite_eq_left_iff.2 fun ne => he.mem s ne b⟩,
    fun s l => (sub_eq_zero.1 (q s l)).trans (cob_congr fun t _ k => (if_neg (by rintro rfl; simp [l] at k)).symm)⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F.SmithCochainDuality
