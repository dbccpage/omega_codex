import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.DualBases
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CollisionCodimension
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {j : Fin (n + 1)} (σ : Spot Th S j) {v : S.primes}

section
open Sh
open Sheet hiding IsCoord ev
variable {R Λ ι κ κ' ν : Type} [CommRing R] [CommRing Λ] [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype ν] {r s : ℕ} {b : Fin s → S.H}

theorem coord_cut [IsCNL R] [FFinite p R] [IsLocalRing Λ] (hp : (p : R) ∈ maximalIdeal R) {T : Ideal R} {u : ν → R ⧸ T} (hu : Sheet.IsCoord p u)
    {π : R →+* Λ} (onto : Surjective π) {f : ι → R} (ker : RingHom.ker π = T ⊔ ideal f) {t : κ → R} (ht : ∀ i, t i ∈ maximalIdeal R)
    (e : κ' → R) (mem : ∀ i, e i ∈ RingHom.ker π ⊔ ideal t) (card : Fintype.card ι + Fintype.card κ = Fintype.card κ')
    (ind : ∀ (K : Type) [Field K] [CharP K p] (g : R →+* K) [IsLocalHom g], T ≤ RingHom.ker g → ∀ c : κ' → K,
      (∀ D, IsDer g D → (∀ r ∈ T, D r = 0) → ∑ i, c i * D (e i) = 0) → ∀ i, c i = 0) : Fintype.card ι ≤ (RingHom.ker π).height := by
  have le : T ≤ RingHom.ker π := le_sup_left.trans ker.ge
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top π) le)
  have su := Ideal.Quotient.mk_surjective (I := T)
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have := IsLocalHom.of_surjective _ onto
  have := complete_of_surjective (I := maximalIdeal R) inferInstance su
  have : PComplete p (R ⧸ T) := .of_mem _ (map_natCast (Ideal.Quotient.mk T) p ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk T) hp)
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p (R ⧸ T))
  obtain ⟨m, y, -, hy⟩ := hu.exists_extend (f := Ideal.Quotient.mk T ∘ Sum.elim f t) (e := fun i => Ideal.Quotient.mk T (e i))
    (fun i => map_nonunit _ _ (by
      obtain i | i := i
      exacts [le_maximalIdeal (RingHom.ker_ne_top π) (ker.ge (Ideal.mem_sup_right (FlagBlowupChart.mem_ideal f i))), ht i]))
    (fun i => by
      rw [Set.range_comp, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup, sup_comm, Set.Sum.elim_range, Ideal.span_union, ← sup_assoc]
      exact sup_le_sup_right ker.le _ (mem i))
    (by rwa [Fintype.card_sum]) fun c hc => ind _ ((residue (R ⧸ T)).comp (Ideal.Quotient.mk T))
      (fun r h => (congrArg (residue _) (Ideal.Quotient.eq_zero_iff_mem.2 h)).trans (map_zero _)) c fun D hD z => by
      obtain ⟨D', hD', e⟩ := hD.descend su (T.mk_ker.trans T.span_eq.symm) z
      simpa only [e] using hc D' hD'
  have := FFinite.of_surjective (p := p) _ su
  have co := coord_of_etale hy (PComplete.mem_maximalIdeal p _) fun i => map_nonunit _ _ (by
    obtain i | i := i
    exacts [le_maximalIdeal (RingHom.ker_ne_top π) (ker.ge (Ideal.mem_sup_right (Box.mem_ideal f i))), ht i])
  have := le_add_self.trans (Box.frame_height co.isFrame (Sum.inr_injective.comp Sum.inl_injective) (Ideal.Quotient.mk T) f rfl)
  rwa [← Box.map_ideal, Ideal.comap_map_quotientMk, ← ker] at this

theorem ker_height (P : Th.ComplexesTheorems) (hb : Sheet.IsUBasis S b) : ∃ c : ℕ, c + j = (n + 2) * s + n * 2 ∧ c ≤ (RingHom.ker σ.π).height := by
  choose a _ ha using fun i : Set.Iio j => (spot_near σ).seed.exists_isT σ.large ⟨i.1.succ, Nat.succ_lt_succ i.2⟩
  replace ha : ∀ i, S.IsChartUnit σ.δ.centre i.1.succ (a i) := fun i => (isT_head (by omega)).1 (ha i)
  have := (spot_near σ).pComplete
  have : FFinite p σ.B := .of_completeNoetherianLocal _ _
  obtain ⟨ι, _, f, card, ker⟩ := spot_gens P σ hb
  obtain ⟨ν, _, u, hu⟩ := exists_coord_tor hb σ.stalk.etale
  use Fintype.card ι, card
  refine coord_cut (t := fun i : Set.Iio j => σ.u i.1.succ (a i)) (PComplete.mem_maximalIdeal p σ.B) hu σ.onto ker
    (fun i => map_globalCharacterIdeal_le_iff.1 (Ideal.map_le_of_le_comap ((IU_le_eis_ideal _).trans σ.eis_le)) _ (ha i).1) (eqns j b σ.δ) ?_
    (by simpa only [Fintype.card_Iio, Fin.card_Iio, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Nat.add_sub_cancel] using card)
    fun K _ _ g _ => eqns_indep (P.hypU σ.large) hb σ.stalk.etale σ.sp1
  generalize eq : RingHom.ker σ.π ⊔ _ = K
  obtain ⟨k₁, -, k₃, k₄⟩ := low_le.1 (σ.ker.ge.trans (le_sup_left.trans eq.le))
  have l : j.1 + 1 ≤ n + 2 := by omega
  have I (i) := (P.upTo σ.large).map_IU_le_of_chr_sub_one_mem (a := fun i : Fin j => a ⟨⟨i, by omega⟩, i.2⟩) (spot_near σ)
    (fun i => (isT_head l).2 (ha ⟨⟨i, by omega⟩, i.2⟩)) i k₁ fun i _ => by
      rw [Pt.chr_pull, head_emb l]; exact FlagBlowupChart.ideal_le.1 (le_sup_right.trans eq.le) ⟨⟨i, by omega⟩, i.2⟩
  refine Sum.rec (fun k => map_globalCharacterIdeal_le_iff.1 ?_ _ (hb.mem _)) (Prod.forall.2 fun ⟨i, ne⟩ => Fin.forall_fin_two.2 ?_)
  · exact (le_or_gt j.succ k.1).elim (k₃ _) fun h => (map_IU_pull_eq_castLE σ.δ l ⟨k.1, h⟩).ge.trans (I _)
  · obtain h | h := ne.lt_or_gt
    swap; · exact k₄ i h
    have := map_linkIdeal_le.1 (((P.upTo σ.large).sheet_le_iff (spot_near σ) I).1 k₁).2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.lt_succ_self _)
    rw [ratios_head _ l, rat_head _ l] at this
    exact this (σ.sp1.link i.castSucc i.succ rfl ((Fin.succ_injective _).ne ne)).zeta_mem

theorem comap_height {g : σ.Λ →+* R} {y : ι → σ.Λ} (h : IsCoord (g ∘ y)) {J} (le : (ideal (g ∘ y)).comap g ≤ J) {c : ℕ} (hc : c ≤ (RingHom.ker σ.π).height) :
    ↑(c + Fintype.card ι) ≤ (J.comap σ.π).height := by
  have := h.1
  obtain ⟨y, rfl⟩ := σ.onto.comp_left y
  exact (add_le_add (hc.trans (Ideal.height_mono fun x m => (congrArg g m).trans g.map_zero)) le_rfl).trans
    ((Box.frame_height h.isFrame injective_id (g.comp σ.π) y rfl).trans (Ideal.height_mono fun _ m => le m))

theorem generic_height (P : Th.ComplexesTheorems) (e : σ.Seed) {c : ℕ} (hc : c ≤ (RingHom.ker σ.π).height) : ↑(c + 3) ≤ (e.𝔢.comap σ.π).height := by
  have pr := (smooth_prime (e.smooth P)).2
  have := (Ideal.span_singleton_prime pr.1).2 pr
  have le : e.𝔢 ≤ (maximalIdeal e.D).comap e.ψ := Ideal.comap_mono (le_maximalIdeal this.1)
  have : e.𝔢.IsPrime := this.comap _
  have site := e.site P (.inr (e.good P)) le
  obtain ⟨a, b, n⟩ := (e.good P).indep
  have m : (σ.eis.p : σ.Λ) ∈ e.𝔢 := by simp [Spot.Seed.𝔢, σ.p_eq, Ideal.mem_span_singleton_self]
  obtain ⟨_, co⟩ := ConeAux.good_coordAt ⟨this, ConeAux.J_le.2 ⟨m, by simp [Spot.Seed.𝔢, site.mapL, site.mapL']⟩, a, b, fun m => n (le m)⟩
    (smooth_at (by rw [σ.p_eq]; exact σ.smooth P) m)
  exact comap_height σ co (fun x m => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ e.𝔢 x).1 (Box.ideal_le.2 co.2.1 m)) hc

theorem rank_le {D Γ : Type} [Group D] [TopologicalSpace D] [CompactSpace D] [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (φ : D →ₜ* Γ) (su : Surjective φ)
    (l : Fin r → D →ₜ* Multiplicative ℤ_[p]) (g : Fin r → D) (dual : ∀ i k, l i (g k) = .ofAdd (if i = k then 1 else 0)) (tors : ∀ d, IsOfFinOrder (φ d) → ∀ i, l i d = 1)
    (a : Fin s → Γ) (gen : ∀ M : Subgroup Γ, IsClosed (M : Set Γ) → (∀ x, IsOfFinOrder x → x ∈ M) → (∀ k, a k ∈ M) → ∀ x, x ∈ M) : r ≤ s := by
  obtain ⟨a, rfl⟩ := su.comp_left a
  let A : Matrix (Fin r) (Fin s) ℤ_[p] := .of fun i k => (l i (a k)).toAdd
  let η : D →* Multiplicative (Fin r → ℤ_[p]) := .mk' (fun d => .ofAdd fun i => (l i d).toAdd) fun _ _ => funext fun i => map_mul (l i) _ _
  have cl : IsClosed {d | (fun i => (l i d).toAdd) ∈ Set.range A.mulVec} :=
    (isCompact_range (continuous_const.matrix_mulVec continuous_id)).isClosed.preimage (continuous_pi fun i => continuous_toAdd.comp (l i).continuous)
  have this (k) : ∃ x, ∀ i, A.mulVec x i = if i = k then 1 else 0 := by
    obtain ⟨d, ⟨x, hx⟩, e⟩ := gen (((LinearMap.range A.mulVecLin).toAddSubgroup.toSubgroup.comap η).map φ.toMonoidHom) (cl.isCompact.image φ.continuous).isClosed
      (su.forall.2 fun d h => ⟨d, ⟨0, A.mulVec_zero.trans (funext fun i => (tors d h i).symm)⟩, rfl⟩) (fun k => ⟨a k, ⟨_, A.mulVec_single_one k⟩, rfl⟩) (φ (g k))
    refine ⟨x, fun i => (congrFun hx i).trans ?_⟩
    have := tors (d / g k) (by rw [map_div, ← e]; simp) i
    rwa [map_div, div_eq_one, dual] at this
  choose x hx using this
  simpa [show A * Matrix.of (swap x) = 1 from Matrix.ext fun i k => hx k i] using (A.rank_mul_le_left (.of (swap x))).trans A.rank_le_width

theorem basis_le (hU : S.HasSplitArtinAndInjectiveUnits) (hb : Sheet.IsUBasis S b) {b' : Fin (r + 1) → S.H} (h : Fld.Lev.IsUBasis S b') : r ≤ s := by
  obtain ⟨e, -⟩ := h
  have : CompactSpace S.U := isCompact_iff_compactSpace.1 (isClosed_eq S.art.continuous (continuous_const (y := 1))).isCompact
  let κ₀ : S.H →ₜ* S.H := .id _ / S.sec.comp S.art
  have ap (x) : κ₀ x = x / S.sec (S.art x) := rfl
  let κ : S.H →* S.U := κ₀.toMonoidHom.codRestrict _ fun x => show S.art (κ₀ x) = 1 by simp [ap, hU.artin_section]
  let l (i : Fin r) : S.U →ₜ* Multiplicative ℤ_[p] := ⟨((Pi.evalAddMonoidHom _ i).comp (.snd (ZMod F.q) (Fin r → ℤ_[p]))).toMultiplicative.comp e.symm.toMonoidHom,
    continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp e.symm.continuous).snd)⟩
  refine rank_le (.id S.U) surjective_id l (fun k => e (.ofAdd (0, Pi.single k 1))) (fun i k => ?_)
    (fun d h i => ((l i).toMonoidHom.isOfFinOrder h).eq_one') (κ ∘ b) fun M c t m x => ?_
  · change Multiplicative.ofAdd ((e.symm (e _)).toAdd.2 i) = _; simp [Pi.single_apply]
  · have : κ x = x := Subtype.ext ((ap _).trans (by simp [show S.art x = 1 from x.2]))
    exact this ▸ hb.gen (M.comap κ) (c.preimage (κ₀.continuous.subtype_mk _)) (fun _ h => t _ (κ.isOfFinOrder h)) m x.2
end

open Gal WildCollision
attribute [-simp] residue_eq_zero_iff
variable (s : σ.B →+* σ.B) (β : Bases v)

theorem exists_bases (hS : S.Full) {c : S.LevelClassGroup →ₜ* S.H} (hc : ∀ g, S.art (c g) = g) (av : ∀ g, S.proj v (c g) = 1) (wild : Wild v.1) : Nonempty (Bases v) := by
  obtain ⟨h, q, a, -, -, dual, gen⟩ := Sheet.exists_basis (p := p) v.1.H
  choose u hu using fun x => show ∃ a : S.U, S.proj v a = x from
    ⟨⟨S.incl v.1 x / c (S.art (S.incl v.1 x)), show S.art _ = 1 by rw [map_div, hc, div_self']⟩, by simp [av]⟩
  choose g hg e using fun i => BaseChange₃.ZetaIdealMembership.exists_loc (a i)
  choose η hη using fun i => show ∃ η : S.U₀, ∀ l, S.kummerClass η (g l) = if i = l then 1 else 0 by
    obtain ⟨η, m, k⟩ := BaseChange₃.exists_hom (S := S) (V := {w | w ∈ S ∧ w.IsDeep F.G}) (fun g hg w h => ⟨S.isLevel.1.1 g hg w h.1, h.2.smul hg⟩) (fun _ => id)
      (fun η m z => hS.l1 η m fun w a b => z w ⟨a, b⟩) ((Pi.evalAddMonoidHom _ i).toMultiplicative.comp (q.comp (S.proj v).toMonoidHom))
    refine (SelmerMatrixPencil.exists_unit (BaseChange₃.hypU_of_full hS) m).imp fun x hx l => ?_
    rw [hx, k _ (S.mem_primes.1 v.2) (fun h => Deep.not_wild h.2 wild) _ (hg l), ← e]
    by_cases c : i = l <;> simp [dual, c]
  exact ⟨h, η, fun i => u (a i), fun i => ⟨g i, hg i⟩, fun i => by rw [part_eq, hu, e], hη, fun M c t m =>
    gen (M.comap (S.incl v.1).toMonoidHom) (c.preimage (S.incl v.1).continuous) (fun _ h => t _ (MonoidHom.isOfFinOrder _ h))
      fun i => by have := m i; rwa [part_eq, hu] at this⟩

theorem deg_le (f1 : F.F1) (wild : Wild v.1) : v.1.place.locDeg F.G + 1 ≤ β.h := by
  obtain ⟨B⟩ := nonempty_locBasis f1 wild
  let ι : v.1.D →ₜ* Dec v.1 := ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine rank_le (ArtinSoluble.toCl v.1.D .univ) (toCl_surjective _ _) (fun i => (B.l i).comp ι) (fun k => ⟨(B.g k).1, (B.g k).2, (B.g k).1.2⟩) B.dual
    (fun d h => (B.tors (ι d)).1 ⟨d.2.1, show IsOfFinOrder (cl v.1.D .univ d) by rwa [cl, dif_pos d.2]⟩) (fun i => S.proj v (S.part {v} (β.u i))) fun M c t m x => ?_
  exact S.proj_incl v x ▸ β.gen (M.comap (S.proj v).toMonoidHom) (c.preimage (S.proj v).continuous) (fun _ h => t _ (MonoidHom.isOfFinOrder _ h)) m x

def eqs (i : Fin β.h) : σ.B := s (σ.u j.succ (β.u i)) - σ.u j.succ (β.u i)

variable {σ s}
local notation "z" => residue σ.Λ

theorem res_zero {x} (h : x ∈ maximalIdeal σ.B) : z (σ.π x) = 0 :=
  have := IsLocalHom.of_surjective σ.π σ.onto; (residue_eq_zero_iff _).2 (map_nonunit σ.π x h)

theorem res_dvd {x : σ.Λ} (h : (p : σ.Λ) ∣ x) : z x = 0 := by
  obtain ⟨c, rfl⟩ := h; rw [map_mul, ← map_natCast σ.π, res_zero (p_mem σ), zero_mul]

variable (sp : σ.IsReflectionTransition v j.castSucc s)
include sp

theorem ideal_equations_sup_torsion : ideal (eqs σ s β) ⊔ (tors O _).map σ.δ = σ.coll v j.castSucc ⊔ (tors O _).map σ.δ := by
  refine le_antisymm (sup_le_sup_right (Box.ideal_le.2 fun _ => sub_mem_coll sp _) _) (sup_le ((coll_le σ).2 fun x => ?_) le_sup_right)
  set K := ideal (eqs σ s β) ⊔ (tors O _).map σ.δ
  let f := S.emb j.castSucc / S.emb j.succ
  have e {x} : x ∈ (Sd.ch (K.comap σ.δ)).ker.comap f.toMonoidHom ↔ (rt σ x : σ.B) - 1 ∈ K := by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, Sd.character_eq_one_iff_sub_one_mem, Ideal.mem_comap, map_sub, map_one]; rfl
  refine e.1 (β.gen _ ((Sd.isClosed_ker (K.comap σ.δ)).preimage f.continuous) (fun x h => e.2 (Ideal.mem_sup_right ?_)) (fun i => e.2 (Ideal.mem_sup_left ?_)) x)
  · rw [tors, Pt.map_augIdeal]; exact Ideal.subset_span ⟨_, f.toMonoidHom.isOfFinOrder h, rfl⟩
  · exact (Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)).1 (Ideal.subset_span ⟨i, s_sub sp _⟩)

theorem derivative_equations_eq_kummer (a i) : z (σ.eis.der a ((σ.π ∘ eqs σ s β) i)) = (S.kummerClass a (β.g i)).val := by
  have e : σ.π (eqs σ s β i) = σ.π (rt σ (S.loc v.1.place (β.g i : F.G))) - 1 := by
    rw [eqs, s_sub sp, map_mul, π_unit σ (β.u i).2, one_mul, map_sub, map_one, β.loc]
  have one : z (σ.π (eqs σ s β i)) = 0 := res_zero (sp.res _)
  have d (l) := res_dvd (σ.der_eq a l _ _ (S.artin_loc (S.mem_primes.1 v.2) (β.g i) (β.g i).2))
  generalize S.loc v.1.place (β.g i : F.G) = x at e d
  have d₁ := d j.castSucc
  have d₂ := d j.succ
  rw [e, map_sub, map_one, sub_eq_zero] at one
  rw [if_neg Fin.castSucc_lt_succ.not_ge, ← rt_mul_chr_succ_eq_chr_castSucc] at d₁
  simp only [le_refl, if_true, map_mul, Derivation.leibniz, map_add, smul_eq_mul, one, map_natCast, map_zero] at d₁ d₂
  rw [Function.comp, e, map_sub, Derivation.map_one_eq_zero, sub_zero]
  exact (((σ.δ.chr (S.emb j.succ x)).isUnit.map σ.π).map z).mul_left_cancel (by linear_combination d₁ - d₂)

theorem card_le {h : ℕ} {y : Fin h → σ.Λ} (hy : ideal y = (σ.coll v j.castSucc).map σ.π) (m : ∀ i, y i ∈ maximalIdeal _) : β.h ≤ h := by
  choose x hx using fun i => Ideal.mem_span_range_iff_exists_fun.1 (show (σ.π ∘ eqs σ s β) i ∈ ideal y from hy.ge (Ideal.mem_map_of_mem _ (sub_mem_coll sp _)))
  let A := Matrix.of fun i k => z (σ.eis.der (β.η i) (y k))
  let B := Matrix.of fun k i => z (x i k)
  have : A * B = 1 := Matrix.ext fun i l => by
    have := derivative_equations_eq_kummer β sp (β.η i) l
    rw [← hx, β.dual] at this
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply, (residue_eq_zero_iff _).2 (m _), apply_ite ZMod.val, ZMod.val_one, mul_comm] using this
  simpa [this] using (A.rank_mul_le_left B).trans A.rank_le_width

end ArtinAllFields.EisensteinContinuation₃.CollisionCodimension
