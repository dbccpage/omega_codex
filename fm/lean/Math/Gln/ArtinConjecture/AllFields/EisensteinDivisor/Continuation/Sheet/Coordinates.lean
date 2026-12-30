import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.SpecialPoint
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R : Type} [CommRing R] [IsLocalRing R] {s : ℕ} {b : Fin s → S.H}

variable (j b) in
def eqns (x : Pt O (S.Tor (n + 2)) R) : Fin (n + 2) × Fin s ⊕ {i // i ≠ j} × Fin 2 → R :=
  Sum.elim (fun k => x.chr (S.emb k.1 (b k.2)) - 1) fun k => rat x k.1.1.castSucc k.1.1.succ (![S.zeta, S.zeta'] k.2)

theorem eqns_indep (hU : S.HasSplitArtinAndInjectiveUnits) (hb : IsUBasis S b) {x : Pt O (S.Tor (n + 2)) R} (et : PEtale p x) (sp : IsRegularChainOffColumn S j (S.ratios x.centre))
    {K : Type} [Field K] [CharP K p] {g : R →+* K} (ht : (tors O _).map x ≤ RingHom.ker g) (c : _ → K)
    (hc : ∀ D, IsDer g D → (∀ r ∈ (tors O _).map x, D r = 0) → ∑ i, c i * D (eqns j b x i) = 0) : ∀ i, c i = 0 := by
  simp only [eqns, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
  have lk : ∀ k, c (.inr k) = 0 := Prod.forall.2 fun i => by
    have key (ξ) (hξ : ξ ∈ S.homs ℤ_[p]) : c (.inr (i, 0)) * g (rat x i.1.castSucc i.1.succ (S.zetaMul ξ)) +
        c (.inr (i, 1)) * g (rat x i.1.castSucc i.1.succ (S.zetaMul (F.dε * ξ))) = 0 := by
      obtain ⟨f, rfl⟩ := exists_cls hξ
      obtain ⟨D, t⟩ := exists_tw (i.1 + 1) g f et
      have e := hc D t.der fun r m => (t.tors_le ht m).2
      have z (k) : S.art (b k) = 1 := hb.mem k
      simp only [t.der.sub, t.der.one, t.chr, tw_emb, z, map_one, inv_one, ite_self, toAdd_one, map_zero, mul_zero, sub_zero, Finset.sum_const_zero, zero_add] at e
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single i, Fin.sum_univ_two] at e
      · obtain ⟨u, v⟩ := t.rat_zeta hU (a := i.1.castSucc) (c := i.1.succ) (Nat.lt_succ_self _) le_rfl
        rw [← u, ← v]; exact e
      · refine fun l ne => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (t.rat_zero ?_ _)
        have := Fin.val_ne_of_ne (Subtype.coe_ne_coe.2 ne)
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
    obtain ⟨ξ, h₁, ξ', h₂, ne⟩ := (sp.link i.1.castSucc i.1.succ rfl ((Fin.succ_injective _).ne i.2)).exists_minor
    replace ne := ((notMem_maximalIdeal.1 (mt mem_ratios.2 ne)).map g).ne_zero
    simp only [RingHom.map_sub, RingHom.map_mul] at ne
    have two {x y a b a' b' : K} (ne : a * b' - a' * b ≠ 0) (e : x * a + y * b = 0) (e' : x * a' + y * b' = 0) : x = 0 ∧ y = 0 :=
      ⟨mul_right_cancel₀ ne (by linear_combination b' * e - b * e'), mul_right_cancel₀ ne (by linear_combination a * e' - a' * e)⟩
    exact Fin.forall_fin_two.2 (two ne (key ξ h₁) (key ξ' h₂))
  refine Sum.rec (fun k => ?_) lk
  obtain ⟨η, d⟩ : ∃ η : S.Tor (n + 2) →* Multiplicative ℤ_[p], ∀ l : _ × _, padicIntHom p K (η (S.emb l.1 (b l.2))).toAdd = if l = k then 1 else 0 := by
    obtain ⟨η, hη⟩ := hb.dual k.2
    refine ⟨η.comp (Pi.evalMonoidHom _ k.1), fun l => (?_ : padicIntHom p K (η (S.emb l.1 (b l.2) k.1)).toAdd = _)⟩
    rw [emb_apply]
    by_cases h : k.1 = l.1
    · simp [h, hη, Prod.ext_iff]
    · simp [h, Ne.symm h, Prod.ext_iff]
  obtain ⟨D, ⟨hD, eq⟩, -⟩ := (isDer_tan (g.comp x) η).extend et
  have v (t) : D (x.chr t - 1) = g (x.chr t) * padicIntHom p K (η t).toAdd := by rw [hD.sub, hD.one, sub_zero]; exact (eq _).trans (tan_chr ..)
  have le : (tors O _).map x ≤ firstOrderComap hD ⊥ := by
    rw [tors, Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff] at ht ⊢
    exact fun t m => ⟨ht m, by simp only [Ideal.mem_bot, v, (η.isOfFinOrder m).eq_one', toAdd_one, map_zero, mul_zero]⟩
  simpa only [lk, zero_mul, Finset.sum_const_zero, add_zero, v, d, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ((Units.isUnit _).map g).mul_left_eq_zero] using hc D hD fun _ m => (le m).2

theorem exists_coord_tor (hb : IsUBasis S b) {x : Pt O (S.Tor N) R} (et : PEtale p x) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → R ⧸ (tors O _).map x), Sheet.IsCoord p u := by
  have rk := hb.rank
  generalize Module.finrank ℤ_[p] (S.homs ℤ_[p]) = r at rk
  obtain ⟨π, su, t⟩ := rk
  exact ⟨_, inferInstance, exists_coord_tors (ι := Fin N × (Fin s ⊕ Fin r)) (.mk' (fun g : S.Tor N => .ofAdd fun i => (π (g i.1)).toAdd i.2)
      fun g g' => funext fun i => congrFun (map_mul π _ _) i.2)
    (fun v => ⟨fun i => Function.surjInv su (.ofAdd fun k => v.toAdd (i, k)), funext fun i => congrFun (Function.surjInv_eq su _) i.2⟩)
    (fun g e => .pi fun i => t _ (funext fun k => congrFun e (i, k))) et⟩

variable (P : Th.ComplexesTheorems) (σ : Spot Th S j)
include P

theorem spot_gens (hb : IsUBasis S b) : ∃ (ι : Type) (_ : Fintype ι) (f : ι → σ.B),
    Fintype.card ι + j = (n + 2) * s + n * 2 ∧ RingHom.ker σ.π = (tors O _).map σ.δ ⊔ ideal f := by
  obtain ⟨ι, _, f, card, e⟩ := (P.upTo σ.large).exists_gens hb (spot_near σ)
  refine ⟨ι ⊕ Set.Ici j.succ × Fin s ⊕ Set.Ioi j × Fin 2, inferInstance, Sum.elim f (Sum.elim (fun k => σ.δ.chr (S.emb k.1.1 (b k.2)) - 1)
    fun k => rat σ.δ k.1.1.castSucc k.1.1.succ (![S.zeta, S.zeta'] k.2)), ?_, σ.ker.trans (eq_of_forall_ge_iff fun K => low_le.trans ?_)⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card, Fintype.card_Ici, Fintype.card_Ioi, Fin.card_Ici, Fin.card_Ioi, Fin.val_succ]
    have : (j + 1) * s + (n + 1 + 1 - (j + 1)) * s = (n + 2) * s := by rw [← add_mul]; congr 1; omega
    omega
  by_cases t : (tors O _).map σ.δ ≤ K
  swap; · simp only [sup_le_iff, t, false_and, and_false]
  have I (i) := congrArg (· ≤ K) (hb.map_globalCharacterIdeal_sup_torsion σ.δ i)
  simp only [Ideal.map_sup, sup_le_iff, t, true_and, and_true] at I
  simp only [e, I, sup_le_iff, t, (tors_head σ.δ).trans t, true_and, FlagBlowupChart.ideal_le, Sum.forall, Prod.forall, Subtype.forall, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_two]
  rfl

theorem spot_coord (a : Set.Iio j → S.H) (ha : ∀ i, S.IsChartUnit σ.δ.centre i.1.succ (a i)) :
    IsCoord (Sum.elim ![(p : σ.Λ)] fun i => σ.π (σ.u i.1.succ (a i))) := by
  have := (spot_near σ).pComplete
  have : FFinite p σ.B := .of_completeNoetherianLocal _ _
  obtain ⟨s, b, hb⟩ := exists_uBasis (P.hypU σ.large)
  obtain ⟨ι, _, f, card, ker⟩ := spot_gens P σ hb
  obtain ⟨ν, _, u, hu⟩ := exists_coord_tor hb σ.stalk.etale
  refine coord_cut (PComplete.mem_maximalIdeal p σ.B) hu σ.onto ker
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

theorem spot_smooth : IsCoord ![(p : σ.Λ)] := by
  choose a _ ha using fun i : Set.Iio j => (spot_near σ).seed.exists_isT σ.large ⟨i.1.succ, Nat.succ_lt_succ i.2⟩
  exact (spot_coord P σ a fun i => (isT_head (by omega)).1 (ha i)).comp Sum.inl_injective

end ArtinAllFields.EisensteinContinuation₃.Sh
